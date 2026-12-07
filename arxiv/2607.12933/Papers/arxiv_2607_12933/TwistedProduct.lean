module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Quantum.Sudoku

/-!
# Small-Order Classicality and Twisted Kronecker Products of MOQLS

This module formalizes two foundational pillars for `arXiv:2607.12933v2`:

1. **Classicality of small-order quantum Latin squares (`n ≤ 3`)**: every quantum Latin square on
   a finite carrier of cardinality at most `3` is classical (`isClassical_of_card_le_three`),
   yielding `not_existsNonclassicalMOQLS_of_le_three` and `maxNonclassicalMOQLS_three` (`M(3) = 0`).
2. **Kronecker and twisted Kronecker products of MOQLS**: the entrywise Kronecker vector product
   `kroneckerVec` and quantum Latin square product `prodQLS` preserve pairwise and mutual
   orthogonality (`Orthogonal.prodQLS`, `AreMutuallyOrthogonal.prodQLS`), and twisting a single
   `1 × n₂` block of a classical square by a two-dimensional Hadamard unitary yields a
   non-classical family of `min t₁ t₂` mutually orthogonal quantum Latin squares of order
   `n₁ * n₂` whenever `2 ≤ min t₁ t₂` (`existsNonclassicalMOQLS_mul_of_min_ge_two`,
   `le_maxNonclassicalMOQLS_mul`).

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2607_12933

/-! ### Classicality of quantum Latin squares of order at most three -/

private theorem isClassical_fin_three (Ψ : QuantumLatinSquareOn (Fin 3)) : Ψ.IsClassical := by
  obtain ⟨Ψ', hIso, hStd⟩ := Ψ.exists_isotopic_isStandardFormAt 0
  rw [hIso.isClassical_iff]
  refine QuantumLatinSquareOn.isClassical_of_forall_vecWeight_eq_one fun i j ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi
  · rw [QuantumLatinSquareOn.isStandardFormAt_iff.mp hStd j,
      QuantumLatinSquareOn.vecWeight_basisFun]
  · have hd0 : Ψ' i 0 0 = 0 := hStd.apply_self_eq_zero_of_ne hi 0
    have hd1 : Ψ' i 1 1 = 0 := hStd.apply_self_eq_zero_of_ne hi 1
    have hd2 : Ψ' i 2 2 = 0 := hStd.apply_self_eq_zero_of_ne hi 2
    have hne : ∀ a : Fin 3, Ψ' i a 0 ≠ 0 ∨ Ψ' i a 1 ≠ 0 ∨ Ψ' i a 2 ≠ 0 := by
      intro a
      obtain ⟨k, hk⟩ :=
        QuantumLatinSquareOn.vecSupport_nonempty_of_norm_eq_one (Ψ'.norm_apply i a)
      have hka : Ψ' i a k ≠ 0 := QuantumLatinSquareOn.mem_vecSupport.mp hk
      fin_cases k
      · exact Or.inl hka
      · exact Or.inr (Or.inl hka)
      · exact Or.inr (Or.inr hka)
    have hn0 : Ψ' i 0 1 ≠ 0 ∨ Ψ' i 0 2 ≠ 0 := by
      rcases hne 0 with h | h | h
      · exact absurd hd0 h
      · exact Or.inl h
      · exact Or.inr h
    have hn1 : Ψ' i 1 0 ≠ 0 ∨ Ψ' i 1 2 ≠ 0 := by
      rcases hne 1 with h | h | h
      · exact Or.inl h
      · exact absurd hd1 h
      · exact Or.inr h
    have hn2 : Ψ' i 2 0 ≠ 0 ∨ Ψ' i 2 1 ≠ 0 := by
      rcases hne 2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hd2 h
    have horth : ∀ a b : Fin 3, a ≠ b →
        starRingEnd ℂ (Ψ' i a 0) * Ψ' i b 0 +
          starRingEnd ℂ (Ψ' i a 1) * Ψ' i b 1 +
          starRingEnd ℂ (Ψ' i a 2) * Ψ' i b 2 = 0 := by
      intro a b hab
      have h0 : inner ℂ (Ψ' i a) (Ψ' i b) = 0 := Ψ'.inner_row_eq_zero hab
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h0
      simpa only [RCLike.inner_apply, mul_comm] using h0
    have ho01 : Ψ' i 0 2 = 0 ∨ Ψ' i 1 2 = 0 := by
      have h := horth 0 1 (by decide)
      rw [hd0, hd1, map_zero, zero_mul, mul_zero, zero_add, zero_add, mul_eq_zero,
        map_eq_zero] at h
      exact h
    have ho12 : Ψ' i 1 0 = 0 ∨ Ψ' i 2 0 = 0 := by
      have h := horth 1 2 (by decide)
      rw [hd1, hd2, map_zero, zero_mul, mul_zero, add_zero, add_zero, mul_eq_zero,
        map_eq_zero] at h
      exact h
    have ho02 : Ψ' i 0 1 = 0 ∨ Ψ' i 2 1 = 0 := by
      have h := horth 0 2 (by decide)
      rw [hd0, hd2, map_zero, zero_mul, mul_zero, zero_add, add_zero, mul_eq_zero,
        map_eq_zero] at h
      exact h
    have hsingle : ∀ (v : EuclideanSpace ℂ (Fin 3)) (k : Fin 3),
        v k ≠ 0 → (∀ x : Fin 3, x ≠ k → v x = 0) → QuantumLatinSquareOn.vecWeight v = 1 := by
      intro v k hvk hvx
      rw [QuantumLatinSquareOn.vecWeight_eq_one_iff_vecSupport_eq_singleton]
      refine ⟨k, Finset.ext fun x ↦ ?_⟩
      rw [QuantumLatinSquareOn.mem_vecSupport, Finset.mem_singleton]
      rcases eq_or_ne x k with rfl | hxk
      · simp [hvk]
      · simp [hxk, hvx x hxk]
    fin_cases j
    · have hnotboth : ¬ (Ψ' i 0 1 ≠ 0 ∧ Ψ' i 0 2 ≠ 0) := by
        rintro ⟨h01, h02⟩
        have h12 : Ψ' i 1 2 = 0 := ho01.resolve_left h02
        have h10 : Ψ' i 1 0 ≠ 0 := hn1.resolve_right (not_not.mpr h12)
        have h20 : Ψ' i 2 0 = 0 := ho12.resolve_left h10
        have h21 : Ψ' i 2 1 = 0 := ho02.resolve_left h01
        exact hn2.elim (fun h ↦ h h20) (fun h ↦ h h21)
      rcases hn0 with h01 | h02
      · have h02 : Ψ' i 0 2 = 0 := by by_contra h; exact hnotboth ⟨h01, h⟩
        refine hsingle (Ψ' i 0) 1 h01 fun x hx ↦ ?_
        fin_cases x
        · exact hd0
        · exact absurd rfl hx
        · exact h02
      · have h01 : Ψ' i 0 1 = 0 := by by_contra h; exact hnotboth ⟨h, h02⟩
        refine hsingle (Ψ' i 0) 2 h02 fun x hx ↦ ?_
        fin_cases x
        · exact hd0
        · exact h01
        · exact absurd rfl hx
    · have hnotboth : ¬ (Ψ' i 1 0 ≠ 0 ∧ Ψ' i 1 2 ≠ 0) := by
        rintro ⟨h10, h12⟩
        have h02 : Ψ' i 0 2 = 0 := ho01.resolve_right h12
        have h01 : Ψ' i 0 1 ≠ 0 := hn0.resolve_right (not_not.mpr h02)
        have h21 : Ψ' i 2 1 = 0 := ho02.resolve_left h01
        have h20 : Ψ' i 2 0 = 0 := ho12.resolve_left h10
        exact hn2.elim (fun h ↦ h h20) (fun h ↦ h h21)
      rcases hn1 with h10 | h12
      · have h12 : Ψ' i 1 2 = 0 := by by_contra h; exact hnotboth ⟨h10, h⟩
        refine hsingle (Ψ' i 1) 0 h10 fun x hx ↦ ?_
        fin_cases x
        · exact absurd rfl hx
        · exact hd1
        · exact h12
      · have h10 : Ψ' i 1 0 = 0 := by by_contra h; exact hnotboth ⟨h, h12⟩
        refine hsingle (Ψ' i 1) 2 h12 fun x hx ↦ ?_
        fin_cases x
        · exact h10
        · exact hd1
        · exact absurd rfl hx
    · have hnotboth : ¬ (Ψ' i 2 0 ≠ 0 ∧ Ψ' i 2 1 ≠ 0) := by
        rintro ⟨h20, h21⟩
        have h10 : Ψ' i 1 0 = 0 := ho12.resolve_right h20
        have h12 : Ψ' i 1 2 ≠ 0 := hn1.resolve_left (not_not.mpr h10)
        have h02 : Ψ' i 0 2 = 0 := ho01.resolve_right h12
        have h01 : Ψ' i 0 1 = 0 := ho02.resolve_right h21
        exact hn0.elim (fun h ↦ h h01) (fun h ↦ h h02)
      rcases hn2 with h20 | h21
      · have h21 : Ψ' i 2 1 = 0 := by by_contra h; exact hnotboth ⟨h20, h⟩
        refine hsingle (Ψ' i 2) 0 h20 fun x hx ↦ ?_
        fin_cases x
        · exact absurd rfl hx
        · exact h21
        · exact hd2
      · have h20 : Ψ' i 2 0 = 0 := by by_contra h; exact hnotboth ⟨h, h21⟩
        refine hsingle (Ψ' i 2) 1 h21 fun x hx ↦ ?_
        fin_cases x
        · exact h20
        · exact absurd rfl hx
        · exact hd2

/-- Every quantum Latin square on a finite carrier of cardinality at most `3` is classical. -/
theorem isClassical_of_card_le_three {α : Type*} [Fintype α] (hcard : Fintype.card α ≤ 3)
    (Ψ : QuantumLatinSquareOn α) : Ψ.IsClassical := by
  rcases Nat.lt_or_eq_of_le hcard with hlt | hcard3
  · exact QuantumLatinSquareOn.isClassical_of_card_le_two (Nat.lt_succ_iff.mp hlt) Ψ
  · let e : α ≃ Fin 3 := Fintype.equivFinOfCardEq hcard3
    let U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (EuclideanSpace.basisFun α ℂ).equiv (EuclideanSpace.basisFun (Fin 3) ℂ) e
    have hIso : Ψ.Isotopic (Ψ.isotopicMap e e U (fun _ _ ↦ 1)) :=
      Ψ.isotopic_isotopicMap e e U (fun _ _ ↦ 1)
    exact hIso.isClassical_iff.mpr (isClassical_fin_three _)

/-- For `n ≤ 3`, no non-classical family of `t` mutually orthogonal quantum Latin squares of
order `n` exists. -/
theorem not_existsNonclassicalMOQLS_of_le_three {n : ℕ} (hn : n ≤ 3) (t : ℕ) :
    ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS t n := by
  intro h
  obtain ⟨F, -, hnc⟩ := (QuantumLatinSquareOn.existsNonclassicalMOQLS_def t n).mp h
  exact hnc (QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr fun r ↦
    isClassical_of_card_le_three (by simpa using hn) (F r))

/-- No non-classical mutually orthogonal quantum Latin squares of order `3` exist: `M(3) = 0`. -/
theorem maxNonclassicalMOQLS_three : QuantumLatinSquareOn.maxNonclassicalMOQLS 3 = 0 :=
  Nat.eq_zero_of_le_zero <| QuantumLatinSquareOn.maxNonclassicalMOQLS_le_of_forall_classical
    fun _ _ _ _ ↦ QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr fun _ ↦
      isClassical_of_card_le_three (by simp) _

/-! ### Kronecker product of quantum Latin squares -/

/-- Coordinatewise Kronecker product of vectors `u : EuclideanSpace ℂ α` and
`v : EuclideanSpace ℂ β` in `EuclideanSpace ℂ (α × β)`. -/
noncomputable def kroneckerVec {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (fun p : α × β ↦ u p.1 * v p.2)

/-- Definitional unfolding of `kroneckerVec`. -/
theorem kroneckerVec_def {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    kroneckerVec u v = WithLp.toLp 2 (fun p : α × β ↦ u p.1 * v p.2) := by
  unfold kroneckerVec; rfl

/-- Coordinate evaluation of `kroneckerVec`. -/
@[simp]
theorem kroneckerVec_apply {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (p : α × β) :
    kroneckerVec u v p = u p.1 * v p.2 := by
  unfold kroneckerVec; rfl

/-- Multiplicativity of the complex `ℓ²` inner product under `kroneckerVec`. -/
theorem inner_kroneckerVec {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : EuclideanSpace ℂ α) (v₁ v₂ : EuclideanSpace ℂ β) :
    inner ℂ (kroneckerVec u₁ v₁) (kroneckerVec u₂ v₂) = inner ℂ u₁ u₂ * inner ℂ v₁ v₂ := by
  simp only [PiLp.inner_apply, kroneckerVec_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The Kronecker product of standard basis vectors is the corresponding product basis vector. -/
theorem kroneckerVec_basisFun {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β) :
    kroneckerVec (EuclideanSpace.basisFun α ℂ a) (EuclideanSpace.basisFun β ℂ b) =
      EuclideanSpace.basisFun (α × β) ℂ (a, b) := by
  classical
  ext ⟨x, y⟩
  simp only [kroneckerVec_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

/-- Entrywise Kronecker product of two quantum Latin squares `Ψ` and `Φ` on `α × β`. -/
noncomputable def prodQLS {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (Φ : QuantumLatinSquareOn β) : QuantumLatinSquareOn (α × β) where
  toFun i j := kroneckerVec (Ψ i.1 j.1) (Φ i.2 j.2)
  row_orthonormal i := by
    classical
    rw [orthonormal_iff_ite]
    intro j j'
    rw [inner_kroneckerVec, Ψ.inner_row_eq_ite, Φ.inner_row_eq_ite]
    by_cases h1 : j.1 = j'.1 <;> by_cases h2 : j.2 = j'.2 <;> simp [Prod.ext_iff, h1, h2]
  col_orthonormal j := by
    classical
    rw [orthonormal_iff_ite]
    intro i i'
    rw [inner_kroneckerVec, Ψ.inner_col_eq_ite, Φ.inner_col_eq_ite]
    by_cases h1 : i.1 = i'.1 <;> by_cases h2 : i.2 = i'.2 <;> simp [Prod.ext_iff, h1, h2]

/-- Definitional unfolding of the underlying map of `prodQLS`. -/
theorem prodQLS_def {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (Φ : QuantumLatinSquareOn β) :
    (prodQLS Ψ Φ).toFun = fun i j ↦ kroneckerVec (Ψ i.1 j.1) (Φ i.2 j.2) := by
  unfold prodQLS; rfl

/-- Evaluating `prodQLS Ψ Φ` at `(i, j)` returns `kroneckerVec (Ψ i.1 j.1) (Φ i.2 j.2)`. -/
@[simp]
theorem prodQLS_apply {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (Φ : QuantumLatinSquareOn β) (i j : α × β) :
    prodQLS Ψ Φ i j = kroneckerVec (Ψ i.1 j.1) (Φ i.2 j.2) := by
  unfold prodQLS; rfl

/-- Pairwise orthogonality of quantum Latin squares is preserved under `prodQLS`. -/
theorem Orthogonal.prodQLS {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ Ψ₂ : QuantumLatinSquareOn α} {Φ₁ Φ₂ : QuantumLatinSquareOn β}
    (hΨ : Ψ₁.Orthogonal Ψ₂) (hΦ : Φ₁.Orthogonal Φ₂) :
    (Papers.arxiv_2607_12933.prodQLS Ψ₁ Φ₁).Orthogonal
      (Papers.arxiv_2607_12933.prodQLS Ψ₂ Φ₂) := by
  rw [QuantumLatinSquareOn.orthogonal_iff_inner]
  intro i₁ j₁ i₂ j₂ hne
  simp only [prodQLS_apply, inner_kroneckerVec]
  have hmul :
      (inner ℂ (Ψ₁ i₁.1 j₁.1) (Ψ₁ i₂.1 j₂.1) * inner ℂ (Φ₁ i₁.2 j₁.2) (Φ₁ i₂.2 j₂.2)) *
        (inner ℂ (Ψ₂ i₁.1 j₁.1) (Ψ₂ i₂.1 j₂.1) * inner ℂ (Φ₂ i₁.2 j₁.2) (Φ₂ i₂.2 j₂.2)) =
      (inner ℂ (Ψ₁ i₁.1 j₁.1) (Ψ₁ i₂.1 j₂.1) * inner ℂ (Ψ₂ i₁.1 j₁.1) (Ψ₂ i₂.1 j₂.1)) *
        (inner ℂ (Φ₁ i₁.2 j₁.2) (Φ₁ i₂.2 j₂.2) * inner ℂ (Φ₂ i₁.2 j₁.2) (Φ₂ i₂.2 j₂.2)) := by
    ring
  rw [hmul]
  by_cases h1 : (i₁.1, j₁.1) = (i₂.1, j₂.1)
  · rcases Prod.mk.inj h1 with ⟨hi1, hj1⟩
    have h2 : (i₁.2, j₁.2) ≠ (i₂.2, j₂.2) := by
      intro h2
      rcases Prod.mk.inj h2 with ⟨hi2, hj2⟩
      exact hne (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2))
    rw [(QuantumLatinSquareOn.orthogonal_iff_inner.mp hΦ) _ _ _ _ h2, mul_zero]
  · rw [(QuantumLatinSquareOn.orthogonal_iff_inner.mp hΨ) _ _ _ _ h1, zero_mul]

/-- Mutual orthogonality of indexed families of quantum Latin squares is preserved componentwise
under `prodQLS`. -/
theorem AreMutuallyOrthogonal.prodQLS {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (h₁ : QuantumLatinSquareOn.AreMutuallyOrthogonal F₁)
    (h₂ : QuantumLatinSquareOn.AreMutuallyOrthogonal F₂) :
    QuantumLatinSquareOn.AreMutuallyOrthogonal
      (fun r ↦ Papers.arxiv_2607_12933.prodQLS (F₁ r) (F₂ r)) :=
  QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun _ _ hrs ↦
    Orthogonal.prodQLS (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp h₁ hrs)
      (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp h₂ hrs)

/-- If `prodQLS Ψ Φ` is classical and `β` is nonempty, then `Ψ` is classical. -/
theorem isClassical_prodQLS_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {Ψ : QuantumLatinSquareOn α} {Φ : QuantumLatinSquareOn β}
    (hC : (prodQLS Ψ Φ).IsClassical) : Ψ.IsClassical := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
  · exact QuantumLatinSquareOn.isClassical_of_card_le_one (by simp) Ψ
  · obtain ⟨b₀⟩ := ‹Nonempty β›
    rw [QuantumLatinSquareOn.isClassical_iff_forall_mem_row a₀]
    intro i₁ j₁
    obtain ⟨⟨j₁', j₂'⟩, c, heq⟩ :=
      (QuantumLatinSquareOn.isClassical_iff_forall_mem_row (a₀, b₀)).mp hC (i₁, b₀) (j₁, b₀)
    simp only [prodQLS_apply] at heq
    have hj₂ : b₀ = j₂' := by
      by_contra hne
      have hin := congrArg (inner ℂ (kroneckerVec (Ψ i₁ j₁) (Φ b₀ b₀))) heq
      rw [inner_smul_right, inner_kroneckerVec, inner_kroneckerVec, Ψ.inner_self_apply,
        Φ.inner_self_apply, Φ.inner_row_eq_zero hne] at hin
      norm_num at hin
    subst hj₂
    obtain ⟨y₀, hy₀⟩ :=
      QuantumLatinSquareOn.vecSupport_nonempty_of_norm_eq_one (Φ.norm_apply b₀ b₀)
    have hy₀_ne : Φ b₀ b₀ y₀ ≠ 0 := QuantumLatinSquareOn.mem_vecSupport.mp hy₀
    refine ⟨j₁', c, ?_⟩
    ext x
    have hx := congrArg (fun w : EuclideanSpace ℂ (α × β) ↦ w (x, y₀)) heq
    simp only [kroneckerVec_apply, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    exact mul_right_cancel₀ hy₀_ne (hx.trans (mul_assoc _ _ _).symm)

/-- If `prodQLS Ψ Φ` is classical and `α` is nonempty, then `Φ` is classical. -/
theorem isClassical_prodQLS_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {Ψ : QuantumLatinSquareOn α} {Φ : QuantumLatinSquareOn β}
    (hC : (prodQLS Ψ Φ).IsClassical) : Φ.IsClassical := by
  rcases isEmpty_or_nonempty β with _ | ⟨⟨b₀⟩⟩
  · exact QuantumLatinSquareOn.isClassical_of_card_le_one (by simp) Φ
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    rw [QuantumLatinSquareOn.isClassical_iff_forall_mem_row b₀]
    intro i₂ j₂
    obtain ⟨⟨j₁', j₂'⟩, c, heq⟩ :=
      (QuantumLatinSquareOn.isClassical_iff_forall_mem_row (a₀, b₀)).mp hC (a₀, i₂) (a₀, j₂)
    simp only [prodQLS_apply] at heq
    have hj₁ : a₀ = j₁' := by
      by_contra hne
      have hin := congrArg (inner ℂ (kroneckerVec (Ψ a₀ a₀) (Φ i₂ j₂))) heq
      rw [inner_smul_right, inner_kroneckerVec, inner_kroneckerVec, Ψ.inner_self_apply,
        Φ.inner_self_apply, Ψ.inner_row_eq_zero hne] at hin
      norm_num at hin
    subst hj₁
    obtain ⟨x₀, hx₀⟩ :=
      QuantumLatinSquareOn.vecSupport_nonempty_of_norm_eq_one (Ψ.norm_apply a₀ a₀)
    have hx₀_ne : Ψ a₀ a₀ x₀ ≠ 0 := QuantumLatinSquareOn.mem_vecSupport.mp hx₀
    refine ⟨j₂', c, ?_⟩
    ext y
    have hy := congrArg (fun w : EuclideanSpace ℂ (α × β) ↦ w (x₀, y)) heq
    simp only [kroneckerVec_apply, PiLp.smul_apply, smul_eq_mul] at hy ⊢
    exact mul_left_cancel₀ hx₀_ne (hy.trans (mul_left_comm _ _ _))

/-- Non-classicality of the left factor propagates to `prodQLS Ψ Φ` over any nonempty `β`. -/
theorem not_isClassical_prodQLS_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {Ψ : QuantumLatinSquareOn α} (hΨ : ¬ Ψ.IsClassical) (Φ : QuantumLatinSquareOn β) :
    ¬ (prodQLS Ψ Φ).IsClassical :=
  fun hC ↦ hΨ (isClassical_prodQLS_left hC)

/-- Non-classicality of the right factor propagates to `prodQLS Ψ Φ` over any nonempty `α`. -/
theorem not_isClassical_prodQLS_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (Ψ : QuantumLatinSquareOn α) {Φ : QuantumLatinSquareOn β} (hΦ : ¬ Φ.IsClassical) :
    ¬ (prodQLS Ψ Φ).IsClassical :=
  fun hC ↦ hΦ (isClassical_prodQLS_right hC)

/-! ### Twisted Kronecker product construction of non-classical MOQLS -/

section TwistedProduct

private noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

private lemma invSqrtTwo_ne_zero : invSqrtTwo ≠ 0 := by
  simp only [invSqrtTwo, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma star_invSqrtTwo : starRingEnd ℂ invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma two_mul_invSqrtTwo_sq : 2 * (invSqrtTwo * invSqrtTwo) = 1 := by
  have hsq : invSqrtTwo * invSqrtTwo = (2 : ℂ)⁻¹ := by
    rw [invSqrtTwo, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

private noncomputable def hadamardBasis {β : Type*} [Fintype β] [DecidableEq β]
    (b₀ b₁ : β) (k : β) : EuclideanSpace ℂ β :=
  if k = b₀ then
    invSqrtTwo • (EuclideanSpace.basisFun β ℂ b₀ + EuclideanSpace.basisFun β ℂ b₁)
  else if k = b₁ then
    invSqrtTwo • (EuclideanSpace.basisFun β ℂ b₀ - EuclideanSpace.basisFun β ℂ b₁)
  else
    EuclideanSpace.basisFun β ℂ k

private lemma orthonormal_hadamardBasis {β : Type*} [Fintype β] [DecidableEq β]
    {b₀ b₁ : β} (hb : b₀ ≠ b₁) :
    Orthonormal ℂ (hadamardBasis b₀ b₁) := by
  have hinner_e : ∀ u v : β,
      inner ℂ (EuclideanSpace.basisFun β ℂ u) (EuclideanSpace.basisFun β ℂ v) =
        if u = v then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun β ℂ).orthonormal
  have hb0 : hadamardBasis b₀ b₁ b₀ =
      invSqrtTwo • (EuclideanSpace.basisFun β ℂ b₀ + EuclideanSpace.basisFun β ℂ b₁) := by
    simp [hadamardBasis]
  have hb1 : hadamardBasis b₀ b₁ b₁ =
      invSqrtTwo • (EuclideanSpace.basisFun β ℂ b₀ - EuclideanSpace.basisFun β ℂ b₁) := by
    simp [hadamardBasis, hb.symm]
  have hbn : ∀ k : β, k ≠ b₀ → k ≠ b₁ →
      hadamardBasis b₀ b₁ k = EuclideanSpace.basisFun β ℂ k := by
    intro k hk0 hk1; simp [hadamardBasis, hk0, hk1]
  rw [orthonormal_iff_ite]
  intro x y
  by_cases hx0 : x = b₀
  · rw [hx0, hb0]
    by_cases hy0 : y = b₀
    · rw [hy0, hb0, inner_smul_left, inner_smul_right, star_invSqrtTwo,
        inner_add_left, inner_add_right, inner_add_right, hinner_e, hinner_e, hinner_e, hinner_e]
      simp only [↓reduceIte, hb, hb.symm]
      calc invSqrtTwo * (invSqrtTwo * (1 + 0 + (0 + 1)))
          = 2 * (invSqrtTwo * invSqrtTwo) := by ring
        _ = 1 := two_mul_invSqrtTwo_sq
    · by_cases hy1 : y = b₁
      · rw [hy1, hb1, inner_smul_left, inner_smul_right, star_invSqrtTwo,
          inner_add_left, inner_sub_right, inner_sub_right, hinner_e, hinner_e, hinner_e, hinner_e]
        simp only [↓reduceIte, hb, hb.symm]
        ring
      · rw [hbn y hy0 hy1, inner_smul_left, inner_add_left, hinner_e, hinner_e]
        simp [Ne.symm hy0, Ne.symm hy1]
  · by_cases hx1 : x = b₁
    · rw [hx1, hb1]
      by_cases hy0 : y = b₀
      · rw [hy0, hb0, inner_smul_left, inner_smul_right, star_invSqrtTwo,
          inner_sub_left, inner_add_right, inner_add_right, hinner_e, hinner_e, hinner_e, hinner_e]
        simp only [↓reduceIte, hb, hb.symm]
        ring
      · by_cases hy1 : y = b₁
        · rw [hy1, hb1, inner_smul_left, inner_smul_right, star_invSqrtTwo,
            inner_sub_left, inner_sub_right, inner_sub_right,
            hinner_e, hinner_e, hinner_e, hinner_e]
          simp only [↓reduceIte, hb, hb.symm]
          calc invSqrtTwo * (invSqrtTwo * (1 - 0 - (0 - 1)))
              = 2 * (invSqrtTwo * invSqrtTwo) := by ring
            _ = 1 := two_mul_invSqrtTwo_sq
        · rw [hbn y hy0 hy1, inner_smul_left, inner_sub_left, hinner_e, hinner_e]
          simp [Ne.symm hy0, Ne.symm hy1]
    · rw [hbn x hx0 hx1]
      by_cases hy0 : y = b₀
      · rw [hy0, hb0, inner_smul_right, inner_add_right, hinner_e, hinner_e]
        simp [hx0, hx1]
      · by_cases hy1 : y = b₁
        · rw [hy1, hb1, inner_smul_right, inner_sub_right, hinner_e, hinner_e]
          simp [hx0, hx1]
        · rw [hbn y hy0 hy1, hinner_e]

private noncomputable def twistedFactor {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ b₁ : β) (i₁ j₁ : α) (k : β) : EuclideanSpace ℂ β :=
  if i₁ = a₀ ∧ j₁ = a₀ then hadamardBasis b₀ b₁ k else EuclideanSpace.basisFun β ℂ k

private lemma orthonormal_twistedFactor {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) {b₀ b₁ : β} (hb : b₀ ≠ b₁) (i₁ j₁ : α) :
    Orthonormal ℂ (twistedFactor a₀ b₀ b₁ i₁ j₁) := by
  by_cases h : i₁ = a₀ ∧ j₁ = a₀
  · have hEq : twistedFactor a₀ b₀ b₁ i₁ j₁ = hadamardBasis b₀ b₁ := by
      ext k x; simp [twistedFactor, h]
    rw [hEq]
    exact orthonormal_hadamardBasis hb
  · have hEq : twistedFactor a₀ b₀ b₁ i₁ j₁ = EuclideanSpace.basisFun β ℂ := by
      ext k x; simp [twistedFactor, h]
    rw [hEq]
    exact (EuclideanSpace.basisFun β ℂ).orthonormal

private noncomputable def twistedProdQLS {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : LatinSquare α) (B : LatinSquare β) (a₀ : α) {b₀ b₁ : β} (hb : b₀ ≠ b₁) :
    QuantumLatinSquareOn (α × β) where
  toFun i j :=
    kroneckerVec (QuantumLatinSquareOn.ofLatinSquare A i.1 j.1)
      (twistedFactor a₀ b₀ b₁ i.1 j.1 (B i.2 j.2))
  row_orthonormal i := by
    rw [orthonormal_iff_ite]
    intro j j'
    rw [inner_kroneckerVec, (QuantumLatinSquareOn.ofLatinSquare A).inner_row_eq_ite]
    by_cases h1 : j.1 = j'.1
    · simp only [h1, ↓reduceIte, one_mul,
        orthonormal_iff_ite.mp (orthonormal_twistedFactor a₀ hb i.1 j'.1),
        (B.row_injective i.2).eq_iff, Prod.ext_iff, true_and]
    · simp [Prod.ext_iff, h1]
  col_orthonormal j := by
    rw [orthonormal_iff_ite]
    intro i i'
    rw [inner_kroneckerVec, (QuantumLatinSquareOn.ofLatinSquare A).inner_col_eq_ite]
    by_cases h1 : i.1 = i'.1
    · simp only [h1, ↓reduceIte, one_mul,
        orthonormal_iff_ite.mp (orthonormal_twistedFactor a₀ hb i'.1 j.1),
        (B.col_injective j.2).eq_iff, Prod.ext_iff, true_and]
    · simp [Prod.ext_iff, h1]

private lemma twistedProdQLS_orthogonal_prodQLS {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : LatinSquare α} {B : LatinSquare β}
    {Ψ : QuantumLatinSquareOn α} {Φ : QuantumLatinSquareOn β}
    (hA : (QuantumLatinSquareOn.ofLatinSquare A).Orthogonal Ψ)
    (hB : (QuantumLatinSquareOn.ofLatinSquare B).Orthogonal Φ)
    (a₀ : α) {b₀ b₁ : β} (hb : b₀ ≠ b₁) :
    (twistedProdQLS A B a₀ hb).Orthogonal (prodQLS Ψ Φ) := by
  rw [QuantumLatinSquareOn.orthogonal_iff_inner]
  intro i₁ j₁ i₂ j₂ hne
  change inner ℂ
      (kroneckerVec (QuantumLatinSquareOn.ofLatinSquare A i₁.1 j₁.1)
        (twistedFactor a₀ b₀ b₁ i₁.1 j₁.1 (B i₁.2 j₁.2)))
      (kroneckerVec (QuantumLatinSquareOn.ofLatinSquare A i₂.1 j₂.1)
        (twistedFactor a₀ b₀ b₁ i₂.1 j₂.1 (B i₂.2 j₂.2))) *
    inner ℂ (prodQLS Ψ Φ i₁ j₁) (prodQLS Ψ Φ i₂ j₂) = 0
  rw [prodQLS_apply, prodQLS_apply, inner_kroneckerVec, inner_kroneckerVec]
  have hmul :
      (inner ℂ (QuantumLatinSquareOn.ofLatinSquare A i₁.1 j₁.1)
          (QuantumLatinSquareOn.ofLatinSquare A i₂.1 j₂.1) *
        inner ℂ (twistedFactor a₀ b₀ b₁ i₁.1 j₁.1 (B i₁.2 j₁.2))
          (twistedFactor a₀ b₀ b₁ i₂.1 j₂.1 (B i₂.2 j₂.2))) *
        (inner ℂ (Ψ i₁.1 j₁.1) (Ψ i₂.1 j₂.1) * inner ℂ (Φ i₁.2 j₁.2) (Φ i₂.2 j₂.2)) =
      (inner ℂ (QuantumLatinSquareOn.ofLatinSquare A i₁.1 j₁.1)
          (QuantumLatinSquareOn.ofLatinSquare A i₂.1 j₂.1) *
        inner ℂ (Ψ i₁.1 j₁.1) (Ψ i₂.1 j₂.1)) *
        (inner ℂ (twistedFactor a₀ b₀ b₁ i₁.1 j₁.1 (B i₁.2 j₁.2))
            (twistedFactor a₀ b₀ b₁ i₂.1 j₂.1 (B i₂.2 j₂.2)) *
          inner ℂ (Φ i₁.2 j₁.2) (Φ i₂.2 j₂.2)) := by
    ring
  rw [hmul]
  by_cases h1 : (i₁.1, j₁.1) = (i₂.1, j₂.1)
  · rcases Prod.mk.inj h1 with ⟨hi1, hj1⟩
    have h2 : (i₁.2, j₁.2) ≠ (i₂.2, j₂.2) := by
      intro h2
      rcases Prod.mk.inj h2 with ⟨hi2, hj2⟩
      exact hne (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2))
    have hinnerB :
        inner ℂ (twistedFactor a₀ b₀ b₁ i₁.1 j₁.1 (B i₁.2 j₁.2))
          (twistedFactor a₀ b₀ b₁ i₂.1 j₂.1 (B i₂.2 j₂.2)) =
        inner ℂ (QuantumLatinSquareOn.ofLatinSquare B i₁.2 j₁.2)
          (QuantumLatinSquareOn.ofLatinSquare B i₂.2 j₂.2) := by
      rw [hi1, hj1, orthonormal_iff_ite.mp (orthonormal_twistedFactor a₀ hb i₂.1 j₂.1),
        QuantumLatinSquareOn.ofLatinSquare_apply, QuantumLatinSquareOn.ofLatinSquare_apply,
        orthonormal_iff_ite.mp (EuclideanSpace.basisFun β ℂ).orthonormal]
    rw [hinnerB, (QuantumLatinSquareOn.orthogonal_iff_inner.mp hB) _ _ _ _ h2, mul_zero]
  · rw [(QuantumLatinSquareOn.orthogonal_iff_inner.mp hA) _ _ _ _ h1, zero_mul]

private lemma not_isClassical_twistedProdQLS {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : LatinSquare α) (B : LatinSquare β) {a₀ a₁ : α} (ha : a₁ ≠ a₀)
    {b₀ b₁ : β} (hb : b₀ ≠ b₁) :
    ¬ (twistedProdQLS A B a₀ hb).IsClassical := by
  intro hC
  obtain ⟨j₂₀, hj₂₀⟩ := B.row_surjective b₀ b₀
  obtain ⟨⟨j₁', j₂'⟩, c, heq⟩ :=
    (QuantumLatinSquareOn.isClassical_iff_forall_mem_row (a₁, b₀)).mp hC (a₀, b₀) (a₀, j₂₀)
  have hL : twistedProdQLS A B a₀ hb (a₀, b₀) (a₀, j₂₀) =
      kroneckerVec (EuclideanSpace.basisFun α ℂ (A a₀ a₀)) (hadamardBasis b₀ b₁ b₀) := by
    change kroneckerVec _ (twistedFactor a₀ b₀ b₁ a₀ a₀ (B b₀ j₂₀)) = _
    rw [hj₂₀, QuantumLatinSquareOn.ofLatinSquare_apply]
    simp [twistedFactor]
  have hR : twistedProdQLS A B a₀ hb (a₁, b₀) (j₁', j₂') =
      EuclideanSpace.basisFun (α × β) ℂ (A a₁ j₁', B b₀ j₂') := by
    change kroneckerVec _ (twistedFactor a₀ b₀ b₁ a₁ j₁' (B b₀ j₂')) = _
    have htf : twistedFactor a₀ b₀ b₁ a₁ j₁' (B b₀ j₂') =
        EuclideanSpace.basisFun β ℂ (B b₀ j₂') := by
      simp [twistedFactor, ha]
    rw [htf, QuantumLatinSquareOn.ofLatinSquare_apply, kroneckerVec_basisFun]
  rw [hL, hR] at heq
  have heq0 := congrArg (fun w : EuclideanSpace ℂ (α × β) ↦ w (A a₀ a₀, b₀)) heq
  have heq1 := congrArg (fun w : EuclideanSpace ℂ (α × β) ↦ w (A a₀ a₀, b₁)) heq
  have hb0 : hadamardBasis b₀ b₁ b₀ b₀ = invSqrtTwo := by
    simp [hadamardBasis, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul, hb.symm]
  have hb1 : hadamardBasis b₀ b₁ b₀ b₁ = invSqrtTwo := by
    simp [hadamardBasis, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
      smul_eq_mul, hb]
  have ha0 : EuclideanSpace.basisFun α ℂ (A a₀ a₀) (A a₀ a₀) = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [kroneckerVec_apply, ha0, hb0, one_mul, PiLp.smul_apply, smul_eq_mul] at heq0
  rw [kroneckerVec_apply, ha0, hb1, one_mul, PiLp.smul_apply, smul_eq_mul] at heq1
  have hne : invSqrtTwo ≠ 0 := invSqrtTwo_ne_zero
  have hjb0 : B b₀ j₂' = b₀ := by
    by_contra h
    have hzero : EuclideanSpace.basisFun (α × β) ℂ (A a₁ j₁', B b₀ j₂') (A a₀ a₀, b₀) = 0 := by
      simp [EuclideanSpace.basisFun_apply, Prod.ext_iff, Ne.symm h]
    rw [hzero, mul_zero] at heq0
    exact hne heq0
  have hjb1 : B b₀ j₂' = b₁ := by
    by_contra h
    have hzero : EuclideanSpace.basisFun (α × β) ℂ (A a₁ j₁', B b₀ j₂') (A a₀ a₀, b₁) = 0 := by
      simp [EuclideanSpace.basisFun_apply, Prod.ext_iff, Ne.symm h]
    rw [hzero, mul_zero] at heq1
    exact hne heq1
  exact hb (hjb0.symm.trans hjb1)

private lemma exists_areMutuallyOrthogonal_eq_ofLatinSquare {ι α : Type*} [Fintype α]
    {F : ι → QuantumLatinSquareOn α} (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F)
    (r₀ : ι) (hC : (F r₀).IsClassical) :
    ∃ (F' : ι → QuantumLatinSquareOn α) (A : LatinSquare α),
      QuantumLatinSquareOn.AreMutuallyOrthogonal F' ∧
        F' r₀ = QuantumLatinSquareOn.ofLatinSquare A := by
  classical
  obtain ⟨U₀, hU₀⟩ := QuantumLatinSquareOn.isClassical_iff_exists_unitary.mp hC
  choose L₀ c₀ hLc₀ using hU₀
  let U : ι → EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    fun r ↦ if r = r₀ then U₀ else LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)
  let c : ι → α → α → Circle :=
    fun r i j ↦ if r = r₀ then (c₀ i j)⁻¹ else 1
  let F' : ι → QuantumLatinSquareOn α :=
    fun r ↦ (F r).isotopicMap (Equiv.refl α) (Equiv.refl α) (U r) (c r)
  have hF'r₀ : ∀ i j : α, F' r₀ i j = EuclideanSpace.basisFun α ℂ (L₀ i j) := by
    intro i j
    simp only [F', U, c, ↓reduceIte, QuantumLatinSquareOn.isotopicMap_apply, Equiv.refl_symm,
      Equiv.refl_apply, hLc₀ i j, smul_smul, Circle.coe_inv,
      inv_mul_cancel₀ (c₀ i j).coe_ne_zero, one_smul]
  have hrow : ∀ i : α, Function.Injective (L₀ i) := fun i j₁ j₂ hj ↦
    ((F' r₀).row_orthonormal i).linearIndependent.injective (by rw [hF'r₀ i j₁, hF'r₀ i j₂, hj])
  have hcol : ∀ j : α, Function.Injective (fun i ↦ L₀ i j) := fun j i₁ i₂ hi ↦
    ((F' r₀).col_orthonormal j).linearIndependent.injective (by
      dsimp only at hi; rw [hF'r₀ i₁ j, hF'r₀ i₂ j, hi])
  let A : LatinSquare α :=
    ⟨L₀, fun i ↦ Finite.injective_iff_bijective.mp (hrow i),
      fun j ↦ Finite.injective_iff_bijective.mp (hcol j)⟩
  exact ⟨F', A, hF.isotopicMap (Equiv.refl α) (Equiv.refl α) U c,
    QuantumLatinSquareOn.ext fun i j ↦
      (hF'r₀ i j).trans (QuantumLatinSquareOn.ofLatinSquare_apply A i j).symm⟩

private lemma existsNonclassicalMOQLS_of_prod {t n₁ n₂ : ℕ}
    (G : Fin t → QuantumLatinSquareOn (Fin n₁ × Fin n₂))
    (hG : QuantumLatinSquareOn.AreMutuallyOrthogonal G)
    (hnc : ¬ QuantumLatinSquareOn.IsClassicalFamily G) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS t (n₁ * n₂) := by
  let e : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
  let U : EuclideanSpace ℂ (Fin n₁ × Fin n₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n₁ * n₂)) :=
    (EuclideanSpace.basisFun (Fin n₁ × Fin n₂) ℂ).equiv
      (EuclideanSpace.basisFun (Fin (n₁ * n₂)) ℂ) e
  let G' : Fin t → QuantumLatinSquareOn (Fin (n₁ * n₂)) :=
    fun r ↦ (G r).isotopicMap e e U (fun _ _ ↦ 1)
  have hIso : QuantumLatinSquareOn.FamilyIsotopic G G' :=
    QuantumLatinSquareOn.familyIsotopic_iff.mpr
      ⟨⟨e, e, fun _ ↦ U, fun _ _ _ ↦ 1, fun r i j ↦ by simp [G']⟩⟩
  exact QuantumLatinSquareOn.existsNonclassicalMOQLS_def _ _ |>.mpr
    ⟨G', hG.isotopicMap e e (fun _ ↦ U) (fun _ _ _ ↦ 1),
      fun hC ↦ hnc (hIso.isClassicalFamily_iff.mpr hC)⟩

/-- Twisted Kronecker product theorem for mutually orthogonal quantum Latin squares: if `t₁`
mutually orthogonal quantum Latin squares of order `n₁ ≥ 2` and `t₂` mutually orthogonal quantum
Latin squares of order `n₂ ≥ 2` exist with `2 ≤ min t₁ t₂`, then there exists a non-classical
family of `min t₁ t₂` mutually orthogonal quantum Latin squares of order `n₁ * n₂`. -/
theorem existsNonclassicalMOQLS_mul_of_min_ge_two {t₁ t₂ n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (h₁ : QuantumLatinSquareOn.ExistsMOQLS t₁ n₁)
    (h₂ : QuantumLatinSquareOn.ExistsMOQLS t₂ n₂)
    (ht : 2 ≤ min t₁ t₂) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS (min t₁ t₂) (n₁ * n₂) := by
  set t := min t₁ t₂
  obtain ⟨F₁₀, hF₁₀⟩ := (QuantumLatinSquareOn.existsMOQLS_def _ _).mp
    (h₁.mono (Nat.min_le_left t₁ t₂))
  obtain ⟨F₂₀, hF₂₀⟩ := (QuantumLatinSquareOn.existsMOQLS_def _ _).mp
    (h₂.mono (Nat.min_le_right t₁ t₂))
  have : Nontrivial (Fin n₁) := Fin.nontrivial_iff_two_le.mpr hn₁
  have : Nontrivial (Fin n₂) := Fin.nontrivial_iff_two_le.mpr hn₂
  have htn₁ : t ≤ n₁ - 1 := by
    simpa only [Fintype.card_fin] using
      QuantumLatinSquareOn.card_le_card_sub_one_of_areMutuallyOrthogonal hF₁₀
  have htn₂ : t ≤ n₂ - 1 := by
    simpa only [Fintype.card_fin] using
      QuantumLatinSquareOn.card_le_card_sub_one_of_areMutuallyOrthogonal hF₂₀
  have hn₁3 : 3 ≤ n₁ := by omega
  have hn₂3 : 3 ≤ n₂ := by omega
  let r₀ : Fin t := ⟨0, by omega⟩
  let a₀ : Fin n₁ := ⟨0, by omega⟩
  let a₁ : Fin n₁ := ⟨1, by omega⟩
  let b₀ : Fin n₂ := ⟨0, by omega⟩
  let b₁ : Fin n₂ := ⟨1, by omega⟩
  have ha : a₁ ≠ a₀ := by simp [a₀, a₁]
  have hb : b₀ ≠ b₁ := by simp [b₀, b₁]
  have : Nonempty (Fin n₁) := ⟨a₀⟩
  have : Nonempty (Fin n₂) := ⟨b₀⟩
  by_cases hC₁ : (F₁₀ r₀).IsClassical
  · by_cases hC₂ : (F₂₀ r₀).IsClassical
    · obtain ⟨F₁, A, hF₁, hA⟩ := exists_areMutuallyOrthogonal_eq_ofLatinSquare hF₁₀ r₀ hC₁
      obtain ⟨F₂, B, hF₂, hB⟩ := exists_areMutuallyOrthogonal_eq_ofLatinSquare hF₂₀ r₀ hC₂
      let G : Fin t → QuantumLatinSquareOn (Fin n₁ × Fin n₂) :=
        fun r ↦ if r = r₀ then twistedProdQLS A B a₀ hb else prodQLS (F₁ r) (F₂ r)
      have hG_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal G := by
        rw [QuantumLatinSquareOn.areMutuallyOrthogonal_iff]
        intro r s hrs
        by_cases hr : r = r₀
        · subst hr
          have hs : s ≠ r₀ := hrs.symm
          simp only [G, ↓reduceIte, hs]
          have horth₁ : (QuantumLatinSquareOn.ofLatinSquare A).Orthogonal (F₁ s) := by
            rw [← hA]
            exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₁ hrs
          have horth₂ : (QuantumLatinSquareOn.ofLatinSquare B).Orthogonal (F₂ s) := by
            rw [← hB]
            exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₂ hrs
          exact twistedProdQLS_orthogonal_prodQLS horth₁ horth₂ a₀ hb
        · by_cases hs : s = r₀
          · subst hs
            simp only [G, hr, ↓reduceIte]
            have horth₁ : (QuantumLatinSquareOn.ofLatinSquare A).Orthogonal (F₁ r) := by
              rw [← hA]
              exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₁ hrs.symm
            have horth₂ : (QuantumLatinSquareOn.ofLatinSquare B).Orthogonal (F₂ r) := by
              rw [← hB]
              exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₂ hrs.symm
            exact (twistedProdQLS_orthogonal_prodQLS horth₁ horth₂ a₀ hb).symm
          · simp only [G, hr, hs, ↓reduceIte]
            exact Orthogonal.prodQLS
              (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₁ hrs)
              (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF₂ hrs)
      have hG_nc : ¬ QuantumLatinSquareOn.IsClassicalFamily G := by
        intro hCF
        have hCr₀ := (QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀
        simp only [G, ↓reduceIte] at hCr₀
        exact not_isClassical_twistedProdQLS A B ha hb hCr₀
      exact existsNonclassicalMOQLS_of_prod G hG_orth hG_nc
    · refine existsNonclassicalMOQLS_of_prod (fun r ↦ prodQLS (F₁₀ r) (F₂₀ r))
        (AreMutuallyOrthogonal.prodQLS hF₁₀ hF₂₀) fun hCF ↦ ?_
      exact not_isClassical_prodQLS_right (F₁₀ r₀) hC₂
        ((QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀)
  · refine existsNonclassicalMOQLS_of_prod (fun r ↦ prodQLS (F₁₀ r) (F₂₀ r))
      (AreMutuallyOrthogonal.prodQLS hF₁₀ hF₂₀) fun hCF ↦ ?_
    exact not_isClassical_prodQLS_left hC₁ (F₂₀ r₀)
      ((QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hCF) r₀)

/-- Product lower bound on `maxNonclassicalMOQLS`: whenever `t₁` MOQLS of order `n₁ ≥ 2` and `t₂`
MOQLS of order `n₂ ≥ 2` exist with `2 ≤ min t₁ t₂`, we have
`min t₁ t₂ ≤ maxNonclassicalMOQLS (n₁ * n₂)`. -/
theorem le_maxNonclassicalMOQLS_mul {t₁ t₂ n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (h₁ : QuantumLatinSquareOn.ExistsMOQLS t₁ n₁)
    (h₂ : QuantumLatinSquareOn.ExistsMOQLS t₂ n₂)
    (ht : 2 ≤ min t₁ t₂) :
    min t₁ t₂ ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS (n₁ * n₂) :=
  QuantumLatinSquareOn.le_maxNonclassicalMOQLS
    (existsNonclassicalMOQLS_mul_of_min_ge_two hn₁ hn₂ h₁ h₂ ht)

end TwistedProduct

end Papers.arxiv_2607_12933

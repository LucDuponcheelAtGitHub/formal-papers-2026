module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.InnerAutomorphisms

/-!
# Generic Optimal-System Solvers for Abelian-Nilradical and `g^(2)_3` Lie Algebras

This module proves generic classification theorems for one-dimensional optimal systems under
`innerAutGroup` (in the sense of `LieAlgebra.IsOptimalOneDimSystem`) covering:

1. 3-dimensional abelian-nilradical Lie algebras with distinct nonzero weights (`Fin 3`, used for
   `g^(1)_1` and `g^(1)_2`).
2. 4-dimensional abelian-nilradical Lie algebras with three pairwise distinct nonzero weights
   (`Fin 4`, used for `g^(2)_1` and `g^(1)_3`).
3. 4-dimensional abelian-nilradical Lie algebras with two equal nonzero weights and one distinct
   weight (`Fin 4`, used for `g^(2)_2`).
4. 5-dimensional non-abelian-nilradical Lie algebras with `[B 2, B 4] = B 3` (`Fin 5`, used for
   `g^(2)_3` with the missing bracket `[∂_z, z ∂_w] = ∂_w`).

## Main declarations

* `Papers.arxiv_2607_02534.hw_of_abelian_nil`,
  `Papers.arxiv_2607_02534.isOptimalOneDimSystem_fin3_distinct`.
* `Papers.arxiv_2607_02534.optVecFin4Distinct`,
  `Papers.arxiv_2607_02534.optVecFin4Equal12`,
  `Papers.arxiv_2607_02534.isOptimalOneDimSystem_fin4_distinct`,
  `Papers.arxiv_2607_02534.isOptimalOneDimSystem_fin4_eq12`.
* `Papers.arxiv_2607_02534.hw_of_g23`,
  `Papers.arxiv_2607_02534.g23_innerAut_invariant`,
  `Papers.arxiv_2607_02534.optVecFin5G23`,
  `Papers.arxiv_2607_02534.isOptimalOneDimSystem_fin5_g23`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 3):
  generic normal-form reductions for `O^(1)_1`–`O^(2)_3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Module

/-! ### 1. Generic Abelian-Nilradical Optimal-System Solvers -/
section GenericSolvers

/-- Weight-additivity hypothesis for `scaleAut` on an abelian-nilradical Lie algebra. -/
theorem hw_of_abelian_nil {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin k) ℝ L) (w : Fin k → ℝ) (hk : 0 < k) (hw0 : w ⟨0, hk⟩ = 0)
    (hbr0 : ∀ i : Fin k, ⁅B ⟨0, hk⟩, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin k, i ≠ ⟨0, hk⟩ → j ≠ ⟨0, hk⟩ → ⁅B i, B j⁆ = 0) :
    ∀ i j m : Fin k, B.repr ⁅B i, B j⁆ m ≠ 0 → w m = w i + w j := by
  intro i j m hm; by_cases hi : i = ⟨0, hk⟩ <;> by_cases hj : j = ⟨0, hk⟩
  · subst hi hj; simp at hm
  · subst hi; rw [hbr0 j, map_smul, B.repr_self] at hm
    obtain rfl : m = j := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
    rw [hw0, zero_add]
  · subst hj; rw [← lie_skew, hbr0 i, neg_smul, neg_neg, map_smul, B.repr_self] at hm
    obtain rfl : m = i := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
    rw [hw0, add_zero]
  · rw [hbr_nil i j hi hj] at hm; simp at hm

private lemma ne_zero_of_repr_ne_zero {k : ℕ} {L : Type*} [AddCommGroup L] [Module ℝ L]
    {B : Basis (Fin k) ℝ L} {x : L} {i : Fin k} (h : B.repr x i ≠ 0) : x ≠ 0 :=
  fun hx0 ↦ h (by rw [hx0, map_zero, Finsupp.zero_apply])

private lemma abelian_conj_coords {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin k) ℝ L) (w : Fin k → ℝ) (hk : 0 < k) (hw0 : w ⟨0, hk⟩ = 0)
    (hbr0 : ∀ i : Fin k, ⁅B ⟨0, hk⟩, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin k, i ≠ ⟨0, hk⟩ → j ≠ ⟨0, hk⟩ → ⁅B i, B j⁆ = 0)
    (hwnz : ∃ i₀ : Fin k, i₀ ≠ ⟨0, hk⟩ ∧ w i₀ ≠ 0) {x y : L} {g : L ≃ₗ⁅ℝ⁆ L}
    (hg : g ∈ innerAutGroup B w (hw_of_abelian_nil B w hk hw0 hbr0 hbr_nil))
    {c : ℝ} (hc : c ≠ 0) (hgx : g x = c • y) :
    (B.repr x ⟨0, hk⟩ ≠ 0 → B.repr y ⟨0, hk⟩ ≠ 0) ∧
    (B.repr x ⟨0, hk⟩ = 0 → B.repr y ⟨0, hk⟩ = 0 ∧
      ∃ ε : ℝ, ∀ i : Fin k, B.repr x i * Real.exp (ε * w i) = c * B.repr y i) := by
  obtain ⟨hg0, ε, hgε⟩ := innerAutGroup_abelian_invariant B w _ hk hw0 hbr0 hbr_nil hwnz hg
  have h0 : B.repr x ⟨0, hk⟩ = c * B.repr y ⟨0, hk⟩ := by
    have h' := congrArg (fun z ↦ B.repr z ⟨0, hk⟩) hgx; rw [hg0 x, map_smul] at h'; exact h'
  refine ⟨fun hx0 hy0 ↦ hx0 (by rw [h0, hy0, mul_zero]), fun hx0 ↦ ?_⟩
  have hge : ∀ i, B.repr x i * Real.exp (ε * w i) = c * B.repr y i := fun i ↦ by
    have hi := congrArg (fun z ↦ B.repr z i) hgx
    rw [hgε x hx0 i, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi; linarith
  exact ⟨(abelian_coord_zero_iff hc (hge ⟨0, hk⟩)).mpr hx0, ε, hge⟩

private inductive Fin3Dist {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 3) ℝ L) (v : L) : Prop
  | c0 : B.repr v 0 ≠ 0 → v = B 0 → Fin3Dist B v
  | c1 : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → v = B 1 → Fin3Dist B v
  | c2 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 ≠ 0 → v = B 2 → Fin3Dist B v
  | c12 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 →
      s ∈ ({1, -1} : Set ℝ) → v = B 1 + s • B 2 → Fin3Dist B v

private lemma fin3_char {L : Type*} [LieRing L] [LieAlgebra ℝ L] {B : Basis (Fin 3) ℝ L} {v : L}
    (hv : v ∈ ({B 0, B 1, B 2, B 1 + B 2, B 1 - B 2} : Set L)) : Fin3Dist B v := by
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .c0 (by simp) rfl
  · exact .c1 (by simp) (by simp) (by simp) rfl
  · exact .c2 (by simp) (by simp) (by simp) rfl
  · exact .c12 1 (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c12 (-1) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])

/-- Optimal 1-dimensional representative system `{B 0, B 1, B 2, B 1 + B 2, B 1 - B 2}` for a
3-dimensional abelian-nilradical Lie algebra with distinct nonzero weights `w 1 ≠ w 2`. -/
theorem isOptimalOneDimSystem_fin3_distinct {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 3) ℝ L) (w : Fin 3 → ℝ) (hw0 : w 0 = 0)
    (hbr0 : ∀ i : Fin 3, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0) (hw12 : w 1 ≠ w 2) :
    LieAlgebra.IsOptimalOneDimSystem
      (innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil))
      {B 0, B 1, B 2, B 1 + B 2, B 1 - B 2} := by
  have hw_nz : ∀ i : Fin 3, i ≠ 0 → w i ≠ 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | exact hw1 | exact hw2
  refine (LieAlgebra.isOptimalOneDimSystem_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro x hx; cases fin3_char hx <;> exact ne_zero_of_repr_ne_zero (by assumption)
  · intro v hv; by_cases hv0 : B.repr v 0 ≠ 0
    · obtain ⟨g, hg, hgv⟩ := kill_nilradical_abelian B w _ (by decide) hbr0 hbr_nil hw_nz v hv0
      exact ⟨B 0, by simp, g, hg, B.repr v 0, hv0, hgv⟩
    · push Not at hv0
      have hsum : v = B.repr v 1 • B 1 + B.repr v 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_three, hv0, zero_smul, zero_add]
      by_cases hv1 : B.repr v 1 = 0 <;> by_cases hv2 : B.repr v 2 = 0
      · exfalso; apply hv; rw [hsum, hv1, hv2]; simp
      · exact ⟨B 2, by simp, .refl, .refl, B.repr v 2, hv2,
          by conv_lhs => rw [LieEquiv.refl_apply, hsum, hv1]; simp⟩
      · exact ⟨B 1, by simp, .refl, .refl, B.repr v 1, hv1,
          by conv_lhs => rw [LieEquiv.refl_apply, hsum, hv2]; simp⟩
      · obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w _ hw12 hv1 hv2
        refine ⟨B 1 + s • B 2, by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg],
          scaleAut B w _ ε, .scale ε, c, hc, ?_⟩; rw [hsum]; exact hsc
  · intro x hx y hy ⟨g, hg, c, hc, hgx⟩
    obtain ⟨hcy0, hc0⟩ :=
      abelian_conj_coords B w (by decide) hw0 hbr0 hbr_nil ⟨1, by decide, hw1⟩ hg hc hgx
    by_cases hx0 : B.repr x 0 = 0
    · obtain ⟨hy0, ε, hge⟩ := hc0 hx0
      have hz1 := abelian_coord_zero_iff hc (hge 1); have hz2 := abelian_coord_zero_iff hc (hge 2)
      cases fin3_char hx <;> cases fin3_char hy
      all_goals try first
        | exact absurd hx0 ‹_› | exact absurd hy0 ‹_› | exact absurd (hz1.mp ‹_›) ‹_›
        | exact absurd (hz1.mpr ‹_›) ‹_› | exact absurd (hz2.mp ‹_›) ‹_›
        | exact absurd (hz2.mpr ‹_›) ‹_› | (subst_vars; rfl)
      case c12.c12 s₁ _ _ _ hs₁ hx_eq s₂ _ _ _ hs₂ hy_eq =>
        subst hx_eq hy_eq; have hnn := abelian_prod_nonneg (hge 1) (hge 2)
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
          first | rfl | (exfalso; simp at hnn; linarith)
    · have hy0 := hcy0 hx0; cases fin3_char hx <;> cases fin3_char hy
      all_goals first
        | (subst_vars; rfl) | exact absurd ‹B.repr x 0 = 0› hx0 | exact absurd ‹B.repr y 0 = 0› hy0

private lemma fin4_exists_reduce {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 4) ℝ L) (w : Fin 4 → ℝ) (hw0 : w 0 = 0)
    (hbr0 : ∀ i : Fin 4, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0) (hw3 : w 3 ≠ 0) (hw13 : w 1 ≠ w 3) (hw23 : w 2 ≠ w 3)
    {S : Set L} (h0 : B 0 ∈ S)
    (hS : {B 1, B 2, B 3, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3} ⊆ S) (v : L) (hv : v ≠ 0)
    (h12 : B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 →
      v = B.repr v 1 • B 1 + B.repr v 2 • B 2 + B.repr v 3 • B 3 →
      ∃ y ∈ S, ∃ g ∈ innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil),
        ∃ c : ℝ, c ≠ 0 ∧ g v = c • y) :
    ∃ y ∈ S, ∃ g ∈ innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil),
      ∃ c : ℝ, c ≠ 0 ∧ g v = c • y := by
  have hw_nz : ∀ i : Fin 4, i ≠ 0 → w i ≠ 0 := fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | exact hw1 | exact hw2 | exact hw3
  by_cases hv0 : B.repr v 0 ≠ 0
  · obtain ⟨g, hg, hgv⟩ := kill_nilradical_abelian B w _ (by decide) hbr0 hbr_nil hw_nz v hv0
    exact ⟨B 0, h0, g, hg, B.repr v 0, hv0, hgv⟩
  · push Not at hv0
    have hsum : v = B.repr v 1 • B 1 + B.repr v 2 • B 2 + B.repr v 3 • B 3 := by
      conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_four, hv0, zero_smul, zero_add]
    by_cases hv1 : B.repr v 1 = 0
    · by_cases hv2 : B.repr v 2 = 0 <;> by_cases hv3 : B.repr v 3 = 0
      · exfalso; apply hv; rw [hsum, hv1, hv2, hv3]; simp
      · exact ⟨B 3, hS (by simp), .refl, .refl, B.repr v 3, hv3,
          by conv_lhs => rw [LieEquiv.refl_apply, hsum, hv1, hv2]; simp⟩
      · exact ⟨B 2, hS (by simp), .refl, .refl, B.repr v 2, hv2,
          by conv_lhs => rw [LieEquiv.refl_apply, hsum, hv1, hv3]; simp⟩
      · obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w _ hw23 hv2 hv3
        refine ⟨B 2 + s • B 3, hS (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
          scaleAut B w _ ε, .scale ε, c, hc, ?_⟩; rw [hsum, hv1, zero_smul, zero_add]; exact hsc
    · by_cases hv2 : B.repr v 2 = 0
      · by_cases hv3 : B.repr v 3 = 0
        · exact ⟨B 1, hS (by simp), .refl, .refl, B.repr v 1, hv1,
            by conv_lhs => rw [LieEquiv.refl_apply, hsum, hv2, hv3]; simp⟩
        · obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w _ hw13 hv1 hv3
          refine ⟨B 1 + s • B 3, hS (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
            scaleAut B w _ ε, .scale ε, c, hc, ?_⟩; rw [hsum, hv2, zero_smul, add_zero]; exact hsc
      · exact h12 hv1 hv2 hsum

private lemma sign_eq_of_prod {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : Basis (Fin k) ℝ L} {w : Fin k → ℝ} {ε c : ℝ} {x y : L} {i j : Fin k}
    (hi : B.repr x i * Real.exp (ε * w i) = c * B.repr y i)
    (hj : B.repr x j * Real.exp (ε * w j) = c * B.repr y j)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ ({1, -1} : Set ℝ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℝ))
    (hxi : B.repr x i = 1) (hxj : B.repr x j = s₁)
    (hyi : B.repr y i = 1) (hyj : B.repr y j = s₂) : s₁ = s₂ := by
  have hnn := abelian_prod_nonneg hi hj; rw [hxi, hxj, hyi, hyj] at hnn
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- Canonical optimal 1-dimensional representative set for a 4-dimensional abelian-nilradical Lie
algebra with three pairwise distinct nonzero weights. -/
def optVecFin4Distinct {L : Type*} [LieRing L] [LieAlgebra ℝ L] (B : Basis (Fin 4) ℝ L) : Set L :=
  { v | v ∈ ({B 0, B 1, B 2, B 3, B 1 + B 2, B 1 - B 2,
        B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3} : Set L) ∨
    ∃ s ∈ ({1, -1} : Set ℝ), ∃ α : ℝ, α ≠ 0 ∧ v = B 1 + s • B 2 + α • B 3 }

/-- Canonical optimal 1-dimensional representative set for a 4-dimensional abelian-nilradical Lie
algebra with two equal nonzero weights (`w 1 = w 2`) and one distinct nonzero weight (`w 3`). -/
def optVecFin4Equal12 {L : Type*} [LieRing L] [LieAlgebra ℝ L] (B : Basis (Fin 4) ℝ L) : Set L :=
  { v | v ∈ ({B 0, B 1, B 2, B 3, B 1 + B 3, B 1 - B 3, B 2 + B 3, B 2 - B 3} : Set L) ∨
    (∃ α : ℝ, α ≠ 0 ∧ v = B 1 + α • B 2) ∨
    (∃ α : ℝ, α ≠ 0 ∧ ∃ s ∈ ({1, -1} : Set ℝ), v = B 1 + α • B 2 + s • B 3) }

private inductive Fin4Char {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (P2 P3 : ℝ → Prop) (B : Basis (Fin 4) ℝ L) (v : L) : Prop
  | c0 : B.repr v 0 ≠ 0 → v = B 0 → Fin4Char P2 P3 B v
  | c1 : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → B.repr v 3 = 0 →
      v = B 1 → Fin4Char P2 P3 B v
  | c2 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 →
      v = B 2 → Fin4Char P2 P3 B v
  | c3 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 = 0 → B.repr v 3 ≠ 0 →
      v = B 3 → Fin4Char P2 P3 B v
  | c12 (a : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 →
      P2 a → v = B 1 + a • B 2 → Fin4Char P2 P3 B v
  | c13 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → B.repr v 3 ≠ 0 →
      s ∈ ({1, -1} : Set ℝ) → v = B 1 + s • B 3 → Fin4Char P2 P3 B v
  | c23 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 ≠ 0 → B.repr v 3 ≠ 0 →
      s ∈ ({1, -1} : Set ℝ) → v = B 2 + s • B 3 → Fin4Char P2 P3 B v
  | c123 (a b : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 → B.repr v 3 ≠ 0 →
      P2 a → P3 b → v = B 1 + a • B 2 + b • B 3 → Fin4Char P2 P3 B v

private lemma fin4_distinct_char {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : Basis (Fin 4) ℝ L} {v : L} (hv : v ∈ optVecFin4Distinct B) :
    Fin4Char (· ∈ ({1, -1} : Set ℝ)) (· ≠ 0) B v := by
  rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, α, hα, rfl⟩
  · exact .c0 (by simp) rfl
  · exact .c1 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c2 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c3 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c12 1 (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c12 (-1) (by simp) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])
  · exact .c13 1 (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c13 (-1) (by simp) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])
  · exact .c23 1 (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c23 (-1) (by simp) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])
  · exact .c123 s α (by simp) (by simp) (by rcases hs with rfl | rfl <;> simp) (by simp [hα])
      hs hα rfl

private lemma fin4_eq12_char {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : Basis (Fin 4) ℝ L} {v : L} (hv : v ∈ optVecFin4Equal12 B) :
    Fin4Char (· ≠ 0) (· ∈ ({1, -1} : Set ℝ)) B v := by
  rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨α, hα, rfl⟩ |
      ⟨α, hα, s, hs, rfl⟩
  · exact .c0 (by simp) rfl
  · exact .c1 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c2 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c3 (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c13 1 (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c13 (-1) (by simp) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])
  · exact .c23 1 (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c23 (-1) (by simp) (by simp) (by simp) (by simp) (.inr rfl) (by simp [sub_eq_add_neg])
  · exact .c12 α (by simp) (by simp) (by simp [hα]) (by simp) hα rfl
  · exact .c123 α s (by simp) (by simp) (by simp [hα]) (by rcases hs with rfl | rfl <;> simp)
      hα hs rfl

private lemma fin4_disjoint_core {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 4) ℝ L) (w : Fin 4 → ℝ) (hw0 : w 0 = 0)
    (hbr0 : ∀ i : Fin 4, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0) (hw1 : w 1 ≠ 0)
    {P2 P3 : ℝ → Prop} {S : Set L} (hchar : ∀ {v : L}, v ∈ S → Fin4Char P2 P3 B v)
    {x y : L} (hx : x ∈ S) (hy : y ∈ S)
    (hconj : ∃ g ∈ innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil),
      ∃ c : ℝ, c ≠ 0 ∧ g x = c • y)
    (hc12 : ∀ {ε c a₁ a₂}, c ≠ 0 →
      (∀ i : Fin 4, B.repr x i * Real.exp (ε * w i) = c * B.repr y i) →
      P2 a₁ → P2 a₂ → x = B 1 + a₁ • B 2 → y = B 1 + a₂ • B 2 → x = y)
    (hc123 : ∀ {ε c a₁ b₁ a₂ b₂}, c ≠ 0 →
      (∀ i : Fin 4, B.repr x i * Real.exp (ε * w i) = c * B.repr y i) →
      P2 a₁ → P3 b₁ → P2 a₂ → P3 b₂ → x = B 1 + a₁ • B 2 + b₁ • B 3 →
      y = B 1 + a₂ • B 2 + b₂ • B 3 → x = y) : x = y := by
  obtain ⟨g, hg, c, hc, hgx⟩ := hconj
  obtain ⟨hcy0, hc0⟩ :=
    abelian_conj_coords B w (by decide) hw0 hbr0 hbr_nil ⟨1, by decide, hw1⟩ hg hc hgx
  by_cases hx0 : B.repr x 0 = 0
  · obtain ⟨hy0, ε, hge⟩ := hc0 hx0
    have hz1 := abelian_coord_zero_iff hc (hge 1); have hz2 := abelian_coord_zero_iff hc (hge 2)
    have hz3 := abelian_coord_zero_iff hc (hge 3)
    cases hchar hx <;> cases hchar hy
    all_goals try first
      | exact absurd hx0 ‹_› | exact absurd hy0 ‹_› | exact absurd (hz1.mp ‹_›) ‹_›
      | exact absurd (hz1.mpr ‹_›) ‹_› | exact absurd (hz2.mp ‹_›) ‹_›
      | exact absurd (hz2.mpr ‹_›) ‹_› | exact absurd (hz3.mp ‹_›) ‹_›
      | exact absurd (hz3.mpr ‹_›) ‹_› | (subst_vars; rfl)
    case c12.c12 a₁ _ _ _ _ ha₁ hx_eq a₂ _ _ _ _ ha₂ hy_eq => exact hc12 hc hge ha₁ ha₂ hx_eq hy_eq
    case c13.c13 s₁ _ _ _ _ hs₁ hx_eq s₂ _ _ _ _ hs₂ hy_eq =>
      subst hx_eq hy_eq
      rw [sign_eq_of_prod (hge 1) (hge 3) hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
    case c23.c23 s₁ _ _ _ _ hs₁ hx_eq s₂ _ _ _ _ hs₂ hy_eq =>
      subst hx_eq hy_eq
      rw [sign_eq_of_prod (hge 2) (hge 3) hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
    case c123.c123 a₁ b₁ _ _ _ _ ha₁ hb₁ hx_eq a₂ b₂ _ _ _ _ ha₂ hb₂ hy_eq =>
      exact hc123 hc hge ha₁ hb₁ ha₂ hb₂ hx_eq hy_eq
  · have hy0 := hcy0 hx0; cases hchar hx <;> cases hchar hy
    all_goals first
      | (subst_vars; rfl) | exact absurd ‹B.repr x 0 = 0› hx0 | exact absurd ‹B.repr y 0 = 0› hy0

private lemma fin4_eq_c2 {L : Type*} [LieRing L] [LieAlgebra ℝ L] {B : Basis (Fin 4) ℝ L}
    {w : Fin 4 → ℝ} {ε c α₁ α₂ : ℝ} {x y : L}
    (h1 : B.repr x 1 * Real.exp (ε * w 1) = c * B.repr y 1)
    (h2 : B.repr x 2 * Real.exp (ε * w 2) = c * B.repr y 2)
    (hw12 : w 1 = w 2) (c₁ c₂ : ℝ) (hx : x = B 1 + α₁ • B 2 + c₁ • B 3)
    (hy : y = B 1 + α₂ • B 2 + c₂ • B 3) : α₁ = α₂ := by
  subst hx hy
  simpa [B.repr_self] using abelian_eq_of_same_weight h2 h1 hw12.symm (by simp) (by simp)

/-- `optVecFin4Distinct B` is a 1-dimensional optimal system for `innerAutGroup B w` when
`w 1, w 2, w 3` are nonzero and pairwise distinct. -/
theorem isOptimalOneDimSystem_fin4_distinct {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 4) ℝ L) (w : Fin 4 → ℝ) (hw0 : w 0 = 0)
    (hbr0 : ∀ i : Fin 4, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0) (hw3 : w 3 ≠ 0)
    (hw12 : w 1 ≠ w 2) (hw13 : w 1 ≠ w 3) (hw23 : w 2 ≠ w 3) :
    LieAlgebra.IsOptimalOneDimSystem
      (innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil))
      (optVecFin4Distinct B) := by
  refine (LieAlgebra.isOptimalOneDimSystem_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro x hx; cases fin4_distinct_char hx <;> exact ne_zero_of_repr_ne_zero (by assumption)
  · intro v hv
    refine fin4_exists_reduce B w hw0 hbr0 hbr_nil hw1 hw2 hw3 hw13 hw23 (Or.inl (by simp))
      (fun _ h ↦ Or.inl (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      v hv fun hv1 hv2 hv_sum ↦ ?_
    obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w _ hw12 hv1 hv2
    by_cases hv3 : B.repr v 3 = 0
    · refine ⟨B 1 + s • B 2, Or.inl (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
        scaleAut B w _ ε, .scale ε, c, hc, ?_⟩; rw [hv_sum, hv3, zero_smul, add_zero]; exact hsc
    · set α : ℝ := B.repr v 3 * Real.exp (ε * w 3) / c
      refine ⟨B 1 + s • B 2 + α • B 3, Or.inr ⟨s, hs, α,
        div_ne_zero (mul_ne_zero hv3 (Real.exp_ne_zero _)) hc, rfl⟩,
        scaleAut B w _ ε, .scale ε, c, hc, ?_⟩
      rw [hv_sum, map_add, hsc, map_smul, scaleAut_apply_basis,
        smul_add c (B 1 + s • B 2), smul_smul, smul_smul]
      congr 2; dsimp [α]; rw [mul_div_cancel₀ _ hc, mul_comm]
  · intro x hx y hy hconj
    refine fin4_disjoint_core B w hw0 hbr0 hbr_nil hw1 fin4_distinct_char hx hy hconj
      (fun _ hge hs₁ hs₂ hx_eq hy_eq ↦ by
        subst hx_eq hy_eq
        rw [sign_eq_of_prod (hge 1) (hge 2) hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)])
      (fun _ hge hs₁ _ hs₂ _ hx_eq hy_eq ↦ by
        subst hx_eq hy_eq
        have hs := sign_eq_of_prod (hge 1) (hge 2) hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)
        subst hs
        have hεc := abelian_eps_eq_zero_of_diff_weight (hge 1) (hge 2) hw12 (by simp) (by simp)
          (by simp) (by rcases hs₁ with rfl | rfl <;> norm_num)
        have h3 := hge 3; rw [hεc.1, hεc.2, zero_mul, Real.exp_zero, mul_one, one_mul] at h3
        simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, B.repr_self, Finsupp.single_apply] at h3; norm_num at h3; rw [h3])

/-- `optVecFin4Equal12 B` is a 1-dimensional optimal system for `innerAutGroup B w` when
`w 1 = w 2 ≠ 0`, `w 3 ≠ 0`, and `w 1 ≠ w 3`. -/
theorem isOptimalOneDimSystem_fin4_eq12 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 4) ℝ L) (w : Fin 4 → ℝ) (hw0 : w 0 = 0)
    (hbr0 : ∀ i : Fin 4, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr_nil : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw3 : w 3 ≠ 0) (hw12 : w 1 = w 2) (hw13 : w 1 ≠ w 3) :
    LieAlgebra.IsOptimalOneDimSystem
      (innerAutGroup B w (hw_of_abelian_nil B w (by decide) hw0 hbr0 hbr_nil))
      (optVecFin4Equal12 B) := by
  have hw2 : w 2 ≠ 0 := hw12 ▸ hw1; have hw23 : w 2 ≠ w 3 := hw12 ▸ hw13
  refine (LieAlgebra.isOptimalOneDimSystem_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro x hx; cases fin4_eq12_char hx <;> exact ne_zero_of_repr_ne_zero (by assumption)
  · intro v hv
    refine fin4_exists_reduce B w hw0 hbr0 hbr_nil hw1 hw2 hw3 hw13 hw23 (Or.inl (by simp))
      (fun _ h ↦ Or.inl (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      v hv fun hv1 hv2 hv_sum ↦ ?_
    set α : ℝ := B.repr v 2 / B.repr v 1
    by_cases hv3 : B.repr v 3 = 0
    · refine ⟨B 1 + α • B 2, Or.inr (Or.inl ⟨α, div_ne_zero hv2 hv1, rfl⟩),
        .refl, .refl, B.repr v 1, hv1, ?_⟩
      conv_lhs => rw [LieEquiv.refl_apply, hv_sum, hv3, zero_smul, add_zero]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hv1]
    · obtain ⟨ε, s, c, hs, hc, hc1, hsc⟩ := scaleAut_pair_eq B w _ hw13 hv1 hv3
      refine ⟨B 1 + α • B 2 + s • B 3, .inr (.inr ⟨α, div_ne_zero hv2 hv1, s, hs, rfl⟩),
        scaleAut B w _ ε, .scale ε, c, hc, ?_⟩
      have hv' : v = (B.repr v 1 • B 1 + B.repr v 3 • B 3) + B.repr v 2 • B 2 := by
        nth_rw 1 [hv_sum]; abel
      have hca : B.repr v 2 * Real.exp (ε * w 1) = c * α := by rw [hc1]; dsimp [α]; field_simp [hv1]
      rw [hv', map_add, hsc, map_smul, scaleAut_apply_basis, ← hw12, smul_smul, hca]
      simp only [smul_add, smul_smul]; abel
  · intro x hx y hy hconj
    refine fin4_disjoint_core B w hw0 hbr0 hbr_nil hw1 fin4_eq12_char hx hy hconj
      (fun _ hge _ _ hx_eq hy_eq ↦ by
        have hα := fin4_eq_c2 (hge 1) (hge 2) hw12 0 0 (by simpa using hx_eq) (by simpa using hy_eq)
        subst hx_eq hy_eq hα; rfl)
      (fun _ hge _ hs₁ _ hs₂ hx_eq hy_eq ↦ by
        have hα := fin4_eq_c2 (hge 1) (hge 2) hw12 _ _ hx_eq hy_eq; subst hx_eq hy_eq hα
        rw [sign_eq_of_prod (hge 1) (hge 3) hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)])

end GenericSolvers

/-! ### 2. Generic Non-Abelian `g^(2)_3` Optimal-System Solver (`[Z, Z_W] = W`) -/
section GenericG23Solver

/-- Weight-additivity hypothesis for `scaleAut` on a 5-dimensional `g^(2)_3`-type Lie algebra
with `[B 2, B 4] = B 3` and `w 3 = w 2 + w 4`. -/
theorem hw_of_g23 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0) :
    ∀ i j m : Fin 5, B.repr ⁅B i, B j⁆ m ≠ 0 → w m = w i + w j := by
  intro i j m hm; by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; simp at hm
  · subst hi; rw [hbr0 j, map_smul, B.repr_self] at hm
    obtain rfl : m = j := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
    rw [hw0, zero_add]
  · subst hj; rw [← lie_skew, hbr0 i, neg_smul, neg_neg, map_smul, B.repr_self] at hm
    obtain rfl : m = i := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
    rw [hw0, add_zero]
  · by_cases h24 : i = 2 ∧ j = 4
    · rcases h24 with ⟨rfl, rfl⟩; rw [hbr24, B.repr_self] at hm
      obtain rfl : m = 3 := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
      exact hw3
    · by_cases h42 : i = 4 ∧ j = 2
      · rcases h42 with ⟨rfl, rfl⟩; rw [← lie_skew, hbr24, map_neg, B.repr_self] at hm
        obtain rfl : m = 3 := by by_contra h; simp [Finsupp.single_eq_of_ne h] at hm
        rw [hw3, add_comm]
      · rw [hbr_nil i j hi hj h24 h42, map_zero] at hm; simp at hm

private lemma g23_bracket_coord0 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr24 : ⁅B 2, B 4⁆ = B 3) (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    (x y : L) : B.repr ⁅x, y⁆ 0 = 0 := by
  have hbas : ∀ i j : Fin 5, B.repr ⁅B i, B j⁆ 0 = 0 := fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp
    · subst hi; simp [hbr0 j, Finsupp.single_eq_of_ne (Ne.symm hj)]
    · subst hj; rw [← lie_skew, hbr0 i]; simp [Finsupp.single_eq_of_ne (Ne.symm hi)]
    · by_cases h24 : i = 2 ∧ j = 4
      · rcases h24 with ⟨rfl, rfl⟩; simp [hbr24]
      · by_cases h42 : i = 4 ∧ j = 2
        · rcases h42 with ⟨rfl, rfl⟩; rw [← lie_skew, hbr24]; simp
        · simp [hbr_nil i j hi hj h24 h42]
  rw [← B.sum_repr x, ← B.sum_repr y, sum_lie, repr_sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [smul_lie, map_smul, Finsupp.coe_smul, Pi.smul_apply, lie_sum, repr_sum_apply]
    exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by simp [hbas i j])

private lemma g23_bracket_nil {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (hbr24 : ⁅B 2, B 4⁆ = B 3) (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    {y z : L} (hy0 : B.repr y 0 = 0) (hz0 : B.repr z 0 = 0) :
    ⁅y, z⁆ = (B.repr y 2 * B.repr z 4 - B.repr y 4 * B.repr z 2) • B 3 := by
  have hb : ∀ i j : Fin 5, B.repr y i • (B.repr z j • ⁅B i, B j⁆) =
      if i = 2 ∧ j = 4 then (B.repr y 2 * B.repr z 4) • B 3
      else if i = 4 ∧ j = 2 then -(B.repr y 4 * B.repr z 2) • B 3 else 0 := fun i j ↦ by
    by_cases hi : i = 0
    · subst hi; simp [hy0]
    · by_cases hj : j = 0
      · subst hj; simp [hz0]
      · by_cases h24 : i = 2 ∧ j = 4
        · rcases h24 with ⟨rfl, rfl⟩; simp [hbr24, smul_smul]
        · by_cases h42 : i = 4 ∧ j = 2
          · rcases h42 with ⟨rfl, rfl⟩; rw [← lie_skew, hbr24]; simp [smul_smul]
          · simp [h24, h42, hbr_nil i j hi hj h24 h42]
  conv_lhs => rw [← B.sum_repr y, ← B.sum_repr z, sum_lie]
  simp_rw [smul_lie, lie_sum, lie_smul, Finset.smul_sum, hb, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]; module

private lemma g23_lie_lie_eq_zero_of_coord0 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (hbr24 : ⁅B 2, B 4⁆ = B 3) (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    {V y : L} (hV0 : B.repr V 0 = 0) (hy0 : B.repr y 0 = 0) : ⁅V, ⁅V, y⁆⁆ = 0 := by
  rw [g23_bracket_nil B hbr24 hbr_nil hV0 hy0, lie_smul,
    g23_bracket_nil B hbr24 hbr_nil hV0 (by simp)]; simp

private lemma g23_basis_ad_nil_pow2 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i)
    (hbr24 : ⁅B 2, B 4⁆ = B 3) (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    {i : Fin 5} (hi0 : i ≠ 0) (t : ℝ) (y : L) :
    ⁅t • B i, ⁅t • B i, y⁆⁆ = 0 ∧ ((LieAlgebra.ad ℝ L (t • B i)) ^ 2) y = 0 := by
  have hll : ⁅t • B i, ⁅t • B i, y⁆⁆ = 0 := by
    have hs : y = B.repr y 0 • B 0 + (y - B.repr y 0 • B 0) := by abel
    rw [smul_lie, smul_lie, lie_smul]; refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
    conv_lhs => arg 2; rw [hs, lie_add, lie_smul, ← lie_skew, hbr0 i, neg_smul, neg_neg]
    rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, smul_zero, zero_add]
    exact g23_lie_lie_eq_zero_of_coord0 B hbr24 hbr_nil (by simp [hi0]) (by simp)
  exact ⟨hll, by rw [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LieAlgebra.ad_apply, LieAlgebra.ad_apply, hll]⟩

private lemma g23_kill_step {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    {i : Fin 5} (hi0 : i ≠ 0) (hwi : w i ≠ 0) (v : L) (hv0 : B.repr v 0 ≠ 0) :
    ∃ g ∈ innerAutGroup B w (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil),
      B.repr (g v) 0 = B.repr v 0 ∧ B.repr (g v) i = 0 ∧
      (∀ j : Fin 5, j ≠ i → j ≠ 3 → B.repr (g v) j = B.repr v j) := by
  set t : ℝ := -B.repr v i / (B.repr v 0 * w i)
  have hnil : ∀ y : L, ∃ n, ((LieAlgebra.ad ℝ L (t • B i)) ^ n) y = 0 :=
    fun y ↦ ⟨2, (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil hi0 t y).2⟩
  refine ⟨expAdReal (t • B i) hnil, .expAd hnil, ?_⟩
  rw [expAdReal_apply_of_lie_lie_eq_zero hnil
    (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil hi0 t v).1]
  have hs : v = B.repr v 0 • B 0 + (v - B.repr v 0 • B 0) := by abel
  have hBi : t • ⁅B i, v⁆ = (-B.repr v i) • B i +
      (t * (B.repr (B i) 2 * B.repr v 4 - B.repr (B i) 4 * B.repr v 2)) • B 3 := by
    conv_lhs => rw [hs, lie_add, lie_smul, ← lie_skew, hbr0 i, neg_smul, neg_neg,
      g23_bracket_nil B hbr24 hbr_nil (by simp [hi0]) (by simp), smul_add, smul_smul, smul_smul]
    rw [smul_smul]; refine congrArg₂ (· + ·) (by congr 1; dsimp [t]; field_simp [hv0, hwi]) ?_
    simp [Finsupp.sub_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 0)]
  rw [smul_lie, hBi]; refine ⟨by simp [hi0.symm, (by decide : (0 : Fin 5) ≠ 3)], ?_,
    fun j hji hj3 ↦ by simp [hji.symm, hj3.symm]⟩
  by_cases hi3 : i = 3
  · subst hi3; simp
  · simp [hi3]

private lemma g23_kill_coord0 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw2 : w 2 ≠ 0) (hw3nz : w 3 ≠ 0) (hw4 : w 4 ≠ 0)
    (v : L) (hv0 : B.repr v 0 ≠ 0) :
    ∃ g ∈ innerAutGroup B w (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil), g v = B.repr v 0 • B 0 := by
  obtain ⟨g₁, hg₁, h10, h11, h1r⟩ :=
    g23_kill_step B w hw0 hw3 hbr0 hbr24 hbr_nil (by decide) hw1 v hv0
  obtain ⟨g₂, hg₂, h20, h22, h2r⟩ :=
    g23_kill_step B w hw0 hw3 hbr0 hbr24 hbr_nil (by decide) hw2 (g₁ v) (h10 ▸ hv0)
  obtain ⟨g₃, hg₃, h30, h34, h3r⟩ :=
    g23_kill_step B w hw0 hw3 hbr0 hbr24 hbr_nil (by decide) hw4 (g₂ (g₁ v)) (h20 ▸ h10 ▸ hv0)
  obtain ⟨g₄, hg₄, h40, h43, h4r⟩ :=
    g23_kill_step B w hw0 hw3 hbr0 hbr24 hbr_nil (by decide) hw3nz (g₃ (g₂ (g₁ v)))
      (h30 ▸ h20 ▸ h10 ▸ hv0)
  refine ⟨((g₁.trans g₂).trans g₃).trans g₄, .trans (.trans (.trans hg₁ hg₂) hg₃) hg₄, ?_⟩
  apply B.repr.injective; ext k; fin_cases k
  · simp [h40, h30, h20, h10]
  · simp [h4r 1 (by decide) (by decide), h3r 1 (by decide) (by decide),
      h2r 1 (by decide) (by decide), h11]
  · simp [h4r 2 (by decide) (by decide), h3r 2 (by decide) (by decide), h22]
  · simp [h43]
  · simp [h4r 4 (by decide) (by decide), h34]

/-- Coordinate invariance under `innerAutGroup` for 5-dimensional `g^(2)_3`-type Lie algebras:
`B 0` is invariant, nilradical coordinates `1, 2, 4` scale diagonally, and coordinate `3` scales
diagonally whenever both `B 2` and `B 4` components vanish. -/
theorem g23_innerAut_invariant {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) {g : L ≃ₗ⁅ℝ⁆ L}
    (hg : g ∈ innerAutGroup B w (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil)) :
    (∀ v : L, B.repr (g v) 0 = B.repr v 0) ∧
    ∃ ε : ℝ, ∀ v : L, B.repr v 0 = 0 →
      B.repr (g v) 1 = Real.exp (ε * w 1) * B.repr v 1 ∧
      B.repr (g v) 2 = Real.exp (ε * w 2) * B.repr v 2 ∧
      B.repr (g v) 4 = Real.exp (ε * w 4) * B.repr v 4 ∧
      (B.repr v 2 = 0 → B.repr v 4 = 0 → B.repr (g v) 3 = Real.exp (ε * w 3) * B.repr v 3) := by
  have hB0 : ∀ y : L, B.repr ⁅B 0, y⁆ 1 = -w 1 * B.repr y 1 := fun y ↦ by
    conv_lhs => rw [← B.sum_repr y]
    rw [lie_sum, repr_sum_apply, Fin.sum_univ_five]; simp [hbr0]; ring
  induction hg with
  | expAd hV =>
    rename_i V
    have hpow : ∀ n : ℕ, B.repr (((LieAlgebra.ad ℝ L V) ^ n) (B 1)) 1 = (-B.repr V 0 * w 1) ^ n ∧
        B.repr (((LieAlgebra.ad ℝ L V) ^ n) (B 1)) 0 = 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, LieAlgebra.ad_apply]
        have hn1 : B.repr ⁅V - B.repr V 0 • B 0, ((LieAlgebra.ad ℝ L V) ^ n) (B 1)⁆ 1 = 0 := by
          rw [g23_bracket_nil B hbr24 hbr_nil (by simp) ih.2]; simp
        have hs : B.repr ⁅V, ((LieAlgebra.ad ℝ L V) ^ n) (B 1)⁆ 1 =
            (-B.repr V 0 * w 1) * B.repr (((LieAlgebra.ad ℝ L V) ^ n) (B 1)) 1 := by
          nth_rw 1 [← add_sub_cancel (B.repr V 0 • B 0) V]
          rw [add_lie, smul_lie, map_add, map_smul, Finsupp.add_apply, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, hn1, hB0]; ring
        exact ⟨by rw [hs, ih.1, pow_succ'], g23_bracket_coord0 B w hbr0 hbr24 hbr_nil _ _⟩
    obtain ⟨n, hn⟩ := hV (B 1); have hpn := (hpow n).1; rw [hn, map_zero, Finsupp.zero_apply] at hpn
    have hV0 : B.repr V 0 = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_pow_eq_zero hpn.symm)).resolve_right hw1)
    have hV3 : ∀ y : L, ⁅V, ⁅V, ⁅V, y⁆⁆⁆ = 0 := fun y ↦ g23_lie_lie_eq_zero_of_coord0
      B hbr24 hbr_nil hV0 (g23_bracket_coord0 B w hbr0 hbr24 hbr_nil V y)
    refine ⟨fun v ↦ ?_, ⟨0, fun v hv0 ↦ ?_⟩⟩
    · rw [expAdReal_apply_of_lie_lie_lie_eq_zero hV (hV3 v)]
      simp [map_add, map_smul, g23_bracket_coord0 B w hbr0 hbr24 hbr_nil]
    · rw [expAdReal_apply_of_lie_lie_lie_eq_zero hV (hV3 v),
        g23_lie_lie_eq_zero_of_coord0 B hbr24 hbr_nil hV0 hv0, smul_zero, add_zero,
        g23_bracket_nil B hbr24 hbr_nil hV0 hv0]
      exact ⟨by simp, by simp, by simp, fun hv2 hv4 ↦ by rw [hv2, hv4]; simp⟩
  | scale ε => exact ⟨fun v ↦ by rw [repr_scaleAut, hw0, mul_zero, Real.exp_zero, one_mul],
      ⟨ε, fun v _ ↦ ⟨repr_scaleAut B _ _ ε v 1, repr_scaleAut B _ _ ε v 2,
        repr_scaleAut B _ _ ε v 4, fun _ _ ↦ repr_scaleAut B _ _ ε v 3⟩⟩⟩
  | refl => exact ⟨fun _ ↦ rfl, ⟨0, fun _ _ ↦ ⟨by simp, by simp, by simp, fun _ _ ↦ by simp⟩⟩⟩
  | symm _ ih =>
    rename_i g' _; obtain ⟨ih0, ε, ihε⟩ := ih
    refine ⟨fun v ↦ by rw [← ih0 (g'.symm v), LieEquiv.apply_symm_apply], ⟨-ε, fun v hv0 ↦ ?_⟩⟩
    have hs0 : B.repr (g'.symm v) 0 = 0 := by
      have h1 := ih0 (g'.symm v); rw [LieEquiv.apply_symm_apply, hv0] at h1; exact h1.symm
    obtain ⟨h1, h2, h4, h3⟩ := ihε (g'.symm v) hs0; rw [LieEquiv.apply_symm_apply] at h1 h2 h4 h3
    have un : ∀ {i : Fin 5}, B.repr v i = Real.exp (ε * w i) * B.repr (g'.symm v) i →
        B.repr (g'.symm v) i = Real.exp (-ε * w i) * B.repr v i := fun h ↦ by
      rw [h, neg_mul, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    exact ⟨un h1, un h2, un h4, fun hv2 hv4 ↦
      un (h3 (by rw [un h2, hv2, mul_zero]) (by rw [un h4, hv4, mul_zero]))⟩
  | trans _ _ ih1 ih2 =>
    rename_i g₁ g₂ _ _; obtain ⟨ih10, ε1, ih1ε⟩ := ih1; obtain ⟨ih20, ε2, ih2ε⟩ := ih2
    refine ⟨fun v ↦ by simp [ih20, ih10], ⟨ε1 + ε2, fun v hv0 ↦ ?_⟩⟩
    obtain ⟨a1, a2, a4, a3⟩ := ih1ε v hv0
    obtain ⟨b1, b2, b4, b3⟩ := ih2ε (g₁ v) (by rw [ih10 v, hv0])
    have cb : ∀ {i : Fin 5}, B.repr (g₂ (g₁ v)) i = Real.exp (ε2 * w i) * B.repr (g₁ v) i →
        B.repr (g₁ v) i = Real.exp (ε1 * w i) * B.repr v i →
        B.repr (g₂ (g₁ v)) i = Real.exp ((ε1 + ε2) * w i) * B.repr v i := fun hb ha ↦ by
      rw [hb, ha, add_mul, Real.exp_add]; ring
    exact ⟨cb b1 a1, cb b2 a2, cb b4 a4, fun hv2 hv4 ↦
      cb (b3 (by rw [a2, hv2, mul_zero]) (by rw [a4, hv4, mul_zero])) (a3 hv2 hv4)⟩

/-- Repaired optimal 1-dimensional representative set for 5-dimensional `g^(2)_3`-type Lie
algebras (`[B 2, B 4] = B 3`). -/
def optVecFin5G23 {L : Type*} [LieRing L] [LieAlgebra ℝ L] (B : Basis (Fin 5) ℝ L) : Set L :=
  { v | v ∈ ({B 0, B 1, B 2, B 3, B 4, B 1 + B 3, B 1 - B 3, B 1 + B 4, B 1 - B 4,
        B 2 + B 4, B 2 - B 4} : Set L) ∨ (∃ α : ℝ, α ≠ 0 ∧ v = B 1 + α • B 2) ∨
    (∃ α : ℝ, α ≠ 0 ∧ ∃ s ∈ ({1, -1} : Set ℝ), v = B 1 + α • B 2 + s • B 4) }

private inductive Fin5G23 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (v : L) : Prop
  | c0 : B.repr v 0 ≠ 0 → v = B 0 → Fin5G23 B v
  | c1 : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → B.repr v 3 = 0 → B.repr v 4 = 0 →
      v = B 1 → Fin5G23 B v
  | c2 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 → B.repr v 4 = 0 →
      v = B 2 → Fin5G23 B v
  | c3 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 = 0 → B.repr v 3 ≠ 0 → B.repr v 4 = 0 →
      v = B 3 → Fin5G23 B v
  | c4 : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 = 0 → B.repr v 3 = 0 → B.repr v 4 ≠ 0 →
      v = B 4 → Fin5G23 B v
  | c13 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → B.repr v 3 ≠ 0 →
      B.repr v 4 = 0 → s ∈ ({1, -1} : Set ℝ) → v = B 1 + s • B 3 → Fin5G23 B v
  | c14 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 = 0 → B.repr v 3 = 0 →
      B.repr v 4 ≠ 0 → s ∈ ({1, -1} : Set ℝ) → v = B 1 + s • B 4 → Fin5G23 B v
  | c24 (s : ℝ) : B.repr v 0 = 0 → B.repr v 1 = 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 →
      B.repr v 4 ≠ 0 → s ∈ ({1, -1} : Set ℝ) → v = B 2 + s • B 4 → Fin5G23 B v
  | c12 (α : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 →
      B.repr v 4 = 0 → α ≠ 0 → v = B 1 + α • B 2 → Fin5G23 B v
  | c124 (α s : ℝ) : B.repr v 0 = 0 → B.repr v 1 ≠ 0 → B.repr v 2 ≠ 0 → B.repr v 3 = 0 →
      B.repr v 4 ≠ 0 → α ≠ 0 → s ∈ ({1, -1} : Set ℝ) → v = B 1 + α • B 2 + s • B 4 → Fin5G23 B v

private lemma fin5_g23_char {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {B : Basis (Fin 5) ℝ L} {v : L} (hv : v ∈ optVecFin5G23 B) : Fin5G23 B v := by
  rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨α, hα, rfl⟩ | ⟨α, hα, s, hs, rfl⟩
  · exact .c0 (by simp) rfl
  · exact .c1 (by simp) (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c2 (by simp) (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c3 (by simp) (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c4 (by simp) (by simp) (by simp) (by simp) (by simp) rfl
  · exact .c13 1 (by simp) (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c13 (-1) (by simp) (by simp) (by simp) (by simp) (by simp) (.inr rfl)
      (by simp [sub_eq_add_neg])
  · exact .c14 1 (by simp) (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c14 (-1) (by simp) (by simp) (by simp) (by simp) (by simp) (.inr rfl)
      (by simp [sub_eq_add_neg])
  · exact .c24 1 (by simp) (by simp) (by simp) (by simp) (by simp) (.inl rfl) (by simp)
  · exact .c24 (-1) (by simp) (by simp) (by simp) (by simp) (by simp) (.inr rfl)
      (by simp [sub_eq_add_neg])
  · exact .c12 α (by simp) (by simp) (by simp [hα]) (by simp) (by simp) hα rfl
  · exact .c124 α s (by simp) (by simp) (by simp [hα]) (by simp)
      (by rcases hs with rfl | rfl <;> simp) hα hs rfl

private lemma g23_kill_W {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    (v : L) (hv0 : B.repr v 0 = 0) (h24 : B.repr v 2 ≠ 0 ∨ B.repr v 4 ≠ 0) :
    ∃ g ∈ innerAutGroup B w (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil),
      g v = B.repr v 1 • B 1 + B.repr v 2 • B 2 + B.repr v 4 • B 4 := by
  have hsum : v = B.repr v 1 • B 1 + B.repr v 2 • B 2 + B.repr v 3 • B 3 + B.repr v 4 • B 4 := by
    conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_five, hv0, zero_smul, zero_add]
  by_cases hv2 : B.repr v 2 = 0
  · have hv4 : B.repr v 4 ≠ 0 := h24.resolve_left (not_not.mpr hv2)
    set t := -B.repr v 3 / B.repr v 4
    have hn : ∀ y, ∃ n, ((LieAlgebra.ad ℝ L (t • B 2)) ^ n) y = 0 :=
      fun y ↦ ⟨2, (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil (by decide) t y).2⟩
    refine ⟨expAdReal (t • B 2) hn, .expAd hn, ?_⟩
    rw [expAdReal_apply_of_lie_lie_eq_zero hn
        (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil (by decide) t v).1,
      smul_lie, g23_bracket_nil B hbr24 hbr_nil (by simp) hv0, (by simp : B.repr (B 2) 2 = 1),
      (by simp : B.repr (B 2) 4 = 0), one_mul, zero_mul, sub_zero, smul_smul,
      show t * B.repr v 4 = -B.repr v 3 from by dsimp [t]; field_simp [hv4], neg_smul]
    conv_lhs => arg 1; rw [hsum]
    rw [hv2, zero_smul, add_zero]; abel
  · set t := B.repr v 3 / B.repr v 2
    have hn : ∀ y, ∃ n, ((LieAlgebra.ad ℝ L (t • B 4)) ^ n) y = 0 :=
      fun y ↦ ⟨2, (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil (by decide) t y).2⟩
    refine ⟨expAdReal (t • B 4) hn, .expAd hn, ?_⟩
    rw [expAdReal_apply_of_lie_lie_eq_zero hn
        (g23_basis_ad_nil_pow2 B w hbr0 hbr24 hbr_nil (by decide) t v).1,
      smul_lie, g23_bracket_nil B hbr24 hbr_nil (by simp) hv0, (by simp : B.repr (B 4) 2 = 0),
      (by simp : B.repr (B 4) 4 = 1), zero_mul, one_mul, zero_sub, smul_smul,
      show t * -B.repr v 2 = -B.repr v 3 from by dsimp [t]; field_simp [hv2], neg_smul]
    conv_lhs => arg 1; rw [hsum]
    abel

private lemma g23_eq_c2 {L : Type*} [LieRing L] [LieAlgebra ℝ L] {B : Basis (Fin 5) ℝ L}
    {w : Fin 5 → ℝ} {ε c α₁ α₂ : ℝ} {x y : L}
    (h1 : B.repr x 1 * Real.exp (ε * w 1) = c * B.repr y 1)
    (h2 : B.repr x 2 * Real.exp (ε * w 2) = c * B.repr y 2)
    (hw12 : w 1 = w 2) (c₁ c₂ : ℝ) (hx : x = B 1 + α₁ • B 2 + c₁ • B 4)
    (hy : y = B 1 + α₂ • B 2 + c₂ • B 4) : α₁ = α₂ := by
  subst hx hy
  simpa [B.repr_self] using abelian_eq_of_same_weight h2 h1 hw12.symm (by simp) (by simp)

private lemma g23_reduce_124 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ)
    (hw : ∀ i j m, B.repr ⁅B i, B j⁆ m ≠ 0 → w m = w i + w j)
    (hw12 : w 1 = w 2) (hw14 : w 1 ≠ w 4) (hw24 : w 2 ≠ w 4)
    (a b d : ℝ) (h24 : b ≠ 0 ∨ d ≠ 0) :
    ∃ y ∈ optVecFin5G23 B, ∃ g ∈ innerAutGroup B w hw,
      ∃ c : ℝ, c ≠ 0 ∧ g (a • B 1 + b • B 2 + d • B 4) = c • y := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨B 4, .inl (by simp), .refl, .refl, d,
        fun hd ↦ h24.elim (fun h ↦ h hb) (fun h ↦ h hd), by simp [ha, hb]⟩
    · by_cases hd : d = 0
      · exact ⟨B 2, .inl (by simp), .refl, .refl, b, hb, by simp [ha, hd]⟩
      · obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w hw hw24 hb hd
        refine ⟨B 2 + s • B 4, .inl (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
          scaleAut B w hw ε, .scale ε, c, hc, ?_⟩; rw [ha, zero_smul, zero_add]; exact hsc
  · by_cases hb : b = 0
    · have hd : d ≠ 0 := h24.resolve_left (not_not.mpr hb)
      obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w hw hw14 ha hd
      refine ⟨B 1 + s • B 4, .inl (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
        scaleAut B w hw ε, .scale ε, c, hc, ?_⟩; rw [hb, zero_smul, add_zero]; exact hsc
    · set α : ℝ := b / a; by_cases hd : d = 0
      · refine ⟨B 1 + α • B 2, .inr (.inl ⟨α, div_ne_zero hb ha, rfl⟩), .refl, .refl, a, ha, ?_⟩
        simp only [LieEquiv.refl_apply, hd, zero_smul, add_zero, smul_add, smul_smul]
        congr 2; dsimp [α]; field_simp [ha]
      · obtain ⟨ε, s, c, hs, hc, hc1, hsc⟩ := scaleAut_pair_eq B w hw hw14 ha hd
        refine ⟨B 1 + α • B 2 + s • B 4, .inr (.inr ⟨α, div_ne_zero hb ha, s, hs, rfl⟩),
          scaleAut B w hw ε, .scale ε, c, hc, ?_⟩
        have hsp : a • B 1 + b • B 2 + d • B 4 = (a • B 1 + d • B 4) + b • B 2 := by abel
        have hca : b * Real.exp (ε * w 1) = c * α := by rw [hc1]; dsimp [α]; field_simp [ha]
        rw [hsp, map_add, hsc, map_smul, scaleAut_apply_basis, ← hw12, smul_smul, hca]
        simp only [smul_add, smul_smul]; abel

/-- `optVecFin5G23 B` is a 1-dimensional optimal system for `innerAutGroup B w` in a
5-dimensional `g^(2)_3`-type Lie algebra (`[B 2, B 4] = B 3`, `w 1 = w 2 ≠ 0`, `w 4 ≠ 0`,
`w 1 ≠ w 4`, `w 3 ≠ 0`). -/
theorem isOptimalOneDimSystem_fin5_g23 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : Basis (Fin 5) ℝ L) (w : Fin 5 → ℝ) (hw0 : w 0 = 0) (hw3 : w 3 = w 2 + w 4)
    (hbr0 : ∀ i : Fin 5, ⁅B 0, B i⁆ = -(w i) • B i) (hbr24 : ⁅B 2, B 4⁆ = B 3)
    (hbr_nil : ∀ i j : Fin 5,
      i ≠ 0 → j ≠ 0 → ¬(i = 2 ∧ j = 4) → ¬(i = 4 ∧ j = 2) → ⁅B i, B j⁆ = 0)
    (hw1 : w 1 ≠ 0) (hw4 : w 4 ≠ 0) (hw12 : w 1 = w 2) (hw14 : w 1 ≠ w 4) (hw3nz : w 3 ≠ 0) :
    LieAlgebra.IsOptimalOneDimSystem
      (innerAutGroup B w (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil)) (optVecFin5G23 B) := by
  have hw2 : w 2 ≠ 0 := hw12 ▸ hw1; have hw24 : w 2 ≠ w 4 := hw12 ▸ hw14
  have hw13 : w 1 ≠ w 3 := fun h ↦ hw4 (by linarith)
  refine (LieAlgebra.isOptimalOneDimSystem_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro x hx; cases fin5_g23_char hx <;> exact ne_zero_of_repr_ne_zero (by assumption)
  · intro v hv; by_cases hv0 : B.repr v 0 ≠ 0
    · obtain ⟨g, hg, hgv⟩ := g23_kill_coord0 B w hw0 hw3 hbr0 hbr24 hbr_nil hw1 hw2 hw3nz hw4 v hv0
      exact ⟨B 0, .inl (by simp), g, hg, B.repr v 0, hv0, hgv⟩
    · push Not at hv0
      have hsum :
          v = B.repr v 1 • B 1 + B.repr v 2 • B 2 + B.repr v 3 • B 3 + B.repr v 4 • B 4 := by
        conv_lhs => rw [← B.sum_repr v, Fin.sum_univ_five, hv0, zero_smul, zero_add]
      by_cases h24z : B.repr v 2 = 0 ∧ B.repr v 4 = 0
      · have hv13 : v = B.repr v 1 • B 1 + B.repr v 3 • B 3 := by
          conv_lhs => rw [hsum, h24z.1, h24z.2]; simp
        by_cases hv1 : B.repr v 1 = 0 <;> by_cases hv3 : B.repr v 3 = 0
        · exfalso; apply hv; rw [hv13, hv1, hv3]; simp
        · exact ⟨B 3, .inl (by simp), .refl, .refl, B.repr v 3, hv3,
            by conv_lhs => rw [LieEquiv.refl_apply, hv13, hv1]; simp⟩
        · exact ⟨B 1, .inl (by simp), .refl, .refl, B.repr v 1, hv1,
            by conv_lhs => rw [LieEquiv.refl_apply, hv13, hv3]; simp⟩
        · obtain ⟨ε, s, c, hs, hc, -, hsc⟩ := scaleAut_pair_eq B w _ hw13 hv1 hv3
          refine ⟨B 1 + s • B 3, .inl (by rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]),
            scaleAut B w _ ε, .scale ε, c, hc, ?_⟩; conv_lhs => rw [hv13]; exact hsc
      · obtain ⟨g₁, hg₁, hg₁v⟩ :=
          g23_kill_W B w hw0 hw3 hbr0 hbr24 hbr_nil v hv0 (not_and_or.mp h24z)
        obtain ⟨y, hy, g₂, hg₂, c, hc, hgv⟩ := g23_reduce_124 B w
          (hw_of_g23 B w hw0 hw3 hbr0 hbr24 hbr_nil) hw12 hw14 hw24
          (B.repr v 1) (B.repr v 2) (B.repr v 4) (not_and_or.mp h24z)
        exact ⟨y, hy, g₁.trans g₂, .trans hg₁ hg₂, c, hc, by rw [← hg₁v] at hgv; exact hgv⟩
  · intro x hx y hy ⟨g, hg, c, hc, hgx⟩
    obtain ⟨hg0, ε, hgε⟩ := g23_innerAut_invariant B w hw0 hw3 hbr0 hbr24 hbr_nil hw1 hg
    by_cases hx0 : B.repr x 0 = 0
    · obtain ⟨h1, h2, h4, h3⟩ := hgε x hx0
      have eq_of : ∀ i : Fin 5, B.repr (g x) i = Real.exp (ε * w i) * B.repr x i →
          B.repr x i * Real.exp (ε * w i) = c * B.repr y i := fun i hgi ↦ by
        have hi := congrArg (fun z ↦ B.repr z i) hgx
        rw [hgi, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi; linarith
      have hg0x : B.repr x 0 * Real.exp (ε * w 0) = c * B.repr y 0 := by
        have hi := congrArg (fun z ↦ B.repr z 0) hgx
        rw [hg0 x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
        rw [hw0, mul_zero, Real.exp_zero, mul_one]; exact hi
      have hy0 : B.repr y 0 = 0 := (abelian_coord_zero_iff hc hg0x).mpr hx0
      have hge1 := eq_of 1 h1; have hge2 := eq_of 2 h2; have hge4 := eq_of 4 h4
      have hz1 := abelian_coord_zero_iff hc hge1; have hz2 := abelian_coord_zero_iff hc hge2
      have hz4 := abelian_coord_zero_iff hc hge4
      cases fin5_g23_char hx <;> cases fin5_g23_char hy
      all_goals try first
        | exact absurd hx0 ‹_› | exact absurd hy0 ‹_› | exact absurd (hz1.mp ‹_›) ‹_›
        | exact absurd (hz1.mpr ‹_›) ‹_› | exact absurd (hz2.mp ‹_›) ‹_›
        | exact absurd (hz2.mpr ‹_›) ‹_› | exact absurd (hz4.mp ‹_›) ‹_›
        | exact absurd (hz4.mpr ‹_›) ‹_› | (subst_vars; rfl)
      case pos.c1.c13 s₂ _ _ _ _ _ _ =>
        exact absurd ((abelian_coord_zero_iff hc (eq_of 3 (h3 ‹_› ‹_›))).mpr ‹B.repr x 3 = 0›) ‹_›
      case pos.c13.c1 s₁ _ _ _ _ _ _ =>
        exact absurd ((abelian_coord_zero_iff hc (eq_of 3 (h3 ‹_› ‹_›))).mp ‹B.repr y 3 = 0›) ‹_›
      case pos.c13.c13 s₁ _ _ _ _ _ hs₁ hx_eq s₂ _ _ _ _ _ hs₂ hy_eq =>
        have hge3 := eq_of 3 (h3 ‹_› ‹_›); subst hx_eq hy_eq
        rw [sign_eq_of_prod hge1 hge3 hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
      case pos.c14.c14 s₁ _ _ _ _ _ hs₁ hx_eq s₂ _ _ _ _ _ hs₂ hy_eq =>
        subst hx_eq hy_eq
        rw [sign_eq_of_prod hge1 hge4 hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
      case pos.c24.c24 s₁ _ _ _ _ _ hs₁ hx_eq s₂ _ _ _ _ _ hs₂ hy_eq =>
        subst hx_eq hy_eq
        rw [sign_eq_of_prod hge2 hge4 hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
      case pos.c12.c12 α₁ _ _ _ _ _ _ hx_eq α₂ _ _ _ _ _ _ hy_eq =>
        have hα := g23_eq_c2 hge1 hge2 hw12 0 0 (by simpa using hx_eq) (by simpa using hy_eq)
        subst hx_eq hy_eq hα; rfl
      case pos.c124.c124 α₁ s₁ _ _ _ _ _ _ hs₁ hx_eq α₂ s₂ _ _ _ _ _ _ hs₂ hy_eq =>
        have hα := g23_eq_c2 hge1 hge2 hw12 s₁ s₂ hx_eq hy_eq; subst hx_eq hy_eq hα
        rw [sign_eq_of_prod hge1 hge4 hs₁ hs₂ (by simp) (by simp) (by simp) (by simp)]
    · have hy0 : B.repr y 0 ≠ 0 := fun hy0' ↦ hx0 (by
        have h0' := congrArg (fun z ↦ B.repr z 0) hgx
        rw [hg0 x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hy0', mul_zero] at h0'
        exact h0')
      cases fin5_g23_char hx <;> cases fin5_g23_char hy
      all_goals first
        | (subst_vars; rfl) | exact absurd ‹B.repr x 0 = 0› hx0 | exact absurd ‹B.repr y 0 = 0› hy0

end GenericG23Solver

end Papers.arxiv_2607_02534

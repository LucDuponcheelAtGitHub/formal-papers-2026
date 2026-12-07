module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Papers.arxiv_2608_15836.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total unimodularity and integrality of the incremental relaxation

Formalizes the total unimodularity and integrality arguments in Section 2 (and the `β = 0` case
of Section 3) of `arXiv:2608.15836` over an arbitrary linearly ordered field `K`.

## Main results

* `incrementalConstraintMatrix_ghouilaHouri`: Ghouila--Houri row signing for the constraint matrix
  of (Eqs. (4)–(5)).
* `incrementalConstraintMatrix_isTotallyUnimodular`: `Matrix.IsTotallyUnimodular` for the
  incremental constraint matrix.
* `exists_optimal_extremePoint_of_nonneg_le`: any minimizer of a linear functional over a
  nonnegative-orthant polyhedron `{z ≥ 0 | A *ᵥ z ≤ b}` can be replaced by an extreme point.
* `extremePoints_relaxedNeighborhood_subset_neighborhood`: every extreme point of the relaxed
  neighborhood `X'(x, r)` is binary (`y ∈ X(x, r)`).
* `incremental_relaxation_eq`: relaxing `y ∈ {0, 1}^N` to `y ∈ [0, 1]^N` preserves the optimal
  incremental value.
-/

public section

namespace Papers.arxiv_2608_15836

open Matrix

section TotalUnimodularity

variable {K : Type*} [Field K] [LinearOrder K]

/-- Constraint matrix of the inner incremental constraints (Eqs. (4)–(5))
for a fixed binary first-stage vector `x`. Rows `inl i` encode `∑_j y_{ij} = 1` and row `inr ()`
encodes `∑_{ij} x_{ij} y_{ij} ≥ r`. -/
def incrementalConstraintMatrix (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    Matrix (Fin inst.n ⊕ Unit) (ItemIdx inst) ℤ
  | Sum.inl i, p => if p.1 = i then 1 else 0
  | Sum.inr (), p => if x p = 1 then 1 else 0

/-- Ghouila--Houri row-signing witness for `incrementalConstraintMatrix`: assigning `+1` to group
rows (`inl i`) and `-1` to the cardinality row (`inr ()`) produces column sums in `{-1, 0, 1}`
for every subset of rows `R`. -/
theorem incrementalConstraintMatrix_ghouilaHouri (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (R : Finset (Fin inst.n ⊕ Unit)) :
    let ε : Fin inst.n ⊕ Unit → ℤ := fun row ↦ match row with | Sum.inl _ => 1 | Sum.inr () => -1
    ∀ p : ItemIdx inst,
      ∑ row ∈ R, ε row * incrementalConstraintMatrix inst x row p ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  intro ε p
  have hsum :
      ∑ row ∈ R, ε row * incrementalConstraintMatrix inst x row p =
        (if Sum.inl p.1 ∈ R then (1 : ℤ) else 0) -
        (if Sum.inr () ∈ R ∧ x p = 1 then (1 : ℤ) else 0) := by
    have hsub : ∀ row ∈ R,
        ε row * incrementalConstraintMatrix inst x row p ≠ 0 →
          row = Sum.inl p.1 ∨ row = Sum.inr () := by
      intro row _ hne
      cases row with
      | inl i =>
        by_cases h : p.1 = i
        · exact Or.inl (by subst h; rfl)
        · exfalso; apply hne; simp [ε, incrementalConstraintMatrix, h]
      | inr u =>
        cases u; exact Or.inr rfl
    have hpair :
        ∑ row ∈ R, ε row * incrementalConstraintMatrix inst x row p =
          ∑ row ∈ R ∩ ({Sum.inl p.1, Sum.inr ()} : Finset (Fin inst.n ⊕ Unit)),
            ε row * incrementalConstraintMatrix inst x row p := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun row hR hnot ↦ ?_
      by_contra hne
      have hor := hsub row hR hne
      apply hnot
      exact Finset.mem_inter.mpr ⟨hR, by simp [hor]⟩
    rw [hpair]
    have hdisj : Sum.inl p.1 ≠ (Sum.inr () : Fin inst.n ⊕ Unit) := by simp
    have hdecomp : R ∩ ({Sum.inl p.1, Sum.inr ()} : Finset (Fin inst.n ⊕ Unit)) =
        (if Sum.inl p.1 ∈ R then {Sum.inl p.1} else ∅) ∪
        (if Sum.inr () ∈ R then {Sum.inr ()} else ∅) := by
      ext row
      by_cases h1 : Sum.inl p.1 ∈ R <;> by_cases h2 : Sum.inr () ∈ R <;>
        simp [h1, h2]
    rw [hdecomp, Finset.sum_union]
    · by_cases h1 : Sum.inl p.1 ∈ R <;> by_cases h2 : Sum.inr () ∈ R <;>
        by_cases h3 : x p = 1 <;>
        simp [h1, h2, h3, ε, incrementalConstraintMatrix]
    · by_cases h1 : Sum.inl p.1 ∈ R <;> by_cases h2 : Sum.inr () ∈ R <;>
        simp [h1, h2, hdisj]
  rw [hsum]
  split_ifs <;> simp

private theorem incrementalConstraintMatrix_zero_or_one (inst : RRRSInstance K)
    (x : ItemIdx inst → K) (row : Fin inst.n ⊕ Unit) (p : ItemIdx inst) :
    incrementalConstraintMatrix inst x row p = 0 ∨
      incrementalConstraintMatrix inst x row p = 1 := by
  cases row with
  | inl i =>
    by_cases h : p.1 = i
    · exact Or.inr (by simp [incrementalConstraintMatrix, h])
    · exact Or.inl (by simp [incrementalConstraintMatrix, h])
  | inr u =>
    cases u
    by_cases h : x p = 1
    · exact Or.inr (by simp [incrementalConstraintMatrix, h])
    · exact Or.inl (by simp [incrementalConstraintMatrix, h])

private theorem mem_range_signType_cast_int {z : ℤ} :
    z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
    · exact ⟨SignType.neg, rfl⟩

/-- The constraint matrix of (Eqs. (4)–(5)) is totally unimodular
(Section 2 of `arXiv:2608.15836`). -/
theorem incrementalConstraintMatrix_isTotallyUnimodular (inst : RRRSInstance K)
    (x : ItemIdx inst → K) :
    (incrementalConstraintMatrix inst x).IsTotallyUnimodular := by
  classical
  rw [Matrix.isTotallyUnimodular_iff]
  intro k
  induction k with
  | zero =>
    intro f g
    rw [mem_range_signType_cast_int]
    exact Or.inr (Or.inl Matrix.det_fin_zero)
  | succ k ih =>
    intro f g
    set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      (incrementalConstraintMatrix inst x).submatrix f g
    by_cases hinj : Function.Injective f
    · by_cases hcol0 : ∃ c : Fin (k + 1), ∀ a : Fin (k + 1), B a c = 0
      · obtain ⟨c, hc⟩ := hcol0
        rw [mem_range_signType_cast_int]
        exact Or.inl (Matrix.det_eq_zero_of_column_eq_zero c hc)
      · by_cases hcol1 : ∃ c a₀ : Fin (k + 1), B a₀ c ≠ 0 ∧ ∀ a ≠ a₀, B a c = 0
        · obtain ⟨c, a₀, ha₀_ne, ha₀_uniq⟩ := hcol1
          have ha₀_one : B a₀ c = 1 :=
            (incrementalConstraintMatrix_zero_or_one inst x (f a₀) (g c)).resolve_left ha₀_ne
          rw [Matrix.det_succ_column B c, Finset.sum_eq_single a₀]
          · rw [ha₀_one, mul_one]
            have hsub : B.submatrix a₀.succAbove c.succAbove =
                (incrementalConstraintMatrix inst x).submatrix
                  (f ∘ a₀.succAbove) (g ∘ c.succAbove) := rfl
            rw [hsub]
            have hih := mem_range_signType_cast_int.mp (ih (f ∘ a₀.succAbove) (g ∘ c.succAbove))
            rw [mem_range_signType_cast_int]
            rcases neg_one_pow_eq_or (R := ℤ) (a₀.val + c.val) with hsign | hsign <;>
              rcases hih with hd | hd | hd <;> simp [hsign, hd]
          · intro a _ hne
            simp [ha₀_uniq a hne]
          · intro hmem
            exact absurd (Finset.mem_univ a₀) hmem
        · push Not at hcol0 hcol1
          have htwo : ∀ c : Fin (k + 1),
              ∃ a₁ a₂ : Fin (k + 1), a₁ ≠ a₂ ∧ B a₁ c ≠ 0 ∧ B a₂ c ≠ 0 := by
            intro c
            obtain ⟨a₁, ha₁⟩ := hcol0 c
            obtain ⟨a₂, hne, ha₂⟩ := hcol1 c a₁ ha₁
            exact ⟨a₁, a₂, hne.symm, ha₁, ha₂⟩
          have hex_inr : ∀ c : Fin (k + 1), ∃ a₀ : Fin (k + 1), f a₀ = Sum.inr () ∧ B a₀ c = 1 := by
            intro c
            obtain ⟨a₁, a₂, hne, ha₁, ha₂⟩ := htwo c
            have hrow_ne : f a₁ ≠ f a₂ := fun h ↦ hne (hinj h)
            cases hf₁ : f a₁ with
            | inr u =>
              cases u
              refine ⟨a₁, hf₁, ?_⟩
              exact (incrementalConstraintMatrix_zero_or_one inst x (f a₁) (g c)).resolve_left ha₁
            | inl i₁ =>
              cases hf₂ : f a₂ with
              | inr u =>
                cases u
                refine ⟨a₂, hf₂, ?_⟩
                exact (incrementalConstraintMatrix_zero_or_one inst x (f a₂) (g c)).resolve_left ha₂
              | inl i₂ =>
                have hi₁ : (g c).1 = i₁ := by
                  by_contra hne1; apply ha₁
                  simp [B, hf₁, incrementalConstraintMatrix, hne1]
                have hi₂ : (g c).1 = i₂ := by
                  by_contra hne2; apply ha₂
                  simp [B, hf₂, incrementalConstraintMatrix, hne2]
                exfalso
                exact hrow_ne (by rw [hf₁, hf₂, ← hi₁, ← hi₂])
          obtain ⟨a₀, ha₀_inr, _⟩ := hex_inr ⟨0, Nat.zero_lt_succ k⟩
          have hrow_eq_sum : ∀ c : Fin (k + 1),
              B a₀ c = ∑ a ∈ Finset.univ.erase a₀, B a c := by
            intro c
            obtain ⟨a₀', ha₀'_inr, ha₀'_one⟩ := hex_inr c
            have ha₀_eq : a₀' = a₀ := hinj (ha₀'_inr.trans ha₀_inr.symm)
            subst ha₀_eq
            obtain ⟨a₁, a₂, hne, ha₁, ha₂⟩ := htwo c
            have hex_inl : ∃ a₁ : Fin (k + 1), a₁ ≠ a₀' ∧ f a₁ = Sum.inl (g c).1 := by
              by_cases h1 : a₁ = a₀'
              · subst h1
                refine ⟨a₂, hne.symm, ?_⟩
                cases hf₂ : f a₂ with
                | inr u =>
                  cases u; exact absurd (hinj (hf₂.trans ha₀'_inr.symm)) hne.symm
                | inl i₂ =>
                  have hi₂ : (g c).1 = i₂ := by
                    by_contra hne2; apply ha₂
                    simp [B, hf₂, incrementalConstraintMatrix, hne2]
                  rw [hi₂]
              · refine ⟨a₁, h1, ?_⟩
                cases hf₁ : f a₁ with
                | inr u =>
                  cases u; exact absurd (hinj (hf₁.trans ha₀'_inr.symm)) h1
                | inl i₁ =>
                  have hi₁ : (g c).1 = i₁ := by
                    by_contra hne1; apply ha₁
                    simp [B, hf₁, incrementalConstraintMatrix, hne1]
                  rw [hi₁]
            obtain ⟨a_in, ha_in_ne, ha_in_eq⟩ := hex_inl
            rw [Finset.sum_eq_single a_in]
            · rw [ha₀'_one]; simp [B, ha_in_eq, incrementalConstraintMatrix]
            · intro a ha_mem ha_ne
              have ha_ne0 : a ≠ a₀' := (Finset.mem_erase.mp ha_mem).1
              cases hfa : f a with
              | inr u =>
                cases u; exact absurd (hinj (hfa.trans ha₀'_inr.symm)) ha_ne0
              | inl i =>
                have hi : (g c).1 ≠ i := by
                  intro hEq; exact ha_ne (hinj (by rw [hfa, ha_in_eq, hEq]))
                simp [B, hfa, incrementalConstraintMatrix, hi]
            · intro hnot
              exact absurd (Finset.mem_erase.mpr ⟨ha_in_ne, Finset.mem_univ a_in⟩) hnot
          have hdet0 : B.det = 0 := by
            let v : Fin (k + 1) → ℤ := fun a ↦ if a = a₀ then 1 else -1
            have hvB : v ᵥ* B = 0 := by
              funext c
              simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, v]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
              simp only [↓reduceIte, one_mul]
              have hrest : ∑ a ∈ Finset.univ.erase a₀,
                  (if a = a₀ then (1 : ℤ) else -1) * B a c =
                  -(∑ a ∈ Finset.univ.erase a₀, B a c) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun a ha ↦ ?_
                have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
                simp [hne]
              rw [hrest, hrow_eq_sum c, add_neg_cancel]
            have hmul : (B.det : ℤ) • v = 0 := by
              have h1 := congr_arg (fun u ↦ u ᵥ* B.adjugate) hvB
              simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate,
                Matrix.vecMul_smul, Matrix.vecMul_one] at h1
              exact h1
            have h0 := congr_fun hmul a₀
            simpa [v] using h0
          rw [mem_range_signType_cast_int]
          exact Or.inl hdet0
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨a₁, a₂, hfeq, hne⟩ := hinj
      rw [mem_range_signType_cast_int]
      refine Or.inl (Matrix.det_zero_of_row_eq hne ?_)
      funext c
      simp [B, hfeq]

end TotalUnimodularity

section OptimalVertexGeneral

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any feasible solution of a polyhedron `{z ≥ 0 | A *ᵥ z ≤ b}` attaining a minimum of `c ⬝ᵥ z`
can be replaced by an extreme point of the polyhedron attaining the same minimum. -/
theorem exists_optimal_extremePoint_of_nonneg_le {m d : Type*} [Finite m] [Fintype d]
    (A : Matrix m d K) (b : m → K) (c : d → K)
    {z₀ : d → K} (hz₀_nn : 0 ≤ z₀) (hz₀_le : A *ᵥ z₀ ≤ b)
    (hopt : ∀ z, 0 ≤ z → A *ᵥ z ≤ b → c ⬝ᵥ z₀ ≤ c ⬝ᵥ z) :
    ∃ z ∈ Set.extremePoints K {z : d → K | 0 ≤ z ∧ A *ᵥ z ≤ b},
      c ⬝ᵥ z = c ⬝ᵥ z₀ := by
  classical
  have := Fintype.ofFinite m
  let M : Matrix (m ⊕ Unit) (d ⊕ m) K :=
    fun row col ↦ match row, col with
      | Sum.inl i, Sum.inl j => A i j
      | Sum.inl i, Sum.inr i' => if i = i' then 1 else 0
      | Sum.inr (), Sum.inl j => c j
      | Sum.inr (), Sum.inr _ => 0
  let rhs : m ⊕ Unit → K := Sum.elim b (fun _ ↦ c ⬝ᵥ z₀)
  let x₀ : d ⊕ m → K := Sum.elim z₀ (fun i ↦ b i - (A *ᵥ z₀) i)
  have hx₀_nn : 0 ≤ x₀ := by
    intro col
    cases col with
    | inl j => exact hz₀_nn j
    | inr i => exact sub_nonneg.mpr (hz₀_le i)
  have hMx₀ : M *ᵥ x₀ = rhs := by
    funext row
    cases row with
    | inl i =>
      have hsum : (M *ᵥ x₀) (Sum.inl i) =
          (A *ᵥ z₀) i + ∑ i' : m, (if i = i' then (1 : K) else 0) * (b i' - (A *ᵥ z₀) i') := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, x₀]
      have hslack : ∑ i' : m, (if i = i' then (1 : K) else 0) * (b i' - (A *ᵥ z₀) i') =
          b i - (A *ᵥ z₀) i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum, hslack]; simp [rhs]
    | inr u =>
      cases u
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, x₀, rhs]
  obtain ⟨y, hy_nn, hMy, _, hbasic⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hx₀_nn hMx₀
  let z : d → K := fun j ↦ y (Sum.inl j)
  let s : m → K := fun i ↦ y (Sum.inr i)
  have hz_nn : 0 ≤ z := fun j ↦ hy_nn (Sum.inl j)
  have hs_nn : 0 ≤ s := fun i ↦ hy_nn (Sum.inr i)
  have hAz_s : ∀ i, (A *ᵥ z) i + s i = b i := by
    intro i
    have hrow := congr_fun hMy (Sum.inl i)
    have hsum : (M *ᵥ y) (Sum.inl i) =
        (A *ᵥ z) i + ∑ i' : m, (if i = i' then (1 : K) else 0) * y (Sum.inr i') := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, z]
    have hslack : ∑ i' : m, (if i = i' then (1 : K) else 0) * y (Sum.inr i') = s i := by
      rw [Finset.sum_eq_single i]
      · simp [s]
      · intro i' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum, hslack] at hrow
    simpa [rhs] using hrow
  have hz_le : A *ᵥ z ≤ b := fun i ↦ by
    have hsi : 0 ≤ s i := hs_nn i
    linarith [hAz_s i, hsi]
  have hcz : c ⬝ᵥ z = c ⬝ᵥ z₀ := by
    have hrow := congr_fun hMy (Sum.inr ())
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, rhs, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, add_zero] at hrow
    exact hrow
  refine ⟨z, ?_, hcz⟩
  rw [mem_extremePoints]
  refine ⟨⟨hz_nn, hz_le⟩, ?_⟩
  rintro z₁ ⟨hz₁_nn, hz₁_le⟩ z₂ ⟨hz₂_nn, hz₂_le⟩ ⟨a, b', ha, hb', hab, hcomb⟩
  have hcz₁_ge : c ⬝ᵥ z₀ ≤ c ⬝ᵥ z₁ := hopt z₁ hz₁_nn hz₁_le
  have hcz₂_ge : c ⬝ᵥ z₀ ≤ c ⬝ᵥ z₂ := hopt z₂ hz₂_nn hz₂_le
  have hcz_comb : c ⬝ᵥ z = a * (c ⬝ᵥ z₁) + b' * (c ⬝ᵥ z₂) := by
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcz₁ : c ⬝ᵥ z₁ = c ⬝ᵥ z₀ := by
    have h1 : 0 ≤ a * (c ⬝ᵥ z₁ - c ⬝ᵥ z₀) := mul_nonneg ha.le (sub_nonneg.mpr hcz₁_ge)
    have h2 : 0 ≤ b' * (c ⬝ᵥ z₂ - c ⬝ᵥ z₀) := mul_nonneg hb'.le (sub_nonneg.mpr hcz₂_ge)
    have hsum0 : a * (c ⬝ᵥ z₁ - c ⬝ᵥ z₀) + b' * (c ⬝ᵥ z₂ - c ⬝ᵥ z₀) = 0 := by
      have : a * (c ⬝ᵥ z₁) + b' * (c ⬝ᵥ z₂) = (a + b') * (c ⬝ᵥ z₀) := by
        rw [hab, one_mul, ← hcz_comb, hcz]
      linarith
    have ha0 : a * (c ⬝ᵥ z₁ - c ⬝ᵥ z₀) = 0 := by linarith
    have hd0 : c ⬝ᵥ z₁ - c ⬝ᵥ z₀ = 0 := (mul_eq_zero.mp ha0).resolve_left ha.ne'
    linarith
  have hcz₂ : c ⬝ᵥ z₂ = c ⬝ᵥ z₀ := by
    have h1 : 0 ≤ b' * (c ⬝ᵥ z₂ - c ⬝ᵥ z₀) := mul_nonneg hb'.le (sub_nonneg.mpr hcz₂_ge)
    have h2 : b' * (c ⬝ᵥ z₂ - c ⬝ᵥ z₀) = 0 := by
      have : a * (c ⬝ᵥ z₁) + b' * (c ⬝ᵥ z₂) = (a + b') * (c ⬝ᵥ z₀) := by
        rw [hab, one_mul, ← hcz_comb, hcz]
      rw [hcz₁] at this; linarith
    have hd0 : c ⬝ᵥ z₂ - c ⬝ᵥ z₀ = 0 := (mul_eq_zero.mp h2).resolve_left hb'.ne'
    linarith
  let w : d ⊕ m → K := Sum.elim (z₁ - z₂) (fun i ↦ (A *ᵥ z₂) i - (A *ᵥ z₁) i)
  have hw_supp : ∀ col, y col = 0 → w col = 0 := by
    intro col hcol0
    cases col with
    | inl j =>
      have hj : a * z₁ j + b' * z₂ j = 0 := by
        have h := congr_fun hcomb j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        have hzj : z j = y (Sum.inl j) := rfl
        linarith
      have ha1 : 0 ≤ a * z₁ j := mul_nonneg ha.le (hz₁_nn j)
      have hb1 : 0 ≤ b' * z₂ j := mul_nonneg hb'.le (hz₂_nn j)
      have hz1j : z₁ j = 0 := (mul_eq_zero.mp (by linarith : a * z₁ j = 0)).resolve_left ha.ne'
      have hz2j : z₂ j = 0 := (mul_eq_zero.mp (by linarith : b' * z₂ j = 0)).resolve_left hb'.ne'
      simp [w, hz1j, hz2j]
    | inr i =>
      have hs1 : 0 ≤ b i - (A *ᵥ z₁) i := sub_nonneg.mpr (hz₁_le i)
      have hs2 : 0 ≤ b i - (A *ᵥ z₂) i := sub_nonneg.mpr (hz₂_le i)
      have hcomb_A : (A *ᵥ z) i = a * (A *ᵥ z₁) i + b' * (A *ᵥ z₂) i := by
        rw [show z = a • z₁ + b' • z₂ from hcomb.symm, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp [smul_eq_mul]
      have hsi0 : b i - (A *ᵥ z) i = 0 := by
        have hEq := hAz_s i
        have hsi : s i = y (Sum.inr i) := rfl
        linarith
      have hcomb_s : a * (b i - (A *ᵥ z₁) i) + b' * (b i - (A *ᵥ z₂) i) = 0 := by
        have h1 : a * b i + b' * b i = b i := by rw [← add_mul, hab, one_mul]
        linarith
      have ha1 : 0 ≤ a * (b i - (A *ᵥ z₁) i) := mul_nonneg ha.le hs1
      have hb1 : 0 ≤ b' * (b i - (A *ᵥ z₂) i) := mul_nonneg hb'.le hs2
      have h1 : b i - (A *ᵥ z₁) i = 0 :=
        (mul_eq_zero.mp (by linarith : a * (b i - (A *ᵥ z₁) i) = 0)).resolve_left ha.ne'
      have h2 : b i - (A *ᵥ z₂) i = 0 :=
        (mul_eq_zero.mp (by linarith : b' * (b i - (A *ᵥ z₂) i) = 0)).resolve_left hb'.ne'
      simp only [w, Sum.elim_inr]
      linarith
  have hMw : M *ᵥ w = 0 := by
    funext row
    cases row with
    | inl i =>
      have hsum : (M *ᵥ w) (Sum.inl i) =
          (A *ᵥ (z₁ - z₂)) i +
          ∑ i' : m, (if i = i' then (1 : K) else 0) * ((A *ᵥ z₂) i' - (A *ᵥ z₁) i') := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, w]
      have h1 : (A *ᵥ (z₁ - z₂)) i = (A *ᵥ z₁) i - (A *ᵥ z₂) i := by
        rw [Matrix.mulVec_sub]; rfl
      have h2 : ∑ i' : m, (if i = i' then (1 : K) else 0) * ((A *ᵥ z₂) i' - (A *ᵥ z₁) i') =
          (A *ᵥ z₂) i - (A *ᵥ z₁) i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum, h1, h2]; simp
    | inr u =>
      cases u
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, w, Sum.elim_inl,
        Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      have h1 : ∑ j : d, c j * (z₁ - z₂) j = c ⬝ᵥ z₁ - c ⬝ᵥ z₂ := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dotProduct]
      rw [h1, hcz₁, hcz₂, sub_self]
  have hw0 : w = 0 := hbasic w hw_supp hMw
  have hz12 : z₁ = z₂ := by
    funext j
    have hj := congr_fun hw0 (Sum.inl j)
    simp only [w, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply] at hj
    linarith
  have hz1z : z₁ = z := by
    rw [← hcomb, ← hz12, ← add_smul, hab, one_smul]
  exact ⟨hz1z, hz12.symm.trans hz1z⟩

end OptimalVertexGeneral

section RelaxedNeighborhoodIntegrality

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Helper: midpoint perturbation argument for `Set.extremePoints`. -/
private theorem extremePoint_perturbation_zero {inst : RRRSInstance K} {S : Set (ItemIdx inst → K)}
    {y d : ItemIdx inst → K} (hy : y ∈ Set.extremePoints K S)
    (hplus : y + d ∈ S) (hminus : y + (-1 : K) • d ∈ S) : d = 0 := by
  have hy_ext := (mem_extremePoints.mp hy).2
  have hmid : y ∈ openSegment K (y + d) (y + (-1 : K) • d) := by
    refine ⟨(2 : K)⁻¹, (2 : K)⁻¹, by positivity, by positivity, by norm_num, ?_⟩
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    ring
  have heq := (hy_ext _ hplus _ hminus hmid).1
  funext p
  have hpt := congr_fun heq p
  simp only [Pi.add_apply, Pi.zero_apply] at hpt ⊢
  linarith

/-- Every extreme point of the relaxed neighborhood `X'(x, r)` is a binary vector in `X(x, r)`
(Section 2 and Section 3 of `arXiv:2608.15836`). -/
theorem extremePoints_relaxedNeighborhood_subset_neighborhood {inst : RRRSInstance K}
    {x : ItemIdx inst → K} (hx : x ∈ firstStageSet inst) {r : ℕ} :
    Set.extremePoints K (relaxedNeighborhood inst x r) ⊆ neighborhood inst x r := by
  classical
  intro y hy
  obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
  have hy_mem : y ∈ relaxedNeighborhood inst x r := hy.1
  rw [mem_relaxedNeighborhood_iff] at hy_mem
  obtain ⟨hy01, hy_sum, hy_card⟩ := hy_mem
  -- Step 1: Within any group `i`, at most one non-`σ i` coordinate is strictly positive.
  have h_at_most_one_non_sigma : ∀ (i : Fin inst.n) (j₁ j₂ : Fin (inst.m i)),
      j₁ ≠ σ i → j₂ ≠ σ i → 0 < y ⟨i, j₁⟩ → 0 < y ⟨i, j₂⟩ → j₁ = j₂ := by
    intro i j₁ j₂ hj₁ hj₂ hy₁ hy₂
    by_contra hne
    let t : K := min (y ⟨i, j₁⟩) (y ⟨i, j₂⟩) / 2
    have ht_pos : 0 < t := by
      have : 0 < min (y ⟨i, j₁⟩) (y ⟨i, j₂⟩) := lt_min hy₁ hy₂
      dsimp only [t]; linarith
    have ht1 : t ≤ y ⟨i, j₁⟩ := by
      have := min_le_left (y ⟨i, j₁⟩) (y ⟨i, j₂⟩); dsimp only [t]; linarith
    have ht2 : t ≤ y ⟨i, j₂⟩ := by
      have := min_le_right (y ⟨i, j₁⟩) (y ⟨i, j₂⟩); dsimp only [t]; linarith
    have hsum12 : y ⟨i, j₁⟩ + y ⟨i, j₂⟩ ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({j₁, j₂} : Finset (Fin (inst.m i))) ⊆ Finset.univ from Finset.subset_univ _)
        (fun k _ _ ↦ (hy01 ⟨i, k⟩).1)
      rw [Finset.sum_pair hne, hy_sum i] at hle
      exact hle
    let d : ItemIdx inst → K := fun p ↦
      if p = ⟨i, j₁⟩ then t else if p = ⟨i, j₂⟩ then -t else 0
    have hd_sum : ∀ i' : Fin inst.n, ∑ j : Fin (inst.m i'), d ⟨i', j⟩ = 0 := by
      intro i'
      by_cases hi : i' = i
      · subst hi
        have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i'))),
            j ∉ ({j₁, j₂} : Finset (Fin (inst.m i'))) → d ⟨i', j⟩ = 0 := by
          intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          simp [d, hjnot.1, hjnot.2]
        rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂}) hsub, Finset.sum_pair hne]
        have hpne : (⟨i', j₂⟩ : ItemIdx inst) ≠ ⟨i', j₁⟩ := fun h ↦
          hne (eq_of_heq (Sigma.mk.inj h).2).symm
        simp [d, hpne]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h1 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i, j₁⟩ := fun h ↦ hi (congr_arg Sigma.fst h)
        have h2 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i, j₂⟩ := fun h ↦ hi (congr_arg Sigma.fst h)
        simp [d, h1, h2]
    have hd_ov : overlap inst x d = 0 := by
      rw [hσ, overlap_choiceToVec]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have h1 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i, j₁⟩ := by
        intro h; cases h; exact hj₁ rfl
      have h2 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i, j₂⟩ := by
        intro h; cases h; exact hj₂ rfl
      simp [d, h1, h2]
    have hmem_pm : ∀ s : K, s = 1 ∨ s = -1 → y + s • d ∈ relaxedNeighborhood inst x r := by
      intro s hs
      rw [mem_relaxedNeighborhood_iff]
      refine ⟨fun p ↦ ?_, fun i' ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hp1 : p = ⟨i, j₁⟩
        · subst hp1; simp only [d, ↓reduceIte]
          rcases hs with rfl | rfl <;> constructor <;> linarith
        · by_cases hp2 : p = ⟨i, j₂⟩
          · subst hp2; simp only [d, hp1, ↓reduceIte]
            rcases hs with rfl | rfl <;> constructor <;> linarith
          · simp only [d, hp1, hp2, ↓reduceIte, mul_zero, add_zero]; exact hy01 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy_sum i', hd_sum i', mul_zero, add_zero]
      · rw [overlap_add_right, overlap_smul_right, hd_ov, mul_zero, add_zero]; exact hy_card
    have hd0 := extremePoint_perturbation_zero hy
      (by simpa using hmem_pm 1 (Or.inl rfl)) (hmem_pm (-1) (Or.inr rfl))
    have hpt := congr_fun hd0 ⟨i, j₁⟩
    simp [d] at hpt
    linarith
  -- Step 2: If `0 < y ⟨i, σ i⟩ < 1`, a unique `j' ≠ σ i` carries `1 - y ⟨i, σ i⟩`.
  have h_frac_partner : ∀ i : Fin inst.n, 0 < y ⟨i, σ i⟩ → y ⟨i, σ i⟩ < 1 →
      ∃ j' : Fin (inst.m i), j' ≠ σ i ∧ y ⟨i, j'⟩ = 1 - y ⟨i, σ i⟩ := by
    intro i _ hlt
    have hex : ∃ j' : Fin (inst.m i), j' ≠ σ i ∧ 0 < y ⟨i, j'⟩ := by
      by_contra h
      push Not at h
      have hsum : ∑ j : Fin (inst.m i), y ⟨i, j⟩ = y ⟨i, σ i⟩ := by
        rw [Finset.sum_eq_single (σ i)]
        · intro j _ hne; exact le_antisymm (h j hne) (hy01 ⟨i, j⟩).1
        · intro hm; exact absurd (Finset.mem_univ _) hm
      linarith [hy_sum i]
    obtain ⟨j', hj'_ne, hj'_pos⟩ := hex
    refine ⟨j', hj'_ne, ?_⟩
    have hsum : ∑ j : Fin (inst.m i), y ⟨i, j⟩ = y ⟨i, σ i⟩ + y ⟨i, j'⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({σ i, j'} : Finset (Fin (inst.m i))))]
      · rw [Finset.sum_pair hj'_ne.symm]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        by_contra hne0
        have hpos : 0 < y ⟨i, j⟩ := lt_of_le_of_ne (hy01 ⟨i, j⟩).1 (Ne.symm hne0)
        exact hjnot.2 (h_at_most_one_non_sigma i j j' hjnot.1 hj'_ne hpos hj'_pos)
    linarith [hy_sum i]
  -- Step 3: At most one group `i` can have `0 < y ⟨i, σ i⟩ < 1`.
  have h_at_most_one_frac_group : ∀ i₁ i₂ : Fin inst.n,
      0 < y ⟨i₁, σ i₁⟩ → y ⟨i₁, σ i₁⟩ < 1 →
      0 < y ⟨i₂, σ i₂⟩ → y ⟨i₂, σ i₂⟩ < 1 → i₁ = i₂ := by
    intro i₁ i₂ h1p h1lt h2p h2lt
    by_contra hne
    obtain ⟨j₁, hj₁_ne, hj₁_eq⟩ := h_frac_partner i₁ h1p h1lt
    obtain ⟨j₂, hj₂_ne, hj₂_eq⟩ := h_frac_partner i₂ h2p h2lt
    let t : K := min (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩))
      (min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩)) / 2
    have ht_pos : 0 < t := by
      have ha : 0 < min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩) := lt_min h1p (by linarith)
      have hb : 0 < min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩) := lt_min h2p (by linarith)
      have hc := lt_min ha hb
      dsimp only [t]; linarith
    have ht_b1 : t ≤ y ⟨i₁, σ i₁⟩ := by
      have h1 := min_le_left (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩))
        (min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩))
      have h2 := min_le_left (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)
      dsimp only [t]; linarith
    have ht_b2 : t ≤ 1 - y ⟨i₁, σ i₁⟩ := by
      have h1 := min_le_left (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩))
        (min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩))
      have h2 := min_le_right (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)
      dsimp only [t]; linarith
    have ht_b3 : t ≤ y ⟨i₂, σ i₂⟩ := by
      have h1 := min_le_right (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩))
        (min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩))
      have h2 := min_le_left (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩)
      dsimp only [t]; linarith
    have ht_b4 : t ≤ 1 - y ⟨i₂, σ i₂⟩ := by
      have h1 := min_le_right (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩))
        (min (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩))
      have h2 := min_le_right (y ⟨i₂, σ i₂⟩) (1 - y ⟨i₂, σ i₂⟩)
      dsimp only [t]; linarith
    let d : ItemIdx inst → K := fun p ↦
      if p = ⟨i₁, σ i₁⟩ then t
      else if p = ⟨i₁, j₁⟩ then -t
      else if p = ⟨i₂, σ i₂⟩ then -t
      else if p = ⟨i₂, j₂⟩ then t
      else 0
    have hd_sum : ∀ i' : Fin inst.n, ∑ j : Fin (inst.m i'), d ⟨i', j⟩ = 0 := by
      intro i'
      by_cases hi1 : i' = i₁
      · subst hi1
        have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i'))),
            j ∉ ({σ i', j₁} : Finset (Fin (inst.m i'))) → d ⟨i', j⟩ = 0 := by
          intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          have h3 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₂, σ i₂⟩ := fun h ↦ hne (congr_arg Sigma.fst h)
          have h4 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₂, j₂⟩ := fun h ↦ hne (congr_arg Sigma.fst h)
          simp [d, hjnot.1, hjnot.2, h3, h4]
        rw [← Finset.sum_subset (Finset.subset_univ {σ i', j₁}) hsub,
          Finset.sum_pair hj₁_ne.symm]
        have hne1 : (⟨i', j₁⟩ : ItemIdx inst) ≠ ⟨i', σ i'⟩ := fun h ↦
          hj₁_ne (eq_of_heq (Sigma.mk.inj h).2)
        simp [d, hne1]
      · by_cases hi2 : i' = i₂
        · subst hi2
          have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i'))),
              j ∉ ({σ i', j₂} : Finset (Fin (inst.m i'))) → d ⟨i', j⟩ = 0 := by
            intro j _ hjnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
            have h1 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ :=
              fun h ↦ hi1 (congr_arg Sigma.fst h)
            have h2 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ :=
              fun h ↦ hi1 (congr_arg Sigma.fst h)
            simp [d, h1, h2, hjnot.1, hjnot.2]
          rw [← Finset.sum_subset (Finset.subset_univ {σ i', j₂}) hsub,
            Finset.sum_pair hj₂_ne.symm]
          have h1 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h2 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h3 : (⟨i', j₂⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h4 : (⟨i', j₂⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h5 : (⟨i', j₂⟩ : ItemIdx inst) ≠ ⟨i', σ i'⟩ := fun h ↦
            hj₂_ne (eq_of_heq (Sigma.mk.inj h).2)
          simp [d, h1, h2, h3, h4, h5]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h1 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h2 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ := fun h ↦ hi1 (congr_arg Sigma.fst h)
          have h3 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₂, σ i₂⟩ := fun h ↦ hi2 (congr_arg Sigma.fst h)
          have h4 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₂, j₂⟩ := fun h ↦ hi2 (congr_arg Sigma.fst h)
          simp [d, h1, h2, h3, h4]
    have hd_ov : overlap inst x d = 0 := by
      rw [hσ, overlap_choiceToVec]
      have hsub : ∀ i' ∈ (Finset.univ : Finset (Fin inst.n)),
          i' ∉ ({i₁, i₂} : Finset (Fin inst.n)) → d ⟨i', σ i'⟩ = 0 := by
        intro i' _ hi'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
        have h1 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ :=
          fun h ↦ hi'.1 (congr_arg Sigma.fst h)
        have h2 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ :=
          fun h ↦ hi'.1 (congr_arg Sigma.fst h)
        have h3 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₂, σ i₂⟩ :=
          fun h ↦ hi'.2 (congr_arg Sigma.fst h)
        have h4 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₂, j₂⟩ :=
          fun h ↦ hi'.2 (congr_arg Sigma.fst h)
        simp [d, h1, h2, h3, h4]
      rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub, Finset.sum_pair hne]
      have h21 : (⟨i₂, σ i₂⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ :=
        fun h ↦ hne (congr_arg Sigma.fst h).symm
      have h22 : (⟨i₂, σ i₂⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ :=
        fun h ↦ hne (congr_arg Sigma.fst h).symm
      simp [d, h21, h22]
    have hmem_pm : ∀ s : K, s = 1 ∨ s = -1 → y + s • d ∈ relaxedNeighborhood inst x r := by
      intro s hs
      rw [mem_relaxedNeighborhood_iff]
      refine ⟨fun p ↦ ?_, fun i' ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hp1 : p = ⟨i₁, σ i₁⟩
        · subst hp1; simp only [d, ↓reduceIte]
          rcases hs with rfl | rfl <;> constructor <;> linarith
        · by_cases hp2 : p = ⟨i₁, j₁⟩
          · subst hp2; simp only [d, hp1, ↓reduceIte]
            rcases hs with rfl | rfl <;> constructor <;> linarith [hj₁_eq]
          · by_cases hp3 : p = ⟨i₂, σ i₂⟩
            · subst hp3; simp only [d, hp1, hp2, ↓reduceIte]
              rcases hs with rfl | rfl <;> constructor <;> linarith
            · by_cases hp4 : p = ⟨i₂, j₂⟩
              · subst hp4; simp only [d, hp1, hp2, hp3, ↓reduceIte]
                rcases hs with rfl | rfl <;> constructor <;> linarith [hj₂_eq]
              · simp only [d, hp1, hp2, hp3, hp4, ↓reduceIte, mul_zero, add_zero]; exact hy01 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy_sum i', hd_sum i', mul_zero, add_zero]
      · rw [overlap_add_right, overlap_smul_right, hd_ov, mul_zero, add_zero]; exact hy_card
    have hd0 := extremePoint_perturbation_zero hy
      (by simpa using hmem_pm 1 (Or.inl rfl)) (hmem_pm (-1) (Or.inr rfl))
    have hpt := congr_fun hd0 ⟨i₁, σ i₁⟩
    simp [d] at hpt
    linarith
  -- Step 4: No group can have `0 < y ⟨i₁, σ i₁⟩ < 1`.
  have h_no_frac_sigma : ∀ i : Fin inst.n, y ⟨i, σ i⟩ = 0 ∨ y ⟨i, σ i⟩ = 1 := by
    intro i₁
    by_contra hnot
    push Not at hnot
    have h1p : 0 < y ⟨i₁, σ i₁⟩ := lt_of_le_of_ne (hy01 ⟨i₁, σ i₁⟩).1 (Ne.symm hnot.1)
    have h1lt : y ⟨i₁, σ i₁⟩ < 1 := lt_of_le_of_ne (hy01 ⟨i₁, σ i₁⟩).2 hnot.2
    have hother_bin : ∀ i ≠ i₁, y ⟨i, σ i⟩ = 0 ∨ y ⟨i, σ i⟩ = 1 := by
      intro i hne
      by_contra hno
      push Not at hno
      have hp := lt_of_le_of_ne (hy01 ⟨i, σ i⟩).1 (Ne.symm hno.1)
      have hlt := lt_of_le_of_ne (hy01 ⟨i, σ i⟩).2 hno.2
      exact hne (h_at_most_one_frac_group i i₁ hp hlt h1p h1lt)
    let S := (Finset.univ.erase i₁).filter (fun i ↦ y ⟨i, σ i⟩ = 1)
    have hov_eq : overlap inst x y = (S.card : K) + y ⟨i₁, σ i₁⟩ := by
      rw [hσ, overlap_choiceToVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), add_comm]
      congr 1
      have hsum_other : ∑ i ∈ Finset.univ.erase i₁, y ⟨i, σ i⟩ =
          ∑ i ∈ Finset.univ.erase i₁, if y ⟨i, σ i⟩ = 1 then (1 : K) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases hother_bin i (Finset.mem_erase.mp hi).1 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_other, Finset.sum_boole]
    have hr_le_S : r ≤ S.card := by
      have hle : (r : K) ≤ (S.card : K) + y ⟨i₁, σ i₁⟩ := hov_eq ▸ hy_card
      have hlt : (r : K) < ((S.card + 1 : ℕ) : K) := by push_cast; linarith
      have hnat : r < S.card + 1 := by exact_mod_cast hlt
      omega
    have hgap : (r : K) < overlap inst x y := by
      rw [hov_eq]
      have hle : (r : K) ≤ (S.card : K) := by exact_mod_cast hr_le_S
      linarith
    obtain ⟨j₁, hj₁_ne, hj₁_eq⟩ := h_frac_partner i₁ h1p h1lt
    let t : K := min (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)) (overlap inst x y - r) / 2
    have ht_pos : 0 < t := by
      have ha : 0 < min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩) := lt_min h1p (by linarith)
      have hb : 0 < overlap inst x y - r := by linarith
      have hc := lt_min ha hb
      dsimp only [t]; linarith
    have ht_b1 : t ≤ y ⟨i₁, σ i₁⟩ := by
      have h1 := min_le_left (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)) (overlap inst x y - r)
      have h2 := min_le_left (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)
      dsimp only [t]; linarith
    have ht_b2 : t ≤ 1 - y ⟨i₁, σ i₁⟩ := by
      have h1 := min_le_left (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)) (overlap inst x y - r)
      have h2 := min_le_right (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)
      dsimp only [t]; linarith
    have ht_b3 : t ≤ overlap inst x y - r := by
      have := min_le_right (min (y ⟨i₁, σ i₁⟩) (1 - y ⟨i₁, σ i₁⟩)) (overlap inst x y - r)
      dsimp only [t]; linarith
    let d : ItemIdx inst → K := fun p ↦
      if p = ⟨i₁, σ i₁⟩ then t else if p = ⟨i₁, j₁⟩ then -t else 0
    have hd_sum : ∀ i' : Fin inst.n, ∑ j : Fin (inst.m i'), d ⟨i', j⟩ = 0 := by
      intro i'
      by_cases hi : i' = i₁
      · subst hi
        have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (inst.m i'))),
            j ∉ ({σ i', j₁} : Finset (Fin (inst.m i'))) → d ⟨i', j⟩ = 0 := by
          intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          simp [d, hjnot.1, hjnot.2]
        rw [← Finset.sum_subset (Finset.subset_univ {σ i', j₁}) hsub, Finset.sum_pair hj₁_ne.symm]
        have hne1 : (⟨i', j₁⟩ : ItemIdx inst) ≠ ⟨i', σ i'⟩ := fun h ↦
          hj₁_ne (eq_of_heq (Sigma.mk.inj h).2)
        simp [d, hne1]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h1 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ := fun h ↦ hi (congr_arg Sigma.fst h)
        have h2 : (⟨i', j⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ := fun h ↦ hi (congr_arg Sigma.fst h)
        simp [d, h1, h2]
    have hd_ov : overlap inst x d = t := by
      rw [hσ, overlap_choiceToVec, Finset.sum_eq_single i₁]
      · simp [d]
      · intro i' _ hne
        have h1 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, σ i₁⟩ := fun h ↦ hne (congr_arg Sigma.fst h)
        have h2 : (⟨i', σ i'⟩ : ItemIdx inst) ≠ ⟨i₁, j₁⟩ := fun h ↦ hne (congr_arg Sigma.fst h)
        simp [d, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem_pm : ∀ s : K, s = 1 ∨ s = -1 → y + s • d ∈ relaxedNeighborhood inst x r := by
      intro s hs
      rw [mem_relaxedNeighborhood_iff]
      refine ⟨fun p ↦ ?_, fun i' ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hp1 : p = ⟨i₁, σ i₁⟩
        · subst hp1; simp only [d, ↓reduceIte]
          rcases hs with rfl | rfl <;> constructor <;> linarith
        · by_cases hp2 : p = ⟨i₁, j₁⟩
          · subst hp2; simp only [d, hp1, ↓reduceIte]
            rcases hs with rfl | rfl <;> constructor <;> linarith [hj₁_eq]
          · simp only [d, hp1, hp2, ↓reduceIte, mul_zero, add_zero]; exact hy01 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy_sum i', hd_sum i', mul_zero, add_zero]
      · rw [overlap_add_right, overlap_smul_right, hd_ov]
        rcases hs with rfl | rfl <;> linarith
    have hd0 := extremePoint_perturbation_zero hy
      (by simpa using hmem_pm 1 (Or.inl rfl)) (hmem_pm (-1) (Or.inr rfl))
    have hpt := congr_fun hd0 ⟨i₁, σ i₁⟩
    simp [d] at hpt
    linarith
  -- Step 5: Every coordinate `y ⟨i, j⟩` is `0` or `1`.
  rw [mem_neighborhood_iff, mem_firstStageSet_iff]
  refine ⟨⟨fun ⟨i, j⟩ ↦ ?_, hy_sum⟩, hy_card⟩
  by_cases hj : j = σ i
  · subst hj; exact h_no_frac_sigma i
  · rcases h_no_frac_sigma i with h0 | h1
    · by_cases hyj : y ⟨i, j⟩ = 0
      · exact Or.inl hyj
      · right
        have hpos : 0 < y ⟨i, j⟩ := lt_of_le_of_ne (hy01 ⟨i, j⟩).1 (Ne.symm hyj)
        have hsum : ∑ k : Fin (inst.m i), y ⟨i, k⟩ = y ⟨i, j⟩ := by
          rw [Finset.sum_eq_single j]
          · intro k _ hne
            by_cases hk : k = σ i
            · subst hk; exact h0
            · by_contra hk0
              have hkpos : 0 < y ⟨i, k⟩ := lt_of_le_of_ne (hy01 ⟨i, k⟩).1 (Ne.symm hk0)
              exact hne (h_at_most_one_non_sigma i k j hk hj hkpos hpos)
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith [hy_sum i]
    · left
      have hge : y ⟨i, σ i⟩ + y ⟨i, j⟩ ≤ ∑ k : Fin (inst.m i), y ⟨i, k⟩ := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (show ({σ i, j} : Finset (Fin (inst.m i))) ⊆ Finset.univ from Finset.subset_univ _)
          (fun k _ _ ↦ (hy01 ⟨i, k⟩).1)
        rwa [Finset.sum_pair (Ne.symm hj)] at hle
      linarith [hy_sum i, (hy01 ⟨i, j⟩).1]

/-- For fixed `x ∈ X` and any cost vector `c`, the relaxed incremental LP attains its minimum at
a binary vector in `X(x, r)`, and its optimal value coincides with the binary incremental problem
(Section 2 of `arXiv:2608.15836`). -/
theorem incremental_relaxation_eq {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) (c : ItemIdx inst → K) :
    ∃ v : K, IsIncrementalVal inst x c v ∧
      IsLeast ((fun y ↦ itemDot inst c y) '' relaxedNeighborhood inst x inst.r) v := by
  classical
  let A : Matrix (Fin inst.n ⊕ Fin inst.n ⊕ Unit) (ItemIdx inst) K :=
    fun row p ↦ match row with
      | Sum.inl i => if p.1 = i then 1 else 0
      | Sum.inr (Sum.inl i) => if p.1 = i then -1 else 0
      | Sum.inr (Sum.inr ()) => -x p
  let b : Fin inst.n ⊕ Fin inst.n ⊕ Unit → K :=
    fun row ↦ match row with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => -1
      | Sum.inr (Sum.inr ()) => -(inst.r : K)
  have hset : {y : ItemIdx inst → K | 0 ≤ y ∧ A *ᵥ y ≤ b} =
      relaxedNeighborhood inst x inst.r := by
    ext y
    rw [Set.mem_ofPred_eq, mem_relaxedNeighborhood_iff]
    constructor
    · rintro ⟨hy0, hAy⟩
      have heq : ∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1 := by
        intro i
        have h1 := hAy (Sum.inl i)
        have h2 := hAy (Sum.inr (Sum.inl i))
        have hs1 : (A *ᵥ y) (Sum.inl i) = ∑ j : Fin (inst.m i), y ⟨i, j⟩ := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, A]
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : (A *ᵥ y) (Sum.inr (Sum.inl i)) = -(∑ j : Fin (inst.m i), y ⟨i, j⟩) := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, A]
          rw [Finset.sum_eq_single i]
          · simp [Finset.sum_neg_distrib]
          · intro i' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1] at h1; rw [hs2] at h2; simp only [b] at h1 h2; linarith
      refine ⟨fun ⟨i, j⟩ ↦ ⟨hy0 ⟨i, j⟩, ?_⟩, heq, ?_⟩
      · have hle := Finset.single_le_sum (fun k _ ↦ hy0 ⟨i, k⟩) (Finset.mem_univ j)
        linarith [heq i]
      · have h3 := hAy (Sum.inr (Sum.inr ()))
        have hs3 : (A *ᵥ y) (Sum.inr (Sum.inr ())) = -overlap inst x y := by
          rw [overlap_eq_sum]
          simp [Matrix.mulVec, dotProduct, A, Finset.sum_neg_distrib]
        rw [hs3] at h3; simp only [b] at h3; linarith
    · rintro ⟨hy01, heq, hcard⟩
      refine ⟨fun p ↦ (hy01 p).1, fun row ↦ ?_⟩
      rcases row with i | (i | ⟨⟩)
      · have hs1 : (A *ᵥ y) (Sum.inl i) = ∑ j : Fin (inst.m i), y ⟨i, j⟩ := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, A]
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, heq i]
      · have hs2 : (A *ᵥ y) (Sum.inr (Sum.inl i)) = -(∑ j : Fin (inst.m i), y ⟨i, j⟩) := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, A]
          rw [Finset.sum_eq_single i]
          · simp [Finset.sum_neg_distrib]
          · intro i' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs2, heq i]
      · have hs3 : (A *ᵥ y) (Sum.inr (Sum.inr ())) = -overlap inst x y := by
          rw [overlap_eq_sum]
          simp [Matrix.mulVec, dotProduct, A, Finset.sum_neg_distrib]
        rw [hs3]; simp only [b]; linarith
  have hP : ∃ y, 0 ≤ y ∧ A *ᵥ y ≤ b := by
    refine ⟨x, ?_⟩
    rw [show (0 ≤ x ∧ A *ᵥ x ≤ b) ↔ x ∈ {y | 0 ≤ y ∧ A *ᵥ y ≤ b} from Iff.rfl, hset]
    exact neighborhood_subset_relaxedNeighborhood inst x inst.r
      (self_mem_neighborhood hx inst.hr)
  have hD : ∃ u : Fin inst.n ⊕ Fin inst.n ⊕ Unit → K, 0 ≤ u ∧ (-c) ≤ u ᵥ* A := by
    let M : K := ∑ p : ItemIdx inst, |c p|
    let u : Fin inst.n ⊕ Fin inst.n ⊕ Unit → K := fun row ↦
      match row with
      | Sum.inl _ => M
      | Sum.inr _ => 0
    refine ⟨u, fun row ↦ ?_, fun p ↦ ?_⟩
    · cases row with
      | inl _ => exact Finset.sum_nonneg fun q _ ↦ abs_nonneg (c q)
      | inr _ => exact le_rfl
    · have huA : (u ᵥ* A) p = M := by
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, u, A, zero_mul,
          Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [huA]
      exact (neg_le_abs (c p)).trans
        (Finset.single_le_sum (fun q _ ↦ abs_nonneg (c q)) (Finset.mem_univ p))
  obtain ⟨_, hmax, _⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b (-c) hP hD
  obtain ⟨y₀, ⟨hy₀_nn, hy₀_le⟩, hcy₀⟩ := hmax.1
  have hopt_y₀ : ∀ y, 0 ≤ y → A *ᵥ y ≤ b → c ⬝ᵥ y₀ ≤ c ⬝ᵥ y := by
    intro y hy_nn hy_le
    have hle := hmax.2 ⟨y, ⟨hy_nn, hy_le⟩, rfl⟩
    rw [← hcy₀] at hle
    simp only [neg_dotProduct] at hle
    linarith
  obtain ⟨y_ext, hy_ext_mem, hcy_ext⟩ :=
    exists_optimal_extremePoint_of_nonneg_le A b c hy₀_nn hy₀_le hopt_y₀
  rw [hset] at hy_ext_mem
  have hy_bin : y_ext ∈ neighborhood inst x inst.r :=
    extremePoints_relaxedNeighborhood_subset_neighborhood hx hy_ext_mem
  refine ⟨itemDot inst c y_ext, ?_, ?_⟩
  · rw [isIncrementalVal_iff]
    refine ⟨⟨y_ext, hy_bin, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy_rel := neighborhood_subset_relaxedNeighborhood inst x inst.r hy
    rw [← hset] at hy_rel
    dsimp only
    rw [itemDot_eq_sum, itemDot_eq_sum]
    change c ⬝ᵥ y_ext ≤ c ⬝ᵥ y
    rw [hcy_ext]
    exact hopt_y₀ y hy_rel.1 hy_rel.2
  · refine ⟨⟨y_ext, neighborhood_subset_relaxedNeighborhood inst x inst.r hy_bin, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← hset] at hy
    dsimp only
    rw [itemDot_eq_sum, itemDot_eq_sum]
    change c ⬝ᵥ y_ext ≤ c ⬝ᵥ y
    rw [hcy_ext]
    exact hopt_y₀ y hy.1 hy.2

end RelaxedNeighborhoodIntegrality

end Papers.arxiv_2608_15836

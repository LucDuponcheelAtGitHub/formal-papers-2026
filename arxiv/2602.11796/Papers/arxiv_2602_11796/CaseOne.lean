module

public import Papers.arxiv_2602_11796.CaseTwo
public import Papers.arxiv_2602_11796.WangXiao
public import Papers.arxiv_2602_11796.DoubleDerangement
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting

import Papers.arxiv_2602_11796.SpreadLemma
import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Hilton–Milner/Frankl Equivalences and Case 1 (`t ≥ 4k`)
Formalizes the Larose–Malvenuto / Hilton–Milner permutation family `hiltonMilnerPermFamily`
(Eq. (1.1)) and its isomorphism with `EFamily n 2`, the literal Frankl set family `franklFamily`
(`𝒜_k`) and its `Fin 7` equality counterexample to Theorem 1, and Case 1 (`t ≥ 4k`,
`case_one_card_lt`) of Theorem 2 via double-derangement lower bounds (`doubleder`),
`sum_choose_mul_numDerangements_div_factorial_le`, and the Wang–Xiao diversity bound
(`wang_xiao_diversity_le`) (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Hilton–Milner Permutation Family (Eq. (1.1)) and `EFamily n 2` -/

section HiltonMilnerPerm

/-- The Larose–Malvenuto / Hilton–Milner permutation family (Eq. (1.1)): `{σ}` together
with all permutations fixing `0` and intersecting `σ`. -/
@[nolint defsWithUnderscore]
def hiltonMilnerPermFamily (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  if hn : 0 < n then
    insert σ (Finset.univ.filter fun π ↦ π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∃ v : Fin n, π v = σ v)
  else ∅

/-- Definitional unfolding of `hiltonMilnerPermFamily`. -/
theorem hiltonMilnerPermFamily_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    hiltonMilnerPermFamily n σ =
      if hn : 0 < n then
        insert σ (Finset.univ.filter fun π ↦ π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∃ v : Fin n, π v = σ v)
      else ∅ := by rfl

/-- Membership characterization for `hiltonMilnerPermFamily` given `0 < n`. -/
theorem mem_hiltonMilnerPermFamily_of_pos {n : ℕ} (hn : 0 < n)
    {σ π : Equiv.Perm (Fin n)} :
    π ∈ hiltonMilnerPermFamily n σ ↔
      π = σ ∨ (π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ Equiv.Perm.Intersecting π σ) := by
  rw [hiltonMilnerPermFamily_def]
  simp [hn, Equiv.Perm.intersecting_iff]

/-- Membership characterization for `hiltonMilnerPermFamily` under `[NeZero n]`. -/
@[simp, grind =] theorem mem_hiltonMilnerPermFamily {n : ℕ} [NeZero n]
    {σ π : Equiv.Perm (Fin n)} :
    π ∈ hiltonMilnerPermFamily n σ ↔
      π = σ ∨ (π 0 = 0 ∧ Equiv.Perm.Intersecting π σ) := by
  rw [mem_hiltonMilnerPermFamily_of_pos (NeZero.pos n), Fin.mk_zero']

private lemma hFamily_two_eq {n : ℕ} (hn : 2 ≤ n) :
    HFamily n 2 = {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩} := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  ext τ
  rw [mem_hFamily_of_pos (by omega : 0 < n), Finset.mem_singleton]
  constructor
  · rintro ⟨h0, hfix⟩
    have hτz_lt : (τ z).val < 2 := by
      by_contra hge
      push Not at hge
      exact h0 (τ.injective (hfix (τ z) hge))
    have hτz_eq : τ z = o := Fin.ext <| by
      have hne0 : (τ z).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      change (τ z).val = 1
      omega
    have hτo_ne : τ o ≠ o := fun h ↦ hzo (τ.injective (hτz_eq.trans h.symm))
    have hτo_lt : (τ o).val < 2 := by
      by_contra hge
      push Not at hge
      exact hτo_ne (τ.injective (hfix (τ o) hge))
    have hτo_eq : τ o = z := Fin.ext <| by
      have hne1 : (τ o).val ≠ 1 := fun h ↦ hτo_ne (Fin.ext h)
      change (τ o).val = 0
      omega
    refine Equiv.Perm.ext fun i ↦ ?_
    by_cases hiz : i = z
    · rw [hiz, hτz_eq]; exact (Equiv.swap_apply_left z o).symm
    · by_cases hio : i = o
      · rw [hio, hτo_eq]; exact (Equiv.swap_apply_right z o).symm
      · have hi2 : 2 ≤ i.val := by
          have hz' : i.val ≠ 0 := fun h ↦ hiz (Fin.ext h)
          have ho' : i.val ≠ 1 := fun h ↦ hio (Fin.ext h)
          omega
        rw [hfix i hi2, Equiv.swap_apply_of_ne_of_ne hiz hio]
  · rintro rfl
    refine ⟨by rw [Equiv.swap_apply_left]; exact hzo.symm, fun i hi2 ↦ ?_⟩
    have hiz : i ≠ z := Fin.ne_of_val_ne (by simp only [z]; omega)
    have hio : i ≠ o := Fin.ne_of_val_ne (by simp only [o]; omega)
    exact Equiv.swap_apply_of_ne_of_ne hiz hio

/-- Every Hilton–Milner permutation family (Eq. (1.1)) with `σ 0 ≠ 0` is isomorphic to
`EFamily n 2` (`diversity.tex:145`). -/
theorem permFamilyIsomorphic_hiltonMilnerPermFamily_eFamily {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    PermFamilyIsomorphic (hiltonMilnerPermFamily n σ) (EFamily n 2) := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  let π : Equiv.Perm (Fin n) := Equiv.swap (σ z) o
  let ρ : Equiv.Perm (Fin n) := (π * σ)⁻¹ * Equiv.swap z o
  have hπz : π z = z := Equiv.swap_apply_of_ne_of_ne hσ.symm hzo
  have hπσz : (π * σ) z = o := by simp [π, Equiv.Perm.mul_apply]
  have hρz : ρ z = z := by
    dsimp only [ρ]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.inv_eq_iff_eq]
    exact hπσz.symm
  have hπσρ : π * σ * ρ = Equiv.swap z o := by
    dsimp only [ρ]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [permFamilyIsomorphic_iff]
  refine ⟨π, ρ, ?_⟩
  ext α
  simp only [Finset.mem_image, mem_hiltonMilnerPermFamily_of_pos (by omega : 0 < n),
    mem_eFamily, hFamily_two_eq hn, Finset.mem_singleton,
    mem_hittingPermFamily_of_pos (by omega : 0 < n)]
  constructor
  · rintro ⟨τ, rfl | ⟨hτ0, hτ_int⟩, rfl⟩
    · left; exact hπσρ
    · right
      refine ⟨?_, fun β hβ ↦ ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρz, hτ0, hπz]
      · subst hβ
        rw [← hπσρ, Equiv.Perm.intersecting_mul_right, Equiv.Perm.intersecting_mul_left]
        exact hτ_int
  · rintro (rfl | ⟨hα0, hα_int⟩)
    · exact ⟨σ, Or.inl rfl, hπσρ⟩
    · refine ⟨π⁻¹ * α * ρ⁻¹, Or.inr ⟨?_, ?_⟩, by simp [mul_assoc]⟩
      · have hπ_inv : π⁻¹ z = z := (Equiv.Perm.inv_eq_iff_eq).mpr hπz.symm
        have hρ_inv : ρ⁻¹ z = z := (Equiv.Perm.inv_eq_iff_eq).mpr hρz.symm
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ_inv, hα0, hπ_inv]
      · rw [← Equiv.Perm.intersecting_mul_left π, ← Equiv.Perm.intersecting_mul_right ρ]
        simpa [mul_assoc, hπσρ] using hα_int (Equiv.swap z o) rfl

end HiltonMilnerPerm

/-! ### 2. Literal Frankl Family (`𝒜_k`, `diversity.tex:113`) -/

section FranklFamily

/-- The Frankl family `𝒜_k` of `m`-element subsets of `Fin n` either containing `0` and
intersecting `{1, ..., k}` or containing `{1, ..., k}`. -/
@[nolint defsWithUnderscore]
def franklFamily (n m k : ℕ) : Finset (Finset (Fin n)) :=
  if hn : 0 < n then
    let B := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ k
    ((Finset.univ : Finset (Fin n)).powersetCard m).filter fun F ↦
      (⟨0, hn⟩ ∈ F ∧ ¬ Disjoint F B) ∨ B ⊆ F
  else ∅

/-- Definitional unfolding of `franklFamily`. -/
theorem franklFamily_def (n m k : ℕ) :
    franklFamily n m k =
      if hn : 0 < n then
        let B := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ k
        ((Finset.univ : Finset (Fin n)).powersetCard m).filter fun F ↦
          (⟨0, hn⟩ ∈ F ∧ ¬ Disjoint F B) ∨ B ⊆ F
      else ∅ := by rfl

/-- Membership characterization for `franklFamily` given `0 < n`. -/
theorem mem_franklFamily_of_pos {n m k : ℕ} (hn : 0 < n) {F : Finset (Fin n)} :
    F ∈ franklFamily n m k ↔
      #F = m ∧ ((⟨0, hn⟩ ∈ F ∧ ∃ i ∈ F, 1 ≤ i.val ∧ i.val ≤ k) ∨
        ∀ i : Fin n, 1 ≤ i.val → i.val ≤ k → i ∈ F) := by
  rw [franklFamily_def]
  simp [hn, Finset.not_disjoint_iff, Finset.subset_iff]

/-- Membership characterization for `franklFamily` under `[NeZero n]`. -/
@[simp, grind =] theorem mem_franklFamily {n m k : ℕ} [NeZero n] {F : Finset (Fin n)} :
    F ∈ franklFamily n m k ↔
      #F = m ∧ ((0 ∈ F ∧ ∃ i ∈ F, 1 ≤ i.val ∧ i.val ≤ k) ∨
        ∀ i : Fin n, 1 ≤ i.val → i.val ≤ k → i ∈ F) := by
  rw [mem_franklFamily_of_pos (NeZero.pos n), Fin.mk_zero']

/-- On `Fin 7` with `m = 3, k = 3`, `franklFamily 7 3 3` coincides with
`Finset.hiltonMilnerFamily 0 {1, 2, 3}`. -/
theorem franklFamily_seven_three_three_eq :
    franklFamily 7 3 3 = Finset.hiltonMilnerFamily (0 : Fin 7) {1, 2, 3} := by
  have hB : (Finset.univ.filter fun i : Fin 7 ↦ 1 ≤ i.val ∧ i.val ≤ 3) = {1, 2, 3} := by decide
  ext F
  simp only [mem_franklFamily, Finset.mem_hiltonMilnerFamily]
  constructor
  · rintro ⟨hF3, ⟨h0, i, hiF, hi1, hi3⟩ | hsub⟩
    · right
      refine ⟨hF3.trans (by decide), h0, Finset.not_disjoint_iff.mpr ⟨i, hiF, ?_⟩⟩
      rw [← hB]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi3⟩
    · left
      have hsub' : ({1, 2, 3} : Finset (Fin 7)) ⊆ F := fun i hi ↦ by
        rw [← hB, Finset.mem_filter] at hi
        exact hsub i hi.2.1 hi.2.2
      exact (Finset.eq_of_subset_of_card_le hsub' (by rw [hF3]; decide)).symm
  · rintro (rfl | ⟨hF3, h0, hnd⟩)
    · refine ⟨by decide, Or.inr fun i hi1 hi3 ↦ ?_⟩
      rw [← hB, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hi1, hi3⟩
    · refine ⟨hF3.trans (by decide), Or.inl ⟨h0, ?_⟩⟩
      obtain ⟨i, hiF, hiB⟩ := Finset.not_disjoint_iff.mp hnd
      rw [← hB, Finset.mem_filter] at hiB
      exact ⟨i, hiF, hiB.2.1, hiB.2.2⟩

/-- Literal `Fin 7` counterexample to the equality clause of Theorem 1 (`diversity.tex:115-119`):
the `3`-uniform intersecting family `{F ∈ [7]^(3) | 2 ≤ |F ∩ {0, 1, 2}|}` attains equality
(`#ℱ = 13`) yet is not isomorphic to `franklFamily 7 3 3`. -/
theorem thmfrdiv_equality_literal_counterexample_fin_seven :
    let ℱ : Finset (Finset (Fin 7)) :=
      ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter fun F ↦
        2 ≤ #(F ∩ ({0, 1, 2} : Finset _));
    #ℱ = 13 ∧ ℱ.diversity = 4 ∧ (7 - 3 - 1).choose (7 - 3 - 1) ≤ ℱ.diversity ∧
      (ℱ : Set (Finset (Fin 7))).Sized 3 ∧ (ℱ : Set (Finset (Fin 7))).Intersecting ∧
      #ℱ = (7 - 1).choose (3 - 1) + (7 - 3 - 1).choose (7 - 3 - 1) -
        (7 - 3 - 1).choose (3 - 1) ∧
      ¬ Finset.FamilyIsomorphic ℱ (franklFamily 7 3 3) := by
  rw [franklFamily_seven_three_three_eq]
  exact thmfrdiv_equality_counterexample_fin_seven

end FranklFamily

/-! ### 3. Case 1 (`t ≥ 4k`, `diversity.tex:298-350`) -/

section CaseOne

private lemma isPartialPerm_subset {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hsub : S ⊆ T) (hT : IsPartialPerm n T) : IsPartialPerm n S := by
  rw [isPartialPerm_iff] at hT ⊢
  exact ⟨fun p hp q hq ↦ hT.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hT.2 p (hsub hp) q (hsub hq)⟩

private lemma exp_le_one_add_mul_of_nonneg_le_quarter {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 4) : Real.exp x ≤ 1 + 1.2 * x := by
  have hb := Real.exp_bound' hx0 (hx1.trans (by norm_num)) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  nlinarith

private lemma log_sq_div_le_of_pow110 {n : ℕ} (hn : 2 ^ 110 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 1 / 100000 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.one_le_pow 110 2 (by norm_num)) hn
    exact_mod_cast this
  have hy_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    exact_mod_cast le_trans (Nat.one_le_pow 110 2 (by norm_num)) hn)
  have hsum := Real.sum_le_exp_of_nonneg (x := Real.log (n : ℝ) / 2) (by positivity) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  have hquad : (Real.log (n : ℝ)) ^ 2 / 8 ≤ Real.exp (Real.log (n : ℝ) / 2) := by
    nlinarith
  have hsq : ((Real.log (n : ℝ)) ^ 2 / 8) ^ 2 ≤ (Real.exp (Real.log (n : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hquad 2
  have hexp_sq : (Real.exp (Real.log (n : ℝ) / 2)) ^ 2 = (n : ℝ) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn_pos]
  rw [hexp_sq] at hsq
  have hy4 : (Real.log (n : ℝ)) ^ 4 ≤ 64 * (n : ℝ) := by nlinarith
  have hbig : (100000 : ℝ) ^ 2 * 64 ≤ (n : ℝ) := by
    have hnat : 100000 ^ 2 * 64 ≤ 2 ^ 110 := by norm_num
    exact_mod_cast hnat.trans hn
  have hsq_le : ((100000 : ℝ) * (Real.log (n : ℝ)) ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc ((100000 : ℝ) * (Real.log (n : ℝ)) ^ 2) ^ 2
        = (100000 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 4 := by ring
      _ ≤ (100000 : ℝ) ^ 2 * (64 * (n : ℝ)) := by gcongr
      _ = ((100000 : ℝ) ^ 2 * 64) * (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 2 := by ring
  have hlin : (100000 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg (Real.log (n : ℝ))]
  rw [div_le_div_iff₀ hn_pos (by norm_num)]
  linarith

private lemma nat_cast_sub_ge (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    linarith

private lemma not_mem_filter_eq_of_disjoint_restGraph {n : ℕ} (hn : 0 < n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    {α τ : Equiv.Perm (Fin n)} (hα : α ∈ ℱ') (hα0 : α ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hτ0 : τ ⟨0, hn⟩ = ⟨0, hn⟩) (havoid : ∀ q ∈ restGraph n α, τ q.1 ≠ q.2) :
    τ ∉ ℱ'.filter fun π ↦ π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  intro hτ
  have hτ_mem : τ ∈ ℱ' := (Finset.mem_filter.mp hτ).1
  obtain ⟨v, hv⟩ := Equiv.Perm.intersecting_iff.mp
    ((Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) τ hτ_mem α hα)
  have hv0 : v.val ≠ 0 := fun h0 ↦ hα0 <| by
    have hvz : v = ⟨0, hn⟩ := Fin.ext h0
    exact hvz ▸ (hv.symm.trans (hvz ▸ hτ0))
  have hαv0 : (α v).val ≠ 0 := fun h0 ↦ hv0 <| by
    have h1 : τ v = ⟨0, hn⟩ := hv.trans (Fin.ext h0)
    exact congrArg Fin.val (τ.injective (h1.trans hτ0.symm))
  exact havoid (v, α v) (mem_restGraph.mpr ⟨rfl, hv0, hαv0⟩) hv

private lemma case_one_analytic_gap {n k t : ℕ} (hn : 2 ^ 110 ≤ n) (hk : 2 ≤ k)
    (ht : 4 * k ≤ t) (htn : t ≤ n) {N_Δ : ℕ}
    (hgap : ((n - 1).factorial : ℝ) / Real.exp 1 + ((n - 2).factorial : ℝ) / Real.exp 1 - 2 +
      ((t - 2 : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) ≤
      ((n - 1).factorial : ℝ) - (N_Δ : ℝ)) :
    (t : ℝ) / 50 * ((n - 2).factorial : ℝ) ≤
      (#(hittingPermFamily n (HFamily n k)) : ℝ) - (N_Δ : ℝ) := by
  have hn10000 : 10000 ≤ n := le_trans (by norm_num) hn
  have hkn2 : k ≤ n - 2 := by omega
  have hsum_le := sum_choose_mul_numDerangements_div_factorial_le hn10000 hk hkn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfact1_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hsum_mul : ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) *
        (numDerangements (n - 1 - i) : ℝ) ≤
      ((n - 1).factorial : ℝ) * (Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1) +
        74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le hfact1_pos.le
    have hrew : ((n - 1).factorial : ℝ) * (∑ i ∈ Finset.range k,
        ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) /
          ((n - 1).factorial : ℝ)) =
        ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rwa [hrew] at hmul
  have hexp_pow : (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ Real.exp ((k : ℝ) / (n : ℝ)) := by
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have h2 : (1 + 1 / (n : ℝ)) ^ (k - 1) ≤ (Real.exp (1 / (n : ℝ))) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) h1 (k - 1)
    have h3 : (Real.exp (1 / (n : ℝ))) ^ (k - 1) = Real.exp (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : Real.exp (((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp ((k : ℝ) / (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      gcongr
      exact_mod_cast Nat.sub_le k 1
    exact h2.trans (h3.symm ▸ h4)
  have hkn_quarter : (k : ℝ) / (n : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : 4 * k ≤ n := ht.trans htn
    exact_mod_cast (by linarith : k * 4 ≤ 1 * n)
  have hexp_lin := hexp_pow.trans (exp_le_one_add_mul_of_nonneg_le_quarter (by positivity)
    hkn_quarter)
  have hcard_N : ((n - 1).factorial : ℝ) - ∑ i ∈ Finset.range k,
        ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) ≤
      (#(hittingPermFamily n (HFamily n k)) : ℝ) := by
    rw [card_hittingPermFamily_hFamily hk (by omega : k ≤ n)]
    have hsub := nat_cast_sub_ge (n - 1).factorial
      (∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i))
    push_cast at hsub
    exact hsub
  set F₂ : ℝ := ((n - 2).factorial : ℝ)
  have hF₂_pos : 0 < F₂ := by positivity
  have hF₁_eq : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * F₂ := by
    have h := Nat.factorial_succ (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at h
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h' : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast h
    change ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * F₂ at h'
    rwa [hc] at h'
  have hF₃_eq : ((n - 3).factorial : ℝ) = F₂ / ((n : ℝ) - 2) := by
    have h := Nat.factorial_succ (n - 3)
    rw [show n - 3 + 1 = n - 2 by omega] at h
    have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
    have hn20 : (n : ℝ) - 2 ≠ 0 := by
      have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
      linarith
    have h' : ((n - 2).factorial : ℝ) = ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
      exact_mod_cast h
    rw [hc] at h'
    change F₂ = ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) at h'
    field_simp; linarith
  have hF₁_div_n : ((n - 1).factorial : ℝ) / (n : ℝ) ≤ F₂ := by
    rw [hF₁_eq, div_le_iff₀ hn_pos]
    nlinarith
  have he_gt : (271 : ℝ) / 100 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have he_lt : Real.exp 1 < (272 : ℝ) / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2_lt : (Real.exp 1) ^ 2 < 74 / 10 := by nlinarith
  have hlog_bd := log_sq_div_le_of_pow110 hn
  have hSk_bd : ∑ i ∈ Finset.range k, ((k - 1).choose i : ℝ) * (numDerangements (n - 1 - i) : ℝ) ≤
      ((n - 1).factorial : ℝ) / Real.exp 1 + 1.2 * (k : ℝ) / Real.exp 1 * F₂ +
        74 * (k : ℝ) * (1 / 100000) * F₂ := by
    have h1 : ((n - 1).factorial : ℝ) * (Real.exp (-1) * (1 + 1 / (n : ℝ)) ^ (k - 1)) ≤
        ((n - 1).factorial : ℝ) / Real.exp 1 * (1 + 1.2 * ((k : ℝ) / (n : ℝ))) := by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
      gcongr
    have h2 : ((n - 1).factorial : ℝ) / Real.exp 1 * (1 + 1.2 * ((k : ℝ) / (n : ℝ))) =
        ((n - 1).factorial : ℝ) / Real.exp 1 +
          1.2 * (k : ℝ) / Real.exp 1 * (((n - 1).factorial : ℝ) / (n : ℝ)) := by ring
    have h3 : 1.2 * (k : ℝ) / Real.exp 1 * (((n - 1).factorial : ℝ) / (n : ℝ)) ≤
        1.2 * (k : ℝ) / Real.exp 1 * F₂ := by gcongr
    have h4 : ((n - 1).factorial : ℝ) * (74 * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) =
        74 * (k : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (((n - 1).factorial : ℝ) / (n : ℝ)) := by ring
    have h5 : 74 * (k : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
          (((n - 1).factorial : ℝ) / (n : ℝ)) ≤
        74 * (k : ℝ) * (1 / 100000) * F₂ := by gcongr
    linarith [hsum_mul]
  have hU_bd : (999 / 1000 : ℝ) * ((t : ℝ) - 2) * (F₂ / (Real.exp 1) ^ 2) ≤
      ((t - 2 : ℕ) : ℝ) * (F₂ / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) := by
    have ht2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ t)
    have h8 : (8 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 8 ≤ t)
    have hdiv_le : 2 / ((n : ℝ) - 2) ≤ 1 / 1000 := by
      have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hfac_rw : F₂ / (Real.exp 1) ^ 2 - 2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 =
        (1 - 2 / ((n : ℝ) - 2)) * (F₂ / (Real.exp 1) ^ 2) := by
      rw [hF₃_eq]
      have hn20 : (n : ℝ) - 2 ≠ 0 := by
        have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
        linarith
      field_simp
    rw [ht2, hfac_rw, ← mul_assoc,
      show (999 / 1000 : ℝ) * ((t : ℝ) - 2) = ((t : ℝ) - 2) * (999 / 1000 : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity)
  have h2_bd : (2 : ℝ) ≤ (1 / 1000 : ℝ) * (F₂ / (Real.exp 1) ^ 2) := by
    have h16k : (16000 : ℝ) ≤ ((n - 2).factorial : ℝ) := by
      have : (8 : ℕ).factorial ≤ (n - 2).factorial := Nat.factorial_le (by omega)
      have h8f : (8 : ℕ).factorial = 40320 := by decide
      exact_mod_cast (show 16000 ≤ (n - 2).factorial by omega)
    rw [show (1 / 1000 : ℝ) * (F₂ / (Real.exp 1) ^ 2) = F₂ / (1000 * (Real.exp 1) ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    change 2 * (1000 * (Real.exp 1) ^ 2) ≤ ((n - 2).factorial : ℝ)
    linarith [he2_lt, h16k]
  have hrem_ge : (179 / 1000 : ℝ) * (t : ℝ) * (F₂ / (Real.exp 1) ^ 2) ≤
      (#(hittingPermFamily n (HFamily n k)) : ℝ) - (N_Δ : ℝ) := by
    have hcoef_k : (1.2 * Real.exp 1 + 74 / 100000 * (Real.exp 1) ^ 2) * (k : ℝ) ≤
        (82 / 100 : ℝ) * (t : ℝ) := by
      have h4k : 4 * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have h1 : 1.2 * Real.exp 1 + 74 / 100000 * (Real.exp 1) ^ 2 ≤ 328 / 100 := by
        linarith [he_lt, he2_lt]
      have h2 : (328 / 100 : ℝ) * (k : ℝ) ≤ (82 / 100 : ℝ) * (t : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
    have hdiff_exp : ((999 / 1000 : ℝ) * ((t : ℝ) - 2) + Real.exp 1 - 1 / 1000 -
          (1.2 * Real.exp 1 + 74 / 100000 * (Real.exp 1) ^ 2) * (k : ℝ)) *
          (F₂ / (Real.exp 1) ^ 2) =
        (999 / 1000 : ℝ) * ((t : ℝ) - 2) * (F₂ / (Real.exp 1) ^ 2) + F₂ / Real.exp 1 -
          (1 / 1000 : ℝ) * (F₂ / (Real.exp 1) ^ 2) -
          1.2 * (k : ℝ) / Real.exp 1 * F₂ - 74 * (k : ℝ) * (1 / 100000) * F₂ := by
      field_simp; ring
    have hdiff_F : ((999 / 1000 : ℝ) * ((t : ℝ) - 2) + Real.exp 1 - 1 / 1000 -
          (1.2 * Real.exp 1 + 74 / 100000 * (Real.exp 1) ^ 2) * (k : ℝ)) *
          (F₂ / (Real.exp 1) ^ 2) ≤
        (#(hittingPermFamily n (HFamily n k)) : ℝ) - (N_Δ : ℝ) := by
      rw [hdiff_exp]
      linarith [hgap, hSk_bd, hU_bd, h2_bd, hcard_N]
    have hcoef_t : (179 / 1000 : ℝ) * (t : ℝ) ≤
        (999 / 1000 : ℝ) * ((t : ℝ) - 2) + Real.exp 1 - 1 / 1000 -
          (1.2 * Real.exp 1 + 74 / 100000 * (Real.exp 1) ^ 2) * (k : ℝ) := by
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef_t (by positivity)).trans hdiff_F
  have hfinal : (t : ℝ) / 50 * F₂ ≤ (179 / 1000 : ℝ) * (t : ℝ) * (F₂ / (Real.exp 1) ^ 2) := by
    rw [show (179 / 1000 : ℝ) * (t : ℝ) * (F₂ / (Real.exp 1) ^ 2) =
        ((179 / 1000 : ℝ) / (Real.exp 1) ^ 2) * ((t : ℝ) * F₂) by ring,
      show (t : ℝ) / 50 * F₂ = (1 / 50 : ℝ) * ((t : ℝ) * F₂) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith [he2_lt]
  exact hfinal.trans hrem_ge

/-- Case 1 (`t ≥ 4k`, `diversity.tex:298-350`): for `2 ^ 110 ≤ n`, `2 ≤ k`, `4k ≤ t ≤ n`,
a normalized intersecting family `ℱ'` with max degree at `(0, 0)`, `|ℱ'_γ| ≥ k! - (k - 1)!`,
`⋂ ℱ'_γ = diagInterval n t n`, and `havoid` satisfies `#ℱ' < #(EFamily n k)`. -/
theorem case_one_card_lt {n k t : ℕ} (hn : 2 ^ 110 ≤ n) (hk : 2 ≤ k) (ht : 4 * k ≤ t)
    (htn : t ≤ n) {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hdeg : permDegree ℱ' (⟨0, by omega⟩, ⟨0, by omega⟩) = permMaxDegree ℱ')
    (hγ_ge : k.factorial - (k - 1).factorial ≤
      #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n t n ⊆ restGraph n σ)
    (havoid : ∀ p : Fin n × Fin n, p.1.val ≠ 0 → p.2.val ≠ 0 → p ∉ diagInterval n t n →
      ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2) :
    #ℱ' < #(EFamily n k) := by
  classical
  have hn0 : 0 < n := by omega
  have hn200 : 200 ≤ n := le_trans (by norm_num) hn
  let z : Fin n := ⟨0, hn0⟩
  let ℱ'_γ := ℱ'.filter fun σ ↦ σ z ≠ z
  let ℱ'_Δ := ℱ'.filter fun σ ↦ σ z = z
  have hcard_split : #ℱ' = #ℱ'_Δ + #ℱ'_γ := by
    have h := Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun σ ↦ σ z = z)
    simp only [← ne_eq] at h; exact h.symm
  have hγ_eq_div : #ℱ'_γ = permDiversity ℱ' := by
    have hdeg_eq : permDegree ℱ' (z, z) = #ℱ'_Δ := by rw [permDegree_def, permStar_def]
    have hdiv_add := permDiversity_add_permMaxDegree ℱ'
    have hdeg' : permDegree ℱ' (z, z) = permMaxDegree ℱ' := by simpa [z] using hdeg
    omega
  have hγ_wx : #ℱ'_γ ≤ (n - 2).factorial - (n - 3).factorial :=
    hγ_eq_div ▸ wang_xiao_diversity_le hn hℱ'_int
  have hγ_sub_diag : ℱ'_γ ⊆ permWith n (diagInterval n t n) := fun σ hσ ↦
    mem_permWith_iff_forall.mpr fun p hp ↦ (mem_restGraph.mp (hdiag σ hσ hp)).1
  have hγ_le_tfact : #ℱ'_γ ≤ t.factorial := by
    calc #ℱ'_γ ≤ #(permWith n (diagInterval n t n)) := Finset.card_le_card hγ_sub_diag
      _ = (n - #(diagInterval n t n)).factorial :=
          card_permWith_eq_factorial (isPartialPerm_diagInterval n t n)
      _ = t.factorial := by rw [card_diagInterval htn le_rfl, Nat.sub_sub_self htn]
  have hγ_pos : 0 < #ℱ'_γ := by
    have hk_lt : (k - 1).factorial < k.factorial := by
      cases k with | zero => omega | succ r =>
        rw [Nat.factorial_succ]; exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
    change k.factorial - (k - 1).factorial ≤ #ℱ'_γ at hγ_ge
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hγ_pos
  have hσ_mem : σ ∈ ℱ' := (Finset.mem_filter.mp hσ).1
  have hσ_ne0 : σ z ≠ z := (Finset.mem_filter.mp hσ).2
  let U : Finset (Fin n × Fin n) := restGraph n σ \ diagInterval n t n
  have hU_card : #U = t - 2 := by
    rw [Finset.card_sdiff_of_subset (hdiag σ hσ), card_restGraph hn0 hσ_ne0,
      card_diagInterval htn le_rfl]
    omega
  let ρ : Fin n × Fin n → Equiv.Perm (Fin n) := fun x ↦
    if hx : x ∈ U then
      (havoid x (mem_restGraph.mp (Finset.sdiff_subset hx)).2.1
        (mem_restGraph.mp (Finset.sdiff_subset hx)).2.2 (Finset.mem_sdiff.mp hx).2).choose
    else σ
  have hρ_spec : ∀ x ∈ U, ρ x ∈ ℱ'_γ ∧ (ρ x) x.1 ≠ x.2 := fun x hx ↦ by
    simp only [ρ]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact (havoid x (mem_restGraph.mp (Finset.sdiff_subset hx)).2.1
      (mem_restGraph.mp (Finset.sdiff_subset hx)).2.2 (Finset.mem_sdiff.mp hx).2).choose_spec
  let ℬ₀ : Finset (Equiv.Perm (Fin n)) := permWithAvoid n {(z, z)} (restGraph n σ)
  let ℬ : Fin n × Fin n → Finset (Equiv.Perm (Fin n)) := fun x ↦
    permAvoidTwo n ((restGraph n σ).erase x) (restGraph n (ρ x)) (z, z) x
  have hℬ₀_sub_with : ℬ₀ ⊆ permWith n {(z, z)} := fun τ hτ ↦
    mem_permWith_iff_forall.mpr fun p hp ↦ (mem_permWithAvoid_iff_forall.mp hτ).1 p hp
  have hℬ₀_not_Δ : ∀ τ ∈ ℬ₀, τ ∉ ℱ'_Δ := fun τ hτ ↦
    let hm := mem_permWithAvoid_iff_forall.mp hτ
    not_mem_filter_eq_of_disjoint_restGraph hn0 hℱ'_int hσ_mem hσ_ne0
      (hm.1 (z, z) (Finset.mem_singleton_self _)) hm.2
  have hℬ_sub_with : ∀ x ∈ U, ℬ x ⊆ permWith n {(z, z)} := fun x _ τ hτ ↦
    mem_permWith_iff_forall.mpr fun p hp ↦
      (Finset.mem_singleton.mp hp) ▸ (mem_permAvoidTwo_iff_forall.mp hτ).1
  have hℬ_not_Δ : ∀ x ∈ U, ∀ τ ∈ ℬ x, τ ∉ ℱ'_Δ := fun x hx τ hτ ↦
    let hm := mem_permAvoidTwo_iff_forall.mp hτ
    let hρx := hρ_spec x hx
    not_mem_filter_eq_of_disjoint_restGraph hn0 hℱ'_int
      (Finset.mem_filter.mp hρx.1).1 (Finset.mem_filter.mp hρx.1).2 hm.1 hm.2.2.2
  have hℬ₀_disj : ∀ x ∈ U, Disjoint ℬ₀ (ℬ x) := fun x hx ↦
    Finset.disjoint_left.mpr fun τ hτ0 hτx ↦
      (mem_permWithAvoid_iff_forall.mp hτ0).2 x (Finset.sdiff_subset hx)
        (mem_permAvoidTwo_iff_forall.mp hτx).2.1
  have hℬ_disj : Set.PairwiseDisjoint (U : Set (Fin n × Fin n)) ℬ := fun x _ y hy hxy ↦
    Finset.disjoint_left.mpr fun τ hτx hτy ↦
      (mem_permAvoidTwo_iff_forall.mp hτx).2.2.1 y
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.sdiff_subset hy⟩)
        (mem_permAvoidTwo_iff_forall.mp hτy).2.1
  have hunion_sub : ℬ₀ ∪ U.biUnion ℬ ⊆ permWith n {(z, z)} \ ℱ'_Δ := by
    intro τ hτ
    rcases Finset.mem_union.mp hτ with h0 | hU
    · exact Finset.mem_sdiff.mpr ⟨hℬ₀_sub_with h0, hℬ₀_not_Δ τ h0⟩
    · obtain ⟨x, hx, hτx⟩ := Finset.mem_biUnion.mp hU
      exact Finset.mem_sdiff.mpr ⟨hℬ_sub_with x hx hτx, hℬ_not_Δ x hx τ hτx⟩
  have hΔ_sub : ℱ'_Δ ⊆ permWith n {(z, z)} := fun τ hτ ↦
    mem_permWith_iff_forall.mpr fun p hp ↦
      (Finset.mem_singleton.mp hp) ▸ (Finset.mem_filter.mp hτ).2
  have hB_pp : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hcard_pack : #ℬ₀ + ∑ x ∈ U, #(ℬ x) + #ℱ'_Δ ≤ (n - 1).factorial := by
    have hdisj_union : Disjoint ℬ₀ (U.biUnion ℬ) :=
      Finset.disjoint_left.mpr fun τ hτ0 hτU ↦ by
        obtain ⟨x, hx, hτx⟩ := Finset.mem_biUnion.mp hτU
        exact Finset.disjoint_left.mp (hℬ₀_disj x hx) hτ0 hτx
    have h1 := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hℬ_disj,
      Finset.card_sdiff_of_subset hΔ_sub, card_permWith_eq_factorial hB_pp,
      Finset.card_singleton] at h1
    have hΔ_le := (Finset.card_le_card hΔ_sub).trans_eq
      (by rw [card_permWith_eq_factorial hB_pp, Finset.card_singleton])
    omega
  have hd1 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.fst)
      ((restGraph n σ).image Prod.fst) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨q, hq, hqz⟩
    exact (mem_restGraph.mp hq).2.1 (congrArg Fin.val hqz)
  have hd2 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.snd)
      ((restGraph n σ).image Prod.snd) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨q, hq, hqz⟩
    exact (mem_restGraph.mp hq).2.2 (congrArg Fin.val hqz)
  have hℬ₀_eq : #ℬ₀ = numDerangements (n - 1) + numDerangements (n - 2) := by
    have hc := card_permWithAvoid_eq_sum_derangements hB_pp (isPartialPerm_restGraph n σ) hd1 hd2
    rw [Finset.card_singleton, card_restGraph hn0 hσ_ne0,
      show n - 1 - (n - 2) = 1 by omega, show (1 : ℕ) + 1 = 2 by rfl,
      Finset.sum_range_succ, Finset.sum_range_one] at hc
    simpa [show n - 1 - 1 = n - 2 by omega] using hc
  have hℬ₀_ge : ((n - 1).factorial : ℝ) / Real.exp 1 +
      ((n - 2).factorial : ℝ) / Real.exp 1 - 2 ≤ (#ℬ₀ : ℝ) := by
    have ha1 := (abs_le.mp (abs_numDerangements_sub_div_exp_le (n - 1))).1
    have ha2 := (abs_le.mp (abs_numDerangements_sub_div_exp_le (n - 2))).1
    have hinv1 : 1 / (((n - 1 : ℕ) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 1 : ℕ) by positivity]) (by positivity)
    have hinv2 : 1 / (((n - 2 : ℕ) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 2 : ℕ) by positivity]) (by positivity)
    have hc : (#ℬ₀ : ℝ) = (numDerangements (n - 1) : ℝ) + (numDerangements (n - 2) : ℝ) := by
      exact_mod_cast hℬ₀_eq
    linarith
  have hℬx_ge : ∀ x ∈ U,
      ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 ≤ (#(ℬ x) : ℝ) := fun x hx ↦ by
    have hxr := mem_restGraph.mp (Finset.sdiff_subset hx)
    have hx1 : x.1 ≠ z := Fin.ne_of_val_ne hxr.2.1
    have hx2 : x.2 ≠ z := Fin.ne_of_val_ne hxr.2.2
    have hpq_pp : IsPartialPerm n {(z, z), x} := by
      rw [isPartialPerm_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp_all [hx1.symm],
        by rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp_all [hx2.symm]⟩
    have hpq_card : #{(z, z), x} = 2 := Finset.card_pair fun h ↦ hx1 (congrArg Prod.fst h).symm
    exact doubleder hn200
      (isPartialPerm_subset (Finset.erase_subset _ _) (isPartialPerm_restGraph n σ))
      (isPartialPerm_restGraph n (ρ x)) hpq_pp hpq_card
      (fun h ↦ (mem_restGraph.mp (Finset.erase_subset _ _ h)).2.1 rfl)
      (Finset.notMem_erase _ _) (fun h ↦ (mem_restGraph.mp h).2.1 rfl)
      fun h ↦ (hρ_spec x hx).2 (mem_restGraph.mp h).1
  have hsum_ℬ_ge : ((t - 2 : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) ≤ (∑ x ∈ U, (#(ℬ x) : ℝ)) := by
    calc ((t - 2 : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2)
        = ∑ _x ∈ U, (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
            2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) := by
          rw [Finset.sum_const, hU_card, nsmul_eq_mul]
      _ ≤ ∑ x ∈ U, (#(ℬ x) : ℝ) := Finset.sum_le_sum hℬx_ge
  have hgap : ((n - 1).factorial : ℝ) / Real.exp 1 + ((n - 2).factorial : ℝ) / Real.exp 1 - 2 +
      ((t - 2 : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) ≤
      ((n - 1).factorial : ℝ) - (#ℱ'_Δ : ℝ) := by
    have hcast : (#ℬ₀ : ℝ) + ∑ x ∈ U, (#(ℬ x) : ℝ) + (#ℱ'_Δ : ℝ) ≤ ((n - 1).factorial : ℝ) := by
      exact_mod_cast hcard_pack
    linarith
  have hmain_gap := case_one_analytic_gap hn hk ht htn hgap
  have hlt_Nk : #ℱ'_Δ + #ℱ'_γ < #(hittingPermFamily n (HFamily n k)) := by
    suffices hR : (#ℱ'_γ : ℝ) < (#(hittingPermFamily n (HFamily n k)) : ℝ) - (#ℱ'_Δ : ℝ) by
      have hlt_real : ((#ℱ'_Δ + #ℱ'_γ : ℕ) : ℝ) <
          (#(hittingPermFamily n (HFamily n k)) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_lt.mp hlt_real
    by_cases ht100 : 100 ≤ t
    · have ht_real : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
      have hF2_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
      have h2_le : 2 * ((n - 2).factorial : ℝ) ≤ (t : ℝ) / 50 * ((n - 2).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hF2_pos.le
      have hγ_real : (#ℱ'_γ : ℝ) ≤ ((n - 2).factorial : ℝ) := by
        exact_mod_cast hγ_wx.trans (Nat.sub_le _ _)
      linarith
    · have ht99 : t ≤ 99 := by omega
      have h8 : (8 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 8 ≤ t)
      have hF2_ge : (100 : ℝ) * ((99 : ℕ).factorial : ℝ) ≤ ((n - 2).factorial : ℝ) := by
        have hnat : 100 * (99 : ℕ).factorial ≤ (n - 2).factorial := by
          have h100 : (100 : ℕ).factorial = 100 * (99 : ℕ).factorial := Nat.factorial_succ 99
          exact h100 ▸ Nat.factorial_le (by omega)
        exact_mod_cast hnat
      have hγ_real : (#ℱ'_γ : ℝ) ≤ ((99 : ℕ).factorial : ℝ) := by
        exact_mod_cast hγ_le_tfact.trans (Nat.factorial_le ht99)
      have h99_pos : (0 : ℝ) < ((99 : ℕ).factorial : ℝ) := by positivity
      have hlow : 16 * ((99 : ℕ).factorial : ℝ) ≤ (t : ℝ) / 50 * ((n - 2).factorial : ℝ) := by
        calc (16 : ℝ) * ((99 : ℕ).factorial : ℝ)
            = (8 / 50 : ℝ) * (100 * ((99 : ℕ).factorial : ℝ)) := by ring
          _ ≤ (t : ℝ) / 50 * ((n - 2).factorial : ℝ) := by gcongr
      calc (#ℱ'_γ : ℝ)
          ≤ ((99 : ℕ).factorial : ℝ) := hγ_real
        _ < 16 * ((99 : ℕ).factorial : ℝ) := by linarith [h99_pos]
        _ ≤ (t : ℝ) / 50 * ((n - 2).factorial : ℝ) := hlow
        _ ≤ (#(hittingPermFamily n (HFamily n k)) : ℝ) - (#ℱ'_Δ : ℝ) := hmain_gap
  rw [hcard_split, card_eFamily]
  omega

end CaseOne

end Papers.arxiv_2602_11796

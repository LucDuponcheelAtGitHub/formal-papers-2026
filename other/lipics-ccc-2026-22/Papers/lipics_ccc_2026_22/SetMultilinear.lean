module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2026_22.ABPDefs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Papers.lipics_ccc_2026_22.ABPLowerBound
import Papers.lipics_ccc_2026_22.FrechetLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear ABP Lower Bounds and Balanced-Chain Extraction (Section 5.5)

This module formalizes the Kronecker rank bound, balanced-chain extraction (`log_N`), and
`2^{Ω(n^{1/5})}` lower bound for sums of interval set-multilinear ABPs from Section 5.5 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`).

## Main definitions

* `IntervalSMABP`, `SumIntervalSMABP`: `π`-interval set-multilinear ABPs and their sums.

## Main results

* `rank_smCoeffMatrix_mul_le_of_isBalanced`: Kronecker rank bound `N ^ (|X| / 2 - |f(S)|)`.
* `theorem_smabp_to_balanced_chain`: balanced-chain extraction with `O(log_N (s n / ε) + 1)`
  imbalance from set-multilinear ABPs.
* `theorem_sum_interval_smabp_lower_bound`: `2 ^ (c n ^ (1 / 5))` size lower bound for sums of
  interval set-multilinear ABPs computing a full-rank polynomial.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset MvPolynomial
open scoped Kronecker

/-! ### 1. Kronecker Rank Bound for `smCoeffMatrix` -/

section SMRankBound

private theorem sm_coeff_eq_zero_of_not_mem_supported {σ F : Type*} [CommSemiring F]
    {S : Set σ} {P : MvPolynomial σ F} (hP : P ∈ MvPolynomial.supported F S)
    {m : σ →₀ ℕ} {x : σ} (hx : x ∉ S) (hmx : m x ≠ 0) : P.coeff m = 0 := by
  by_contra hne
  exact hx (MvPolynomial.mem_supported.mp hP (Finset.mem_coe.mpr
    ((MvPolynomial.mem_vars_iff_mem_support x).mpr
      ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmx⟩)))

private theorem sm_coeff_mul_disjoint_supported {σ F : Type*} [CommSemiring F]
    {S : Set σ} {P Q : MvPolynomial σ F}
    (hP : P ∈ MvPolynomial.supported F S)
    (hQ : Q ∈ MvPolynomial.supported F Sᶜ)
    {m₁ m₂ : σ →₀ ℕ} (hm₁ : ∀ x, m₁ x ≠ 0 → x ∈ S) (hm₂ : ∀ x, m₂ x ≠ 0 → x ∉ S) :
    (P * Q).coeff (m₁ + m₂) = P.coeff m₁ * Q.coeff m₂ := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  have huniq : ∀ d ∈ P.support, ∀ e ∈ Q.support, d + e = m₁ + m₂ ↔ d = m₁ ∧ e = m₂ := by
    intro d hd e he
    constructor
    · intro heq
      have hdS : ∀ x, d x ≠ 0 → x ∈ S := fun x hdx => by
        by_contra hxS
        exact MvPolynomial.mem_support_iff.mp hd
          (sm_coeff_eq_zero_of_not_mem_supported hP hxS hdx)
      have heS : ∀ x, e x ≠ 0 → x ∉ S := fun x hex hxS =>
        MvPolynomial.mem_support_iff.mp he
          (sm_coeff_eq_zero_of_not_mem_supported hQ (fun h => h hxS) hex)
      have hd1 : d = m₁ := by
        ext x
        have hsum : d x + e x = m₁ x + m₂ x := by
          simpa only [Finsupp.add_apply] using congrArg (fun g : σ →₀ ℕ => g x) heq
        by_cases hx : x ∈ S
        · have he0 : e x = 0 := by by_contra h; exact heS x h hx
          have hm20 : m₂ x = 0 := by by_contra h; exact hm₂ x h hx
          omega
        · have hd0 : d x = 0 := by by_contra h; exact hx (hdS x h)
          have hm10 : m₁ x = 0 := by by_contra h; exact hx (hm₁ x h)
          omega
      exact ⟨hd1, add_left_cancel (hd1 ▸ heq)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  calc ∑ d ∈ P.support, ∑ e ∈ Q.support,
        (if d + e = m₁ + m₂ then P.coeff d * Q.coeff e else 0)
      = ∑ d ∈ P.support, ∑ e ∈ Q.support,
          (if d = m₁ ∧ e = m₂ then P.coeff d * Q.coeff e else 0) :=
        Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
          rw [if_congr (huniq d hd e he) rfl rfl]
    _ = ∑ d ∈ P.support, if d = m₁ then
          (∑ e ∈ Q.support, if e = m₂ then P.coeff d * Q.coeff e else 0) else 0 :=
        Finset.sum_congr rfl fun d _ => by by_cases hd : d = m₁ <;> simp [hd]
    _ = P.coeff m₁ * Q.coeff m₂ := by
        by_cases hm1 : m₁ ∈ P.support
        · rw [Finset.sum_ite_eq']; simp only [hm1, ↓reduceIte]
          by_cases hm2 : m₂ ∈ Q.support
          · rw [Finset.sum_ite_eq']; simp only [hm2, ↓reduceIte]
          · rw [Finset.sum_ite_eq']; simp only [hm2, ↓reduceIte]
            rw [MvPolynomial.notMem_support_iff.mp hm2, mul_zero]
        · rw [Finset.sum_ite_eq']; simp only [hm1, ↓reduceIte]
          rw [MvPolynomial.notMem_support_iff.mp hm1, zero_mul]

private theorem smCoeffMatrix_zero {X F : Type*} [Fintype X] [CommSemiring F]
    (N : ℕ) (f : X → Bool) : smCoeffMatrix N f (0 : MvPolynomial (X × Fin N) F) = 0 := by
  ext r c; simp [smCoeffMatrix_apply]

private theorem smCoeffMatrix_add {X F : Type*} [Fintype X] [CommSemiring F]
    (N : ℕ) (f : X → Bool) (P Q : MvPolynomial (X × Fin N) F) :
    smCoeffMatrix N f (P + Q) = smCoeffMatrix N f P + smCoeffMatrix N f Q := by
  ext r c; simp [smCoeffMatrix_apply]

/-- Functoriality of `smCoeffMatrix` under ring homomorphisms. -/
theorem smCoeffMatrix_map {X R S : Type*} [Fintype X] [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (N : ℕ) (f : X → Bool) (P : MvPolynomial (X × Fin N) R) :
    smCoeffMatrix N f (MvPolynomial.map φ P) = (smCoeffMatrix N f P).map φ := by
  ext r c; simp [smCoeffMatrix_apply, MvPolynomial.coeff_map]

private theorem rank_smCoeffMatrix_sum_le {X F ι : Type*} [Fintype X] [DecidableEq X] [Field F]
    (N : ℕ) (f : X → Bool) (s : Finset ι) (P : ι → MvPolynomial (X × Fin N) F) :
    (smCoeffMatrix N f (∑ i ∈ s, P i)).rank ≤ ∑ i ∈ s, (smCoeffMatrix N f (P i)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smCoeffMatrix_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smCoeffMatrix_add]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem rank_smCoeffMatrix_list_sum_le {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (N : ℕ) (f : X → Bool) (L : List (MvPolynomial (X × Fin N) F)) :
    (smCoeffMatrix N f L.sum).rank ≤ (L.map fun P => (smCoeffMatrix N f P).rank).sum := by
  induction L with
  | nil => simp [smCoeffMatrix_zero]
  | cons P Ps ih =>
    simp only [List.sum_cons, List.map_cons, smCoeffMatrix_add]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def smCoeffMatrixOn {X F : Type*} [Fintype X] [DecidableEq X]
    [CommSemiring F] (N : ℕ) (S : Finset X) (f : X → Bool) (P : MvPolynomial (X × Fin N) F) :
    Matrix ({x : X // x ∈ S ∧ f x = true} → Fin N)
      ({x : X // x ∈ S ∧ f x = false} → Fin N) F :=
  Matrix.of fun r c =>
    P.coeff (∑ x : {x : X // x ∈ S ∧ f x = true}, Finsupp.single (x.1, r x) 1 +
      ∑ x : {x : X // x ∈ S ∧ f x = false}, Finsupp.single (x.1, c x) 1)

/-- **Set-multilinear Kronecker rank bound across a block split**: if `P` is supported on
`S ×ˢ Set.univ` and `Q` is supported on `(Sᶜ) ×ˢ Set.univ`, then for any balanced partition `f`
of `X`, `rank(smCoeffMatrix N f (P * Q)) ≤ N ^ (|X| / 2 - |f(S)|)`. -/
theorem rank_smCoeffMatrix_mul_le_of_isBalanced {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (N : ℕ) {f : X → Bool} (hf : IsBalanced f) (S : Finset X)
    {P Q : MvPolynomial (X × Fin N) F}
    (hP : P ∈ MvPolynomial.supported F ((S : Set X) ×ˢ (Set.univ : Set (Fin N))))
    (hQ : Q ∈ MvPolynomial.supported F (((Sᶜ : Finset X) : Set X) ×ˢ (Set.univ : Set (Fin N)))) :
    (smCoeffMatrix N f (P * Q)).rank ≤ N ^ (Fintype.card X / 2 - (partSum f S).natAbs) := by
  classical
  let eRow : ({x : X // f x = true} → Fin N) →
      ({x : X // x ∈ S ∧ f x = true} → Fin N) × ({x : X // x ∈ Sᶜ ∧ f x = true} → Fin N) :=
    fun r => (fun x => r ⟨x.1, x.2.2⟩, fun x => r ⟨x.1, x.2.2⟩)
  let eCol : ({x : X // f x = false} → Fin N) →
      ({x : X // x ∈ S ∧ f x = false} → Fin N) × ({x : X // x ∈ Sᶜ ∧ f x = false} → Fin N) :=
    fun c => (fun x => c ⟨x.1, x.2.2⟩, fun x => c ⟨x.1, x.2.2⟩)
  have hQ' : Q ∈ MvPolynomial.supported F (((S : Set X) ×ˢ (Set.univ : Set (Fin N)))ᶜ) := by
    refine MvPolynomial.supported_mono (fun p hp => ?_) hQ
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_compl, Set.mem_univ, and_true] at hp
    simp [hp]
  have hsub : smCoeffMatrix N f (P * Q) =
      (smCoeffMatrixOn N S f P ⊗ₖ smCoeffMatrixOn N Sᶜ f Q).submatrix eRow eCol := by
    ext r c
    simp only [smCoeffMatrix_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, smCoeffMatrixOn]
    set mR1 := ∑ x : {x : X // x ∈ S ∧ f x = true}, Finsupp.single (x.1, (eRow r).1 x) (1 : ℕ)
    set mR2 := ∑ x : {x : X // x ∈ Sᶜ ∧ f x = true}, Finsupp.single (x.1, (eRow r).2 x) (1 : ℕ)
    set mC1 := ∑ x : {x : X // x ∈ S ∧ f x = false}, Finsupp.single (x.1, (eCol c).1 x) (1 : ℕ)
    set mC2 := ∑ x : {x : X // x ∈ Sᶜ ∧ f x = false}, Finsupp.single (x.1, (eCol c).2 x) (1 : ℕ)
    have hsplit : (∑ x : {x : X // f x = true}, Finsupp.single (x.1, r x) (1 : ℕ)) +
        (∑ x : {x : X // f x = false}, Finsupp.single (x.1, c x) (1 : ℕ)) =
        (mR1 + mC1) + (mR2 + mC2) := by
      have hpart : ∀ (b : Bool) (g : {x : X // f x = b} → Fin N),
          (∑ x : {x : X // f x = b}, Finsupp.single (x.1, g x) (1 : ℕ)) =
            (∑ x : {x : X // x ∈ S ∧ f x = b}, Finsupp.single (x.1, g ⟨x.1, x.2.2⟩) (1 : ℕ)) +
            (∑ x : {x : X // x ∈ Sᶜ ∧ f x = b}, Finsupp.single (x.1, g ⟨x.1, x.2.2⟩) (1 : ℕ)) := by
        intro b g
        ext p
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
        have h1 : ∀ (T : Finset X),
            (∑ x : {x : X // x ∈ T ∧ f x = b}, if (x.1, g ⟨x.1, x.2.2⟩) = p then (1 : ℕ) else 0) =
            if h : p.1 ∈ T ∧ f p.1 = b then
              if g ⟨p.1, h.2⟩ = p.2 then 1 else 0 else 0 := by
          intro T
          by_cases hp : p.1 ∈ T ∧ f p.1 = b
          · simp only [hp]
            rw [Finset.sum_eq_single ⟨p.1, hp⟩]
            · by_cases hgp : g ⟨p.1, hp.2⟩ = p.2
              · simp [hgp]
              · simp [hgp, Prod.ext_iff]
            · intro x _ hne
              have hxne : x.1 ≠ p.1 := fun h => hne (Subtype.ext h)
              simp [Prod.ext_iff, hxne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hp]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hxne : x.1 ≠ p.1 := fun h => hp (h ▸ x.2)
            simp [Prod.ext_iff, hxne]
        have h0 : (∑ x : {x : X // f x = b}, if (x.1, g x) = p then (1 : ℕ) else 0) =
            if h : f p.1 = b then if g ⟨p.1, h⟩ = p.2 then 1 else 0 else 0 := by
          by_cases hp : f p.1 = b
          · simp only [hp]
            rw [Finset.sum_eq_single ⟨p.1, hp⟩]
            · by_cases hgp : g ⟨p.1, hp⟩ = p.2
              · simp [hgp]
              · simp [hgp, Prod.ext_iff]
            · intro x _ hne
              have hxne : x.1 ≠ p.1 := fun h => hne (Subtype.ext h)
              simp [Prod.ext_iff, hxne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hp]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hxne : x.1 ≠ p.1 := fun h => hp (h ▸ x.2)
            simp [Prod.ext_iff, hxne]
        rw [h0, h1 S, h1 Sᶜ]
        by_cases hS : p.1 ∈ S <;> by_cases hfb : f p.1 = b <;> simp [hS, hfb]
      rw [hpart true r, hpart false c]
      simp only [mR1, mR2, mC1, mC2, eRow, eCol]
      abel
    rw [hsplit]
    refine sm_coeff_mul_disjoint_supported hP hQ' ?_ ?_
    · intro p hp
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, mR1, mC1] at hp
      by_contra hpnot
      have hpS : p.1 ∉ S := fun h => hpnot ⟨h, trivial⟩
      have hz1 : ∑ x : {x : X // x ∈ S ∧ f x = true},
          (if (x.1, (eRow r).1 x) = p then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => by
          have hx1 : x.1 = p.1 := congrArg Prod.fst h
          exact absurd (hx1 ▸ x.2.1) hpS
      have hz2 : ∑ x : {x : X // x ∈ S ∧ f x = false},
          (if (x.1, (eCol c).1 x) = p then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => by
          have hx1 : x.1 = p.1 := congrArg Prod.fst h
          exact absurd (hx1 ▸ x.2.1) hpS
      omega
    · intro p hp hpS
      simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true] at hpS
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, mR2, mC2] at hp
      have hz1 : ∑ x : {x : X // x ∈ Sᶜ ∧ f x = true},
          (if (x.1, (eRow r).2 x) = p then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => by
          have hx1 : x.1 = p.1 := congrArg Prod.fst h
          exact absurd (hx1.symm ▸ hpS) (Finset.mem_compl.mp x.2.1)
      have hz2 : ∑ x : {x : X // x ∈ Sᶜ ∧ f x = false},
          (if (x.1, (eCol c).2 x) = p then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => by
          have hx1 : x.1 = p.1 := congrArg Prod.fst h
          exact absurd (hx1.symm ▸ hpS) (Finset.mem_compl.mp x.2.1)
      omega
  have hcard : ∀ (T : Finset X) (b : Bool),
      Fintype.card ({x : X // x ∈ T ∧ f x = b} → Fin N) = N ^ (T.filter fun x => f x = b).card := by
    intro T b
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [← Fintype.card_coe (T.filter fun x => f x = b)]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hr1 : (smCoeffMatrixOn N S f P).rank ≤
      N ^ min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card := by
    rcases le_total (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card
      with hle | hle
    · rw [min_eq_left hle, ← hcard S true]; exact Matrix.rank_le_card_height _
    · rw [min_eq_right hle, ← hcard S false]; exact Matrix.rank_le_card_width _
  have hr2 : (smCoeffMatrixOn N Sᶜ f Q).rank ≤
      N ^ min (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card := by
    rcases le_total (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card
      with hle | hle
    · rw [min_eq_left hle, ← hcard Sᶜ true]; exact Matrix.rank_le_card_height _
    · rw [min_eq_right hle, ← hcard Sᶜ false]; exact Matrix.rank_le_card_width _
  have hbound : (smCoeffMatrix N f (P * Q)).rank ≤
      N ^ (min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card +
           min (Sᶜ.filter fun x => f x = true).card (Sᶜ.filter fun x => f x = false).card) := by
    calc (smCoeffMatrix N f (P * Q)).rank
        = ((smCoeffMatrixOn N S f P ⊗ₖ smCoeffMatrixOn N Sᶜ f Q).submatrix eRow eCol).rank := by
          rw [hsub]
      _ ≤ (smCoeffMatrixOn N S f P ⊗ₖ smCoeffMatrixOn N Sᶜ f Q).rank :=
          Matrix.rank_submatrix_le _ _ _
      _ ≤ (smCoeffMatrixOn N S f P).rank * (smCoeffMatrixOn N Sᶜ f Q).rank :=
          Matrix.rank_kronecker_le _ _
      _ ≤ _ := Nat.mul_le_mul hr1 hr2
      _ = _ := (pow_add N _ _).symm
  refine hbound.trans_eq ?_
  congr 1
  set a := (S.filter fun x => f x = true).card
  set b := (S.filter fun x => f x = false).card
  set c := (Sᶜ.filter fun x => f x = true).card
  set d := (Sᶜ.filter fun x => f x = false).card
  have hab : a + b = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
    have hne : (S.filter fun x => ¬ f x = true) = (S.filter fun x => f x = false) := by
      ext x; simp
    rwa [hne] at h
  have hac : a + c = (Finset.univ.filter fun x : X => f x = true).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hbd : b + d = (Finset.univ.filter fun x : X => f x = false).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hbal1 := (isBalanced_iff_card_filter f).mp hf
  have hbal2 := (isBalanced_iff_card_false f).mp hf
  have hps := partSum_eq_two_mul_filter_sub_card f S
  omega

end SMRankBound

/-! ### 2. Section 5.5 Part 1: Set-Multilinear ABP → Balanced-Chain Set System (`log_N`) -/

section SMToBalanced

private theorem sm_evalFromTo_eq_evalFromToRestrict_true {X F : Type*} [Fintype X] [CommSemiring F]
    (A : MlABP X F) (u v : Fin A.size) :
    A.evalFromTo u v = A.evalFromToRestrict (fun _ _ => true) u v := by
  induction v using A.wf_edge.induction with
  | h v ih =>
    rw [A.evalFromTo_eq, A.evalFromToRestrict_eq]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : A.edge w v = true
    · simp only [hw, and_self, ↓reduceIte, ih w hw]
    · simp [hw]

private theorem sm_natAbs_partSum_le_half {X : Type*} [Fintype X]
    {f : X → Bool} (hf : IsBalanced f) (S : Finset X) :
    (partSum f S).natAbs ≤ Fintype.card X / 2 := by
  classical
  have h1 : (S.filter fun x => f x = true).card ≤ Fintype.card X / 2 := by
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun x => f x = true) (Finset.subset_univ S))
    have hbal := (isBalanced_iff_card_filter f).mp hf
    omega
  have h2 : (S.filter fun x => f x = false).card ≤ Fintype.card X / 2 := by
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun x => f x = false) (Finset.subset_univ S))
    have hbal := (isBalanced_iff_card_false f).mp hf
    omega
  have hsum : (S.filter fun x => f x = true).card + (S.filter fun x => f x = false).card =
      S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
    have hne : (S.filter fun x => ¬ f x = true) = (S.filter fun x => f x = false) := by
      ext x; simp
    rwa [hne] at h
  have hps := partSum_eq_two_mul_filter_sub_card f S
  omega

private theorem sm_exists_list_of_reflTransGen {V : Type*} {R : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) :
    ∃ (m : ℕ) (vs : Fin (m + 1) → V),
      vs 0 = u ∧ vs (Fin.last m) = v ∧ ∀ j : Fin m, R (vs j.castSucc) (vs j.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun j => Fin.elim0 j⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, vs, h0, hlast, hstep⟩ := ih
    refine ⟨m + 1, fun j => if h : j.val ≤ m then vs ⟨j.val, by omega⟩ else c, ?_, ?_, ?_⟩
    · simp [h0]
    · simp [Fin.last]
    · intro j
      by_cases hj : j.val < m
      · have hj1 : j.val ≤ m := by omega
        have hj2 : j.val + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
        exact hstep ⟨j.val, hj⟩
      · have hjm : j.val = m := by have := j.isLt; omega
        have hj1 : j.val ≤ m := by omega
        have hj2 : ¬ j.val + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
        have hlast' : vs ⟨j.val, by omega⟩ = b := by
          have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
          rw [this, hlast]
        rw [hlast']
        exact hbc

/-- Blocks occurring on some `src`-to-`v` path in a set-multilinear ABP. -/
private def SetMultilinearABP.blockVarsTo {X F : Type*} {N : ℕ} [Fintype X] [CommSemiring F]
    (A : SetMultilinearABP X F N) (v : Fin A.size) : Set X :=
  {x | ∃ a : Fin N, (x, a) ∈ A.toMlABP.varsTo v}

/-- Blocks occurring on some `v`-to-`snk` path in a set-multilinear ABP. -/
private def SetMultilinearABP.blockVarsFrom {X F : Type*} {N : ℕ} [Fintype X] [CommSemiring F]
    (A : SetMultilinearABP X F N) (v : Fin A.size) : Set X :=
  {x | ∃ a : Fin N, (x, a) ∈ A.toMlABP.varsFrom v}

private theorem SetMultilinearABP.disjoint_blockVarsTo_blockVarsFrom {X F : Type*} {N : ℕ}
    [Fintype X] [CommSemiring F] (A : SetMultilinearABP X F N) (v : Fin A.size) :
    Disjoint (A.blockVarsTo v) (A.blockVarsFrom v) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, p, hp, hphead, hplast, i, hi, hix⟩ ⟨b, q, hq, hqhead, hqlast, j, hj, hjx⟩
  have hpne : p ≠ [] := hp.1
  have hqne : q ≠ [] := hq.1
  let r := p ++ q.tail
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hqlen : 0 < q.length := List.length_pos_of_ne_nil hqne
  have hq0 : q[0] = v := by obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hqhead; rfl
  have hplast' : p[p.length - 1] = v := by
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hplast; simp
  have hrpath : IsDagPath A.edge r := by
    refine ⟨by simp [r, hpne], fun k hk => ?_⟩
    have hrlen : r.length = p.length + (q.length - 1) := by simp [r]
    by_cases hk1 : k + 1 < p.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]; exact hp.2 k hk1
    · by_cases hk2 : k + 1 = p.length
      · have hk_eq : k = p.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx : k + 1 - p.length = 0 := by omega
        simp only [hidx, List.getElem_tail, Nat.zero_add]
        have hpk : p[k] = p[p.length - 1] := by congr 1
        rw [hpk, hplast', ← hq0]; exact hq.2 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have h1 : k - p.length + 1 + 1 = k + 1 - p.length + 1 := by omega
        simpa [h1] using hq.2 (k - p.length + 1) (by omega)
  have hj_idx : p.length - 1 + j + 1 < r.length := by simp [r]; omega
  have hne : i ≠ p.length - 1 + j := by omega
  have hri : r[i] = p[i] := List.getElem_append_left (by omega)
  have hri1 : r[i + 1] = p[i + 1] := List.getElem_append_left hi
  have hrj : r[p.length - 1 + j] = q[j] := by
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.add_zero]
      rw [List.getElem_append_left (by omega), hplast', hq0]
    · rw [List.getElem_append_right (by omega), List.getElem_tail]; congr 1; omega
  have hrj1 : r[p.length - 1 + j + 1] = q[j + 1] := by
    rw [List.getElem_append_right (by omega), List.getElem_tail]; congr 1; omega
  have hzero := A.block_disjoint r hrpath i (p.length - 1 + j) (by simp [r]; omega)
    hj_idx hne x a b (by rwa [hri, hri1])
  rw [hrj, hrj1] at hzero
  exact hjx hzero

/-- **Section 5.5 (first part of Theorem 3, set-multilinear case)**: any set-multilinear ABP `A`
of size `s` over `X × Fin N` (`n ≥ 2`, `N ≥ 2`) computing a `(p, ε)`-almost full-rank
set-multilinear polynomial (`ε ∈ (0, 1]`) yields a `(p, 2 log_N(s n / ε) + 2)`-balanced-chain
set system `𝒳` over `X` of size at most `3 s² n`. -/
theorem theorem_smabp_to_balanced_chain {X F : Type*} {N : ℕ} [Fintype X] [DecidableEq X] [Field F]
    (hn : 2 ≤ Fintype.card X) (hN : 2 ≤ N)
    {p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A : SetMultilinearABP X F N)
    (hfull : IsSMAlmostFullRank N p ε A.toMlABP.eval) :
    ∃ (𝒳 : Finset (Finset X)) (k : ℕ),
      𝒳.card ≤ 3 * A.size ^ 2 * Fintype.card X ∧
      (k : ℝ) ≤ 2 * (Real.log ((A.size : ℝ) * (Fintype.card X : ℝ) / ε) / Real.log (N : ℝ)) + 2 ∧
      IsAvgBalancedChain p (k : ℝ) 𝒳 := by
  classical
  set n := Fintype.card X
  set s := A.size
  have hs_ge1 : 1 ≤ s := Fin.pos A.src
  let Vset (v : Fin s) : Finset X := (A.blockVarsTo v).toFinset
  have hVset_coe : ∀ v, (Vset v : Set X) = A.blockVarsTo v := fun v => Set.coe_toFinset _
  have hVset_src : Vset A.src = ∅ := by
    ext x
    rw [← Finset.mem_coe, hVset_coe]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨a, ha⟩
    exact (Set.mem_empty_iff_false _).mp (A.toMlABP.varsTo_src_eq_empty ▸ ha)
  have hVset_mono : ∀ {u v : Fin s},
      Relation.ReflTransGen (fun a b => A.edge a b = true) A.src u →
      A.edge u v = true → Vset u ⊆ Vset v := by
    intro u v hreach huv x hx
    rw [← Finset.mem_coe, hVset_coe] at hx ⊢
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, (A.toMlABP.varsTo_edge_mono huv hreach).1 ha⟩
  let pairChain (e : Fin s × Fin s) : Finset (Finset X) :=
    if Relation.ReflTransGen (fun a b => A.edge a b = true) A.src e.1 ∧ A.edge e.1 e.2 = true then
      stepChain (Vset e.1) (Vset e.2)
    else ∅
  let tailChain : Finset (Finset X) := stepChain (Vset A.snk) Finset.univ
  let 𝒳 : Finset (Finset X) :=
    ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain) ∪ tailChain
  have h𝒳_card : 𝒳.card ≤ 3 * s ^ 2 * n := by
    have hpair_le : ∀ e : Fin s × Fin s, (pairChain e).card ≤ n + 1 := by
      intro e; simp only [pairChain]; split_ifs
      · exact (card_stepChain_le _ _).trans (by
          have : (Vset e.2 \ Vset e.1).card ≤ n := (Finset.card_le_univ _).trans_eq rfl; omega)
      · simp
    have htail_le : tailChain.card ≤ n + 1 :=
      (card_stepChain_le _ _).trans (by
        have : (Finset.univ \ Vset A.snk).card ≤ n := (Finset.card_le_univ _).trans_eq rfl; omega)
    have hbi : ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain).card ≤
        s ^ 2 * (n + 1) := by
      calc _ ≤ ∑ e : Fin s × Fin s, (pairChain e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e : Fin s × Fin s, (n + 1) := Finset.sum_le_sum fun e _ => hpair_le e
        _ = s ^ 2 * (n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
    calc 𝒳.card
        ≤ ((Finset.univ : Finset (Fin s × Fin s)).biUnion pairChain).card + tailChain.card :=
          Finset.card_union_le _ _
      _ ≤ s ^ 2 * (n + 1) + (n + 1) := Nat.add_le_add hbi htail_le
      _ = (s ^ 2 + 1) * (n + 1) := by ring
      _ ≤ 3 * s ^ 2 * n := by
          have hs2 : 1 ≤ s ^ 2 := by nlinarith
          nlinarith
  let M : ℕ := Nat.ceil (2 * (s : ℝ) ^ 2 / ε)
  let k : ℕ := Nat.clog N M + 1
  have hM_ge2 : 2 ≤ M := by
    have h2div : (2 : ℝ) ≤ 2 * (s : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε0]
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
      nlinarith
    have h2 : (2 : ℝ) ≤ (M : ℝ) := le_trans h2div (Nat.le_ceil _)
    exact_mod_cast h2
  have hNpow_k : 4 * (s : ℝ) ^ 2 / ε ≤ (N : ℝ) ^ k := by
    have h1 : (M : ℝ) ≤ (N : ℝ) ^ (Nat.clog N M) := by
      exact_mod_cast Nat.le_pow_clog (by omega) M
    have h2 : 2 * (s : ℝ) ^ 2 / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hk_pow : (N : ℝ) ^ k = (N : ℝ) * (N : ℝ) ^ (Nat.clog N M) := by
      simp only [k, pow_succ']
    have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h4eq : 4 * (s : ℝ) ^ 2 / ε = 2 * (2 * (s : ℝ) ^ 2 / ε) := by ring
    rw [hk_pow]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ N) (Nat.clog N M)]
  have hk_log : (k : ℝ) ≤ 2 * (Real.log ((s : ℝ) * (n : ℝ) / ε) / Real.log (N : ℝ)) + 2 := by
    set Xr : ℝ := (s : ℝ) * (n : ℝ) / ε
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hM_le_Xr2 : (M : ℝ) ≤ Xr ^ 2 := by
      have h1 : (M : ℝ) < 2 * (s : ℝ) ^ 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * (s : ℝ) ^ 2 / ε + 1 ≤ 4 * (s : ℝ) ^ 2 / ε := by
        have : (1 : ℝ) ≤ 2 * (s : ℝ) ^ 2 / ε := by rw [le_div_iff₀ hε0]; nlinarith
        have h4eq : 4 * (s : ℝ) ^ 2 / ε = 2 * (2 * (s : ℝ) ^ 2 / ε) := by ring
        linarith
      have h3 : 4 * (s : ℝ) ^ 2 / ε ≤ Xr ^ 2 := by
        simp only [Xr]
        rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        have h4n : 4 * (s : ℝ) ^ 2 ≤ ((s : ℝ) * (n : ℝ)) ^ 2 := by
          have hn4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          rw [mul_pow]; nlinarith [sq_nonneg (s : ℝ)]
        have hεsq : ε ^ 2 ≤ ε := by nlinarith
        calc 4 * (s : ℝ) ^ 2 * ε ^ 2
            ≤ ((s : ℝ) * (n : ℝ)) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right h4n (sq_nonneg ε)
          _ ≤ ((s : ℝ) * (n : ℝ)) ^ 2 * ε := mul_le_mul_of_nonneg_left hεsq (sq_nonneg _)
      linarith
    have hclog_pos : 1 ≤ Nat.clog N M := by
      have h1 : 1 < M := by omega
      by_contra h0
      have hc0 : Nat.clog N M = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < N) M
      rw [hc0, pow_zero] at hle; omega
    have hpow_lt : (N : ℝ) ^ (Nat.clog N M - 1) < (M : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self (b := N) (show 1 < M by omega)
    have hlog_step : ((Nat.clog N M - 1 : ℕ) : ℝ) * Real.log (N : ℝ) < 2 * Real.log Xr := by
      have h1 := Real.log_lt_log (by positivity) (lt_of_lt_of_le hpow_lt hM_le_Xr2)
      rw [Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hclog_le : ((Nat.clog N M - 1 : ℕ) : ℝ) ≤ 2 * (Real.log Xr / Real.log (N : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogN_pos]
      exact le_of_lt hlog_step
    have hk_eq : (k : ℝ) = ((Nat.clog N M - 1 : ℕ) : ℝ) + 2 := by
      have : k = (Nat.clog N M - 1) + 2 := by omega
      exact_mod_cast this
    linarith
  have hlow_rank : ∀ f : X → Bool, IsBalanced f → ¬ HasBalancedChain 𝒳 f k →
      ((smCoeffMatrix N f A.toMlABP.eval).rank : ℝ) < ε * (N : ℝ) ^ (n / 2) := by
    intro f hf hnotbal
    have hterm_bound : ∀ S : Finset X, k < (partSum f S).natAbs →
        2 * ((N : ℝ) ^ (n / 2 - (partSum f S).natAbs)) ≤
          (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) := by
      intro S hSk
      have hle_half : (partSum f S).natAbs ≤ n / 2 := sm_natAbs_partSum_le_half hf S
      have hk1_le : k + 1 ≤ n / 2 := by omega
      have hpow_le : (N : ℝ) ^ (n / 2 - (partSum f S).natAbs) ≤ (N : ℝ) ^ (n / 2 - (k + 1)) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2_le_N : 2 * (N : ℝ) ^ (n / 2 - (k + 1)) ≤ (N : ℝ) ^ (n / 2) / (N : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * (N : ℝ) ^ (n / 2 - (k + 1)) * (N : ℝ) ^ k
            ≤ (N : ℝ) * (N : ℝ) ^ (n / 2 - (k + 1)) * (N : ℝ) ^ k := by gcongr
          _ = (N : ℝ) ^ (n / 2 - (k + 1)) * (N : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
          _ = (N : ℝ) ^ (n / 2) := by rw [← pow_add, Nat.sub_add_cancel hk1_le]
      have hinv : (1 : ℝ) / (N : ℝ) ^ k ≤ ε / (4 * (s : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := (div_le_iff₀ hε0).mp hNpow_k
        linarith
      calc 2 * (N : ℝ) ^ (n / 2 - (partSum f S).natAbs)
          ≤ 2 * (N : ℝ) ^ (n / 2 - (k + 1)) := by linarith
        _ ≤ (N : ℝ) ^ (n / 2) * (1 / (N : ℝ) ^ k) := by
            simpa [div_eq_mul_inv] using h2_le_N
        _ ≤ (N : ℝ) ^ (n / 2) * (ε / (4 * (s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) := by
            have hpos : (0 : ℝ) ≤ ε * (N : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2) := by positivity
            have hr1 : (N : ℝ) ^ (n / 2) * (ε / (4 * (s : ℝ) ^ 2)) =
                ε * (N : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2) := by ring
            have hr2 : (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) =
                2 * (ε * (N : ℝ) ^ (n / 2) / (4 * (s : ℝ) ^ 2)) := by ring
            linarith
    by_cases htail_bad : ∃ S ∈ tailChain, k < (partSum f S).natAbs
    · obtain ⟨S, hS_mem, hSk⟩ := htail_bad
      have hsub : Vset A.snk ⊆ S := (mem_stepChain_between (Finset.subset_univ _) hS_mem).1
      have hP : A.toMlABP.eval ∈ MvPolynomial.supported F ((S : Set X) ×ˢ Set.univ) := by
        have h1 : A.toMlABP.eval ∈ MvPolynomial.supported F (A.toMlABP.varsTo A.snk) := by
          rw [MlABP.eval_eq_evalFromTo, sm_evalFromTo_eq_evalFromToRestrict_true]
          exact A.toMlABP.evalFromToRestrict_mem_supported_varsTo (fun _ _ => true) A.snk
        refine MvPolynomial.supported_mono (fun p hp => ?_) h1
        refine ⟨Finset.mem_coe.mpr (hsub ?_), trivial⟩
        rw [← Finset.mem_coe, hVset_coe]; exact ⟨p.2, hp⟩
      have hQ : (1 : MvPolynomial (X × Fin N) F) ∈
          MvPolynomial.supported F (((Sᶜ : Finset X) : Set X) ×ˢ Set.univ) :=
        Subalgebra.one_mem _
      have hrk : (smCoeffMatrix N f A.toMlABP.eval).rank ≤ N ^ (n / 2 - (partSum f S).natAbs) := by
        have h := rank_smCoeffMatrix_mul_le_of_isBalanced N hf S hP hQ
        rwa [mul_one] at h
      have hrkR : ((smCoeffMatrix N f A.toMlABP.eval).rank : ℝ) ≤
          (N : ℝ) ^ (n / 2 - (partSum f S).natAbs) := by exact_mod_cast hrk
      have htb := hterm_bound S hSk
      have h1 : (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) < ε * (N : ℝ) ^ (n / 2) := by
        have hlt : ε / (2 * (s : ℝ) ^ 2) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
          have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
          nlinarith
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ N) (n / 2 - (partSum f S).natAbs)]
    · push Not at htail_bad
      let bad (u v : Fin s) : Bool :=
        decide (Relation.ReflTransGen (fun a b => A.edge a b = true) A.src u ∧
          A.edge u v = true ∧ ∃ S ∈ stepChain (Vset u) (Vset v), k < (partSum f S).natAbs)
      have hno_good_path :
          ¬ Relation.ReflTransGen (fun a b => A.edge a b = true ∧ (!bad a b) = true)
            A.src A.snk := by
        intro hreach
        obtain ⟨m, vs, hvs0, hvslast, hvs_step⟩ := sm_exists_list_of_reflTransGen hreach
        have hvs_reach : ∀ j : Fin (m + 1),
            Relation.ReflTransGen (fun a b => A.edge a b = true) A.src (vs j) := by
          intro j
          have aux : ∀ r : ℕ, ∀ hr : r < m + 1,
              Relation.ReflTransGen (fun a b => A.edge a b = true) A.src (vs ⟨r, hr⟩) := by
            intro r; induction r with
            | zero =>
              intro hr; have : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
              rw [this, hvs0]
            | succ r ih => intro hr; exact (ih (by omega)).tail (hvs_step ⟨r, by omega⟩).1
          exact aux j.val j.isLt
        let U : Fin (m + 2) → Finset X := fun j =>
          if hj : j.val ≤ m then Vset (vs ⟨j.val, by omega⟩) else Finset.univ
        have hU0 : U 0 = ∅ := by simp [U, hvs0, hVset_src]
        have hUlast : U (Fin.last (m + 1)) = Finset.univ := by simp [U, Fin.last]
        have hU_mono : ∀ j : Fin (m + 1), U j.castSucc ⊆ U j.succ := by
          intro j
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            exact hVset_mono (hvs_reach ⟨j.val, by omega⟩) (hvs_step ⟨j.val, hj⟩).1
          · have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            exact Finset.subset_univ _
        have hU_in_𝒳 : ∀ j : Fin (m + 1), stepChain (U j.castSucc) (U j.succ) ⊆ 𝒳 := by
          intro j
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            let e : Fin s × Fin s := (vs ⟨j.val, by omega⟩, vs ⟨j.val + 1, by omega⟩)
            have he_eq : pairChain e = stepChain (Vset e.1) (Vset e.2) := by
              have h1 : Relation.ReflTransGen (fun a b => A.edge a b = true) A.src e.1 :=
                hvs_reach ⟨j.val, by omega⟩
              have h2 : A.edge e.1 e.2 = true := (hvs_step ⟨j.val, hj⟩).1
              simp only [pairChain, h1, h2, and_self, ↓reduceIte]
            exact (he_eq ▸ Finset.subset_biUnion_of_mem pairChain (Finset.mem_univ e)).trans
              Finset.subset_union_left
          · have hjm : j.val = m := by have := j.isLt; omega
            have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
            have hsnk : vs ⟨j.val, by omega⟩ = A.snk := by
              have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
              rw [this, hvslast]
            rw [hsnk]; exact Finset.subset_union_right
        have hU_bal : ∀ j : Fin (m + 1), ∀ S ∈ stepChain (U j.castSucc) (U j.succ),
            (partSum f S).natAbs ≤ k := by
          intro j S hS
          by_cases hj : j.val < m
          · have hj1 : j.val ≤ m := by omega
            have hj2 : j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte] at hS
            have hbf : bad (vs ⟨j.val, by omega⟩) (vs ⟨j.val + 1, by omega⟩) = false := by
              simpa using (hvs_step ⟨j.val, hj⟩).2
            simp only [bad, decide_eq_false_iff_not, not_and, not_exists, not_lt] at hbf
            exact hbf (hvs_reach ⟨j.val, by omega⟩) (hvs_step ⟨j.val, hj⟩).1 S hS
          · have hjm : j.val = m := by have := j.isLt; omega
            have hj1 : j.val ≤ m := by omega
            have hj2 : ¬ j.val + 1 ≤ m := by omega
            simp only [U, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte] at hS
            have hsnk : vs ⟨j.val, by omega⟩ = A.snk := by
              have : (⟨j.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjm
              rw [this, hvslast]
            rw [hsnk] at hS; exact htail_bad S hS
        exact hnotbal (exists_maximalChain_of_finset_chain U hU0 hUlast hU_mono hU_in_𝒳 hU_bal)
      have hdecomp := A.toMlABP.evalFromTo_eq_sum_first_bad_edge bad A.src A.snk
      have hzero_good := A.toMlABP.evalFromToRestrict_eq_zero_of_no_path (fun a b => !bad a b)
        hno_good_path
      rw [hzero_good, zero_add] at hdecomp
      change ((smCoeffMatrix N f (A.toMlABP.evalFromTo A.src A.snk)).rank : ℝ) <
        ε * (N : ℝ) ^ (n / 2)
      rw [hdecomp]
      have hterm_rk : ∀ a b : Fin s,
          ((smCoeffMatrix N f (if A.edge a b = true ∧ bad a b = true then
            A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
              (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank : ℝ) ≤
            (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) := by
        intro a b
        by_cases hab : A.edge a b = true ∧ bad a b = true
        · simp only [hab, and_self, ↓reduceIte]
          obtain ⟨hreach_a, h_eab, S, hS_mem, hSk⟩ := of_decide_eq_true hab.2
          obtain ⟨haS, hSb⟩ := mem_stepChain_between (hVset_mono hreach_a h_eab) hS_mem
          have hpref_supp : A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a ∈
              MvPolynomial.supported F ((S : Set X) ×ˢ Set.univ) := by
            have h1 := A.toMlABP.evalFromToRestrict_mem_supported_varsTo (fun x y => !bad x y) a
            refine MvPolynomial.supported_mono (fun p hp => ?_) h1
            refine ⟨Finset.mem_coe.mpr (haS ?_), trivial⟩
            rw [← Finset.mem_coe, hVset_coe]; exact ⟨p.2, hp⟩
          have hsuff_supp : A.toMlABP.evalFromTo b A.snk ∈
              MvPolynomial.supported F (((Sᶜ : Finset X) : Set X) ×ˢ Set.univ) := by
            have h1 := A.toMlABP.evalFromTo_mem_supported_varsFrom b
            have hdisj := A.disjoint_blockVarsTo_blockVarsFrom b
            refine MvPolynomial.supported_mono (fun p hp => ?_) h1
            refine ⟨Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hxS => ?_), trivial⟩
            have hxb : p.1 ∈ A.blockVarsTo b := by
              rw [← hVset_coe b]; exact Finset.mem_coe.mpr (hSb hxS)
            exact Set.disjoint_left.mp hdisj hxb ⟨p.2, hp⟩
          obtain ⟨pL, qR, hpL, hqR, hsplit⟩ := (A.label a b).split_supported (S ×ˢ Finset.univ)
          have hpL' : pL ∈ MvPolynomial.supported F ((S : Set X) ×ˢ Set.univ) := by
            simpa [Finset.coe_product, Finset.coe_univ] using hpL
          have hqR' : qR ∈ MvPolynomial.supported F (((Sᶜ : Finset X) : Set X) ×ˢ Set.univ) := by
            refine MvPolynomial.supported_mono (fun p hp => ?_) hqR
            simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product,
              Finset.mem_univ, and_true] at hp
            exact ⟨Finset.mem_coe.mpr (Finset.mem_compl.mpr hp), trivial⟩
          set P₁ := (A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a * pL) *
            A.toMlABP.evalFromTo b A.snk
          set P₂ := A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
            (qR * A.toMlABP.evalFromTo b A.snk)
          have hrew : A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk = P₁ + P₂ := by
            simp only [P₁, P₂]; rw [hsplit]; ring
          rw [hrew, smCoeffMatrix_add]
          have hr1 : (smCoeffMatrix N f P₁).rank ≤ N ^ (n / 2 - (partSum f S).natAbs) :=
            rank_smCoeffMatrix_mul_le_of_isBalanced N hf S
              (Subalgebra.mul_mem _ hpref_supp hpL') hsuff_supp
          have hr2 : (smCoeffMatrix N f P₂).rank ≤ N ^ (n / 2 - (partSum f S).natAbs) :=
            rank_smCoeffMatrix_mul_le_of_isBalanced N hf S
              hpref_supp (Subalgebra.mul_mem _ hqR' hsuff_supp)
          have hle_nat : (smCoeffMatrix N f P₁ + smCoeffMatrix N f P₂).rank ≤
              2 * N ^ (n / 2 - (partSum f S).natAbs) := by
            have hadd := Matrix.rank_add_le (smCoeffMatrix N f P₁) (smCoeffMatrix N f P₂)
            omega
          have hle_R : ((smCoeffMatrix N f P₁ + smCoeffMatrix N f P₂).rank : ℝ) ≤
              2 * (N : ℝ) ^ (n / 2 - (partSum f S).natAbs) := by exact_mod_cast hle_nat
          exact hle_R.trans (hterm_bound S hSk)
        · simp only [hab, ↓reduceIte, smCoeffMatrix_zero, Matrix.rank_zero, Nat.cast_zero]
          positivity
      let sumP : MvPolynomial (X × Fin N) F :=
        ∑ a : Fin s, ∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
          A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
            (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0
      have hsum_rk : ((smCoeffMatrix N f sumP).rank : ℝ) ≤
          ∑ a : Fin s, ∑ b : Fin s, (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2) := by
        have hnat1 : (smCoeffMatrix N f sumP).rank ≤ ∑ a : Fin s,
            (smCoeffMatrix N f (∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
              A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank :=
          rank_smCoeffMatrix_sum_le N f Finset.univ _
        have hnat2 : ∀ a : Fin s,
            (smCoeffMatrix N f (∑ b : Fin s, if A.edge a b = true ∧ bad a b = true then
              A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank ≤
            ∑ b : Fin s, (smCoeffMatrix N f (if A.edge a b = true ∧ bad a b = true then
              A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank :=
          fun a => rank_smCoeffMatrix_sum_le N f Finset.univ _
        have hnat : (smCoeffMatrix N f sumP).rank ≤
            ∑ a : Fin s, ∑ b : Fin s,
              (smCoeffMatrix N f (if A.edge a b = true ∧ bad a b = true then
                A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                  (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank :=
          hnat1.trans (Finset.sum_le_sum fun a _ => hnat2 a)
        have hR : ((smCoeffMatrix N f sumP).rank : ℝ) ≤
            ∑ a : Fin s, ∑ b : Fin s,
              ((smCoeffMatrix N f (if A.edge a b = true ∧ bad a b = true then
                A.toMlABP.evalFromToRestrict (fun x y => !bad x y) A.src a *
                  (A.label a b).toMvPolynomial * A.toMlABP.evalFromTo b A.snk else 0)).rank : ℝ) :=
          by exact_mod_cast hnat
        exact hR.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_rk a b)
      have heval_sum : (∑ _a : Fin s, ∑ _b : Fin s,
            (ε / (2 * (s : ℝ) ^ 2)) * (N : ℝ) ^ (n / 2)) =
          (ε / 2) * (N : ℝ) ^ (n / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        field_simp
      rw [heval_sum] at hsum_rk
      have hpos : (0 : ℝ) < ε * (N : ℝ) ^ (n / 2) := by positivity
      linarith
  refine ⟨𝒳, k, h𝒳_card, hk_log, ?_⟩
  rw [isAvgBalancedChain_iff]
  have hprob_mono : balancedProb X (fun f =>
        ε * (N : ℝ) ^ (n / 2) ≤ ((smCoeffMatrix N f A.toMlABP.eval).rank : ℝ)) ≤
      balancedProb X (fun f => HasBalancedChainReal 𝒳 f (k : ℝ)) := by
    rw [balancedProb_eq_div, balancedProb_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    rw [hasBalancedChainReal_natCast_iff]
    by_contra hnot
    have hlt := hlow_rank f (mem_balancedPartitions.mp hf.1) hnot
    linarith [hf.2]
  exact hfull.2.trans hprob_mono

end SMToBalanced


/-! ### 4. Section 5.5 Part 3: Sums of Interval Set-Multilinear ABPs -/

section SumIntervalSMABP

/-- A `π`-interval set-multilinear ABP over `X × Fin N` (Section 5.5). -/
structure IntervalSMABP (X F : Type*) (N : ℕ) [Fintype X] [DecidableEq X] [CommSemiring F] where
  /-- Variable-block ordering bijection `π : Fin |X| ≃ X`. -/
  π : Fin (Fintype.card X) ≃ X
  /-- Underlying set-multilinear ABP. -/
  abp : SetMultilinearABP X F N
  /-- Layer assignment `0, …, |X|`. -/
  layer : Fin abp.size → Fin (Fintype.card X + 1)
  /-- Interval label `Y_v ∈ ℐ_{X, π}` attached to each vertex `v`. -/
  vset : Fin abp.size → Finset X
  /-- Source lies in layer `0`. -/
  src_layer : layer abp.src = 0
  /-- Sink lies in layer `|X|`. -/
  snk_layer : layer abp.snk = Fin.last (Fintype.card X)
  /-- Every vertex label is a `π`-interval. -/
  vset_mem : ∀ v, vset v ∈ permIntervalSetSystem π
  /-- Layer-`i` vertices have interval labels of cardinality `i`. -/
  vset_card : ∀ v, (vset v).card = (layer v).val
  /-- Every edge goes from layer `i` to layer `i + 1`. -/
  edge_layer : ∀ u v, abp.edge u v = true → (layer v).val = (layer u).val + 1
  /-- Vertex interval labels grow monotonically along edges. -/
  edge_subset : ∀ u v, abp.edge u v = true → vset u ⊆ vset v
  /-- Each edge label uses only variables from blocks in `Y_v \ Y_u`. -/
  edge_label_vars : ∀ u v x a, abp.edge u v = true →
    (abp.label u v).coeff (x, a) ≠ 0 → x ∈ vset v \ vset u

attribute [nolint defsWithUnderscore]
  IntervalSMABP.π IntervalSMABP.abp IntervalSMABP.layer IntervalSMABP.vset

/-- A finite sum of interval set-multilinear ABPs (Section 5.5). -/
structure SumIntervalSMABP (X F : Type*) (N : ℕ) [Fintype X] [DecidableEq X] [CommSemiring F] where
  /-- Summand interval set-multilinear ABPs. -/
  terms : List (IntervalSMABP X F N)

/-- Total size of a sum of interval set-multilinear ABPs. -/
@[expose, nolint defsWithUnderscore] def SumIntervalSMABP.size {X F : Type*} {N : ℕ}
    [Fintype X] [DecidableEq X] [CommSemiring F] (S : SumIntervalSMABP X F N) : ℕ :=
  (S.terms.map fun A => A.abp.size).sum

/-- Polynomial computed by a sum of interval set-multilinear ABPs. -/
@[nolint defsWithUnderscore]
noncomputable def SumIntervalSMABP.eval {X F : Type*} {N : ℕ} [Fintype X] [DecidableEq X]
    [CommSemiring F] (S : SumIntervalSMABP X F N) : MvPolynomial (X × Fin N) F :=
  (S.terms.map fun A => A.abp.toMlABP.eval).sum

private theorem IntervalSMABP.evalFromToRestrict_mem_supported_vset {X F : Type*} {N : ℕ}
    [Fintype X] [DecidableEq X] [CommSemiring F]
    (A : IntervalSMABP X F N) (keep : Fin A.abp.size → Fin A.abp.size → Bool)
    (v : Fin A.abp.size) :
    A.abp.toMlABP.evalFromToRestrict keep A.abp.src v ∈
      MvPolynomial.supported F ((A.vset v : Set X) ×ˢ (Set.univ : Set (Fin N))) := by
  induction v using A.abp.toMlABP.wf_edge.induction with
  | h v ih =>
    rw [A.abp.toMlABP.evalFromToRestrict_eq]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hw
      · refine Subalgebra.mul_mem _
          (MvPolynomial.supported_mono
            (Set.prod_mono_left (Finset.coe_subset.mpr (A.edge_subset w v hw.1))) (ih w hw.1))
          ((A.abp.label w v).toMvPolynomial_mem_supported fun p hp =>
            ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mp (A.edge_label_vars w v p.1 p.2 hw.1 hp)).1,
              trivial⟩)
      · exact Subalgebra.zero_mem _

private theorem IntervalSMABP.evalFromTo_mem_supported_vset_compl {X F : Type*} {N : ℕ}
    [Fintype X] [DecidableEq X] [CommSemiring F]
    (A : IntervalSMABP X F N) (v : Fin A.abp.size) :
    A.abp.toMlABP.evalFromTo v A.abp.snk ∈
      MvPolynomial.supported F (((A.vset v)ᶜ : Finset X) ×ˢ (Set.univ : Set (Fin N))) := by
  induction v using A.abp.toMlABP.wf_edge_rev.induction with
  | h v ih =>
    rw [A.abp.toMlABP.evalFromTo_eq_first]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun w _ => ?_)
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs with hvw
      · have hcompl_sub : (((A.vset w)ᶜ : Finset X) : Set X) ⊆ (((A.vset v)ᶜ : Finset X) : Set X) :=
          Finset.coe_subset.mpr (Finset.compl_subset_compl.mpr (A.edge_subset v w hvw))
        refine Subalgebra.mul_mem _
          ((A.abp.label v w).toMvPolynomial_mem_supported fun p hp =>
            ⟨Finset.mem_coe.mpr (Finset.mem_compl.mpr
              (Finset.mem_sdiff.mp (A.edge_label_vars v w p.1 p.2 hvw hp)).2), trivial⟩)
          (MvPolynomial.supported_mono (Set.prod_mono_left hcompl_sub) (ih w hvw))
      · exact Subalgebra.zero_mem _

private theorem IntervalSMABP.rank_smCoeffMatrix_le_of_not_hasBalancedChain {X F : Type*} {N : ℕ}
    [Fintype X] [DecidableEq X] [Field F] (hN : 1 ≤ N)
    (A : IntervalSMABP X F N) {f : X → Bool} (hf : IsBalanced f) {k : ℕ}
    (hnot : ¬ HasBalancedChain (permIntervalSetSystem A.π) f k) :
    (smCoeffMatrix N f A.abp.toMlABP.eval).rank ≤
      A.abp.size * N ^ (Fintype.card X / 2 - (k + 1)) := by
  classical
  let bad (v : Fin A.abp.size) : Bool := decide (k < (partSum f (A.vset v)).natAbs)
  have hsrc_empty : A.vset A.abp.src = ∅ := by
    rw [← Finset.card_eq_zero, A.vset_card, A.src_layer]; rfl
  have hsnk_univ : A.vset A.abp.snk = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [A.vset_card, A.snk_layer]; rfl
  have hbad_src : bad A.abp.src = false := by simp [bad, hsrc_empty]
  have hbad_snk : bad A.abp.snk = false := by
    simp only [bad, hsnk_univ, decide_eq_false_iff_not, not_lt]
    have : partSum f Finset.univ = 0 := hf
    simp [this]
  have hno_path :
      ¬ Relation.ReflTransGen (fun a b => A.abp.edge a b = true ∧ (!bad b) = true)
        A.abp.src A.abp.snk := by
    intro hreach
    obtain ⟨m, vs, hvs0, hvslast, hvs_step⟩ := sm_exists_list_of_reflTransGen hreach
    have hlayer : ∀ j : Fin (m + 1), (A.layer (vs j)).val = j.val := by
      intro j
      have aux : ∀ r : ℕ, ∀ hr : r < m + 1, (A.layer (vs ⟨r, hr⟩)).val = r := by
        intro r; induction r with
        | zero =>
          intro hr; have : (⟨0, hr⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [this, hvs0, A.src_layer]; rfl
        | succ r ih =>
          intro hr
          have hst := A.edge_layer _ _ (hvs_step ⟨r, by omega⟩).1
          have hcs : (⟨r, by omega⟩ : Fin m).castSucc = ⟨r, by omega⟩ := rfl
          have hs : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hr⟩ := rfl
          rw [hcs, hs, ih (by omega)] at hst
          exact hst
      exact aux j.val j.isLt
    have hm_eq : m = Fintype.card X := by
      have h1 := hlayer (Fin.last m); rw [hvslast, A.snk_layer] at h1; simpa using h1.symm
    let C : Fin (Fintype.card X + 1) → Finset X := fun i => A.vset (vs (i.cast (by omega)))
    refine hnot ⟨C, ⟨fun i => A.vset_mem _, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
    · rw [A.vset_card, hlayer]; rfl
    · have haux : ∀ d : ℕ, ∀ hi : i.val + d < Fintype.card X + 1,
          C i ⊆ C ⟨i.val + d, hi⟩ := by
        intro d; induction d with
        | zero => intro _; exact Subset.rfl
        | succ d ih =>
          intro hi
          exact (ih (by omega)).trans (A.edge_subset _ _ (hvs_step ⟨i.val + d, by omega⟩).1)
      have heq : j = ⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact haux (j.val - i.val) (by have := j.isLt; omega)
    · by_cases hi0 : i.val = 0
      · have : vs (i.cast (by omega)) = A.abp.src := by
          have h0 : i.cast (by omega) = (0 : Fin (m + 1)) := Fin.ext hi0
          rw [h0, hvs0]
        simp [C, this, hsrc_empty]
      · have hnb := (hvs_step ⟨i.val - 1, by have := i.isLt; omega⟩).2
        have hsucc : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m).succ =
            i.cast (by omega) := Fin.ext (by simp only [Fin.val_succ, Fin.val_cast]; omega)
        rw [hsucc] at hnb
        have hbf : bad (vs (i.cast (by omega))) = false := by simpa using hnb
        simp only [bad, decide_eq_false_iff_not, not_lt] at hbf
        exact hbf
  have hdecomp := A.abp.toMlABP.evalFromTo_eq_sum_first_bad_vertex bad hbad_src A.abp.snk
  have hzero := A.abp.toMlABP.evalFromToRestrict_eq_zero_of_no_path (fun _ y => !bad y) hno_path
  rw [hzero] at hdecomp
  simp only [hbad_snk, Bool.false_eq_true, ↓reduceIte, zero_add] at hdecomp
  change (smCoeffMatrix N f (A.abp.toMlABP.evalFromTo A.abp.src A.abp.snk)).rank ≤ _
  rw [hdecomp]
  calc (smCoeffMatrix N f _).rank
      ≤ ∑ w : Fin A.abp.size, (smCoeffMatrix N f (if bad w = true then
          (∑ x : Fin A.abp.size, if A.abp.edge x w = true then
            A.abp.toMlABP.evalFromToRestrict (fun _ y => !bad y) A.abp.src x *
              (A.abp.label x w).toMvPolynomial else 0) *
            A.abp.toMlABP.evalFromTo w A.abp.snk else 0)).rank :=
        rank_smCoeffMatrix_sum_le N f Finset.univ _
    _ ≤ ∑ _w : Fin A.abp.size, N ^ (Fintype.card X / 2 - (k + 1)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hbw : bad w = true
        · simp only [hbw, ↓reduceIte]
          have hL : (∑ x : Fin A.abp.size, if A.abp.edge x w = true then
              A.abp.toMlABP.evalFromToRestrict (fun _ y => !bad y) A.abp.src x *
                (A.abp.label x w).toMvPolynomial else 0) ∈
              MvPolynomial.supported F ((A.vset w : Set X) ×ˢ Set.univ) := by
            refine Subalgebra.sum_mem _ fun x _ => ?_
            split_ifs with hxw
            · exact Subalgebra.mul_mem _
                (MvPolynomial.supported_mono
                  (Set.prod_mono_left (Finset.coe_subset.mpr (A.edge_subset x w hxw)))
                  (A.evalFromToRestrict_mem_supported_vset _ x))
                ((A.abp.label x w).toMvPolynomial_mem_supported fun p hp =>
                  ⟨Finset.mem_coe.mpr
                    (Finset.mem_sdiff.mp (A.edge_label_vars x w p.1 p.2 hxw hp)).1, trivial⟩)
            · exact Subalgebra.zero_mem _
          have hR := A.evalFromTo_mem_supported_vset_compl w
          have hrk := rank_smCoeffMatrix_mul_le_of_isBalanced N hf (A.vset w) hL hR
          have hkw : k < (partSum f (A.vset w)).natAbs := of_decide_eq_true hbw
          exact hrk.trans (Nat.pow_le_pow_right hN (by omega))
        · simp [hbw, smCoeffMatrix_zero]
    _ = A.abp.size * N ^ (Fintype.card X / 2 - (k + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Section 5.5 (`2^{Ω(n^{1/5})}` lower bound for sums of interval set-multilinear ABPs)**:
there exist universal constants `c > 0` and `N₀ : ℕ` such that for every finite variable set `X`
of even size `n ≥ N₀`, every block size `N ≥ 2`, every field `F`, and every sum `S` of interval
set-multilinear ABPs over `X × Fin N` computing a full-rank set-multilinear polynomial,
`2 ^ (c * n ^ (1 / 5)) ≤ S.size`. -/
theorem theorem_sum_interval_smabp_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {X F : Type*} {N : ℕ} [Fintype X] [DecidableEq X] [Field F],
        Even (Fintype.card X) → N₀ ≤ Fintype.card X → 2 ≤ N →
        ∀ (S : SumIntervalSMABP X F N), IsSMFullRank N S.eval →
          (2 : ℝ) ^ (c * (Fintype.card X : ℝ) ^ ((1 : ℝ) / 5)) ≤ (S.size : ℝ) := by
  obtain ⟨c₁, N₀, hc₁, hthm23⟩ := theorem23_intervals_not_avg_balanced
  let c : ℝ := min (c₁ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (by linarith) (by norm_num)
  refine ⟨c, max N₀ 32, hc_pos, ?_⟩
  intro X F N _ _ _ heven hn hN S hfull
  classical
  set n := Fintype.card X
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_32 : 32 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  by_contra hlt
  push Not at hlt
  let k : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 5) / 2)
  have hn5_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn_32
    have hp := Real.rpow_le_rpow (by positivity) h32 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hp
    norm_num at hp; exact hp
  have hk_lt : (k : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := Nat.floor_le (by positivity)
    linarith
  have hk1_gt : (n : ℝ) ^ ((1 : ℝ) / 5) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk1_le_half : k + 1 ≤ n / 2 := by
    have hle : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) / 2 := by
      have hpow5 : (n : ℝ) ≤ ((n : ℝ) / 2) ^ (5 : ℕ) := by
        have hnR : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_32
        have hhalf : (16 : ℝ) ≤ (n : ℝ) / 2 := by linarith
        have h4 : (2 : ℝ) ≤ ((n : ℝ) / 2) ^ (4 : ℕ) :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hhalf 4)
        have h5 : ((n : ℝ) / 2) ^ (5 : ℕ) = ((n : ℝ) / 2) ^ (4 : ℕ) * ((n : ℝ) / 2) := by ring
        nlinarith
      have hp := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp; exact hp
    have hk_le : (k : ℝ) ≤ (n : ℝ) / 4 := by
      have h1 : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := Nat.floor_le (by positivity)
      linarith
    have hnat : 4 * k ≤ n := by exact_mod_cast (by linarith : 4 * (k : ℝ) ≤ (n : ℝ))
    omega
  have hperm_prob : ∀ (π : Fin n ≃ X),
      balancedProb X (fun f => HasBalancedChain (permIntervalSetSystem π) f k) ≤
        (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
    intro π
    have heq : balancedProb X (fun f => HasBalancedChain (permIntervalSetSystem π) f k) =
        balancedProb (Fin n) (fun g => HasBalancedChainReal (intervalSetSystem n 1) g (k : ℝ)) := by
      rw [balancedProb_eq_div, balancedProb_eq_div]
      have hden : (balancedPartitions X).card = (balancedPartitions (Fin n)).card := by
        refine Finset.card_bij (fun f _ => f ∘ π)
          (fun f hf => mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr
            (mem_balancedPartitions.mp hf)))
          (fun f₁ _ f₂ _ heq => by funext x; simpa using congrFun heq (π.symm x))
          (fun g hg => ⟨g ∘ π.symm, mem_balancedPartitions.mpr (by
            have h1 : (g ∘ π.symm) ∘ π = g := by funext i; simp
            exact (isBalanced_comp_equiv π).mp (h1.symm ▸ mem_balancedPartitions.mp hg)),
            by funext i; simp⟩)
      have hchain : ∀ f : X → Bool,
          HasBalancedChain (permIntervalSetSystem π) f k ↔
            HasBalancedChainReal (intervalSetSystem n 1) (f ∘ π) (k : ℝ) := by
        intro f
        rw [← hasBalancedChainReal_natCast_iff]
        constructor
        · rintro ⟨C, hC, hCbal⟩
          refine ⟨fun i => (C (i.cast (by simp [n]))).map π.symm.toEmbedding,
            ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
          · obtain ⟨I, hI, hIeq⟩ := mem_permIntervalSetSystem.mp (hC.1 (i.cast (by simp [n])))
            have : (C (i.cast (by simp [n]))).map π.symm.toEmbedding = I := by
              rw [← hIeq]; ext y; simp
            dsimp only
            rw [this]
            exact mem_intervalSetSystem_one.mpr hI
          · rw [Finset.card_map, hC.2.1]; rfl
          · exact Finset.map_subset_map.mpr (hC.2.2 _ _ hij)
          · have hps : partSum (f ∘ π) ((C (i.cast (by simp [n]))).map π.symm.toEmbedding) =
                partSum f (C (i.cast (by simp [n]))) := by
              rw [partSum_map]; simp [Function.comp_def]
            rw [hps]; exact hCbal _
        · rintro ⟨C, hC, hCbal⟩
          refine ⟨fun i => (C (i.cast (by simp [n]))).map π.toEmbedding,
            ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
          · exact mem_permIntervalSetSystem.mpr
              ⟨C (i.cast (by simp [n])), mem_intervalSetSystem_one.mp (hC.1 _), rfl⟩
          · rw [Finset.card_map, hC.2.1]; rfl
          · exact Finset.map_subset_map.mpr (hC.2.2 _ _ hij)
          · have hps : partSum f ((C (i.cast (by simp [n]))).map π.toEmbedding) =
                partSum (f ∘ π) (C (i.cast (by simp [n]))) :=
              partSum_map f π.toEmbedding _
            rw [hps]; exact hCbal _
      have hnum : ((balancedPartitions X).filter
            (fun f => HasBalancedChain (permIntervalSetSystem π) f k)).card =
          ((balancedPartitions (Fin n)).filter
            (fun g => HasBalancedChainReal (intervalSetSystem n 1) g (k : ℝ))).card := by
        refine Finset.card_bij (fun f _ => f ∘ π)
          (fun f hf => by
            rw [Finset.mem_filter] at hf ⊢
            exact ⟨mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr
              (mem_balancedPartitions.mp hf.1)), (hchain f).mp hf.2⟩)
          (fun f₁ _ f₂ _ heq => by funext x; simpa using congrFun heq (π.symm x))
          (fun g hg => by
            rw [Finset.mem_filter] at hg
            have hcomp : (g ∘ π.symm) ∘ π = g := by funext i; simp
            refine ⟨g ∘ π.symm, Finset.mem_filter.mpr ⟨mem_balancedPartitions.mpr
              ((isBalanced_comp_equiv π).mp (hcomp.symm ▸ mem_balancedPartitions.mp hg.1)),
              (hchain _).mpr (hcomp.symm ▸ hg.2)⟩, hcomp⟩)
      rw [hnum, hden]
    rw [heq]
    by_contra hgt; push Not at hgt
    exact hthm23 n _ (k : ℝ) hn_N₀ heven hgt hk_lt le_rfl
  have hlen_le_size : S.terms.length ≤ S.size := by
    unfold SumIntervalSMABP.size
    induction S.terms with
    | nil => simp
    | cons A As ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 1 ≤ A.abp.size := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ A.abp.src)
      omega
  have hden_pos : (0 : ℝ) < (balancedPartitions X).card := by
    exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
  have hbad_lt_one :
      balancedProb X (fun f => ∃ A ∈ S.terms, HasBalancedChain (permIntervalSetSystem A.π) f k) <
        1 := by
    have hunion_card : ∀ L : List (IntervalSMABP X F N),
        (((balancedPartitions X).filter fun f =>
            ∃ A ∈ L, HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ) ≤
          (L.map fun A => (((balancedPartitions X).filter fun f =>
            HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum := by
      intro L; induction L with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsub : (balancedPartitions X).filter (fun f =>
              ∃ B ∈ A :: As, HasBalancedChain (permIntervalSetSystem B.π) f k) ⊆
            ((balancedPartitions X).filter fun f =>
              HasBalancedChain (permIntervalSetSystem A.π) f k) ∪
            ((balancedPartitions X).filter fun f =>
              ∃ B ∈ As, HasBalancedChain (permIntervalSetSystem B.π) f k) := by
          intro f hf; rw [Finset.mem_filter] at hf
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hf.2 with ⟨B, hB, hch⟩
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact Or.inl ⟨hf.1, hch⟩
          · exact Or.inr ⟨hf.1, B, hB', hch⟩
        have hle : (((balancedPartitions X).filter fun f =>
              ∃ B ∈ A :: As, HasBalancedChain (permIntervalSetSystem B.π) f k).card : ℝ) ≤
            (((balancedPartitions X).filter fun f =>
              HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ) +
            (((balancedPartitions X).filter fun f =>
              ∃ B ∈ As, HasBalancedChain (permIntervalSetSystem B.π) f k).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        linarith
    have hsum_le : (S.terms.map fun A => (((balancedPartitions X).filter fun f =>
          HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum ≤
        (S.terms.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
          ((balancedPartitions X).card : ℝ)) := by
      have haux : ∀ L : List (IntervalSMABP X F N),
          (L.map fun A => (((balancedPartitions X).filter fun f =>
            HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)).sum ≤
          (L.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) := by
        intro L; induction L with
        | nil => simp
        | cons A As ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hA := hperm_prob A.π
          rw [balancedProb_eq_div, div_le_iff₀ hden_pos] at hA
          linarith
      exact haux S.terms
    rw [balancedProb_eq_div, div_lt_one hden_pos]
    have hlenR : (S.terms.length : ℝ) ≤ (S.size : ℝ) := by exact_mod_cast hlen_le_size
    have hprod_lt : (S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) < 1 := by
      calc (S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5))
          < (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) *
              (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) :=
            mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos (by norm_num) _)
        _ = (2 : ℝ) ^ ((c - c₁) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ < (2 : ℝ) ^ (0 : ℝ) := by
            refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
            have hc_lt : c < c₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
            nlinarith
        _ = 1 := Real.rpow_zero 2
    calc (((balancedPartitions X).filter fun f =>
            ∃ A ∈ S.terms, HasBalancedChain (permIntervalSetSystem A.π) f k).card : ℝ)
        ≤ (S.terms.length : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) := (hunion_card S.terms).trans hsum_le
      _ ≤ (S.size : ℝ) * ((2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5)) *
            ((balancedPartitions X).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hlenR (by positivity)
      _ = ((S.size : ℝ) * (2 : ℝ) ^ (-c₁ * (n : ℝ) ^ ((1 : ℝ) / 5))) *
            ((balancedPartitions X).card : ℝ) := by ring
      _ < 1 * ((balancedPartitions X).card : ℝ) := mul_lt_mul_of_pos_right hprod_lt hden_pos
      _ = ((balancedPartitions X).card : ℝ) := one_mul _
  have hex_f : ∃ f : X → Bool, IsBalanced f ∧
      ∀ A ∈ S.terms, ¬ HasBalancedChain (permIntervalSetSystem A.π) f k := by
    by_contra hall; push Not at hall
    have hfilt_eq : (balancedPartitions X).filter
        (fun f => ∃ A ∈ S.terms, HasBalancedChain (permIntervalSetSystem A.π) f k) =
        balancedPartitions X := by
      rw [Finset.filter_eq_self]; intro f hf; exact hall f (mem_balancedPartitions.mp hf)
    rw [balancedProb_eq_div, hfilt_eq, div_self hden_pos.ne'] at hbad_lt_one; linarith
  obtain ⟨f, hf, hno_any⟩ := hex_f
  have hrank_le : (smCoeffMatrix N f S.eval).rank ≤ S.size * N ^ (n / 2 - (k + 1)) := by
    unfold SumIntervalSMABP.eval SumIntervalSMABP.size
    have h1 := rank_smCoeffMatrix_list_sum_le N f (S.terms.map fun A => A.abp.toMlABP.eval)
    rw [List.map_map] at h1
    refine h1.trans ?_
    have haux : ∀ L : List (IntervalSMABP X F N),
        (∀ A ∈ L, ¬ HasBalancedChain (permIntervalSetSystem A.π) f k) →
        (L.map fun A => (smCoeffMatrix N f A.abp.toMlABP.eval).rank).sum ≤
          (L.map fun A => A.abp.size).sum * N ^ (n / 2 - (k + 1)) := by
      intro L hL; induction L with
      | nil => simp
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact Nat.add_le_add
          (A.rank_smCoeffMatrix_le_of_not_hasBalancedChain (by omega) hf
            (hL A (List.mem_cons_self ..)))
          (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))
    exact haux S.terms hno_any
  rw [hfull.2 f hf] at hrank_le
  have hrankR : (N : ℝ) ^ (n / 2) ≤ (S.size : ℝ) * (N : ℝ) ^ (n / 2 - (k + 1)) := by
    exact_mod_cast hrank_le
  have hstrict : (S.size : ℝ) * (N : ℝ) ^ (n / 2 - (k + 1)) < (N : ℝ) ^ (n / 2) := by
    have hk_pow_lt : (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) < (N : ℝ) ^ (k + 1) := by
      have h1 : (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
        have hc_le : c ≤ 1 / 2 := min_le_right _ _
        push_cast; nlinarith
      have h2 : (2 : ℝ) ^ (k + 1) ≤ (N : ℝ) ^ (k + 1) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) _
      exact lt_of_lt_of_le h1 h2
    calc (S.size : ℝ) * (N : ℝ) ^ (n / 2 - (k + 1))
        < (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5)) * (N : ℝ) ^ (n / 2 - (k + 1)) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ < (N : ℝ) ^ (k + 1) * (N : ℝ) ^ (n / 2 - (k + 1)) :=
          mul_lt_mul_of_pos_right hk_pow_lt (by positivity)
      _ = (N : ℝ) ^ (n / 2) := by rw [← pow_add, Nat.add_sub_of_le hk1_le_half]
  linarith

end SumIntervalSMABP


end Papers.lipics_ccc_2026_22

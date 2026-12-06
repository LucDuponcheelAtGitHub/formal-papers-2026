module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_05480.SupernomialStrata

/-!
# Tableau Model and Joint Non-Vacuity Witnesses

This module proves Corollary 1.4 (`\label{cor:tableau-model}`) and joint non-vacuity witnesses for
Kenny Lau and Ken Ono, *"Modularity of Point Counts for the Curves $X^a = Y^b$: New
Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under standard Lean axioms:

1. **Corollary 1.4 (`\label{cor:tableau-model}`)**: unconditional tableau-model formula for
   $Z_{3,b}(q)$ valid for all $\lVert q \rVert < 1$ (including $q = 0$) and over arbitrary fields,
   in both `schillingCountFinset` and `OneRowMultitableau` forms, with nonnegativity of `coinv`
   and total exponents and row-ordering independence.
2. **Joint non-vacuity witnesses**: simultaneous satisfiability across $b \in \{4, 5, 10\}$,
   `ZMod 2`, modular nonvanishing, and combinatorial tableau model data.

## Source correspondence

- Source: `main.tex` (`arXiv:2608.05480v1`)
  - `\label{cor:tableau-model}`: `cor_tableau_model_fixed_plus`,
    `cor_tableau_model_fixed_plus_tsum`, `cor_tableau_model_fixed_minus`,
    `cor_tableau_model_fixed_minus_tsum`, `cor_tableau_model_plus`, `cor_tableau_model_minus`,
    `cor_tableau_model_oneRowMultitableau_plus`, `cor_tableau_model_oneRowMultitableau_minus`,
    `cor_tableau_model`.
  - Joint non-vacuity: `witness_thm_main_nonvacuous`.
-/

public section

namespace Papers.arxiv_2608_05480

open Complex
open scoped Polynomial

/-! ### §1 Corollary 1.4 (`\label{cor:tableau-model}`): Tableau Model for $Z_{3,b}(q)$ -/

private lemma fixedBoundary_tableau_poly_and_nonneg {k ℓ : ℕ} (r : Fin k → ℕ)
    (r' : Fin ℓ → ℕ) (s : ℕ) (P : ℤ[X])
    (hL_eq : Polynomial.toLaurent P =
      ∑ M ∈ Finset.range (boundarySize r' s + 1),
        LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ)) *
          Polynomial.toLaurent (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r' s - M))
            (boundaryPartition r' s)))
    {m : ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r' s).parts) :
    (∀ M ∈ Finset.range (boundarySize r' s + 1),
      ∀ u ∈ SymmetricFunction.schillingCountFinset L M,
        0 ≤ (∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)) ∧
    P = ∑ M ∈ Finset.range (boundarySize r' s + 1),
      ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
        Polynomial.X ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)).toNat := by
  have hLau : Polynomial.toLaurent P =
      ∑ M ∈ Finset.range (boundarySize r' s + 1),
        ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
          LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ) +
            (SymmetricFunction.schillingCoinv L u : ℤ)) := by
    rw [hL_eq]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv _
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)) hL,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Polynomial.toLaurent_X_pow, ← LaurentPolynomial.T_add]
  have hnn := nonneg_exponents_of_toLaurent_eq_double_sum P
    (Finset.range (boundarySize r' s + 1)) (SymmetricFunction.schillingCountFinset L)
    (fun M u ↦ (∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
      ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ) +
      (SymmetricFunction.schillingCoinv L u : ℤ)) hLau
  refine ⟨hnn, Polynomial.toLaurent_injective ?_⟩
  rw [hLau, map_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg (hnn M hM u hu)]

private lemma schillingCountFinset_empty_of_gt {m : ℕ} (L : Fin m → ℕ) {M d : ℕ}
    (p : d.Partition)
    (hparts : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = p.parts) (hgt : d < M) :
    SymmetricFunction.schillingCountFinset L M = ∅ := by
  have hsum_ne : ∀ (t : Multiset ℕ), (t.filter (· ≠ 0)).sum = t.sum := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => by_cases ha : a = 0 <;> simp [ha, ih]
  have hsumL : ∑ i : Fin m, L i = d := by
    change (Multiset.map L Finset.univ.val).sum = d
    rw [← hsum_ne, hparts, p.parts_sum]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (SymmetricFunction.mem_schillingCountFinset.mp hu).1 i
  have hsumu := (SymmetricFunction.mem_schillingCountFinset.mp hu).2
  omega

private lemma schillingRowWeight_eq_boundaryPartition {ℓ s m : ℕ} {r : Fin ℓ → ℕ}
    {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r s).parts) :
    SymmetricFunction.schillingRowWeight L =
      (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight := by
  rw [SymmetricFunction.rowWeight_eq_sum_min_rowLen, ← SymmetricFunction.schillingRowWeight_def]
  exact SymmetricFunction.schillingRowWeight_eq_of_filter_ne_zero_eq
    (hL.trans (SymmetricFunction.rowLen_filter_eq_parts _).symm)

private lemma sum_schillingCountFinset_eq_oneRowMultitableau {m : ℕ} (L : Fin m → ℕ) (M : ℕ)
    (f : ℕ → ℂ) :
    (∑ u ∈ SymmetricFunction.schillingCountFinset L M, f (SymmetricFunction.schillingCoinv L u)) =
      ∑ T ∈ Finset.univ.filter (fun T : SymmetricFunction.OneRowMultitableau L ↦
          ∑ p, (SymmetricFunction.oneRowMultitableauEquiv L T).1 p = M),
        f (SymmetricFunction.schillingRowWeight L - SymmetricFunction.schillingCellInv T) := by
  refine (Finset.sum_bij (fun u hu ↦ (SymmetricFunction.oneRowMultitableauEquiv L).symm
        ⟨u, (SymmetricFunction.mem_schillingCountFinset.mp hu).1⟩)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (SymmetricFunction.mem_schillingCountFinset.mp hu).2⟩)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun T hT ↦ ⟨(SymmetricFunction.oneRowMultitableauEquiv L T).1,
        SymmetricFunction.mem_schillingCountFinset.mpr
          ⟨(SymmetricFunction.oneRowMultitableauEquiv L T).2, (Finset.mem_filter.mp hT).2⟩,
        by simp⟩)
      fun u _ ↦ ?_)
  · have h' := congrArg (fun T ↦ (SymmetricFunction.oneRowMultitableauEquiv L T).1) h
    simpa using h'
  · rw [SymmetricFunction.schillingCoinv_def, SymmetricFunction.schillingCellInv_eq_schillingInv]
    simp

/-- **Corollary 1.4 (fixed-boundary plus tableau model, `\label{cor:tableau-model}`)** over any
field `K` (including `q = 0`), with guaranteed nonnegativity of every exponent and `coinv`. -/
theorem cor_tableau_model_fixed_plus {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) {m : ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition r (r ⟨k - 1, by omega⟩)).parts) :
    let s := r ⟨k - 1, by omega⟩
    let μ := boundaryPartition r s
    (∀ M ∈ Finset.range (boundarySize r s + 1),
      ∀ u ∈ SymmetricFunction.schillingCountFinset L M,
        0 ≤ (∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)) ∧
    fixedBoundarySeriesPlus q k r =
      ∑ M ∈ Finset.range (boundarySize r s + 1),
        ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
          q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
            (SymmetricFunction.schillingCoinv L u : ℤ)) := by
  intro s μ
  rcases fixedBoundary_tableau_poly_and_nonneg r r s
      (fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r)
      (fixedBoundarySeriesPlus_eq_sum_supernomial_laurent hk hr) hL with ⟨hnn, hpoly⟩
  refine ⟨hnn, ?_⟩
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) hpoly
  rw [eval_fixedBoundarySeriesPlus, ← Polynomial.coe_eval₂RingHom, map_sum] at heval
  refine heval.trans (Finset.sum_congr rfl fun M hM ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (hnn M hM u hu)]

/-- Infinite-sum variant of `cor_tableau_model_fixed_plus` over any topological field `K`. -/
theorem cor_tableau_model_fixed_plus_tsum {K : Type*} [Field K] [TopologicalSpace K] (q : K)
    {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) {m : ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition r (r ⟨k - 1, by omega⟩)).parts) :
    let s := r ⟨k - 1, by omega⟩
    let μ := boundaryPartition r s
    fixedBoundarySeriesPlus q k r =
      ∑' M : ℕ, ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)) := by
  intro s μ
  refine (cor_tableau_model_fixed_plus q hk hr hL).2.trans (tsum_eq_sum fun M hM ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hM
  rw [schillingCountFinset_empty_of_gt L μ hL hM, Finset.sum_empty]

/-- **Corollary 1.4 (fixed-boundary minus tableau model, `\label{cor:tableau-model}`)** over any
field `K` (including `q = 0`), with guaranteed nonnegativity of every exponent and `coinv`. -/
theorem cor_tableau_model_fixed_minus {K : Type*} [Field K] (q : K) {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) {m : ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)).parts) :
    let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
    let s := r ⟨k - 1, by omega⟩
    let μ := boundaryPartition r' s
    (∀ M ∈ Finset.range (boundarySize r' s + 1),
      ∀ u ∈ SymmetricFunction.schillingCountFinset L M,
        0 ≤ (∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)) ∧
    fixedBoundarySeriesMinus q k r =
      ∑ M ∈ Finset.range (boundarySize r' s + 1),
        ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
          q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
            (SymmetricFunction.schillingCoinv L u : ℤ)) := by
  intro r' s μ
  rcases fixedBoundary_tableau_poly_and_nonneg r r' s
      (fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r)
      (fixedBoundarySeriesMinus_eq_sum_supernomial_laurent hk hr) hL with ⟨hnn, hpoly⟩
  refine ⟨hnn, ?_⟩
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) hpoly
  rw [eval_fixedBoundarySeriesMinus, ← Polynomial.coe_eval₂RingHom, map_sum] at heval
  refine heval.trans (Finset.sum_congr rfl fun M hM ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (hnn M hM u hu)]

/-- Infinite-sum variant of `cor_tableau_model_fixed_minus` over any topological field `K`. -/
theorem cor_tableau_model_fixed_minus_tsum {K : Type*} [Field K] [TopologicalSpace K] (q : K)
    {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) {m : ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) =
      (boundaryPartition (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)).parts) :
    let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
    let s := r ⟨k - 1, by omega⟩
    let μ := boundaryPartition r' s
    fixedBoundarySeriesMinus q k r =
      ∑' M : ℕ, ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition μ).rowWeight : ℤ) +
          (SymmetricFunction.schillingCoinv L u : ℤ)) := by
  intro r' s μ
  refine (cor_tableau_model_fixed_minus q hk hr hL).2.trans (tsum_eq_sum fun M hM ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hM
  rw [schillingCountFinset_empty_of_gt L μ hL hM, Finset.sum_empty]

/-- **Corollary 1.4 (tableau model in the plus family, `\label{cor:tableau-model}`)** for any
choice of row-length ordering `L r` at each antitone boundary chain `r`, valid for all
$\lVert q \rVert < 1$ (including `q = 0`). -/
theorem cor_tableau_model_plus {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1)
    (m : (Fin k → ℕ) → ℕ) (L : ∀ r : Fin k → ℕ, Fin (m r) → ℕ)
    (hL : ∀ r : {r : Fin k → ℕ // Antitone r},
      (Multiset.map (L r.1) Finset.univ.val).filter (· ≠ 0) =
        (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩)).parts) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1),
            QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          ∑' M : ℕ, ∑ u ∈ SymmetricFunction.schillingCountFinset (L r.1) M,
            q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
              ((YoungDiagram.ofPartition
                (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩))).rowWeight : ℤ) +
              (SymmetricFunction.schillingCoinv (L r.1) u : ℤ)) := by
  rw [semigroupThetaSeries_three_mul_add_one_eq_reassemble_antitone hk hq]
  exact tsum_congr fun r ↦ by rw [cor_tableau_model_fixed_plus_tsum q hk r.2 (hL r)]

/-- **Corollary 1.4 (tableau model in the minus family, `\label{cor:tableau-model}`)** for any
choice of row-length ordering `L r` at each antitone boundary chain `r`, valid for all
$\lVert q \rVert < 1$ (including `q = 0`). -/
theorem cor_tableau_model_minus {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1)
    (m : (Fin k → ℕ) → ℕ) (L : ∀ r : Fin k → ℕ, Fin (m r) → ℕ)
    (hL : ∀ r : {r : Fin k → ℕ // Antitone r},
      (Multiset.map (L r.1) Finset.univ.val).filter (· ≠ 0) =
        (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
          (r.1 ⟨k - 1, by omega⟩)).parts) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1),
            QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          ∑' M : ℕ, ∑ u ∈ SymmetricFunction.schillingCountFinset (L r.1) M,
            q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
              ((YoungDiagram.ofPartition
                (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
                  (r.1 ⟨k - 1, by omega⟩))).rowWeight : ℤ) +
              (SymmetricFunction.schillingCoinv (L r.1) u : ℤ)) := by
  rw [semigroupThetaSeries_three_mul_sub_one_eq_reassemble_antitone hk hq]
  exact tsum_congr fun r ↦ by rw [cor_tableau_model_fixed_minus_tsum q hk r.2 (hL r)]

/-- **Corollary 1.4 (`OneRowMultitableau` form, plus family, `\label{cor:tableau-model}`)**. -/
theorem cor_tableau_model_oneRowMultitableau_plus {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1)
    (m : (Fin k → ℕ) → ℕ) (L : ∀ r : Fin k → ℕ, Fin (m r) → ℕ)
    (hL : ∀ r : {r : Fin k → ℕ // Antitone r},
      (Multiset.map (L r.1) Finset.univ.val).filter (· ≠ 0) =
        (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩)).parts) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k + 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1),
            QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          ∑' M : ℕ, ∑ T ∈ Finset.univ.filter
              (fun T : SymmetricFunction.OneRowMultitableau (L r.1) ↦
                ∑ p, (SymmetricFunction.oneRowMultitableauEquiv (L r.1) T).1 p = M),
            q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
              ((YoungDiagram.ofPartition
                (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩))).rowWeight : ℤ) +
              (((YoungDiagram.ofPartition
                (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩))).rowWeight -
                SymmetricFunction.schillingCellInv T : ℕ) : ℤ)) := by
  rw [cor_tableau_model_plus hk hq m L hL]
  refine tsum_congr fun r ↦ ?_
  congr 1
  refine tsum_congr fun M ↦ ?_
  have hrw : (YoungDiagram.ofPartition
      (boundaryPartition r.1 (r.1 ⟨k - 1, by omega⟩))).rowWeight =
      SymmetricFunction.schillingRowWeight (L r.1) :=
    (schillingRowWeight_eq_boundaryPartition (hL r)).symm
  simp_rw [hrw]
  exact sum_schillingCountFinset_eq_oneRowMultitableau (L r.1) M fun c ↦
    q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
      (SymmetricFunction.schillingRowWeight (L r.1) : ℤ) + (c : ℤ))

/-- **Corollary 1.4 (`OneRowMultitableau` form, minus family, `\label{cor:tableau-model}`)**. -/
theorem cor_tableau_model_oneRowMultitableau_minus {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1)
    (m : (Fin k → ℕ) → ℕ) (L : ∀ r : Fin k → ℕ, Fin (m r) → ℕ)
    (hL : ∀ r : {r : Fin k → ℕ // Antitone r},
      (Multiset.map (L r.1) Finset.univ.val).filter (· ≠ 0) =
        (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
          (r.1 ⟨k - 1, by omega⟩)).parts) :
    AddSubmonoid.semigroupThetaSeries 3 (3 * k - 1) q =
      ∑' r : {r : Fin k → ℕ // Antitone r},
        (TauCeti.qPochhammer q q (r.1 ⟨0, by omega⟩))⁻¹ *
          (∏ i : Fin (k - 1),
            QAnalogue.qBinom q (r.1 ⟨i.1, by omega⟩) (r.1 ⟨i.1 + 1, by omega⟩)) *
          ∑' M : ℕ, ∑ T ∈ Finset.univ.filter
              (fun T : SymmetricFunction.OneRowMultitableau (L r.1) ↦
                ∑ p, (SymmetricFunction.oneRowMultitableauEquiv (L r.1) T).1 p = M),
            q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
              ((YoungDiagram.ofPartition
                (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
                  (r.1 ⟨k - 1, by omega⟩))).rowWeight : ℤ) +
              (((YoungDiagram.ofPartition
                (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
                  (r.1 ⟨k - 1, by omega⟩))).rowWeight -
                SymmetricFunction.schillingCellInv T : ℕ) : ℤ)) := by
  rw [cor_tableau_model_minus hk hq m L hL]
  refine tsum_congr fun r ↦ ?_
  congr 1
  refine tsum_congr fun M ↦ ?_
  have hrw : (YoungDiagram.ofPartition
      (boundaryPartition (fun i : Fin (k - 1) ↦ r.1 ⟨i.1, by omega⟩)
        (r.1 ⟨k - 1, by omega⟩))).rowWeight =
      SymmetricFunction.schillingRowWeight (L r.1) :=
    (schillingRowWeight_eq_boundaryPartition (hL r)).symm
  simp_rw [hrw]
  exact sum_schillingCountFinset_eq_oneRowMultitableau (L r.1) M fun c ↦
    q ^ ((∑ j : Fin k, (r.1 j : ℤ) ^ 2) + (r.1 ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
      (SymmetricFunction.schillingRowWeight (L r.1) : ℤ) + (c : ℤ))

/-- **Corollary 1.4 (`\label{cor:tableau-model}`)** structural package: $n(\mu) = \sum \binom{r_i +
s}{2}$, nonnegativity of `coinv` (i.e., `schillingCellInv ≤ n(μ)`), and row-order independence of
every fixed-$M$ tableau sum across arbitrary permutations of the parts of $\mu$. -/
theorem cor_tableau_model :
    (∀ {ℓ : ℕ} {r : Fin ℓ → ℕ}, Antitone r → ∀ (s : ℕ),
      (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight =
        ∑ i : Fin ℓ, (r i + s).choose 2) ∧
    (∀ {ℓ s m : ℕ} {r : Fin ℓ → ℕ} {L : Fin m → ℕ},
      (Multiset.map L Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r s).parts →
      ∀ (T : SymmetricFunction.OneRowMultitableau L),
        SymmetricFunction.schillingCellInv T ≤
          (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight) ∧
    (∀ {ℓ s m₁ m₂ : ℕ} {r : Fin ℓ → ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ},
      (Multiset.map L₁ Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r s).parts →
      (Multiset.map L₂ Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r s).parts →
      ∀ (M : ℕ),
        (∑ u ∈ SymmetricFunction.schillingCountFinset L₁ M,
          (Polynomial.X : ℤ[X]) ^ SymmetricFunction.schillingCoinv L₁ u) =
        ∑ u ∈ SymmetricFunction.schillingCountFinset L₂ M,
          (Polynomial.X : ℤ[X]) ^ SymmetricFunction.schillingCoinv L₂ u) := by
  refine ⟨fun {ℓ r} hr s ↦ rowWeight_boundaryPartition hr s,
    fun {ℓ s m r L} hL T ↦ ?_,
    fun {ℓ s m₁ m₂ r L₁ L₂} hL₁ hL₂ M ↦ ?_⟩
  · rw [← schillingRowWeight_eq_boundaryPartition hL,
      SymmetricFunction.schillingCellInv_eq_schillingInv]
    exact SymmetricFunction.schillingInv_le_schillingRowWeight
      (SymmetricFunction.oneRowMultitableauEquiv _ T).2
  · by_cases hM : M ≤ boundarySize r s
    · rw [← SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv _ hM hL₁,
        ← SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv _ hM hL₂]
    · have hlt := Nat.lt_of_not_le hM
      rw [schillingCountFinset_empty_of_gt L₁ (boundaryPartition r s) hL₁ hlt,
        schillingCountFinset_empty_of_gt L₂ (boundaryPartition r s) hL₂ hlt]
      simp

/-! ### §2 Joint Non-Vacuity Witnesses -/

/-- Joint satisfiability / non-vacuity witness across the $b = 4$ ($3 \cdot 1 + 1$), $b = 5$
($3 \cdot 2 - 1$), and $b = 10$ ($3 \cdot 3 + 1$) instances of `thm_main_part2`,
`thm_main_part3`, `thm_main_part1_for`, and `cor_tableau_model`. -/
theorem witness_thm_main_nonvacuous :
    (∀ b ∈ ([4, 5, 10] : List ℕ),
      3 < b ∧ Nat.Coprime 3 b ∧
      AddSubmonoid.semigroupThetaSeries 3 b (1 / 2 : ℂ) =
        AddSubmonoid.semigroupChargeProduct 3 b (1 / 2 : ℂ) ∧
      AddSubmonoid.semigroupThetaSeries 3 b (1 / 2 : ℂ) ≠ 0 ∧
      modularChargeFunction3 b UpperHalfPlane.I ≠ 0) ∧
    (∃ (_ : Fact (Nat.Prime 2)),
      Fintype.card (ZMod 2) = 2 ∧
      ((Fintype.card (ZMod 2) : ℂ)⁻¹) = (1 / 2 : ℂ) ∧
      (AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor (ZMod 2) 3 4 →
        AddSubmonoid.normalizedCurvePointCount (ZMod 2) 3 4 =
          AddSubmonoid.semigroupChargeProduct 3 4 (1 / 2 : ℂ))) ∧
    ((![1, 0, 1, 0] : Fin 4 → ℕ) ∈
      SymmetricFunction.schillingCountFinset (fun _ : Fin 4 ↦ (1 : ℕ)) 2 ∧
      (∑ j : Fin 1, ((![2] : Fin 1 → ℕ) j : ℤ) ^ 2) + (2 : ℤ) * (2 : ℤ) -
        ((YoungDiagram.ofPartition (boundaryPartition (![2] : Fin 1 → ℕ) 2)).rowWeight : ℤ) +
        (SymmetricFunction.schillingCoinv (fun _ : Fin 4 ↦ (1 : ℕ)) ![1, 0, 1, 0] : ℤ) = 7 ∧
      fixedBoundarySeriesPlus (0 : ℂ) 1 (![2] : Fin 1 → ℕ) =
        ∑ M ∈ Finset.range (boundarySize (![2] : Fin 1 → ℕ) 2 + 1),
          ∑ u ∈ SymmetricFunction.schillingCountFinset
              (twoBlockLengthsPlus (![2] : Fin 1 → ℕ) 2) M,
            (0 : ℂ) ^ ((∑ j : Fin 1, ((![2] : Fin 1 → ℕ) j : ℤ) ^ 2) + (2 : ℤ) * (M : ℤ) -
              ((YoungDiagram.ofPartition
                (boundaryPartition (![2] : Fin 1 → ℕ) 2)).rowWeight : ℤ) +
              (SymmetricFunction.schillingCoinv
                (twoBlockLengthsPlus (![2] : Fin 1 → ℕ) 2) u : ℤ))) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hinv : ((Fintype.card (ZMod 2) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [hcard]; norm_num
  have hrow6 : (YoungDiagram.ofPartition (boundaryPartition (![2] : Fin 1 → ℕ) 2)).rowWeight =
      6 :=
    rem_strata_negative_exponent_witness.2.2.1
  have hcoinv : SymmetricFunction.schillingCoinv (fun _ : Fin 4 ↦ (1 : ℕ)) ![1, 0, 1, 0] = 5 := by
    rw [SymmetricFunction.schillingCoinv_def, SymmetricFunction.schillingRowWeight_def,
      SymmetricFunction.schillingInv_def]
    simp_rw [SymmetricFunction.schillingPairInv_def]
    decide
  have hfixed0 := (cor_tableau_model_fixed_plus (0 : ℂ) (by decide)
    rem_strata_negative_exponent_witness.1
    (filter_twoBlockLengthsPlus_eq_parts rem_strata_negative_exponent_witness.1 2)).2
  refine ⟨fun b hb ↦ ?_, ⟨h2, hcard, hinv, fun hHJO ↦ ?_⟩, ?_, ?_, hfixed0⟩
  · have h3b : 3 < b ∧ Nat.Coprime 3 b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> decide
    refine ⟨h3b.1, h3b.2, thm_main_part2 h3b.1 h3b.2 hnorm, ?_,
      modularChargeFunction3_ne_zero h3b.1 h3b.2 UpperHalfPlane.I⟩
    rw [thm_main_part2 h3b.1 h3b.2 hnorm]
    exact AddSubmonoid.semigroupChargeProduct_ne_zero 3 b hnorm
  · rw [← hinv]
    exact (thm_main_part1_for (by decide) (by decide) (ZMod 2) hHJO).2.2
  · rw [SymmetricFunction.mem_schillingCountFinset]
    exact ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  · rw [hrow6, hcoinv, Fin.sum_univ_one]; norm_num

end Papers.arxiv_2608_05480

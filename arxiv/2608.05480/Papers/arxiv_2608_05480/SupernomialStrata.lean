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

public import Papers.arxiv_2608_05480.PointCountIdentities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supernomial Stratum Decomposition and Nonnegativity Restoration

This module proves Remark 1.5 (`\label{rem:strata}`) of Kenny Lau and Ken Ono, *"Modularity of
Point Counts for the Curves $X^a = Y^b$: New Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`)
under standard Lean axioms:

1. Laurent-polynomial stratum expansions of $S_{3k+1}(\boldsymbol{r})$ and
   $S_{3k-1}(\boldsymbol{r})$ in terms of $A_1$ supernomials (`\label{rem:strata}`), together with
   polynomial exponent nonnegativity extraction.
2. Field specializations `rem_strata_plus` and `rem_strata_minus` (and topological `tsum` variants)
   over any field `K` (`q ≠ 0`).
3. Explicit negative-exponent witness `rem_strata_negative_exponent_witness` at $b = 4$,
   $\boldsymbol{r} = (2)$, $s = 2$, $M = 0$.

## Source correspondence

- Source: `main.tex` (`arXiv:2608.05480v1`)
  - `\label{rem:strata}`: `rem_strata_plus`, `rem_strata_plus_tsum`, `rem_strata_minus`,
    `rem_strata_minus_tsum`, `rem_strata_negative_exponent_witness`.
-/

public section

namespace Papers.arxiv_2608_05480

open scoped Polynomial

/-! ### §1 Laurent-Polynomial Stratum Expansions and Exponent Nonnegativity -/

private lemma fixedBoundaryPlus_quad_nonneg_pt {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) {p : (Fin k → ℕ) × (Fin k → ℕ)}
    (hp : p ∈ admissibleAZFinset r (r ⟨k - 1, by omega⟩)) :
    0 ≤ (∑ j : Fin k, (r j : ℤ) ^ 2) +
      expPlus (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) := by
  let vZ := buildGapVecPlus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  let v : ℤ → ℕ := fun t ↦ (vZ t).toNat
  have hv_eq : ∀ t, (v t : ℤ) = vZ t := fun t ↦
    Int.toNat_of_nonneg (by
      dsimp only [vZ]; rw [buildGapVecPlus_def]; dsimp only; split_ifs <;> positivity)
  have hbnd0 := hasFixedBoundary3_buildGapVecPlus k (fun j ↦ (r j : ℤ))
    (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  have hbnd : HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
    rwa [funext hv_eq]
  have hR : natCoordsR (3 * k + 1) k v = r := funext fun j ↦
    Nat.cast_injective (by rw [natCoordsR_apply]; exact (hasFixedBoundary3_iff.mp hbnd).2 j)
  have hA : natCoordsAPlus k v = p.1 := funext fun i ↦ Nat.cast_injective <| by
    have h := congrFun (coordsAPlus_buildGapVecPlus k (fun j ↦ (r j : ℤ))
      (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) i
    rw [coordsAPlus_apply] at h; rw [natCoordsAPlus_apply, hv_eq]; exact h
  have hZ : natCoordsZPlus k v = p.2 := funext fun i ↦ Nat.cast_injective <| by
    have h := congrFun (coordsZPlus_buildGapVecPlus k (fun j ↦ (r j : ℤ))
      (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) i
    rw [coordsZPlus_apply] at h; rw [natCoordsZPlus_apply, hv_eq]; exact h
  have hv_mem : v ∈ AddSubmonoid.semigroupIntCone 3 (3 * k + 1) :=
    (mem_semigroupIntCone_three_mul_add_one_iff hk).mpr
      ⟨by rw [hR]; exact hbnd, hR.symm ▸ hr, by rw [hR, hA, hZ]; exact mem_admissibleAZFinset.mp hp⟩
  have hQ := AddSubmonoid.semigroupQuadForm_nonneg_of_mem_semigroupIntCone (by decide) (by omega)
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega) : Nat.Coprime 3 (3 * k + 1)) hv_mem
  rw [funext hv_eq, semigroupQuadForm_three_mul_add_one hk hbnd0, coordsAPlus_buildGapVecPlus,
    coordsZPlus_buildGapVecPlus] at hQ
  exact hQ

private lemma fixedBoundaryMinus_quad_nonneg_pt {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) {p : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hp : p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩)
      (r ⟨k - 1, by omega⟩)) :
    0 ≤ (∑ j : Fin k, (r j : ℤ) ^ 2) +
      expMinus (fun i : Fin (k - 1) ↦ (r ⟨i.1, by omega⟩ : ℤ)) (r ⟨k - 1, by omega⟩ : ℤ)
        (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) := by
  let vZ := buildGapVecMinus k (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  let v : ℤ → ℕ := fun t ↦ (vZ t).toNat
  have hv_eq : ∀ t, (v t : ℤ) = vZ t := fun t ↦
    Int.toNat_of_nonneg (by
      dsimp only [vZ]; rw [buildGapVecMinus_def]; dsimp only; split_ifs <;> positivity)
  have hbnd0 := hasFixedBoundary3_buildGapVecMinus (by omega : 1 ≤ k) (fun j ↦ (r j : ℤ))
    (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))
  have hbnd : HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) (fun t ↦ (v t : ℤ)) := by
    rwa [funext hv_eq]
  have hR : natCoordsR (3 * k - 1) k v = r := funext fun j ↦
    Nat.cast_injective (by rw [natCoordsR_apply]; exact (hasFixedBoundary3_iff.mp hbnd).2 j)
  have hA : natCoordsAMinus k v = p.1 := funext fun i ↦ Nat.cast_injective <| by
    have h := congrFun (coordsAMinus_buildGapVecMinus k (fun j ↦ (r j : ℤ))
      (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) i
    rw [coordsAMinus_apply] at h; rw [natCoordsAMinus_apply, hv_eq]; exact h
  have hZ : natCoordsZMinus k v = p.2 := funext fun i ↦ Nat.cast_injective <| by
    have h := congrFun (coordsZMinus_buildGapVecMinus k (fun j ↦ (r j : ℤ))
      (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) i
    rw [coordsZMinus_apply] at h; rw [natCoordsZMinus_apply, hv_eq]; exact h
  have hv_mem : v ∈ AddSubmonoid.semigroupIntCone 3 (3 * k - 1) :=
    (mem_semigroupIntCone_three_mul_sub_one_iff hk).mpr
      ⟨by rw [hR]; exact hbnd, hR.symm ▸ hr, by rw [hR, hA, hZ]; exact mem_admissibleAZFinset.mp hp⟩
  have hQ := AddSubmonoid.semigroupQuadForm_nonneg_of_mem_semigroupIntCone (by decide) (by omega)
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega) : Nat.Coprime 3 (3 * k - 1)) hv_mem
  rw [funext hv_eq, semigroupQuadForm_three_mul_sub_one hk hbnd0, coordsAMinus_buildGapVecMinus,
    coordsZMinus_buildGapVecMinus] at hQ
  exact hQ

private lemma toLaurent_fermionicWeightB_pt {ℓ s : ℕ} (r a z : Fin ℓ → ℕ) :
    Polynomial.toLaurent (fermionicWeightB (Polynomial.X : ℤ[X]) r s a z) =
      fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s a z := by
  rw [fermionicWeightB_def, fermionicWeightB_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, QAnalogue.map_qBinom, QAnalogue.map_qBinom, Polynomial.toLaurent_X]

private lemma apply_le_s_of_admissible {ℓ s : ℕ} {r a z : Fin ℓ → ℕ}
    (hadm : AdmissibleAZ r s a z) : ∀ (m : ℕ) (hm : m < ℓ), a ⟨m, hm⟩ ≤ s
  | 0, hm => by simpa using (admissibleAZ_iff.mp hadm).1 ⟨0, hm⟩
  | m + 1, hm => by
    have hstep := (admissibleAZ_iff.mp hadm).1 ⟨m + 1, hm⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
    exact hstep.trans (apply_le_s_of_admissible hadm m (by omega))

private lemma sum_AZ_mem_range_boundarySize {ℓ s : ℕ} (r : Fin ℓ → ℕ)
    {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)} (hp : p ∈ admissibleAZFinset r s) :
    (∑ i : Fin ℓ, (p.1 i + p.2 i)) ∈ Finset.range (boundarySize r s + 1) := by
  have hadm := mem_admissibleAZFinset.mp hp
  rw [Finset.mem_range, boundarySize_def]
  exact Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦
    (Nat.add_le_add (apply_le_s_of_admissible hadm i.1 i.2)
      ((admissibleAZ_iff.mp hadm).2 i).2).trans_eq (add_comm _ _))

private lemma coeff_toLaurent_of_neg (P : ℤ[X]) {d : ℤ} (hd : d < 0) :
    (Polynomial.toLaurent P).coeff d = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (Polynomial.toLaurent p).coeff d + (Polynomial.toLaurent q).coeff d = 0
    rw [hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (by omega)

/-- Any double sum of monomials `T (e M u)` agreeing with an ordinary polynomial `P : ℤ[X]`
has only nonnegative exponents `0 ≤ e M u`. -/
theorem nonneg_exponents_of_toLaurent_eq_double_sum {α : Type*} (P : ℤ[X])
    (S : Finset ℕ) (F : ℕ → Finset α) (e : ℕ → α → ℤ)
    (hEq : Polynomial.toLaurent P =
      ∑ M ∈ S, ∑ u ∈ F M, LaurentPolynomial.T (e M u)) :
    ∀ M ∈ S, ∀ u ∈ F M, 0 ≤ e M u := by
  classical
  intro M₀ hM₀ u₀ hu₀
  by_contra hlt; push Not at hlt
  have hlhs := coeff_toLaurent_of_neg P hlt
  have hterm : ∀ M ∈ S, 0 ≤ ∑ u ∈ F M, (LaurentPolynomial.T (e M u) : LaurentPolynomial ℤ).coeff
      (e M₀ u₀) := fun M _ ↦
    Finset.sum_nonneg fun u _ ↦ by rw [LaurentPolynomial.T_apply]; split_ifs <;> norm_num
  have hM0_ge : 1 ≤ ∑ u ∈ F M₀, (LaurentPolynomial.T (e M₀ u) : LaurentPolynomial ℤ).coeff
      (e M₀ u₀) := by
    have hsplit := Finset.add_sum_erase (F M₀)
      (fun u ↦ (LaurentPolynomial.T (e M₀ u) : LaurentPolynomial ℤ).coeff (e M₀ u₀)) hu₀
    have h0 : (LaurentPolynomial.T (e M₀ u₀) : LaurentPolynomial ℤ).coeff (e M₀ u₀) = 1 := by
      rw [LaurentPolynomial.T_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hrest : 0 ≤ ∑ u ∈ (F M₀).erase u₀,
        (LaurentPolynomial.T (e M₀ u) : LaurentPolynomial ℤ).coeff (e M₀ u₀) :=
      Finset.sum_nonneg fun u _ ↦ by rw [LaurentPolynomial.T_apply]; split_ifs <;> norm_num
    linarith
  have hrhs_ge : (1 : ℤ) ≤ (Polynomial.toLaurent P).coeff (e M₀ u₀) := by
    rw [hEq]
    have hcsum : (∑ M ∈ S, ∑ u ∈ F M, (LaurentPolynomial.T (e M u) : LaurentPolynomial ℤ)).coeff
        (e M₀ u₀) =
        ∑ M ∈ S, ∑ u ∈ F M,
          (LaurentPolynomial.T (e M u) : LaurentPolynomial ℤ).coeff (e M₀ u₀) := by
      simp
    rw [hcsum]
    exact hM0_ge.trans (Finset.single_le_sum (fun M hM ↦ hterm M hM) hM₀)
  omega

/-- Laurent-polynomial supernomial stratum expansion of `fixedBoundarySeriesPlus`
(`\label{rem:strata}`). -/
theorem fixedBoundarySeriesPlus_eq_sum_supernomial_laurent {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    Polynomial.toLaurent (fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r) =
      ∑ M ∈ Finset.range (boundarySize r (r ⟨k - 1, by omega⟩) + 1),
        LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) +
            (r ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition
              (boundaryPartition r (r ⟨k - 1, by omega⟩))).rowWeight : ℤ)) *
          Polynomial.toLaurent (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r (r ⟨k - 1, by omega⟩) - M))
            (boundaryPartition r (r ⟨k - 1, by omega⟩))) := by
  let s := r ⟨k - 1, by omega⟩
  change Polynomial.toLaurent (fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r) =
    ∑ M ∈ Finset.range (boundarySize r s + 1),
      LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight : ℤ)) *
        Polynomial.toLaurent (SymmetricFunction.qSupernomial
          (SymmetricFunction.pairContent M (boundarySize r s - M)) (boundaryPartition r s))
  rw [fixedBoundarySeriesPlus_of_one_le _ hk, map_sum]
  have hfact : (∑ p ∈ admissibleAZFinset r s, Polynomial.toLaurent
        ((Polynomial.X : ℤ[X]) ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
            expPlus (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
          fermionicWeightB (Polynomial.X : ℤ[X]) r s p.1 p.2)) =
      LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
        ∑ p ∈ admissibleAZFinset r s,
          LaurentPolynomial.T (expPlus (fun j ↦ (r j : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow,
      Int.toNat_of_nonneg (fixedBoundaryPlus_quad_nonneg_pt hk hr hp),
      toLaurent_fermionicWeightB_pt, ← mul_assoc, ← LaurentPolynomial.T_add]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := admissibleAZFinset r s) (t := Finset.range (boundarySize r s + 1))
    (fun (p : (Fin k → ℕ) × (Fin k → ℕ)) hp ↦ sum_AZ_mem_range_boundarySize (s := s) r hp)
    (fun p ↦ LaurentPolynomial.T (expPlus (fun j ↦ (r j : ℤ))
        (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
      fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2)
  rw [hfact, ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rcases prop_left_supernomial_laurent hr M with ⟨_, hplus, hqS⟩
  rw [hplus, hqS, ← mul_assoc, ← LaurentPolynomial.T_add]
  congr 2; ring

/-- Laurent-polynomial supernomial stratum expansion of `fixedBoundarySeriesMinus`
(`\label{rem:strata}`). -/
theorem fixedBoundarySeriesMinus_eq_sum_supernomial_laurent {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
    let s := r ⟨k - 1, by omega⟩
    Polynomial.toLaurent (fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r) =
      ∑ M ∈ Finset.range (boundarySize r' s + 1),
        LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ)) *
          Polynomial.toLaurent (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r' s - M))
            (boundaryPartition r' s)) := by
  intro r' s
  have hr' : Antitone r' := fun _ _ h ↦ hr h
  change Polynomial.toLaurent (fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r) =
    ∑ M ∈ Finset.range (boundarySize r' s + 1),
      LaurentPolynomial.T ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ)) *
        Polynomial.toLaurent (SymmetricFunction.qSupernomial
          (SymmetricFunction.pairContent M (boundarySize r' s - M)) (boundaryPartition r' s))
  rw [fixedBoundarySeriesMinus_of_two_le _ hk, map_sum]
  have hfact : (∑ p ∈ admissibleAZFinset r' s, Polynomial.toLaurent
        ((Polynomial.X : ℤ[X]) ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
            expMinus (fun i ↦ (r' i : ℤ)) (s : ℤ)
              (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
          fermionicWeightB (Polynomial.X : ℤ[X]) r' s p.1 p.2)) =
      LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
        ∑ p ∈ admissibleAZFinset r' s,
          LaurentPolynomial.T (expMinus (fun i ↦ (r' i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r' s p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow,
      Int.toNat_of_nonneg (fixedBoundaryMinus_quad_nonneg_pt hk hr hp),
      toLaurent_fermionicWeightB_pt, ← mul_assoc, ← LaurentPolynomial.T_add]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := admissibleAZFinset r' s) (t := Finset.range (boundarySize r' s + 1))
    (fun (p : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) hp ↦
      sum_AZ_mem_range_boundarySize (s := s) r' hp)
    (fun p ↦ LaurentPolynomial.T (expMinus (fun i ↦ (r' i : ℤ)) (s : ℤ)
        (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
      fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r' s p.1 p.2)
  rw [hfact, ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rcases prop_left_supernomial_laurent hr' M with ⟨hminus, _, hqS⟩
  rw [hminus, hqS, ← mul_assoc, ← LaurentPolynomial.T_add]
  congr 2; ring

/-- Ring evaluation of `fixedBoundarySeriesPlus (X : ℤ[X]) k r` at `q : K`. -/
theorem eval_fixedBoundarySeriesPlus {K : Type*} [CommRing K] (q : K) (k : ℕ)
    (r : Fin k → ℕ) :
    Polynomial.eval₂ (Int.castRingHom K) q (fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r) =
      fixedBoundarySeriesPlus q k r := by
  change (Polynomial.eval₂RingHom (Int.castRingHom K) q)
      (fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r) =
    fixedBoundarySeriesPlus q k r
  rw [fixedBoundarySeriesPlus_def, fixedBoundarySeriesPlus_def]
  simp only [map_sum, map_mul, map_pow, fermionicWeightB_def, map_prod, QAnalogue.map_qBinom,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- Ring evaluation of `fixedBoundarySeriesMinus (X : ℤ[X]) k r` at `q : K`. -/
theorem eval_fixedBoundarySeriesMinus {K : Type*} [CommRing K] (q : K) (k : ℕ)
    (r : Fin k → ℕ) :
    Polynomial.eval₂ (Int.castRingHom K) q (fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r) =
      fixedBoundarySeriesMinus q k r := by
  change (Polynomial.eval₂RingHom (Int.castRingHom K) q)
      (fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r) =
    fixedBoundarySeriesMinus q k r
  rw [fixedBoundarySeriesMinus_def, fixedBoundarySeriesMinus_def]
  simp only [map_sum, map_mul, map_pow, fermionicWeightB_def, map_prod, QAnalogue.map_qBinom,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-! ### §2 Remark 1.5 (`\label{rem:strata}`): Field Evaluations and Negative-Exponent Witness -/

/-- **Remark 1.5 (`\label{rem:strata}`) in the plus family ($b = 3k + 1$, $k \ge 1$)**: finite
stratum decomposition of $S_{3k+1}(\boldsymbol{r})$ in terms of $A_1$ supernomials over any field
`K` with `q ≠ 0`. -/
theorem rem_strata_plus {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesPlus q k r =
      ∑ M ∈ Finset.range (boundarySize r (r ⟨k - 1, by omega⟩) + 1),
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (r ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition
              (boundaryPartition r (r ⟨k - 1, by omega⟩))).rowWeight : ℤ)) *
          Polynomial.eval₂ (Int.castRingHom K) q (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r (r ⟨k - 1, by omega⟩) - M))
            (boundaryPartition r (r ⟨k - 1, by omega⟩))) := by
  let u : Kˣ := Units.mk0 q hq
  have hu : (u : K) = q := rfl
  have hL := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom K) u)
    (fixedBoundarySeriesPlus_eq_sum_supernomial_laurent hk hr)
  rw [LaurentPolynomial.eval₂_toLaurent, eval_fixedBoundarySeriesPlus, map_sum] at hL
  refine hL.trans (Finset.sum_congr rfl fun M _ ↦ ?_)
  rw [map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent,
    Units.val_zpow_eq_zpow_val, hu]

/-- Infinite-sum variant of `rem_strata_plus` over any topological field `K` (`q ≠ 0`). -/
theorem rem_strata_plus_tsum {K : Type*} [Field K] [TopologicalSpace K] {q : K} (hq : q ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesPlus q k r =
      ∑' M : ℕ,
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (r ⟨k - 1, by omega⟩ : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition
              (boundaryPartition r (r ⟨k - 1, by omega⟩))).rowWeight : ℤ)) *
          Polynomial.eval₂ (Int.castRingHom K) q (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r (r ⟨k - 1, by omega⟩) - M))
            (boundaryPartition r (r ⟨k - 1, by omega⟩))) := by
  refine (rem_strata_plus hq hk hr).trans (tsum_eq_sum fun M hM ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hM
  rw [SymmetricFunction.qSupernomial_pairContent_eq_zero_of_add_ne _ (by omega),
    Polynomial.eval₂_zero, mul_zero]

/-- **Remark 1.5 (`\label{rem:strata}`) in the minus family ($b = 3k - 1$, $k \ge 2$)**: finite
stratum decomposition of $S_{3k-1}(\boldsymbol{r})$ in terms of $A_1$ supernomials over any field
`K` with `q ≠ 0`. -/
theorem rem_strata_minus {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
    let s := r ⟨k - 1, by omega⟩
    fixedBoundarySeriesMinus q k r =
      ∑ M ∈ Finset.range (boundarySize r' s + 1),
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ)) *
          Polynomial.eval₂ (Int.castRingHom K) q (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r' s - M))
            (boundaryPartition r' s)) := by
  intro r' s
  let u : Kˣ := Units.mk0 q hq
  have hu : (u : K) = q := rfl
  have hL := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom K) u)
    (fixedBoundarySeriesMinus_eq_sum_supernomial_laurent hk hr)
  rw [LaurentPolynomial.eval₂_toLaurent, eval_fixedBoundarySeriesMinus, map_sum] at hL
  refine hL.trans (Finset.sum_congr rfl fun M _ ↦ ?_)
  rw [map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent,
    Units.val_zpow_eq_zpow_val, hu]

/-- Infinite-sum variant of `rem_strata_minus` over any topological field `K` (`q ≠ 0`). -/
theorem rem_strata_minus_tsum {K : Type*} [Field K] [TopologicalSpace K] {q : K} (hq : q ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) :
    let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
    let s := r ⟨k - 1, by omega⟩
    fixedBoundarySeriesMinus q k r =
      ∑' M : ℕ,
        q ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) + (s : ℤ) * (M : ℤ) -
            ((YoungDiagram.ofPartition (boundaryPartition r' s)).rowWeight : ℤ)) *
          Polynomial.eval₂ (Int.castRingHom K) q (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r' s - M))
            (boundaryPartition r' s)) := by
  intro r' s
  refine (rem_strata_minus hq hk hr).trans (tsum_eq_sum fun M hM ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hM
  rw [SymmetricFunction.qSupernomial_pairContent_eq_zero_of_add_ne _ (by omega),
    Polynomial.eval₂_zero, mul_zero]

/-- **Remark 1.5 (`\label{rem:strata}`) explicit negative-exponent witness**: at $b = 4$ ($k = 1$),
$\boldsymbol{r} = (2)$, $s = 2$, $M = 0$, the stratum prefactor exponent is
$\sum r_i^2 + s M - n(\mu) = 4 + 0 - 6 = -2 < 0$, while $S_{(0,4),\mu}(q) = q^6 \ne 0$ restores
nonnegativity of the product. -/
theorem rem_strata_negative_exponent_witness :
    let r : Fin 1 → ℕ := ![2]
    let s : ℕ := 2
    let μ := boundaryPartition r s
    Antitone r ∧
      boundarySize r s = 4 ∧
      (YoungDiagram.ofPartition μ).rowWeight = 6 ∧
      ((∑ j : Fin 1, (r j : ℤ) ^ 2) + (s : ℤ) * (0 : ℤ) -
        ((YoungDiagram.ofPartition μ).rowWeight : ℤ)) = -2 ∧
      SymmetricFunction.qSupernomial (SymmetricFunction.pairContent 0 4) μ =
        (Polynomial.X : ℤ[X]) ^ 6 := by
  intro r s μ
  have hr : Antitone r := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl
  have hsize : boundarySize r s = 4 := by
    rw [boundarySize_def, Fin.sum_univ_one]; rfl
  have hrow : (YoungDiagram.ofPartition μ).rowWeight = 6 := by
    rw [rowWeight_boundaryPartition hr s, Fin.sum_univ_one]; decide
  have hexp : ((∑ j : Fin 1, (r j : ℤ) ^ 2) + (s : ℤ) * (0 : ℤ) -
      ((YoungDiagram.ofPartition μ).rowWeight : ℤ)) = -2 := by
    rw [hrow, Fin.sum_univ_one]; dsimp [r]; norm_num
  have hnum : numBetaRows r = 2 := by rw [numBetaRows_def]; dsimp [r]
  have hL : (Multiset.map (fun _ : Fin 4 ↦ (1 : ℕ)) Finset.univ.val).filter (· ≠ 0) =
      μ.parts := by
    have hsub := filter_twoBlockLengthsPlus_eq_parts hr s
    let e4 : Fin 4 ≃ Fin (s + numBetaRows r) := finCongr (by rw [hnum])
    have h4 : twoBlockLengthsPlus r s ∘ e4 = fun _ : Fin 4 ↦ 1 := by
      ext p
      rw [Function.comp_apply, twoBlockLengthsPlus_def]
      obtain ⟨i | j, hp⟩ := finSumFinEquiv.surjective (e4 p)
      · rw [← hp]; simp [Fin.append_left]
      · rw [← hp]; simp only [finSumFinEquiv_apply_right, Fin.append_right]
        have := betaBlockLen_bounds r j; omega
    have hmap : Multiset.map (fun _ : Fin 4 ↦ (1 : ℕ)) Finset.univ.val =
        Multiset.map (twoBlockLengthsPlus r s) Finset.univ.val := by
      have hu : (Finset.univ : Finset (Fin 4)).val.map e4 = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv e4)
      rw [← h4, ← Multiset.map_map, hu]
    rw [hmap]; exact hsub
  have hS : SymmetricFunction.qSupernomial (SymmetricFunction.pairContent 0 4) μ =
      (Polynomial.X : ℤ[X]) ^ 6 := by
    rw [show (4 : ℕ) = boundarySize r s - 0 by rw [hsize],
      SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv μ (by omega) hL]
    have hset : SymmetricFunction.schillingCountFinset (fun _ : Fin 4 ↦ (1 : ℕ)) 0 = {0} := by
      ext u; simp only [SymmetricFunction.mem_schillingCountFinset, Finset.mem_singleton,
        Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      exact ⟨fun h ↦ funext h.2, fun h ↦ ⟨fun _ ↦ by simp [h], fun _ ↦ by simp [h]⟩⟩
    have hcoinv0 : SymmetricFunction.schillingCoinv (fun _ : Fin 4 ↦ (1 : ℕ)) 0 = 6 := by
      rw [SymmetricFunction.schillingCoinv_def, SymmetricFunction.schillingInv_def,
        SymmetricFunction.schillingRowWeight_def]
      simp_rw [SymmetricFunction.schillingPairInv_def]
      decide
    rw [hset, Finset.sum_singleton, hcoinv0]
  exact ⟨hr, hsize, hrow, hexp, hS⟩

end Papers.arxiv_2608_05480

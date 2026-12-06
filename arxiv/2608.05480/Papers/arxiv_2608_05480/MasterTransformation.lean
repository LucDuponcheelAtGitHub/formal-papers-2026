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

public import Papers.arxiv_2608_05480.MultitableauExpansion
public import Papers.arxiv_2608_05480.SeriesReassembly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Master Fixed-Boundary $q$-Supernomial Transformation and Theorem 3.1

This module formalizes §3, §3.2, and §3.4–§3.5 of Kenny Lau and Ken Ono, *"Modularity of Point
Counts for the Curves $X^a = Y^b$: New Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under
standard Lean axioms:

1. **Theorem 3.3 (`\label{thm:master}`, `\eqref{eq:master}`)**: fixed-$M$ and total
   $q$-supernomial transformation in both the $E^-$ and $E^+$ cases over arbitrary units `q : Rˣ`,
   over `LaurentPolynomial ℤ`, and over fields (`q ≠ 0`).
2. **Remark 3.4 (`\label{rem:laurent}`)**: explicit negative-exponent witness for
   `\eqref{eq:master}` at $\ell = 1, \boldsymbol{r} = (2), s = 0, M = 1$ (nonvanishing $q^{-1}$
   coefficient), together with nonnegativity restoration on reassembly.
3. **Theorem 3.1 (`\label{thm:fixed-boundary}`, `\eqref{eq:sum-plus}`–`\eqref{eq:sum-minus}`)**:
   exact polynomial identities in `ℤ[X]`, over every commutative ring `R` (valid at `q = 0`), and
   in `ℂ` as infinite `HasFixedBoundary3` / `tsum` identities.
-/

public section

namespace Papers.arxiv_2608_05480

open scoped Polynomial

/-! ### §3.2 & §3.4 Proof of Theorem 3.3 (`\label{thm:master}`) -/

private lemma le_colLen_of_le_fermionicVacancy {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {m : Fin ℓ → ℕ}
    (hle : ∀ i : Fin ℓ,
      m i ≤ SymmetricFunction.fermionicVacancy
        (YoungDiagram.ofPartition (boundaryPartition r s)).colLen m i) :
    ∀ i : Fin ℓ, m i ≤ r i + s := by
  let c := (YoungDiagram.ofPartition (boundaryPartition r s)).colLen
  have hc0 : c ℓ = 0 := colLen_boundaryPartition_of_le hr s le_rfl
  have hanti : ∀ i, i < ℓ → c (i + 1) ≤ c i := fun i _ ↦
    (YoungDiagram.ofPartition (boundaryPartition r s)).colLen_anti i (i + 1) (Nat.le_succ i)
  suffices ∀ d : ℕ, ∀ i : Fin ℓ, ℓ - 1 - i.1 = d → m i ≤ c i from fun i ↦ by
    simpa [c, colLen_boundaryPartition hr s i] using this (ℓ - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro i hi
    have hlast : (i : ℕ) + 1 = ℓ := by have := i.2; omega
    have hvi := hle i
    change m i ≤ SymmetricFunction.fermionicVacancy c m i at hvi
    rw [SymmetricFunction.fermionicVacancy_def, SymmetricFunction.fermionicNext_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hlast, hc0] at hvi
    omega
  | succ d ih =>
    intro i hi
    have hlt : (i : ℕ) + 1 < ℓ := by have := i.2; omega
    have hnext := ih ⟨(i : ℕ) + 1, hlt⟩ (by dsimp; omega)
    dsimp only at hnext
    have hvi := hle i
    change m i ≤ SymmetricFunction.fermionicVacancy c m i at hvi
    rw [SymmetricFunction.fermionicVacancy_def, SymmetricFunction.fermionicNext_def,
      dite_eq_left_of_eq_true (eq_true hlt)] at hvi
    have hc_le := hanti i.1 i.2
    omega

private lemma prod_qBinom_master_last_eq_zero_of_not_le {R : Type*} [CommRing R] (q : R)
    {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) {r : Fin ℓ → ℕ} (hr : Antitone r) {m : Fin ℓ → ℕ}
    (hnot : ¬ ∀ i : Fin ℓ, m i ≤ r i + s) :
    QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
        ∏ i : Fin (ℓ - 1),
          QAnalogue.qBinom q (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) =
      0 := by
  by_contra hne
  apply hnot
  refine le_colLen_of_le_fermionicVacancy hr fun j ↦ ?_
  rw [SymmetricFunction.fermionicVacancy_def]
  by_cases hj : (j : ℕ) + 1 < ℓ
  · have hmem : (⟨j.1, by omega⟩ : Fin (ℓ - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hfj : QAnalogue.qBinom q
        (r ⟨j.1, by omega⟩ - r ⟨j.1 + 1, by omega⟩ + m ⟨j.1 + 1, by omega⟩)
        (m ⟨j.1, by omega⟩) ≠ 0 := by
      intro hz; apply hne
      rw [Finset.prod_eq_zero hmem hz, mul_zero]
    by_contra hlt; push Not at hlt
    apply hfj
    refine QAnalogue.qBinom_eq_zero_of_lt q ?_
    rw [colLen_boundaryPartition hr s j, colLen_boundaryPartition hr s ⟨j.1 + 1, hj⟩,
      SymmetricFunction.fermionicNext_def, dite_eq_left_of_eq_true (eq_true hj)] at hlt
    have hr_anti : r ⟨j.1 + 1, hj⟩ ≤ r ⟨j.1, by omega⟩ :=
      hr (Fin.mk_le_mk.mpr (Nat.le_succ _))
    have hsub : r ⟨j.1, by omega⟩ + s - (r ⟨j.1 + 1, hj⟩ + s) =
        r ⟨j.1, by omega⟩ - r ⟨j.1 + 1, hj⟩ := by omega
    rw [← hsub]; exact hlt
  · have hj_eq : j = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
    have hfj : QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) ≠ 0 := by
      intro hz; apply hne; rw [hz, zero_mul]
    by_contra hlt; push Not at hlt
    apply hfj
    refine QAnalogue.qBinom_eq_zero_of_lt q ?_
    have hlast : (j : ℕ) + 1 = ℓ := by have := j.2; omega
    rw [colLen_boundaryPartition hr s j, hlast, colLen_boundaryPartition_of_le hr s le_rfl,
      SymmetricFunction.fermionicNext_def, dite_eq_right_iff.mpr fun h ↦ absurd h hj,
      Nat.sub_zero, add_zero] at hlt
    simpa [hj_eq] using hlt

private lemma fermionicVacancy_term_eq_master {R : Type*} [CommRing R] (u : Rˣ) {ℓ s M : ℕ}
    (hℓ : 1 ≤ ℓ) {r : Fin ℓ → ℕ} (hr : Antitone r) {m : Fin ℓ → ℕ} (hM : ∑ i : Fin ℓ, m i = M) :
    ((u ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
        (((u⁻¹ : Rˣ) : R) ^ SymmetricFunction.fermionicRiggingWeight
            (YoungDiagram.ofPartition (boundaryPartition r s)).colLen m *
          ∏ i : Fin ℓ,
            QAnalogue.qBinom ((u⁻¹ : Rˣ) : R)
              (SymmetricFunction.fermionicVacancy
                (YoungDiagram.ofPartition (boundaryPartition r s)).colLen m i) (m i)) =
      ((u ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
        (QAnalogue.qBinom (u : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
          ∏ i : Fin (ℓ - 1),
            QAnalogue.qBinom (u : R)
              (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
              (m ⟨i.1, by omega⟩)) := by
  let c := (YoungDiagram.ofPartition (boundaryPartition r s)).colLen
  have hc0 : c ℓ = 0 := colLen_boundaryPartition_of_le hr s le_rfl
  have hc_at : ∀ (n : ℕ) (hn : n < ℓ), c n = r ⟨n, hn⟩ + s :=
    fun n hn ↦ colLen_boundaryPartition hr s ⟨n, hn⟩
  by_cases hadm : ∀ i : Fin ℓ, m i ≤ SymmetricFunction.fermionicVacancy c m i
  · have hm_le : ∀ i : Fin ℓ, m i ≤ r i + s := le_colLen_of_le_fermionicVacancy hr hadm
    have hm_c : ∀ i : Fin ℓ, m i ≤ c i := fun i ↦ by
      simpa [c, colLen_boundaryPartition hr s i] using hm_le i
    have hprod_recip :
        (∏ i : Fin ℓ, QAnalogue.qBinom ((u⁻¹ : Rˣ) : R) (SymmetricFunction.fermionicVacancy c m i)
            (m i)) =
          ((u ^ (-∑ i : Fin ℓ, ((m i * (SymmetricFunction.fermionicVacancy c m i - m i) : ℕ) :
              ℤ)) : Rˣ) : R) *
            ∏ i : Fin ℓ, QAnalogue.qBinom (u : R) (SymmetricFunction.fermionicVacancy c m i)
              (m i) := by
      simp_rw [qBinom_inv_unit u, Finset.prod_mul_distrib]
      congr 1
      have hprod_u : ∀ (S : Finset (Fin ℓ)) (f : Fin ℓ → ℤ),
          (∏ i ∈ S, ((u ^ f i : Rˣ) : R)) = ((u ^ (∑ i ∈ S, f i) : Rˣ) : R) := by
        intro S f; induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Units.val_mul, zpow_add]
      rw [hprod_u, Finset.sum_neg_distrib]
    have hrig :
        ((u⁻¹ : Rˣ) : R) ^ SymmetricFunction.fermionicRiggingWeight c m =
          ((u ^ (-(SymmetricFunction.fermionicRiggingWeight c m : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast u⁻¹ _, inv_zpow', zpow_neg]
    have hexp_rig :
        (SymmetricFunction.fermionicRiggingWeight c m : ℤ) =
          ∑ i : Fin ℓ,
            if h : (i : ℕ) + 1 < ℓ then
              ((r ⟨(i : ℕ) + 1, h⟩ : ℤ) + (s : ℤ) - (m ⟨(i : ℕ) + 1, h⟩ : ℤ)) * (m i : ℤ)
            else 0 := by
      rw [SymmetricFunction.fermionicRiggingWeight_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (i : ℕ) + 1 < ℓ
      · simp only [hi, ↓reduceIte, Nat.cast_mul]
        have hle := hm_le ⟨(i : ℕ) + 1, hi⟩
        rw [SymmetricFunction.fermionicNext_def, dite_eq_left_of_eq_true (eq_true hi),
          hc_at ((i : ℕ) + 1) hi, Nat.cast_sub hle]
        push_cast; rfl
      · simp [hi]
    have hexp_vac :
        (∑ i : Fin ℓ, ((m i * (SymmetricFunction.fermionicVacancy c m i - m i) : ℕ) : ℤ)) =
          ∑ i : Fin ℓ,
            (m i : ℤ) * ((r i : ℤ) + (s : ℤ) - (m i : ℤ) -
              if h : (i : ℕ) + 1 < ℓ then
                ((r ⟨(i : ℕ) + 1, h⟩ : ℤ) + (s : ℤ) - (m ⟨(i : ℕ) + 1, h⟩ : ℤ))
              else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_sub (hadm i), SymmetricFunction.fermionicVacancy_def]
      by_cases hi : (i : ℕ) + 1 < ℓ
      · simp only [hi, ↓reduceDIte]
        have hc_anti : c ((i : ℕ) + 1) ≤ c i :=
          (YoungDiagram.ofPartition (boundaryPartition r s)).colLen_anti i.1 (i.1 + 1)
            (Nat.le_succ _)
        rw [Nat.cast_add, Nat.cast_sub hc_anti, SymmetricFunction.fermionicNext_def,
          dite_eq_left_of_eq_true (eq_true hi), hc_at i.1 i.2, hc_at ((i : ℕ) + 1) hi]
        push_cast; ring
      · have hlast : (i : ℕ) + 1 = ℓ := by have := i.2; omega
        simp only [hi, ↓reduceDIte]
        rw [hlast, hc0, Nat.sub_zero, SymmetricFunction.fermionicNext_def,
          dite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero, hc_at i.1 i.2]
        push_cast; ring
    have hexp :
        (s : ℤ) * (M : ℤ) +
            (-(SymmetricFunction.fermionicRiggingWeight c m : ℤ) +
              -∑ i : Fin ℓ, ((m i * (SymmetricFunction.fermionicVacancy c m i - m i) : ℕ) : ℤ)) =
          ∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ)) := by
      have hM_sum : (s : ℤ) * (M : ℤ) = ∑ i : Fin ℓ, (s : ℤ) * (m i : ℤ) := by
        rw [← hM, Nat.cast_sum, Finset.mul_sum]
      rw [hM_sum, hexp_rig, hexp_vac, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (i : ℕ) + 1 < ℓ <;> simp [hi] <;> ring
    have hprod_master :
        (∏ i : Fin ℓ, QAnalogue.qBinom (u : R) (SymmetricFunction.fermionicVacancy c m i) (m i)) =
          QAnalogue.qBinom (u : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (u : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩) := by
      obtain ⟨ℓ₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · have hlast : (Fin.last ℓ₀ : Fin (ℓ₀ + 1)) = ⟨ℓ₀ + 1 - 1, by omega⟩ := rfl
        rw [SymmetricFunction.fermionicVacancy_last, hc_at ℓ₀ (by omega), hc0, Nat.sub_zero,
          hlast]
        rfl
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : (i.castSucc : ℕ) + 1 < ℓ₀ + 1 := by simp
        rw [SymmetricFunction.fermionicVacancy_def, SymmetricFunction.fermionicNext_castSucc,
          hc_at i.castSucc.1 i.castSucc.2, hc_at (i.castSucc.1 + 1) hi]
        have hr_anti : r ⟨i.1 + 1, by omega⟩ ≤ r ⟨i.1, by omega⟩ :=
          hr (Fin.mk_le_mk.mpr (Nat.le_succ _))
        have hsub : r ⟨i.1, by omega⟩ + s - (r ⟨i.1 + 1, by omega⟩ + s) =
            r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ := by omega
        change QAnalogue.qBinom (u : R)
            (r ⟨i.1, by omega⟩ + s - (r ⟨i.1 + 1, by omega⟩ + s) + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) = _
        rw [hsub]
    rw [hrig, hprod_recip, hprod_master, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
      ← Units.val_mul, ← zpow_add, ← zpow_add, add_assoc, hexp]
  · push Not at hadm
    obtain ⟨i₀, hi₀⟩ := hadm
    have hLHS : ∏ i : Fin ℓ, QAnalogue.qBinom ((u⁻¹ : Rˣ) : R)
        (SymmetricFunction.fermionicVacancy c m i) (m i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (QAnalogue.qBinom_eq_zero_of_lt _ hi₀)
    have hRHS : QAnalogue.qBinom (u : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
        ∏ i : Fin (ℓ - 1),
          QAnalogue.qBinom (u : R)
            (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) = 0 := by
      by_cases hi_last : (i₀ : ℕ) + 1 < ℓ
      · have hj : (⟨i₀.1, by omega⟩ : Fin (ℓ - 1)) ∈ Finset.univ := Finset.mem_univ _
        have hq0 : QAnalogue.qBinom (u : R)
            (r ⟨i₀.1, by omega⟩ - r ⟨i₀.1 + 1, by omega⟩ + m ⟨i₀.1 + 1, by omega⟩)
            (m ⟨i₀.1, by omega⟩) = 0 := by
          refine QAnalogue.qBinom_eq_zero_of_lt _ ?_
          rw [SymmetricFunction.fermionicVacancy_def, SymmetricFunction.fermionicNext_def,
            dite_eq_left_of_eq_true (eq_true hi_last), hc_at i₀.1 i₀.2,
            hc_at (i₀.1 + 1) hi_last] at hi₀
          have hr_anti : r ⟨i₀.1 + 1, hi_last⟩ ≤ r ⟨i₀.1, by omega⟩ :=
            hr (Fin.mk_le_mk.mpr (Nat.le_succ _))
          change r ⟨i₀.1, by omega⟩ + s - (r ⟨i₀.1 + 1, hi_last⟩ + s) +
              m ⟨i₀.1 + 1, hi_last⟩ < m ⟨i₀.1, by omega⟩ at hi₀
          omega
        rw [Finset.prod_eq_zero hj hq0, mul_zero]
      · have hlast : (i₀ : ℕ) + 1 = ℓ := by have := i₀.2; omega
        have hi₀_eq : i₀ = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; have := i₀.2; omega)
        have hq0 : QAnalogue.qBinom (u : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) =
            0 := by
          refine QAnalogue.qBinom_eq_zero_of_lt _ ?_
          rw [SymmetricFunction.fermionicVacancy_def, SymmetricFunction.fermionicNext_def,
            dite_eq_right_iff.mpr fun h ↦ absurd h hi_last, hlast, hc0, Nat.sub_zero, add_zero,
            hc_at i₀.1 i₀.2] at hi₀
          simpa [hi₀_eq] using hi₀
        rw [hq0, zero_mul]
    rw [hLHS, mul_zero, mul_zero, hRHS, mul_zero]

/-- **Theorem 3.3 (fixed-`M` refinement, `\label{thm:master}`)** over any commutative ring `R`
and unit `q : Rˣ`, for both `E^-` and `E^+`. -/
theorem thm_master_fixedM_unit {R : Type*} [CommRing R] (q : Rˣ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → ℕ} (hr : Antitone r) (s M : ℕ) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        ((q ^ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      (∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
          (fun m ↦ ∑ i : Fin ℓ, m i = M),
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩))) ∧
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        ((q ^ expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
          (fun m ↦ ∑ i : Fin ℓ, m i = M),
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  rcases prop_left_supernomial_unit q hr M with ⟨hminus, hplus, _⟩
  have hA1 := (prop_schilling_A1 ((q⁻¹ : Rˣ) : R) (boundaryPartition r s)
    (rowLen_zero_boundaryPartition_le hr s) M).2
  have hRHS : ((q ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
      SymmetricFunction.fermionicSumA1 ((q⁻¹ : Rˣ) : R)
        (YoungDiagram.ofPartition (boundaryPartition r s)).colLen ℓ M =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
          (fun m ↦ ∑ i : Fin ℓ, m i = M),
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
    rw [SymmetricFunction.fermionicSumA1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact fermionicVacancy_term_eq_master q hℓ hr (Finset.mem_filter.mp hm).2
  rw [hA1, hRHS] at hminus hplus
  exact ⟨hminus, hplus⟩

/-- **Theorem 3.3 (total sum, `\label{thm:master}`, `\eqref{eq:master}`)** over any commutative
ring `R` and unit `q : Rˣ`, for both `E^-` and `E^+`. -/
theorem thm_master_unit {R : Type*} [CommRing R] (q : Rˣ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (∑ p ∈ admissibleAZFinset r s,
        ((q ^ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      (∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩))) ∧
    (∑ p ∈ admissibleAZFinset r s,
        ((q ^ expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      ∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  let S := Finset.range (boundarySize r s + 1)
  let F_M : ℕ → R := fun M ↦
    ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
        (fun m ↦ ∑ i : Fin ℓ, m i = M),
      ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
        (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
          ∏ i : Fin (ℓ - 1),
            QAnalogue.qBinom (q : R)
              (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
              (m ⟨i.1, by omega⟩))
  let Box := Fintype.piFinset fun i : Fin ℓ ↦ Finset.range (r i + s + 1)
  have hRHS_sum : (∑ M ∈ S, F_M M) =
      ∑ m ∈ Box,
        ((q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) : Rˣ) : R) *
          (QAnalogue.qBinom (q : R) (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (q : R)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
    have hmaps : ∀ m ∈ Box, (∑ i : Fin ℓ, m i) ∈ S := fun m hm ↦ by
      rw [Finset.mem_range, boundarySize_def]
      refine Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦ ?_)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm i))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    let A := (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
      (fun m ↦ ∑ i : Fin ℓ, m i = M)
    let B := Box.filter (fun m ↦ ∑ i : Fin ℓ, m i = M)
    change ∑ m ∈ A, _ = ∑ m ∈ B, _
    refine (Finset.sum_subset (fun m hmB ↦ ?_) (fun m hmA hmB ↦ ?_)).symm
    · rcases Finset.mem_filter.mp hmB with ⟨_, hmM⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hmM⟩
      have hle : m i ≤ ∑ j : Fin ℓ, m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hmM] at hle; exact Nat.lt_succ_of_le hle
    · have hmM : ∑ i : Fin ℓ, m i = M := (Finset.mem_filter.mp hmA).2
      have hnot : ¬ ∀ i : Fin ℓ, m i ≤ r i + s := fun hle ↦
        hmB (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)), hmM⟩)
      rw [prod_qBinom_master_last_eq_zero_of_not_le (q : R) hℓ hr hnot, mul_zero]
  have hmapsAZ : ∀ p ∈ admissibleAZFinset r s, (∑ i : Fin ℓ, (p.1 i + p.2 i)) ∈ S := fun p hp ↦ by
    have hadm := mem_admissibleAZFinset.mp hp
    have ha_le : ∀ (m : ℕ) (hm : m < ℓ), p.1 ⟨m, hm⟩ ≤ s := by
      intro m; induction m with
      | zero => intro hm; simpa using (admissibleAZ_iff.mp hadm).1 ⟨0, hm⟩
      | succ m ih =>
        intro hm
        have hstep := (admissibleAZ_iff.mp hadm).1 ⟨m + 1, hm⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
        exact hstep.trans (ih (by omega))
    rw [Finset.mem_range, boundarySize_def]
    exact Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦
      (Nat.add_le_add (ha_le i.1 i.2) ((admissibleAZ_iff.mp hadm).2 i).2).trans_eq (add_comm _ _))
  refine ⟨?_, ?_⟩
  · rw [← hRHS_sum, ← Finset.sum_fiberwise_of_maps_to hmapsAZ]
    exact Finset.sum_congr rfl fun M _ ↦ (thm_master_fixedM_unit q hℓ hr s M).1
  · rw [← hRHS_sum, ← Finset.sum_fiberwise_of_maps_to hmapsAZ]
    exact Finset.sum_congr rfl fun M _ ↦ (thm_master_fixedM_unit q hℓ hr s M).2

/-- **Theorem 3.3 in $\mathbb{Z}[q, q^{-1}]$ (fixed-`M` refinement, `\label{thm:master}`)**. -/
theorem thm_master_fixedM_laurent {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : Fin ℓ → ℕ} (hr : Antitone r)
    (s M : ℕ) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        LaurentPolynomial.T (expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      (∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
          (fun m ↦ ∑ i : Fin ℓ, m i = M),
        LaurentPolynomial.T (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩))) ∧
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        LaurentPolynomial.T (expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
          (fun m ↦ ∑ i : Fin ℓ, m i = M),
        LaurentPolynomial.T (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  simpa only [val_zpow_laurentTUnit, val_laurentTUnit] using
    thm_master_fixedM_unit laurentTUnit hℓ hr s M

/-- **Theorem 3.3 in $\mathbb{Z}[q, q^{-1}]$ (`\label{thm:master}`, `\eqref{eq:master}`)**. -/
theorem thm_master_laurent {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (∑ p ∈ admissibleAZFinset r s,
        LaurentPolynomial.T (expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      (∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        LaurentPolynomial.T (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩))) ∧
    (∑ p ∈ admissibleAZFinset r s,
        LaurentPolynomial.T (expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      ∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        LaurentPolynomial.T (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  simpa only [val_zpow_laurentTUnit, val_laurentTUnit] using
    thm_master_unit laurentTUnit hℓ hr s

/-- **Theorem 3.3 over any field `K` (`q ≠ 0`)** (`\label{thm:master}`). -/
theorem thm_master_field {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → ℕ} (hr : Antitone r) (s : ℕ) :
    (∑ p ∈ admissibleAZFinset r s,
        q ^ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) *
          fermionicWeightB q r s p.1 p.2) =
      (∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩))) ∧
    (∑ p ∈ admissibleAZFinset r s,
        q ^ expPlus (fun i ↦ (r i : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) *
          fermionicWeightB q r s p.1 p.2) =
      ∑ m ∈ Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (r i + s + 1)),
        q ^ (∑ i : Fin ℓ, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom q (r ⟨ℓ - 1, by omega⟩ + s) (m ⟨ℓ - 1, by omega⟩) *
            ∏ i : Fin (ℓ - 1),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  let u : Kˣ := Units.mk0 q hq
  have hu : (u : K) = q := rfl
  simpa only [Units.val_zpow_eq_zpow_val, hu] using thm_master_unit u hℓ hr s

/-- **Remark 3.4 (`\label{rem:laurent}`, `main.tex:1182–1191`)**: at $\ell = 1$,
$\boldsymbol{r} = (2)$, $s = 0$, both sides of `\eqref{eq:master}` are genuine Laurent polynomials
with nonvanishing $q^{-1}$ term (`coeff (-1) = 1`), while $a^2 - a b + b^2 \ge 0$ and the boundary
prefactor restore nonnegativity on reassembly. -/
theorem rem_laurent :
    expMinus (fun i ↦ ((![2] : Fin 1 → ℕ) i : ℤ)) 0
        (fun i ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) (fun i ↦ ((![1] : Fin 1 → ℕ) i : ℤ)) = -1 ∧
      (∑ i : Fin 1, (((![1] : Fin 1 → ℕ) i : ℤ) ^ 2 -
        ((![2] : Fin 1 → ℕ) i : ℤ) * ((![1] : Fin 1 → ℕ) i : ℤ))) = -1 ∧
      (∑ m ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range ((![2] : Fin 1 → ℕ) i + 0 + 1)),
        LaurentPolynomial.T
            (∑ i : Fin 1, ((m i : ℤ) ^ 2 - ((![2] : Fin 1 → ℕ) i : ℤ) * (m i : ℤ))) *
          (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              ((![2] : Fin 1 → ℕ) ⟨1 - 1, by omega⟩ + 0) (m ⟨1 - 1, by omega⟩) *
            ∏ i : Fin (1 - 1),
              QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                ((![2] : Fin 1 → ℕ) ⟨i.1, by omega⟩ - (![2] : Fin 1 → ℕ) ⟨i.1 + 1, by omega⟩ +
                  m ⟨i.1 + 1, by omega⟩) (m ⟨i.1, by omega⟩))) =
        LaurentPolynomial.T (-1) + 3 ∧
      (LaurentPolynomial.T (-1) + (3 : LaurentPolynomial ℤ)).coeff (-1) = 1 ∧
      ∀ x y : ℤ, 0 ≤ x ^ 2 - x * y + y ^ 2 := by
  have hexp_lhs : expMinus (fun i ↦ ((![2] : Fin 1 → ℕ) i : ℤ)) 0
      (fun i ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) (fun i ↦ ((![1] : Fin 1 → ℕ) i : ℤ)) = -1 := by
    rw [expMinus_def, Fin.sum_univ_one]; simp [extAPrev_def]
  have hexp_rhs : (∑ i : Fin 1, (((![1] : Fin 1 → ℕ) i : ℤ) ^ 2 -
      ((![2] : Fin 1 → ℕ) i : ℤ) * ((![1] : Fin 1 → ℕ) i : ℤ))) = -1 := by
    rw [Fin.sum_univ_one]; norm_num
  have hbox : (Fintype.piFinset (fun i : Fin 1 ↦ Finset.range ((![2] : Fin 1 → ℕ) i + 0 + 1))) =
      {![0], ![1], ![2]} := by
    ext m; simp only [Fintype.mem_piFinset, Fin.forall_fin_one, Matrix.cons_val_zero, add_zero,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      have hm_eq : m = ![m 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hm_eq]; rcases (by omega : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2) with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    · rintro (rfl | rfl | rfl) <;> simp
  have hsum : (∑ m ∈ Fintype.piFinset
        (fun i : Fin 1 ↦ Finset.range ((![2] : Fin 1 → ℕ) i + 0 + 1)),
      LaurentPolynomial.T (∑ i : Fin 1, ((m i : ℤ) ^ 2 - ((![2] : Fin 1 → ℕ) i : ℤ) * (m i : ℤ))) *
        (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
            ((![2] : Fin 1 → ℕ) ⟨1 - 1, by omega⟩ + 0) (m ⟨1 - 1, by omega⟩) *
          ∏ i : Fin (1 - 1),
            QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              ((![2] : Fin 1 → ℕ) ⟨i.1, by omega⟩ - (![2] : Fin 1 → ℕ) ⟨i.1 + 1, by omega⟩ +
                m ⟨i.1 + 1, by omega⟩) (m ⟨i.1, by omega⟩))) =
      LaurentPolynomial.T (-1) + 3 := by
    rw [hbox, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hfin0 : ∀ g : Fin (1 - 1) → LaurentPolynomial ℤ, (∏ i, g i) = 1 :=
      fun g ↦ Fin.prod_univ_zero g
    have hidx : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := rfl
    simp only [hfin0, mul_one, add_zero, Fin.sum_univ_one, hidx, Matrix.cons_val_zero]
    have hq21 : QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) 2 1 =
        1 + LaurentPolynomial.T 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self _ 1,
        QAnalogue.qBinom_zero_right]
      ring
    rw [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self _ 2, hq21]
    norm_num
    rw [add_mul, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    ring
  have hcoeff : (LaurentPolynomial.T (-1) + (3 : LaurentPolynomial ℤ)).coeff (-1) = 1 := by
    have hsplit : (LaurentPolynomial.T (-1) + LaurentPolynomial.C (3 : ℤ)).coeff (-1) =
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ).coeff (-1) +
          (LaurentPolynomial.C (3 : ℤ)).coeff (-1) := rfl
    rw [show (3 : LaurentPolynomial ℤ) = LaurentPolynomial.C (3 : ℤ) from rfl, hsplit,
      LaurentPolynomial.T_apply, LaurentPolynomial.C_apply]
    norm_num
  refine ⟨hexp_lhs, hexp_rhs, hsum, hcoeff, fun x y ↦ ?_⟩
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-! ### §3.5 Polynomial and Series Forms of Theorem 3.1 (`\label{thm:fixed-boundary}`) -/

private lemma nat_mul_le_sq_add_sq (a b : ℕ) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h <;> nlinarith

private lemma nat_quad_cast_int (a b : ℕ) :
    ((a ^ 2 + b ^ 2 - a * b : ℕ) : ℤ) = (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
  rw [Nat.cast_sub (nat_mul_le_sq_add_sq a b)]; push_cast; ring

private lemma toLaurent_fermionicWeightB {ℓ s : ℕ} (r a z : Fin ℓ → ℕ) :
    Polynomial.toLaurent (fermionicWeightB (Polynomial.X : ℤ[X]) r s a z) =
      fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s a z := by
  rw [fermionicWeightB_def, fermionicWeightB_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, QAnalogue.map_qBinom, QAnalogue.map_qBinom, Polynomial.toLaurent_X]

private lemma map_fermionicWeightB {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    {ℓ s : ℕ} (r a z : Fin ℓ → ℕ) :
    f (fermionicWeightB q r s a z) = fermionicWeightB (f q) r s a z := by
  simp only [fermionicWeightB_def, map_prod, map_mul, QAnalogue.map_qBinom]

private lemma map_fixedBoundarySeriesPlus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : R) (k : ℕ) (r : Fin k → ℕ) :
    f (fixedBoundarySeriesPlus q k r) = fixedBoundarySeriesPlus (f q) k r := by
  simp only [fixedBoundarySeriesPlus_def, map_sum, map_mul, map_pow, map_fermionicWeightB]

private lemma map_fixedBoundarySeriesMinus {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : R) (k : ℕ) (r : Fin k → ℕ) :
    f (fixedBoundarySeriesMinus q k r) = fixedBoundarySeriesMinus (f q) k r := by
  simp only [fixedBoundarySeriesMinus_def, map_sum, map_mul, map_pow, map_fermionicWeightB]

private lemma fixedBoundaryPlus_quad_nonneg {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : Antitone r)
    {p : (Fin k → ℕ) × (Fin k → ℕ)} (hp : p ∈ admissibleAZFinset r (r ⟨k - 1, by omega⟩)) :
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

private lemma fixedBoundaryMinus_quad_nonneg {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} (hr : Antitone r)
    {p : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)}
    (hp : p ∈ admissibleAZFinset (fun i : Fin (k - 1) ↦ r ⟨i.1, by omega⟩) (r ⟨k - 1, by omega⟩)) :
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

/-- **Theorem 3.1(i) in $\mathbb{Z}[q]$ (`\label{thm:fixed-boundary}`, `\eqref{eq:sum-plus}`)**. -/
theorem thm_fixed_boundary_plus_poly {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesPlus (Polynomial.X : ℤ[X]) k r =
      ∑ m ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.range (r i + r ⟨k - 1, by omega⟩ + 1)),
        (Polynomial.X : ℤ[X]) ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
          (QAnalogue.qBinom (Polynomial.X : ℤ[X])
              (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
            ∏ i : Fin (k - 1),
              QAnalogue.qBinom (Polynomial.X : ℤ[X])
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  apply Polynomial.toLaurent_injective
  rw [fixedBoundarySeriesPlus_of_one_le _ hk, map_sum, map_sum]
  have hLHS :
      (∑ p ∈ admissibleAZFinset r (r ⟨k - 1, by omega⟩),
          Polynomial.toLaurent
            ((Polynomial.X : ℤ[X]) ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
                expPlus (fun j ↦ (r j : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
              fermionicWeightB (Polynomial.X : ℤ[X]) r (r ⟨k - 1, by omega⟩) p.1 p.2)) =
        LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
          ∑ p ∈ admissibleAZFinset r (r ⟨k - 1, by omega⟩),
            LaurentPolynomial.T (expPlus (fun j ↦ (r j : ℤ))
              (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
            fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              r (r ⟨k - 1, by omega⟩) p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow,
      Int.toNat_of_nonneg (fixedBoundaryPlus_quad_nonneg hk hr hp), toLaurent_fermionicWeightB,
      ← mul_assoc, ← LaurentPolynomial.T_add]
  have hRHS :
      (∑ m ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.range (r i + r ⟨k - 1, by omega⟩ + 1)),
          Polynomial.toLaurent
            ((Polynomial.X : ℤ[X]) ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
              (QAnalogue.qBinom (Polynomial.X : ℤ[X])
                  (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
                ∏ i : Fin (k - 1),
                  QAnalogue.qBinom (Polynomial.X : ℤ[X])
                    (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                    (m ⟨i.1, by omega⟩)))) =
        LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
          ∑ m ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.range (r i + r ⟨k - 1, by omega⟩ + 1)),
            LaurentPolynomial.T (∑ i : Fin k, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ))) *
              (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                  (r ⟨k - 1, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
                ∏ i : Fin (k - 1),
                  QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                    (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                    (m ⟨i.1, by omega⟩)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow, map_mul, map_prod, QAnalogue.map_qBinom,
      Polynomial.toLaurent_X, two_mul (r ⟨k - 1, by omega⟩)]
    have hprod : (∏ i : Fin (k - 1), Polynomial.toLaurent
        (QAnalogue.qBinom (Polynomial.X : ℤ[X])
          (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
          (m ⟨i.1, by omega⟩))) =
        ∏ i : Fin (k - 1),
          QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
            (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [QAnalogue.map_qBinom, Polynomial.toLaurent_X]
    have hexp : ((∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i) : ℕ) : ℤ) =
        (∑ j : Fin k, (r j : ℤ) ^ 2) + ∑ i : Fin k, ((m i : ℤ) ^ 2 - (r i : ℤ) * (m i : ℤ)) := by
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nat_quad_cast_int]; ring
    rw [hprod, hexp, LaurentPolynomial.T_add, mul_assoc]
  rw [hLHS, hRHS, (thm_master_laurent hk hr (r ⟨k - 1, by omega⟩)).2]

/-- **Theorem 3.1(ii) in $\mathbb{Z}[q]$** (`\label{thm:fixed-boundary}`,
`\eqref{eq:sum-minus}`). -/
theorem thm_fixed_boundary_minus_poly {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesMinus (Polynomial.X : ℤ[X]) k r =
      ∑ m ∈ Fintype.piFinset (fun i : Fin (k - 1) ↦
          Finset.range (r ⟨i.1, by omega⟩ + r ⟨k - 1, by omega⟩ + 1)),
        (Polynomial.X : ℤ[X]) ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
            ∑ i : Fin (k - 1), ((r ⟨i.1, by omega⟩) ^ 2 + (m i) ^ 2 - r ⟨i.1, by omega⟩ * m i)) *
          (QAnalogue.qBinom (Polynomial.X : ℤ[X])
              (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
            ∏ i : Fin (k - 2),
              QAnalogue.qBinom (Polynomial.X : ℤ[X])
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
  have hr' : Antitone r' := fun i j hij ↦ hr hij
  have hk1 : 1 ≤ k - 1 := by omega
  apply Polynomial.toLaurent_injective
  rw [fixedBoundarySeriesMinus_of_two_le _ hk, map_sum, map_sum]
  have hLHS :
      (∑ p ∈ admissibleAZFinset r' (r ⟨k - 1, by omega⟩),
          Polynomial.toLaurent
            ((Polynomial.X : ℤ[X]) ^ ((∑ j : Fin k, (r j : ℤ) ^ 2) +
                expMinus (fun i ↦ (r' i : ℤ)) (r ⟨k - 1, by omega⟩ : ℤ)
                  (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))).toNat *
              fermionicWeightB (Polynomial.X : ℤ[X]) r' (r ⟨k - 1, by omega⟩) p.1 p.2)) =
        LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
          ∑ p ∈ admissibleAZFinset r' (r ⟨k - 1, by omega⟩),
            LaurentPolynomial.T (expMinus (fun i ↦ (r' i : ℤ)) (r ⟨k - 1, by omega⟩ : ℤ)
              (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
            fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
              r' (r ⟨k - 1, by omega⟩) p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow,
      Int.toNat_of_nonneg (fixedBoundaryMinus_quad_nonneg hk hr hp), toLaurent_fermionicWeightB,
      ← mul_assoc, ← LaurentPolynomial.T_add]
  have hRHS :
      (∑ m ∈ Fintype.piFinset (fun i : Fin (k - 1) ↦
            Finset.range (r' i + r ⟨k - 1, by omega⟩ + 1)),
          Polynomial.toLaurent
            ((Polynomial.X : ℤ[X]) ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
                ∑ i : Fin (k - 1), ((r' i) ^ 2 + (m i) ^ 2 - r' i * m i)) *
              (QAnalogue.qBinom (Polynomial.X : ℤ[X])
                  (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
                ∏ i : Fin (k - 2),
                  QAnalogue.qBinom (Polynomial.X : ℤ[X])
                    (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                    (m ⟨i.1, by omega⟩)))) =
        LaurentPolynomial.T (∑ j : Fin k, (r j : ℤ) ^ 2) *
          ∑ m ∈ Fintype.piFinset (fun i : Fin (k - 1) ↦
              Finset.range (r' i + r ⟨k - 1, by omega⟩ + 1)),
            LaurentPolynomial.T (∑ i : Fin (k - 1), ((m i : ℤ) ^ 2 - (r' i : ℤ) * (m i : ℤ))) *
              (QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                  (r' ⟨(k - 1) - 1, by omega⟩ + r ⟨k - 1, by omega⟩)
                  (m ⟨(k - 1) - 1, by omega⟩) *
                ∏ i : Fin ((k - 1) - 1),
                  QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
                    (r' ⟨i.1, by omega⟩ - r' ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                    (m ⟨i.1, by omega⟩)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, Polynomial.toLaurent_X_pow, map_mul, map_prod, QAnalogue.map_qBinom,
      Polynomial.toLaurent_X]
    have hprod1 : QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
        (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) =
        QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
          (r' ⟨(k - 1) - 1, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨(k - 1) - 1, by omega⟩) :=
      rfl
    have hprod2 : (∏ i : Fin (k - 2), Polynomial.toLaurent
        (QAnalogue.qBinom (Polynomial.X : ℤ[X])
          (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
          (m ⟨i.1, by omega⟩))) =
        ∏ i : Fin ((k - 1) - 1),
          QAnalogue.qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
            (r' ⟨i.1, by omega⟩ - r' ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
            (m ⟨i.1, by omega⟩) := by
      refine Finset.prod_bij (fun (i : Fin (k - 2)) _ ↦ (⟨i.1, by omega⟩ : Fin ((k - 1) - 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
      rw [QAnalogue.map_qBinom, Polynomial.toLaurent_X]
    have hsplitR : (∑ j : Fin k, (r j : ℤ) ^ 2) =
        (∑ i : Fin (k - 1), (r' i : ℤ) ^ 2) + (r ⟨k - 1, by omega⟩ : ℤ) ^ 2 := by
      obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Fin.sum_univ_castSucc]; congr 1
    have hexp : (((r ⟨k - 1, by omega⟩) ^ 2 +
          ∑ i : Fin (k - 1), ((r' i) ^ 2 + (m i) ^ 2 - r' i * m i) : ℕ) : ℤ) =
        (∑ j : Fin k, (r j : ℤ) ^ 2) +
          ∑ i : Fin (k - 1), ((m i : ℤ) ^ 2 - (r' i : ℤ) * (m i : ℤ)) := by
      rw [hsplitR, Nat.cast_add, Nat.cast_sum]
      have hquad : (∑ i : Fin (k - 1), (((r' i) ^ 2 + (m i) ^ 2 - r' i * m i : ℕ) : ℤ)) =
          (∑ i : Fin (k - 1), (r' i : ℤ) ^ 2) +
            ∑ i : Fin (k - 1), ((m i : ℤ) ^ 2 - (r' i : ℤ) * (m i : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [nat_quad_cast_int]; ring
      rw [hquad]; push_cast; ring
    rw [hprod1, hprod2, hexp, LaurentPolynomial.T_add, mul_assoc]
  rw [hLHS, hRHS, (thm_master_laurent hk1 hr' (r ⟨k - 1, by omega⟩)).1]

/-- **Theorem 3.1(i) over any commutative ring `R`** (including `q = 0`,
`\label{thm:fixed-boundary}`, `\eqref{eq:sum-plus}`). -/
theorem thm_fixed_boundary_plus {R : Type*} [CommRing R] (q : R) {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesPlus q k r =
      ∑ m ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.range (r i + r ⟨k - 1, by omega⟩ + 1)),
        q ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
          (QAnalogue.qBinom q (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
            ∏ i : Fin (k - 1),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (thm_fixed_boundary_plus_poly hk hr)
  simpa only [Polynomial.coe_eval₂RingHom, map_fixedBoundarySeriesPlus, Polynomial.eval₂_X,
    map_sum, map_mul, map_pow, map_prod, QAnalogue.map_qBinom] using h

/-- **Theorem 3.1(ii) over any commutative ring `R`** (including `q = 0`,
`\label{thm:fixed-boundary}`, `\eqref{eq:sum-minus}`). -/
theorem thm_fixed_boundary_minus {R : Type*} [CommRing R] (q : R) {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : Antitone r) :
    fixedBoundarySeriesMinus q k r =
      ∑ m ∈ Fintype.piFinset (fun i : Fin (k - 1) ↦
          Finset.range (r ⟨i.1, by omega⟩ + r ⟨k - 1, by omega⟩ + 1)),
        q ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
            ∑ i : Fin (k - 1), ((r ⟨i.1, by omega⟩) ^ 2 + (m i) ^ 2 - r ⟨i.1, by omega⟩ * m i)) *
          (QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
            ∏ i : Fin (k - 2),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (thm_fixed_boundary_minus_poly hk hr)
  simpa only [Polynomial.coe_eval₂RingHom, map_fixedBoundarySeriesMinus, Polynomial.eval₂_X,
    map_sum, map_mul, map_pow, map_prod, QAnalogue.map_qBinom] using h

/-- **Theorem 3.1(i) as a `tsum` over `HasFixedBoundary3` in `ℂ`** (`\label{thm:fixed-boundary}`,
`\eqref{eq:sum-plus}`). -/
theorem thm_fixed_boundary_plus_tsum (q : ℂ) {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) :
    (∑' n : {n : ℤ → ℤ // HasFixedBoundary3 (3 * k + 1) k (fun j ↦ (r j : ℤ)) n},
        q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k + 1) n.1 *
          fixedBoundaryGaussianPlus q k r n.1) =
      ∑' m : Fin k → ℕ,
        q ^ (∑ i : Fin k, ((r i) ^ 2 + (m i) ^ 2 - r i * m i)) *
          (QAnalogue.qBinom q (2 * r ⟨k - 1, by omega⟩) (m ⟨k - 1, by omega⟩) *
            ∏ i : Fin (k - 1),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  rw [← fixedBoundarySeriesPlus_eq_tsum q hk hr, thm_fixed_boundary_plus q hk hr]
  refine (tsum_eq_sum fun m hm ↦ ?_).symm
  have hnot : ¬ ∀ i : Fin k, m i ≤ r i + r ⟨k - 1, by omega⟩ := fun hle ↦
    hm (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)))
  rw [show 2 * r ⟨k - 1, by omega⟩ = r ⟨k - 1, by omega⟩ + r ⟨k - 1, by omega⟩ by ring,
    prod_qBinom_master_last_eq_zero_of_not_le q hk hr hnot, mul_zero]

/-- **Theorem 3.1(ii) as a `tsum` over `HasFixedBoundary3` in `ℂ`** (`\label{thm:fixed-boundary}`,
`\eqref{eq:sum-minus}`). -/
theorem thm_fixed_boundary_minus_tsum (q : ℂ) {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ}
    (hr : Antitone r) :
    (∑' n : {n : ℤ → ℤ // HasFixedBoundary3 (3 * k - 1) k (fun j ↦ (r j : ℤ)) n},
        q ^ AddSubmonoid.semigroupQuadForm 3 (3 * k - 1) n.1 *
          fixedBoundaryGaussianMinus q k r n.1) =
      ∑' m : Fin (k - 1) → ℕ,
        q ^ ((r ⟨k - 1, by omega⟩) ^ 2 +
            ∑ i : Fin (k - 1), ((r ⟨i.1, by omega⟩) ^ 2 + (m i) ^ 2 - r ⟨i.1, by omega⟩ * m i)) *
          (QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
            ∏ i : Fin (k - 2),
              QAnalogue.qBinom q
                (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
                (m ⟨i.1, by omega⟩)) := by
  let r' : Fin (k - 1) → ℕ := fun i ↦ r ⟨i.1, by omega⟩
  have hr' : Antitone r' := fun _ _ hij ↦ hr hij
  have hk1 : 1 ≤ k - 1 := by omega
  rw [← fixedBoundarySeriesMinus_eq_tsum q hk hr, thm_fixed_boundary_minus q hk hr]
  refine (tsum_eq_sum fun m hm ↦ ?_).symm
  have hnot : ¬ ∀ i : Fin (k - 1), m i ≤ r' i + r ⟨k - 1, by omega⟩ := fun hle ↦
    hm (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)))
  have hprod0 := prod_qBinom_master_last_eq_zero_of_not_le q hk1 hr' hnot
  have hprod_eq :
      QAnalogue.qBinom q (r ⟨k - 2, by omega⟩ + r ⟨k - 1, by omega⟩) (m ⟨k - 2, by omega⟩) *
          (∏ i : Fin (k - 2),
            QAnalogue.qBinom q
              (r ⟨i.1, by omega⟩ - r ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
              (m ⟨i.1, by omega⟩)) =
        QAnalogue.qBinom q (r' ⟨(k - 1) - 1, by omega⟩ + r ⟨k - 1, by omega⟩)
            (m ⟨(k - 1) - 1, by omega⟩) *
          ∏ i : Fin ((k - 1) - 1),
            QAnalogue.qBinom q
              (r' ⟨i.1, by omega⟩ - r' ⟨i.1 + 1, by omega⟩ + m ⟨i.1 + 1, by omega⟩)
              (m ⟨i.1, by omega⟩) := by
    congr 1
  rw [hprod_eq, hprod0, mul_zero]

end Papers.arxiv_2608_05480

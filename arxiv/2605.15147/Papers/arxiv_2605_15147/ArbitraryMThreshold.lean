module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Miyazaki, Eion Mulrenin, Cosmin
   Pohoata, Michael Zheng, "Improved Ramsey bounds for generalized Schur equations",
   arXiv:2605.15147, https://arxiv.org/abs/2605.15147v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15147.Defs
public import PaperLib.Data.Int.ArithmeticProgressionCover
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD

/-!
# Exact Threshold `2 ^ r` for Arbitrary-Length Generalized Schur Equations

This module formalizes Section 4 (and Theorem 1.3 from the Introduction) of *Improved Ramsey
bounds for generalized Schur equations* (`arXiv:2605.15147`) by Rafael Miyazaki, Eion Mulrenin,
Cosmin Pohoata, and Michael Zheng, establishing that `N = 2 ^ r` is the exact threshold at which
every `r`-coloring of `[N]` contains a monochromatic solution to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for some `m ≥ 1`, and consequently `2 ^ r ≤ S_m(r)` for all
`m ≥ 1`.

All definitions and theorems are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2605_15147.padicValNat_two_lt_of_mem_Icc` and
  `Papers.arxiv_2605_15147.dyadicValColoring`: the `2`-adic valuation `r`-coloring of
  `[2 ^ r - 1]`.
* `Papers.arxiv_2605_15147.not_hasMonoBalancedSchur_dyadicValColoring` and
  `Papers.arxiv_2605_15147.exists_coloring_forall_not_hasMonoBalancedSchur_of_lt_two_pow`:
  avoidance of monochromatic balanced Schur solutions for all `m` whenever `N < 2 ^ r`.
* `Papers.arxiv_2605_15147.InNonzeroResidueClass`,
  `Papers.arxiv_2605_15147.not_hasBalancedSchurSolution_of_inNonzeroResidueClass`,
  `Papers.arxiv_2605_15147.inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution`,
  `Papers.arxiv_2605_15147.colorClass_inNonzeroResidueClass_of_forall_not_hasMonoBalancedSchur`,
  `Papers.arxiv_2605_15147.forall_not_hasBalancedSchurSolution_iff_inNonzeroResidueClass`, and
  `Papers.arxiv_2605_15147.exists_balancedSchurSolution_of_not_inNonzeroResidueClass`:
  the affine residue-class obstruction and its exact Bézout/GCD characterization.
* `Papers.arxiv_2605_15147.exists_monoBalancedSchur_two_pow`,
  `Papers.arxiv_2605_15147.isLeast_arbitraryMThreshold`, and
  `Papers.arxiv_2605_15147.two_pow_le_balancedSchurNumber`: exact threshold `2 ^ r` and uniform
  lower bound `2 ^ r ≤ S_m(r)`.

## Source correspondence

* Theorem 1.3 (Section 1 lines 267–271 & Section 4 lines 540–578):
  `exists_monoBalancedSchur_two_pow`, `isLeast_arbitraryMThreshold`,
  `two_pow_le_balancedSchurNumber`.
* Section 1 affine obstruction equivalence (lines 277–278): `InNonzeroResidueClass`,
  `not_hasBalancedSchurSolution_of_inNonzeroResidueClass`,
  `forall_not_hasBalancedSchurSolution_iff_inNonzeroResidueClass`,
  `exists_balancedSchurSolution_of_not_inNonzeroResidueClass`.
* Section 4 `2`-adic valuation lower-bound coloring (lines 527–531): `dyadicValColoring`,
  `not_hasMonoBalancedSchur_dyadicValColoring`,
  `exists_coloring_forall_not_hasMonoBalancedSchur_of_lt_two_pow`.
* Theorem 4.1 (lines 536–538):
  `Int.crittenden_vanden_eynden`, `Int.crittenden_vanden_eynden_finset`
  (`PaperLib.Data.Int.ArithmeticProgressionCover`).
* Section 4 Claim (Equations `(5)`–`(6)`, lines 543–575):
  `inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution`,
  `colorClass_inNonzeroResidueClass_of_forall_not_hasMonoBalancedSchur`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15147

/-! ### Lower bound on `[2 ^ r - 1]` via the `2`-adic valuation coloring -/

private lemma pow_padicValNat_two_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

/-- Every integer `n ∈ Finset.Icc 1 (2 ^ r - 1)` has `2`-adic valuation strictly less than `r`. -/
theorem padicValNat_two_lt_of_mem_Icc {r n : ℕ} (hn : n ∈ Finset.Icc 1 (2 ^ r - 1)) :
    padicValNat 2 n < r := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hr_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hpow_le : 2 ^ padicValNat 2 n ≤ n :=
    Nat.le_of_dvd (by omega) (pow_padicValNat_two_dvd n)
  by_contra hge
  have hpow_ge : 2 ^ r ≤ 2 ^ padicValNat 2 n :=
    Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
  omega

/-- The `2`-adic valuation `r`-coloring `n ↦ ν₂(n)` on `[2 ^ r - 1] = Finset.Icc 1 (2 ^ r - 1)`.
-/
@[nolint defsWithUnderscore]
def dyadicValColoring (r : ℕ) : ↥(Finset.Icc 1 (2 ^ r - 1)) → Fin r :=
  fun n ↦ ⟨padicValNat 2 n.1, padicValNat_two_lt_of_mem_Icc n.2⟩

/-- Definitional unfolding of `dyadicValColoring`. -/
lemma dyadicValColoring_def (r : ℕ) :
    dyadicValColoring r = fun n ↦ ⟨padicValNat 2 n.1, padicValNat_two_lt_of_mem_Icc n.2⟩ := by
  rfl

/-- Evaluation of `dyadicValColoring` at `n`. -/
@[simp]
lemma dyadicValColoring_apply (r : ℕ) (n : ↥(Finset.Icc 1 (2 ^ r - 1))) :
    dyadicValColoring r n = ⟨padicValNat 2 n.1, padicValNat_two_lt_of_mem_Icc n.2⟩ := by
  rfl

private lemma odd_div_two_pow_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    (n / 2 ^ padicValNat 2 n) % 2 = 1 := by
  by_contra hnot
  have heven : 2 ∣ n / 2 ^ padicValNat 2 n := Nat.dvd_of_mod_eq_zero (by omega)
  have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' (pow_padicValNat_two_dvd n)
  rcases heven with ⟨q, hq⟩
  have hdvd : 2 ^ (padicValNat 2 n + 1) ∣ n :=
    ⟨q, calc
      n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := hmul.symm
      _ = 2 ^ padicValNat 2 n * (2 * q) := by rw [hq]
      _ = 2 ^ (padicValNat 2 n + 1) * q := by ring⟩
  have hle : multiplicity 2 n + 1 ≤ multiplicity 2 n := by
    rw [Nat.padicValNat_def] at hdvd
    exact (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp hdvd
  omega

/-- The `2`-adic valuation `r`-coloring of `[2 ^ r - 1]` avoids monochromatic solutions to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for every `m : ℕ`. -/
theorem not_hasMonoBalancedSchur_dyadicValColoring (r m : ℕ) :
    ¬ HasMonoBalancedSchur (dyadicValColoring r) m := by
  intro h
  obtain ⟨k, x, y, hx, hy, hsum⟩ :=
    hasMonoSchurEq_iff_tuple.mp (hasMonoBalancedSchur_iff.mp h)
  have hxk : ∀ i : Fin (m + 1), padicValNat 2 (x i : ℕ) = k.1 := fun i ↦ by
    simpa [dyadicValColoring_apply, Fin.ext_iff] using hx i
  have hyk : ∀ j : Fin m, padicValNat 2 (y j : ℕ) = k.1 := fun j ↦ by
    simpa [dyadicValColoring_apply, Fin.ext_iff] using hy j
  let u : Fin (m + 1) → ℕ := fun i ↦ (x i : ℕ) / 2 ^ k.1
  let v : Fin m → ℕ := fun j ↦ (y j : ℕ) / 2 ^ k.1
  have hxu : ∀ i : Fin (m + 1), (x i : ℕ) = 2 ^ k.1 * u i := fun i ↦ by
    dsimp only [u]
    rw [← hxk i]
    exact (Nat.mul_div_cancel' (pow_padicValNat_two_dvd (x i : ℕ))).symm
  have hyv : ∀ j : Fin m, (y j : ℕ) = 2 ^ k.1 * v j := fun j ↦ by
    dsimp only [v]
    rw [← hyk j]
    exact (Nat.mul_div_cancel' (pow_padicValNat_two_dvd (y j : ℕ))).symm
  have hu_odd : ∀ i : Fin (m + 1), u i % 2 = 1 := fun i ↦ by
    dsimp only [u]
    rw [← hxk i]
    exact odd_div_two_pow_padicValNat (Finset.mem_Icc.mp (x i).2).1
  have hv_odd : ∀ j : Fin m, v j % 2 = 1 := fun j ↦ by
    dsimp only [v]
    rw [← hyk j]
    exact odd_div_two_pow_padicValNat (Finset.mem_Icc.mp (y j).2).1
  simp only [hxu, hyv, ← Finset.mul_sum] at hsum
  have hsum_uv : ∑ i : Fin (m + 1), u i = ∑ j : Fin m, v j :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k.1) hsum
  have hmod1 : (∑ i : Fin (m + 1), u i) % 2 = (m + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    simp [hu_odd]
  have hmod2 : (∑ j : Fin m, v j) % 2 = m % 2 := by
    rw [Finset.sum_nat_mod]
    simp [hv_odd]
  omega

/-- For every `N < 2 ^ r`, there exists an `r`-coloring of `[N]` avoiding monochromatic balanced
Schur solutions for all `m : ℕ`. -/
theorem exists_coloring_forall_not_hasMonoBalancedSchur_of_lt_two_pow {r N : ℕ}
    (hN : N < 2 ^ r) :
    ∃ c : ↥(Finset.Icc 1 N) → Fin r, ∀ m : ℕ, ¬ HasMonoBalancedSchur c m := by
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (2 ^ r - 1) :=
    Finset.Icc_subset_Icc_right (by omega)
  refine ⟨fun n ↦ dyadicValColoring r ⟨n.1, hsub n.2⟩, fun m hm_sol ↦ ?_⟩
  obtain ⟨k, x, y, hx, hy, hsum⟩ :=
    hasMonoSchurEq_iff_tuple.mp (hasMonoBalancedSchur_iff.mp hm_sol)
  refine not_hasMonoBalancedSchur_dyadicValColoring r m
    (hasMonoBalancedSchur_iff.mpr (hasMonoSchurEq_iff_tuple.mpr ?_))
  exact ⟨k, fun i ↦ ⟨(x i).1, hsub (x i).2⟩, fun j ↦ ⟨(y j).1, hsub (y j).2⟩, hx, hy, hsum⟩

/-! ### Affine nonzero residue-class obstruction and Bézout/GCD characterization -/

/-- `InNonzeroResidueClass A` holds when `A ⊆ ℕ` is contained in a nonzero residue class
`dℤ + r₀` for integers `1 < d` and `0 < r₀ < d`. -/
@[nolint defsWithUnderscore]
def InNonzeroResidueClass (A : Set ℕ) : Prop :=
  ∃ d r₀ : ℕ, 1 < d ∧ 0 < r₀ ∧ r₀ < d ∧
    ∀ a ∈ A, (a : ℤ) ∈ {z : ℤ | ∃ q : ℤ, z = (d : ℤ) * q + (r₀ : ℤ)}

/-- Definitional unfolding of `InNonzeroResidueClass`. -/
lemma inNonzeroResidueClass_def (A : Set ℕ) :
    InNonzeroResidueClass A =
      (∃ d r₀ : ℕ, 1 < d ∧ 0 < r₀ ∧ r₀ < d ∧
        ∀ a ∈ A, (a : ℤ) ∈ {z : ℤ | ∃ q : ℤ, z = (d : ℤ) * q + (r₀ : ℤ)}) := by
  rfl

/-- Unfolded characterization of `InNonzeroResidueClass`. -/
@[simp, grind =]
lemma inNonzeroResidueClass_iff {A : Set ℕ} :
    InNonzeroResidueClass A ↔
      ∃ d r₀ : ℕ, 1 < d ∧ 0 < r₀ ∧ r₀ < d ∧
        ∀ a ∈ A, (a : ℤ) ∈ {z : ℤ | ∃ q : ℤ, z = (d : ℤ) * q + (r₀ : ℤ)} := by
  rfl

/-- Natural-number remainder characterization of `InNonzeroResidueClass`. -/
theorem inNonzeroResidueClass_iff_mod {A : Set ℕ} :
    InNonzeroResidueClass A ↔
      ∃ d r₀ : ℕ, 2 ≤ d ∧ 0 < r₀ ∧ r₀ < d ∧ ∀ a ∈ A, a % d = r₀ := by
  rw [inNonzeroResidueClass_iff]
  constructor
  · rintro ⟨d, r₀, hd, hr0_pos, hr0_lt, hmem⟩
    refine ⟨d, r₀, by omega, hr0_pos, hr0_lt, fun a ha ↦ ?_⟩
    rcases hmem a ha with ⟨q, hq⟩
    have hmod : (a : ℤ) % (d : ℤ) = (r₀ : ℤ) := by
      have h1 : ((d : ℤ) * q + (r₀ : ℤ)) % (d : ℤ) = (r₀ : ℤ) % (d : ℤ) := by
        rw [add_comm]
        exact Int.add_mul_emod_self_left (r₀ : ℤ) (d : ℤ) q
      rw [hq, h1]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr0_lt)
    exact_mod_cast hmod
  · rintro ⟨d, r₀, hd, hr0_pos, hr0_lt, hmod⟩
    refine ⟨d, r₀, by omega, hr0_pos, hr0_lt, fun a ha ↦ ?_⟩
    refine ⟨(a / d : ℕ), ?_⟩
    have hdiv : d * (a / d) + r₀ = a := by
      rw [← hmod a ha]
      exact Nat.div_add_mod a d
    exact_mod_cast hdiv.symm

/-- If `A` is contained in a nonzero residue class modulo some `d ≥ 2`, then `A` contains no
solution to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for any `m : ℕ`. -/
theorem not_hasBalancedSchurSolution_of_inNonzeroResidueClass {A : Set ℕ}
    (hA : InNonzeroResidueClass A) (m : ℕ) :
    ¬ HasBalancedSchurSolution A m := by
  obtain ⟨d, r₀, _, hr0_pos, hr0_lt, hmem⟩ := inNonzeroResidueClass_iff.mp hA
  intro hsol
  obtain ⟨x, y, hx, hy, hsum⟩ := hasSchurEqSolution_iff.mp (hasBalancedSchurSolution_iff.mp hsol)
  choose qx hqx using fun i ↦ hmem (x i) (hx i)
  choose qy hqy using fun j ↦ hmem (y j) (hy j)
  have hsum_int : (∑ i : Fin (m + 1), (x i : ℤ)) = ∑ j : Fin m, (y j : ℤ) := by
    exact_mod_cast hsum
  simp only [hqx, hqy, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_int
  push_cast at hsum_int
  have hdvd : (d : ℤ) ∣ (r₀ : ℤ) :=
    ⟨∑ j : Fin m, qy j - ∑ i : Fin (m + 1), qx i, by linarith⟩
  have hle : d ≤ r₀ := Nat.le_of_dvd hr0_pos (Int.ofNat_dvd.mp hdvd)
  omega

private lemma exists_linear_comb_eq_finset_gcd_natAbs {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∃ c : α → ℤ, ∑ x ∈ s, c x * f x = ((s.gcd fun x ↦ (f x).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert a s' ha ih =>
    rcases ih with ⟨c', hc'⟩
    let g' : ℕ := s'.gcd fun x ↦ (f x).natAbs
    have hg'_eq : ∑ x ∈ s', c' x * f x = (g' : ℤ) := hc'
    have hgcd_insert : ((insert a s').gcd fun x ↦ (f x).natAbs) =
        Nat.gcd (f a).natAbs g' := by
      rw [Finset.gcd_insert]
      rfl
    have hint_gcd : (Int.gcd (f a) (g' : ℤ) : ℤ) = (Nat.gcd (f a).natAbs g' : ℤ) := by
      simp [Int.gcd]
    have hbezout := Int.gcd_eq_gcd_ab (f a) (g' : ℤ)
    refine ⟨fun x ↦ if x = a then Int.gcdA (f a) (g' : ℤ)
      else Int.gcdB (f a) (g' : ℤ) * c' x, ?_⟩
    rw [Finset.sum_insert ha, hgcd_insert, ← hint_gcd, hbezout]
    dsimp only
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ s', (if x = a then Int.gcdA (f a) (g' : ℤ)
        else Int.gcdB (f a) (g' : ℤ) * c' x) * f x =
        Int.gcdB (f a) (g' : ℤ) * ∑ x ∈ s', c' x * f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [ite_eq_right_iff.mpr fun h ↦ (hxa h).elim, mul_assoc]
    rw [hrest, hg'_eq]
    ring

private lemma exists_tuple_of_multiplicities {t M : ℕ} (b w : Fin t → ℕ)
    (hM : ∑ i : Fin t, w i = M) :
    ∃ x : Fin M → ℕ, (∀ r : Fin M, ∃ i : Fin t, x r = b i) ∧
      ∑ r : Fin M, x r = ∑ i : Fin t, w i * b i := by
  let L : List ℕ := ((List.finRange t).map fun i ↦ List.replicate (w i) (b i)).flatten
  have hL_len : L.length = M := by
    simp only [L, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate]
    rw [← Fin.sum_univ_def, hM]
  have hL_sum : L.sum = ∑ i : Fin t, w i * b i := by
    simp only [L, List.sum_flatten, List.map_map, Function.comp_def, List.sum_replicate,
      smul_eq_mul]
    rw [← Fin.sum_univ_def]
  let e : Fin M ≃ Fin L.length := finCongr hL_len.symm
  refine ⟨fun r ↦ L.get (e r), fun r ↦ ?_, ?_⟩
  · have hmem : L.get (e r) ∈ L := List.get_mem L (e r)
    rcases List.mem_flatten.mp hmem with ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact ⟨i, List.eq_of_mem_replicate hxl⟩
  · rw [e.sum_comp L.get, ← List.sum_ofFn, List.ofFn_get, hL_sum]

/-- **Bézout / GCD Claim**: every finite set `A ⊆ ℕ` of positive integers avoiding solutions to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for all `m ≥ 1` is contained in a nonzero residue class
modulo some `d ≥ 2`. -/
theorem inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution {A : Set ℕ}
    (hfin : A.Finite) (hpos : ∀ a ∈ A, 1 ≤ a)
    (havoid : ∀ m : ℕ, 1 ≤ m → ¬ HasBalancedSchurSolution A m) :
    InNonzeroResidueClass A := by
  classical
  let S : Finset ℕ := hfin.toFinset
  have hmem_S : ∀ x : ℕ, x ∈ S ↔ x ∈ A := fun x ↦ hfin.mem_toFinset
  by_cases hcard0 : S.card = 0
  · rw [Finset.card_eq_zero] at hcard0
    refine inNonzeroResidueClass_iff_mod.mpr ⟨2, 1, le_rfl, zero_lt_one, by omega, fun x hx ↦ ?_⟩
    exact False.elim (Finset.notMem_empty x (hcard0 ▸ (hmem_S x).mpr hx))
  by_cases hcard1 : S.card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨a₁, ha₁⟩
    have ha₁_pos : 1 ≤ a₁ := hpos a₁ ((hmem_S a₁).mp (ha₁ ▸ Finset.mem_singleton_self a₁))
    refine inNonzeroResidueClass_iff_mod.mpr
      ⟨a₁ + 1, a₁, by omega, by omega, by omega, fun x hx ↦ ?_⟩
    have hxeq : x = a₁ := Finset.mem_singleton.mp (ha₁ ▸ (hmem_S x).mpr hx)
    rw [hxeq]
    exact Nat.mod_eq_of_lt (by omega)
  have ht2 : 2 ≤ S.card := by omega
  let t : ℕ := S.card
  let eS : Fin t ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let a : Fin t → ℕ := fun i ↦ (eS i).1
  have ha_mem : ∀ i : Fin t, a i ∈ A := fun i ↦ (hmem_S (a i)).mp (eS i).2
  have ha_pos : ∀ i : Fin t, 1 ≤ a i := fun i ↦ hpos (a i) (ha_mem i)
  have ha_inj : Function.Injective a := fun i j hij ↦ eS.injective (Subtype.ext hij)
  let d : ℕ := Finset.univ.gcd a
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hd_dvd : ∀ i : Fin t, d ∣ a i := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (hd_dvd i₀) (ha_pos i₀)
  let b : Fin t → ℕ := fun i ↦ a i / d
  have hdb : ∀ i : Fin t, d * b i = a i := fun i ↦ Nat.mul_div_cancel' (hd_dvd i)
  have hb_pos : ∀ i : Fin t, 1 ≤ b i := fun i ↦ by
    by_contra h0
    have hb0 : b i = 0 := by omega
    have := ha_pos i
    rw [← hdb i, hb0, mul_zero] at this
    omega
  let diff : Fin t × Fin t → ℤ := fun p ↦ (b p.1 : ℤ) - (b p.2 : ℤ)
  let d' : ℕ := Finset.univ.gcd fun p : Fin t × Fin t ↦ (diff p).natAbs
  have hb_ne : b i₀ ≠ b i₁ := fun h ↦ by
    have ha_eq : a i₀ = a i₁ := by rw [← hdb i₀, ← hdb i₁, h]
    have hi_eq := ha_inj ha_eq
    simp [i₀, i₁, Fin.ext_iff] at hi_eq
  have hdiff_pos : 1 ≤ (diff (i₀, i₁)).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hb_ne))
  have hd'_pos : 1 ≤ d' :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ (i₀, i₁))) hdiff_pos
  by_cases hd'_gt : 1 < d'
  · let d_s : ℕ := d' * d
    have hds_gt_d : d < d_s := by
      dsimp only [d_s]
      nlinarith
    let r_s : ℕ := a i₀ % d_s
    have hai_mod : ∀ i : Fin t, a i % d_s = r_s := fun i ↦ by
      have hd'_dvd_nat : d' ∣ (diff (i, i₀)).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (i, i₀))
      have hd'_dvd_int : (d' : ℤ) ∣ diff (i, i₀) := Int.ofNat_dvd_left.mpr hd'_dvd_nat
      rcases hd'_dvd_int with ⟨q, hq⟩
      have hdiff_a : (a i : ℤ) - (a i₀ : ℤ) = (d_s : ℤ) * q := by
        have h1 : (a i : ℤ) = (d : ℤ) * (b i : ℤ) := by exact_mod_cast (hdb i).symm
        have h2 : (a i₀ : ℤ) = (d : ℤ) * (b i₀ : ℤ) := by exact_mod_cast (hdb i₀).symm
        have h3 : (d_s : ℤ) = (d' : ℤ) * (d : ℤ) := by push_cast [d_s]; ring
        dsimp only [diff] at hq
        calc (a i : ℤ) - (a i₀ : ℤ)
            = (d : ℤ) * ((b i : ℤ) - (b i₀ : ℤ)) := by rw [h1, h2]; ring
          _ = (d : ℤ) * ((d' : ℤ) * q) := by rw [hq]
          _ = (d_s : ℤ) * q := by rw [h3]; ring
      have hmodEq : (a i : ℤ) % (d_s : ℤ) = (a i₀ : ℤ) % (d_s : ℤ) :=
        (Int.modEq_iff_dvd.mpr ⟨q, hdiff_a⟩).symm
      exact_mod_cast hmodEq
    have hrs_pos : 0 < r_s := by
      by_contra hrs0
      have hrs_eq : r_s = 0 := by omega
      have hds_dvd_all : ∀ i : Fin t, d_s ∣ a i := fun i ↦
        Nat.dvd_of_mod_eq_zero ((hai_mod i).trans hrs_eq)
      have hds_dvd_d : d_s ∣ d := Finset.dvd_gcd fun i _ ↦ hds_dvd_all i
      have hle : d_s ≤ d := Nat.le_of_dvd hd_pos hds_dvd_d
      omega
    refine inNonzeroResidueClass_iff_mod.mpr
      ⟨d_s, r_s, by omega, hrs_pos, Nat.mod_lt _ (by omega), fun x hx ↦ ?_⟩
    let ix : Fin t := eS.symm ⟨x, (hmem_S x).mpr hx⟩
    have hx_eq : x = a ix := by simp [a, ix]
    rw [hx_eq, hai_mod ix]
  · have hd'_eq : d' = 1 := by omega
    obtain ⟨c, hc⟩ :=
      exists_linear_comb_eq_finset_gcd_natAbs (Finset.univ : Finset (Fin t × Fin t)) diff
    rw [show (Finset.univ.gcd fun x : Fin t × Fin t ↦ (diff x).natAbs) = 1 from hd'_eq,
      Nat.cast_one] at hc
    let k : Fin t → ℤ := fun i ↦ ∑ j : Fin t, (c (j, i) - c (i, j)) * (b j : ℤ)
    have h_orth : ∑ i : Fin t, k i * (b i : ℤ) = 0 := by
      have hexp : ∑ i : Fin t, k i * (b i : ℤ) =
          (∑ i : Fin t, ∑ j : Fin t, c (j, i) * (b j : ℤ) * (b i : ℤ)) -
            ∑ i : Fin t, ∑ j : Fin t, c (i, j) * (b j : ℤ) * (b i : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [k]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, Finset.sum_comm (f := fun i j ↦ c (j, i) * (b j : ℤ) * (b i : ℤ))]
      have hswap : (∑ j : Fin t, ∑ i : Fin t, c (j, i) * (b j : ℤ) * (b i : ℤ)) =
          ∑ i : Fin t, ∑ j : Fin t, c (i, j) * (b j : ℤ) * (b i : ℤ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hswap, sub_self]
    have h_sum_k : ∑ i : Fin t, k i = 1 := by
      have hexp : ∑ i : Fin t, k i =
          (∑ i : Fin t, ∑ j : Fin t, c (j, i) * (b j : ℤ)) -
            ∑ i : Fin t, ∑ j : Fin t, c (i, j) * (b j : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [k]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, Finset.sum_comm (f := fun i j ↦ c (j, i) * (b j : ℤ)),
        ← Finset.sum_sub_distrib]
      have hprod : (∑ i : Fin t, (∑ j : Fin t, c (i, j) * (b i : ℤ) -
          ∑ j : Fin t, c (i, j) * (b j : ℤ))) =
          ∑ p : Fin t × Fin t, c p * diff p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [diff]; ring
      rw [hprod, hc]
    let w_pos : Fin t → ℕ := fun i ↦ (k i).toNat
    let w_neg : Fin t → ℕ := fun i ↦ (-k i).toNat
    have hw_sub : ∀ i : Fin t, (w_pos i : ℤ) - (w_neg i : ℤ) = k i := fun i ↦ by
      dsimp only [w_pos, w_neg]
      omega
    let m : ℕ := ∑ i : Fin t, w_neg i
    have hw_pos_sum : ∑ i : Fin t, w_pos i = m + 1 := by
      have hcast : (∑ i : Fin t, (w_pos i : ℤ)) - ∑ i : Fin t, (w_neg i : ℤ) = 1 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [hw_sub] using h_sum_k
      have hm_cast : (∑ i : Fin t, (w_neg i : ℤ)) = (m : ℤ) := by
        dsimp only [m]
        push_cast
        rfl
      have hpos_cast : (∑ i : Fin t, (w_pos i : ℤ)) = ((∑ i : Fin t, w_pos i : ℕ) : ℤ) := by
        push_cast
        rfl
      omega
    have hw_bal : ∑ i : Fin t, w_pos i * b i = ∑ i : Fin t, w_neg i * b i := by
      have hcast : (∑ i : Fin t, (w_pos i : ℤ) * (b i : ℤ)) -
          ∑ i : Fin t, (w_neg i : ℤ) * (b i : ℤ) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin t,
            (w_pos i : ℤ) * (b i : ℤ) - (w_neg i : ℤ) * (b i : ℤ) = k i * (b i : ℤ) :=
          fun i ↦ by rw [← sub_mul, hw_sub]
        simpa only [hterm] using h_orth
      have heq_int : (∑ i : Fin t, (w_pos i : ℤ) * (b i : ℤ)) =
          ∑ i : Fin t, (w_neg i : ℤ) * (b i : ℤ) := sub_eq_zero.mp hcast
      exact_mod_cast heq_int
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_zero : m = 0 := by omega
      have hw_neg_zero : ∀ i : Fin t, w_neg i = 0 := fun i ↦
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hm_zero.le)
      have hsum_zero : ∑ i : Fin t, w_pos i * b i = 0 := by
        rw [hw_bal]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hw_neg_zero i, zero_mul]
      have hex_pos : ∃ i : Fin t, w_pos i ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have : ∑ i : Fin t, w_pos i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
        omega
      rcases hex_pos with ⟨i_star, hi_star⟩
      have hge1 : 1 ≤ w_pos i_star * b i_star :=
        Nat.mul_pos (Nat.pos_of_ne_zero hi_star) (hb_pos i_star)
      have hle0 : w_pos i_star * b i_star ≤ ∑ i : Fin t, w_pos i * b i :=
        Finset.single_le_sum (f := fun i ↦ w_pos i * b i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i_star)
      omega
    obtain ⟨xB, hxB_mem, hxB_sum⟩ := exists_tuple_of_multiplicities b w_pos hw_pos_sum
    obtain ⟨yB, hyB_mem, hyB_sum⟩ := exists_tuple_of_multiplicities b w_neg (rfl : _ = m)
    have hsol_A : HasBalancedSchurSolution A m := by
      rw [hasBalancedSchurSolution_iff, hasSchurEqSolution_iff]
      refine ⟨fun r ↦ d * xB r, fun r ↦ d * yB r, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
      · dsimp only
        rcases hxB_mem r with ⟨i, hi⟩
        rw [hi, hdb i]
        exact ha_mem i
      · dsimp only
        rcases hyB_mem r with ⟨i, hi⟩
        rw [hi, hdb i]
        exact ha_mem i
      · simp only [← Finset.mul_sum, hxB_sum, hyB_sum, hw_bal]
    exact False.elim (havoid m hm_pos hsol_A)

/-- Every color class of an `r`-coloring `c : ↥(Finset.Icc 1 N) → Fin r` avoiding monochromatic
solutions to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for all `m ≥ 1` lies in a nonzero residue class
modulo some `d_s > 1`. -/
theorem colorClass_inNonzeroResidueClass_of_forall_not_hasMonoBalancedSchur {N r : ℕ}
    {c : ↥(Finset.Icc 1 N) → Fin r}
    (hc : ∀ m : ℕ, 1 ≤ m → ¬ HasMonoBalancedSchur c m) (s : Fin r) :
    InNonzeroResidueClass (colorClass c s) :=
  inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution (colorClass_finite c s)
    (fun _ hn ↦ pos_of_mem_colorClass hn) fun m hm hsol ↦
      hc m hm (hasMonoBalancedSchur_iff.mpr
        (hasMonoSchurEq_iff.mpr ⟨s, hasBalancedSchurSolution_iff.mp hsol⟩))

/-- A finite subset `A ⊆ ℕ` of positive integers avoids solutions to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for all `m ≥ 1` if and only if `A` is contained in a nonzero
residue class modulo some integer `d ≥ 2`. -/
theorem forall_not_hasBalancedSchurSolution_iff_inNonzeroResidueClass {A : Set ℕ}
    (hfin : A.Finite) (hpos : ∀ a ∈ A, 1 ≤ a) :
    (∀ m : ℕ, 1 ≤ m → ¬ HasBalancedSchurSolution A m) ↔ InNonzeroResidueClass A :=
  ⟨inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution hfin hpos,
    fun hA m _ ↦ not_hasBalancedSchurSolution_of_inNonzeroResidueClass hA m⟩

/-- Contrapositive form: if a finite set `A ⊆ ℕ` of positive integers is not contained in any
nonzero residue class modulo `d ≥ 2`, then `A` admits a solution to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for some `m ≥ 1`. -/
theorem exists_balancedSchurSolution_of_not_inNonzeroResidueClass {A : Set ℕ}
    (hfin : A.Finite) (hpos : ∀ a ∈ A, 1 ≤ a) (hnot : ¬ InNonzeroResidueClass A) :
    ∃ m : ℕ, 1 ≤ m ∧ HasBalancedSchurSolution A m := by
  by_contra h
  push Not at h
  exact hnot (inNonzeroResidueClass_of_forall_not_hasBalancedSchurSolution hfin hpos h)

/-! ### Exact `2 ^ r` threshold via Crittenden–Vanden Eynden -/

/-- Every `r`-coloring of `[2 ^ r]` contains a monochromatic solution to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for some `m ≥ 1`. -/
theorem exists_monoBalancedSchur_two_pow (r : ℕ) (c : ↥(Finset.Icc 1 (2 ^ r)) → Fin r) :
    ∃ m : ℕ, 1 ≤ m ∧ HasMonoBalancedSchur c m := by
  classical
  by_contra hnot
  push Not at hnot
  have hres : ∀ s : Fin r, InNonzeroResidueClass (colorClass c s) :=
    colorClass_inNonzeroResidueClass_of_forall_not_hasMonoBalancedSchur hnot
  choose d r₀ hd hr₀_pos hr₀_lt hmem using fun s ↦ inNonzeroResidueClass_iff.mp (hres s)
  let A : Fin r → Set ℤ := fun s ↦ {z : ℤ | ∃ q : ℤ, z = (d s : ℤ) * q + (r₀ s : ℤ)}
  have hAP : ∀ s : Fin r, Int.IsArithProg (A s) := fun s ↦
    Int.isArithProg_iff.mpr ⟨(r₀ s : ℤ), (d s : ℤ), by
      ext z
      simp only [A, Set.mem_ofPred_eq, add_comm]⟩
  have hcov : ∀ z : ℤ, 1 ≤ z → z ≤ (2 ^ r : ℤ) → ∃ s : Fin r, z ∈ A s := by
    intro z hz1 hz2
    have hz2' : z ≤ ((2 ^ r : ℕ) : ℤ) := by
      push_cast
      exact hz2
    have hn_mem : z.toNat ∈ Finset.Icc 1 (2 ^ r) := by
      rw [Finset.mem_Icc]
      omega
    let s : Fin r := c ⟨z.toNat, hn_mem⟩
    refine ⟨s, ?_⟩
    have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    rw [← hz_eq]
    exact hmem s z.toNat (mem_colorClass_iff.mpr ⟨hn_mem, rfl⟩)
  obtain ⟨s₀, q₀, hq₀⟩ := Int.crittenden_vanden_eynden hAP hcov 0
  have hdvd : (d s₀ : ℤ) ∣ (r₀ s₀ : ℤ) := ⟨-q₀, by linarith⟩
  have hle : d s₀ ≤ r₀ s₀ := Nat.le_of_dvd (hr₀_pos s₀) (Int.ofNat_dvd.mp hdvd)
  exact absurd hle (not_le_of_gt (hr₀_lt s₀))

/-- `2 ^ r` is the least integer `N` such that every `r`-coloring of `[N]` contains a
monochromatic solution to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m` for some `m ≥ 1`. -/
theorem isLeast_arbitraryMThreshold (r : ℕ) :
    IsLeast {N : ℕ | ∀ c : ↥(Finset.Icc 1 N) → Fin r, ∃ m : ℕ, 1 ≤ m ∧ HasMonoBalancedSchur c m}
      (2 ^ r) := by
  refine ⟨exists_monoBalancedSchur_two_pow r, fun N hN ↦ ?_⟩
  by_contra hlt
  obtain ⟨c, hc⟩ :=
    exists_coloring_forall_not_hasMonoBalancedSchur_of_lt_two_pow (Nat.lt_of_not_ge hlt)
  obtain ⟨m, _, hm⟩ := hN c
  exact hc m hm

/-- Uniform exponential lower bound on balanced Schur numbers: for every `m ≥ 1` and `r : ℕ`,
`2 ^ r ≤ S_m(r)`. -/
theorem two_pow_le_balancedSchurNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    2 ^ r ≤ balancedSchurNumber m r := by
  refine (isLeast_arbitraryMThreshold r).2 fun c ↦ ⟨m, hm, ?_⟩
  exact hasMonoBalancedSchur_iff.mpr
    (forcesMonoSchurEq_iff.mp
      (forcesMonoBalancedSchur_iff.mp (forcesMonoBalancedSchur_balancedSchurNumber hm r)) c)

end Papers.arxiv_2605_15147

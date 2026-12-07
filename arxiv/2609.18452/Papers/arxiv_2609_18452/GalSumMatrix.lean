module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.FieldTheory.Finite.IrreducibleCount
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Content

/-!
# Gál Sum Definitions, Tensor Factorization, and 2×2 $\ell^p \to \ell^{p'}$ Norm Bounds

Defines the polynomial Gál sums `galSum` ($S$) and `galSumSigma` ($S_\sigma$) and extremal
functions `gammaSup`, `gammaSupSqf`, `gammaSupSqfSigma` from Section 3 of Hossain
(`arXiv:2609.18452v3`), proves prime-indicator injectivity and the prime-factor product identities
for $\sqrt{|(A, B)| / |[A, B]|}$ and $(|(A, B)| / |[A, B]|)^\sigma$ on monic squarefree
polynomials, establishes the tensorized $2 \times 2$ $\ell^p \to \ell^{p'}$ operator norm and
bilinear bounds (`tensor_lp_lqp_norm_le`, `tensor_bilinear_le`) consumed by `GalSumUpper.lean`,
and provides elementary iterated-logarithm, harmonic-sum, and binomial-tail helpers
(`exists_large_N`, `log_le_two_sqrt`, `sum_Icc_inv_le_log_add_one`, `log_add_two_le_sum_Icc_inv`,
`sum_Icc_inv_sq_le_two`, `sum_Icc_log_div_sq_le_four`, `sum_choose_le_exp`) shared across the
Section 3 resonator modules.
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

/-! ### 1. Gál Sum, Extremal Functions, and Squarefree Factorization -/

/-- The polynomial Gál sum `S(M) = ∑_{A, B ∈ M} √(|(A, B)| / |[A, B]|)` over a field `F`. -/
noncomputable def galSum {F : Type*} [Field F] (M : Finset F[X]) : ℝ := by
  classical
  exact ∑ A ∈ M, ∑ B ∈ M,
    Real.sqrt ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ))

/-- The generalized polynomial Gál sum
`S_σ(M) = ∑_{A, B ∈ M} (|(A, B)| / |[A, B]|)^σ` from Section 3 of `arXiv:2609.18452v3`. -/
noncomputable def galSumSigma {F : Type*} [Field F] (σ : ℝ) (M : Finset F[X]) : ℝ := by
  classical
  exact ∑ A ∈ M, ∑ B ∈ M,
    ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)) ^ σ

/-- Extremal Gál sum ratio `Γ(N)` over families of `N` monic polynomials in `F[X]`. -/
@[expose] noncomputable def gammaSup (F : Type*) [Field F] (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic) ∧ M.card = N ∧ x = galSum M / (N : ℝ)}

/-- Definitional unfolding of `gammaSup`. -/
theorem gammaSup_def (F : Type*) [Field F] (N : ℕ) :
    gammaSup F N = sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic) ∧
      M.card = N ∧ x = galSum M / (N : ℝ)} := rfl

/-- Extremal Gál sum ratio over families of `N` monic squarefree polynomials in `F[X]`. -/
@[expose] noncomputable def gammaSupSqf (F : Type*) [Field F] (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧
    M.card = N ∧ x = galSum M / (N : ℝ)}

/-- Definitional unfolding of `gammaSupSqf`. -/
theorem gammaSupSqf_def (F : Type*) [Field F] (N : ℕ) :
    gammaSupSqf F N = sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧
      M.card = N ∧ x = galSum M / (N : ℝ)} := rfl

/-- Extremal generalized Gál sum ratio over families of `N` monic squarefree polynomials
in `F[X]`. -/
@[expose] noncomputable def gammaSupSqfSigma (F : Type*) [Field F] (σ : ℝ) (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧
    M.card = N ∧ x = galSumSigma σ M / (N : ℝ)}

/-- Definitional unfolding of `gammaSupSqfSigma`. -/
theorem gammaSupSqfSigma_def (F : Type*) [Field F] (σ : ℝ) (N : ℕ) :
    gammaSupSqfSigma F σ N = sSup {x : ℝ | ∃ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧
      M.card = N ∧ x = galSumSigma σ M / (N : ℝ)} := rfl

private lemma assoc_gcd_inst {R : Type*} [CommRing R] [IsDomain R] (i₁ i₂ : GCDMonoid R) (A B : R) :
    Associated (@gcd R _ i₁ A B) (@gcd R _ i₂ A B) :=
  associated_of_dvd_dvd
    (@dvd_gcd R _ i₂ _ _ _ (@gcd_dvd_left R _ i₁ A B) (@gcd_dvd_right R _ i₁ A B))
    (@dvd_gcd R _ i₁ _ _ _ (@gcd_dvd_left R _ i₂ A B) (@gcd_dvd_right R _ i₂ A B))

private lemma assoc_lcm_inst {R : Type*} [CommRing R] [IsDomain R] (i₁ i₂ : GCDMonoid R) (A B : R) :
    Associated (@lcm R _ i₁ A B) (@lcm R _ i₂ A B) :=
  associated_of_dvd_dvd
    (@lcm_dvd R _ i₁ _ _ _ (@dvd_lcm_left R _ i₂ A B) (@dvd_lcm_right R _ i₂ A B))
    (@lcm_dvd R _ i₂ _ _ _ (@dvd_lcm_left R _ i₁ A B) (@dvd_lcm_right R _ i₁ A B))

/-- Unfolding identity for `galSum` with respect to any `GCDMonoid F[X]` instance. -/
theorem galSum_def {F : Type*} [Field F] [inst : GCDMonoid F[X]] (M : Finset F[X]) :
    galSum M = ∑ A ∈ M, ∑ B ∈ M,
      Real.sqrt ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)) := by
  classical
  unfold galSum
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Polynomial.polyNorm_associated (assoc_gcd_inst _ inst A B),
    Polynomial.polyNorm_associated (assoc_lcm_inst _ inst A B)]

/-- `galSum M` is always nonnegative. -/
theorem galSum_nonneg {F : Type*} [Field F] (M : Finset F[X]) : 0 ≤ galSum M := by
  classical
  rw [galSum_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- The Gál sum of the empty set is `0`. -/
@[simp] theorem galSum_empty {F : Type*} [Field F] : galSum (∅ : Finset F[X]) = 0 := by
  classical simp [galSum_def]

/-- The Gál sum of a nonzero singleton `{A}` over a finite field `F` equals `1`. -/
theorem galSum_singleton {F : Type*} [Field F] [Finite F] {A : F[X]} (hA : A ≠ 0) :
    galSum ({A} : Finset F[X]) = 1 := by
  classical
  rw [galSum_def, Finset.sum_singleton, Finset.sum_singleton,
    Polynomial.polyNorm_associated
      (associated_of_dvd_dvd (gcd_dvd_left A A) (dvd_gcd dvd_rfl dvd_rfl)),
    Polynomial.polyNorm_associated
      (associated_of_dvd_dvd (lcm_dvd dvd_rfl dvd_rfl) (dvd_lcm_left A A))]
  have hpos : (0 : ℝ) < (Polynomial.polyNorm A : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hA
  rw [div_self hpos.ne', Real.sqrt_one]

/-- Monotonicity of `galSum` under finset inclusion. -/
theorem galSum_mono {F : Type*} [Field F] {M₁ M₂ : Finset F[X]} (h : M₁ ⊆ M₂) :
    galSum M₁ ≤ galSum M₂ := by
  classical
  rw [galSum_def, galSum_def]
  exact (Finset.sum_le_sum_of_subset_of_nonneg h
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _).trans
    (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.sqrt_nonneg _)

/-- Unfolding identity for `galSumSigma` with respect to any `GCDMonoid F[X]` instance. -/
theorem galSumSigma_def {F : Type*} [Field F] [inst : GCDMonoid F[X]]
    (σ : ℝ) (M : Finset F[X]) :
    galSumSigma σ M = ∑ A ∈ M, ∑ B ∈ M,
      ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)) ^ σ := by
  classical
  unfold galSumSigma
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Polynomial.polyNorm_associated (assoc_gcd_inst _ inst A B),
    Polynomial.polyNorm_associated (assoc_lcm_inst _ inst A B)]

/-- At `σ = 1 / 2`, the generalized Gál sum `galSumSigma (1 / 2) M` equals `galSum M`. -/
theorem galSumSigma_half {F : Type*} [Field F] (M : Finset F[X]) :
    galSumSigma (1 / 2) M = galSum M := by
  classical
  rw [galSumSigma_def, galSum_def]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Real.sqrt_eq_rpow]

/-- `galSumSigma σ M` is always nonnegative. -/
theorem galSumSigma_nonneg {F : Type*} [Field F] (σ : ℝ) (M : Finset F[X]) :
    0 ≤ galSumSigma σ M := by
  classical
  rw [galSumSigma_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

/-- The generalized Gál sum of the empty set is `0`. -/
@[simp] theorem galSumSigma_empty {F : Type*} [Field F] (σ : ℝ) :
    galSumSigma σ (∅ : Finset F[X]) = 0 := by
  classical simp [galSumSigma_def]

/-- Monotonicity of `galSumSigma σ` under finset inclusion. -/
theorem galSumSigma_mono {F : Type*} [Field F] (σ : ℝ) {M₁ M₂ : Finset F[X]} (h : M₁ ⊆ M₂) :
    galSumSigma σ M₁ ≤ galSumSigma σ M₂ := by
  classical
  rw [galSumSigma_def, galSumSigma_def]
  exact (Finset.sum_le_sum_of_subset_of_nonneg h
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _).trans
    (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)

/-- For nonzero polynomials over a finite field, `galSumSigma σ M` is antitone in `σ`
because `0 < |(A, B)| / |[A, B]| ≤ 1`. -/
theorem galSumSigma_anti_sigma {F : Type*} [Field F] [Finite F] {M : Finset F[X]}
    (hM : ∀ A ∈ M, A ≠ 0) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    galSumSigma σ₂ M ≤ galSumSigma σ₁ M := by
  classical
  rw [galSumSigma_def, galSumSigma_def]
  refine Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ ?_
  have hA0 := hM A hA
  have hB0 := hM B hB
  have hg0 : gcd A B ≠ 0 := fun h0 ↦ hA0 (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left A B))
  have hl0 : lcm A B ≠ 0 := fun h0 ↦
    mul_ne_zero hA0 hB0 ((gcd_mul_lcm A B).eq_zero_iff.mp (by simp [h0]))
  have hg_pos : (0 : ℝ) < (Polynomial.polyNorm (gcd A B) : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hg0
  have hl_pos : (0 : ℝ) < (Polynomial.polyNorm (lcm A B) : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hl0
  have hnorm : Polynomial.polyNorm (gcd A B) ≤ Polynomial.polyNorm (lcm A B) := by
    rw [Polynomial.polyNorm_of_ne_zero hg0, Polynomial.polyNorm_of_ne_zero hl0]
    exact Nat.pow_le_pow_right Nat.card_pos
      (Polynomial.natDegree_le_of_dvd ((gcd_dvd_left A B).trans (dvd_lcm_left A B)) hl0)
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hg_pos hl_pos)
    ((div_le_one hl_pos).mpr (by exact_mod_cast hnorm)) hσ

/-- Every monic squarefree polynomial whose monic irreducible factors lie in a finset `S` of monic
irreducibles equals the product of the elements of `S` dividing it. -/
theorem monic_squarefree_eq_prod_filter_dvd {F : Type*} [Field F] {S : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {A : F[X]} (hAm : A.Monic) (hAs : Squarefree A)
    (hAfac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S)
    [DecidablePred (· ∣ A)] : A = ∏ P ∈ S.filter (· ∣ A), P := by
  classical
  have hnf_eq : UniqueFactorizationMonoid.normalizedFactors A = (S.filter (· ∣ A)).val := by
    refine (Multiset.Nodup.ext
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hAm.ne_zero).mp hAs)
      (S.filter (· ∣ A)).nodup).mpr fun P ↦ ?_
    rw [Polynomial.mem_normalizedFactors_iff hAm.ne_zero, Finset.mem_val, Finset.mem_filter]
    exact ⟨fun ⟨hi, hm, hd⟩ ↦ ⟨hAfac P hm hi hd, hd⟩,
      fun ⟨hPS, hd⟩ ↦ ⟨(hS P hPS).2, (hS P hPS).1, hd⟩⟩
  have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors A
  rw [hAm.leadingCoeff, map_one, one_mul, hnf_eq] at hprod
  simpa [Finset.prod_eq_multiset_prod] using hprod.symm

/-- The divisibility indicator `A ↦ (P ↦ decide (P ∣ A))` is injective on monic squarefree
polynomials whose monic irreducible factors lie in `S`. -/
theorem sqf_dvd_indicator_injective {F : Type*} [Field F]
    {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    [∀ P A : F[X], Decidable (P ∣ A)] :
    Set.InjOn (fun A (P : S) ↦ decide (P.1 ∣ A))
      {A : F[X] | A.Monic ∧ Squarefree A ∧
        ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S} := by
  intro A hA B hB hEq
  rw [monic_squarefree_eq_prod_filter_dvd hS hA.1 hA.2.1 hA.2.2,
    monic_squarefree_eq_prod_filter_dvd hS hB.1 hB.2.1 hB.2.2]
  congr 1; ext P; simp only [Finset.mem_filter, and_congr_right_iff]
  intro hPS; simpa only [decide_eq_decide] using congrFun hEq ⟨P, hPS⟩

private lemma polyNorm_prod {F : Type*} [Field F] {ι : Type*} (s : Finset ι) (f : ι → F[X]) :
    Polynomial.polyNorm (∏ i ∈ s, f i) = ∏ i ∈ s, Polynomial.polyNorm (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, polyNorm_mul, ih]

private lemma sqrt_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Prime-factor product identity for `√(|(A, B)| / |[A, B]|)` when `A` and `B` are monic
squarefree polynomials whose irreducible factors lie in `S`. -/
theorem sqrt_polyNorm_gcd_div_lcm_eq_prod {F : Type*} [Field F] [Finite F] [GCDMonoid F[X]]
    {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    {A B : F[X]} (hAm : A.Monic) (hAs : Squarefree A)
    (hAfac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S)
    (hBm : B.Monic) (hBs : Squarefree B)
    (hBfac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ B → P ∈ S)
    [∀ P : F[X], Decidable (P ∣ A ↔ P ∣ B)] :
    Real.sqrt ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)) =
      ∏ P ∈ S, if (P ∣ A ↔ P ∣ B) then (1 : ℝ) else
        (Polynomial.polyNorm P : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let SA := S.filter (· ∣ A); let SB := S.filter (· ∣ B)
  have hGL : (∏ P ∈ SA ∩ SB, P) * (∏ P ∈ SA ∪ SB, P) = A * B := by
    rw [monic_squarefree_eq_prod_filter_dvd hS hAm hAs hAfac,
      monic_squarefree_eq_prod_filter_dvd hS hBm hBs hBfac, mul_comm]
    exact Finset.prod_union_inter
  have hg_ne : gcd A B ≠ 0 := fun h0 ↦ hAm.ne_zero (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left A B))
  have hgn_eq : normalize (gcd A B) = ∏ P ∈ SA ∩ SB, P := by
    rw [monic_squarefree_eq_prod_filter_dvd hS (Polynomial.monic_normalize hg_ne)
      (hAs.squarefree_of_dvd ((normalize_associated _).dvd.trans (gcd_dvd_left A B)))
      (fun P hPm hPi hPd ↦ hAfac P hPm hPi ((dvd_normalize_iff.mp hPd).trans (gcd_dvd_left A B)))]
    congr 1; ext P
    simp only [SA, SB, Finset.mem_filter, Finset.mem_inter, dvd_normalize_iff, dvd_gcd_iff]; tauto
  have hG_assoc : Associated (gcd A B) (∏ P ∈ SA ∩ SB, P) := hgn_eq ▸ (normalize_associated _).symm
  have hL_assoc : Associated (lcm A B) (∏ P ∈ SA ∪ SB, P) :=
    (hGL ▸ gcd_mul_lcm A B).of_mul_left hG_assoc hg_ne
  have hne : (∏ P ∈ SA ∩ SB, (Polynomial.polyNorm P : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P hP ↦ by
      exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr
        (hS P (Finset.mem_filter.mp (Finset.mem_inter.mp hP).1).1).1.ne_zero).ne'
  have hsub : SA ∩ SB ⊆ SA ∪ SB := Finset.inter_subset_left.trans Finset.subset_union_left
  have hset : (SA ∪ SB) \ (SA ∩ SB) = S.filter (fun P ↦ ¬(P ∣ A ↔ P ∣ B)) := by
    ext P
    simp only [SA, SB, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [Polynomial.polyNorm_associated hG_assoc, Polynomial.polyNorm_associated hL_assoc,
    polyNorm_prod, polyNorm_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_sdiff hsub,
    mul_comm (∏ P ∈ (SA ∪ SB) \ (SA ∩ SB), _), div_mul_eq_div_div, div_self hne, one_div,
    ← Finset.prod_inv_distrib, sqrt_prod_nonneg _ _ (fun _ _ ↦ by positivity), hset,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun P hPS ↦ ?_
  by_cases hiff : P ∣ A ↔ P ∣ B
  · simp only [hiff, not_true_eq_false, ↓reduceIte]
  · simp only [hiff, not_false_eq_true, ↓reduceIte]
    have hPpos : (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := by
      exact_mod_cast Polynomial.polyNorm_pos_iff.mpr (hS P hPS).1.ne_zero
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hPpos.le, ← Real.rpow_neg hPpos.le]

private lemma rpow_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (σ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ σ = ∏ i ∈ s, (f i) ^ σ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Prime-factor product identity for `(|(A, B)| / |[A, B]|)^σ` when `A` and `B` are monic
squarefree polynomials whose irreducible factors lie in `S`. -/
theorem rpow_polyNorm_gcd_div_lcm_eq_prod {F : Type*} [Field F] [Finite F] [GCDMonoid F[X]]
    {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    {A B : F[X]} (hAm : A.Monic) (hAs : Squarefree A)
    (hAfac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S)
    (hBm : B.Monic) (hBs : Squarefree B)
    (hBfac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ B → P ∈ S)
    [∀ P : F[X], Decidable (P ∣ A ↔ P ∣ B)] (σ : ℝ) :
    ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)) ^ σ =
      ∏ P ∈ S, if (P ∣ A ↔ P ∣ B) then (1 : ℝ) else (Polynomial.polyNorm P : ℝ) ^ (-σ) := by
  set r : ℝ := (Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_eq : r ^ σ = (Real.sqrt r) ^ (2 * σ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_nn]
    congr 1; ring
  rw [hr_eq, sqrt_polyNorm_gcd_div_lcm_eq_prod hS hAm hAs hAfac hBm hBs hBfac,
    rpow_prod_nonneg S _ (2 * σ) fun P _ ↦ by
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  split_ifs
  · simp
  · rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring

/-! ### 2. Exact Tensor-Product $\ell^p \to \ell^{p'}$ Norm Factorization -/

/-- Exact tensor-product $\ell^p \to \ell^{p'}$ operator-norm factorization for symmetric
product kernels `K(x, y) = ∏ j, (if x j = y j then 1 else t j)` on `(Fin R → Bool)`. -/
theorem tensor_lp_lqp_norm_le {p p' : ℝ} (hp : 0 < p) (hp' : 1 ≤ p') :
    ∀ (R : ℕ) (t C : Fin R → ℝ), (∀ j, 0 ≤ t j) → (∀ j, 0 ≤ C j) →
      (∀ j u₀ u₁, 0 ≤ u₀ → 0 ≤ u₁ →
        ((u₀ + t j * u₁) ^ p' + (t j * u₀ + u₁) ^ p') ^ (1 / p') ≤
          C j * (u₀ ^ p + u₁ ^ p) ^ (1 / p)) →
      ∀ g : (Fin R → Bool) → ℝ, (∀ x, 0 ≤ g x) →
        (∑ x : Fin R → Bool,
            (∑ y : Fin R → Bool,
              (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) * g y) ^ p') ^ (1 / p') ≤
          (∏ j : Fin R, C j) * (∑ x : Fin R → Bool, g x ^ p) ^ (1 / p) := by
  have hp'_pos : 0 < p' := by linarith
  intro R; induction R with
  | zero =>
    intro t C _ _ _ g hg
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp [eq_iff_true_of_subsingleton]
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      Fin.prod_univ_zero, Fin.prod_univ_zero, one_mul, one_mul, ← Real.rpow_mul (hg _),
      ← Real.rpow_mul (hg _), mul_one_div_cancel hp'_pos.ne', mul_one_div_cancel hp.ne',
      Real.rpow_one]
  | succ R ih =>
    intro t C ht hC hstep g hg
    let t' := fun j : Fin R ↦ t j.succ; let C' := fun j : Fin R ↦ C j.succ
    let mk := fun b (x' : Fin R → Bool) ↦ Fin.cons (α := fun _ ↦ Bool) b x'
    let gF := fun x' ↦ g (mk false x'); let gT := fun x' ↦ g (mk true x')
    let K := fun x' y' : Fin R → Bool ↦ ∏ j : Fin R, if x' j = y' j then (1 : ℝ) else t' j
    let hF := fun x' ↦ ∑ y', K x' y' * gF y'; let hT := fun x' ↦ ∑ y', K x' y' * gT y'
    have hK_nn : ∀ x' y', 0 ≤ K x' y' := fun _ _ ↦
      Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact zero_le_one; exact ht j.succ]
    have hhF_nn : ∀ x', 0 ≤ hF x' := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hK_nn _ _) (hg _)
    have hhT_nn : ∀ x', 0 ≤ hT x' := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hK_nn _ _) (hg _)
    have hsum_split : ∀ F : (Fin (R + 1) → Bool) → ℝ,
        ∑ x : Fin (R + 1) → Bool, F x =
          (∑ x', F (mk false x')) + (∑ x', F (mk true x')) := fun F ↦ by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (R + 1) ↦ Bool)),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
    have hinner : ∀ (a : Bool) (x' : Fin R → Bool),
        (∑ y : Fin (R + 1) → Bool,
          (∏ j : Fin (R + 1), if mk a x' j = y j then (1 : ℝ) else t j) * g y) =
          (if a = false then 1 else t 0) * hF x' + (if a = true then 1 else t 0) * hT x' := by
      intro a x'; rw [hsum_split]
      have hterm : ∀ b y', (∏ j, if mk a x' j = mk b y' j then (1 : ℝ) else t j) * g (mk b y') =
          (if a = b then 1 else t 0) * (K x' y' * g (mk b y')) := fun b y' ↦ by
        rw [Fin.prod_univ_succ, mul_assoc]; simp [mk, K, t']
      simp only [hterm, ← Finset.mul_sum, hF, hT, gF, gT]
    let u₀ : ℝ := (∑ x', hF x' ^ p') ^ (1 / p'); let u₁ : ℝ := (∑ x', hT x' ^ p') ^ (1 / p')
    have hu₀ : 0 ≤ u₀ :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hhF_nn _) _) _
    have hu₁ : 0 ≤ u₁ :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hhT_nn _) _) _
    have htri : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ∑ x', (a * hF x' + b * hT x') ^ p' ≤ (a * u₀ + b * u₁) ^ p' := fun a b ha hb ↦ by
      have hsc : ∀ c (hc : 0 ≤ c) (f : (Fin R → Bool) → ℝ) (hf : ∀ x', 0 ≤ f x'),
          (∑ x', (c * f x') ^ p') ^ (1 / p') = c * (∑ x', f x' ^ p') ^ (1 / p') := by
        intro c hc f hf
        rw [show ∑ x', (c * f x') ^ p' = c ^ p' * ∑ x', f x' ^ p' by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ Real.mul_rpow hc (hf x'),
          Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x' _ ↦ Real.rpow_nonneg (hf x') _),
          ← Real.rpow_mul hc, mul_one_div_cancel hp'_pos.ne', Real.rpow_one]
      have hle := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x' ↦ a * hF x')
        (g := fun x' ↦ b * hT x') hp' (fun x' _ ↦ mul_nonneg ha (hhF_nn x'))
        (fun x' _ ↦ mul_nonneg hb (hhT_nn x'))
      rw [hsc a ha hF hhF_nn, hsc b hb hT hhT_nn] at hle
      have hnn : 0 ≤ ∑ x', (a * hF x' + b * hT x') ^ p' := Finset.sum_nonneg fun x' _ ↦
        Real.rpow_nonneg (add_nonneg (mul_nonneg ha (hhF_nn x')) (mul_nonneg hb (hhT_nn x'))) _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hp'_pos.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp'_pos.ne', Real.rpow_one] at hpow
    have hsum_le : ∑ x : Fin (R + 1) → Bool,
        (∑ y, (∏ j, if x j = y j then (1 : ℝ) else t j) * g y) ^ p' ≤
        (u₀ + t 0 * u₁) ^ p' + (t 0 * u₀ + u₁) ^ p' := by
      rw [hsum_split,
        Finset.sum_congr rfl fun x' _ ↦ show (∑ y, (∏ j, if mk false x' j = y j then (1 : ℝ) else
          t j) * g y) ^ p' = (1 * hF x' + t 0 * hT x') ^ p' by rw [hinner false x']; simp,
        Finset.sum_congr rfl fun x' _ ↦ show (∑ y, (∏ j, if mk true x' j = y j then (1 : ℝ) else
          t j) * g y) ^ p' = (t 0 * hF x' + 1 * hT x') ^ p' by rw [hinner true x']; simp]
      simpa only [one_mul] using add_le_add (htri 1 (t 0) zero_le_one (ht 0))
        (htri (t 0) 1 (ht 0) zero_le_one)
    have hP_nn : 0 ≤ ∏ j : Fin R, C' j := Finset.prod_nonneg fun j _ ↦ hC j.succ
    have hlift : ∀ (f : (Fin R → Bool) → ℝ) (hf : ∀ x', 0 ≤ f x'),
        ((∑ x', (∑ y', K x' y' * f y') ^ p') ^ (1 / p')) ^ p ≤
          (∏ j, C' j) ^ p * ∑ x', f x' ^ p := fun f hf ↦ by
      have hs : 0 ≤ ∑ x', f x' ^ p := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hf _) _
      have h := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun x' _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (hK_nn x' y') (hf y')) _) _)
        (ih t' C' (fun j ↦ ht j.succ) (fun j ↦ hC j.succ) (fun j ↦ hstep j.succ) f hf) hp.le
      rwa [Real.mul_rpow hP_nn (Real.rpow_nonneg hs _),
        ← Real.rpow_mul hs, one_div_mul_cancel hp.ne', Real.rpow_one] at h
    have hup_le : u₀ ^ p + u₁ ^ p ≤ (∏ j, C' j) ^ p * ((∑ x', gF x' ^ p) + (∑ x', gT x' ^ p)) := by
      linarith [hlift gF (fun _ ↦ hg _), hlift gT (fun _ ↦ hg _)]
    calc _ ≤ ((u₀ + t 0 * u₁) ^ p' + (t 0 * u₀ + u₁) ^ p') ^ (1 / p') :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ by
              split_ifs <;> [exact zero_le_one; exact ht j]) (hg y)) _) hsum_le (by positivity)
      _ ≤ C 0 * (u₀ ^ p + u₁ ^ p) ^ (1 / p) := hstep 0 u₀ u₁ hu₀ hu₁
      _ ≤ C 0 * ((∏ j, C' j) ^ p * ((∑ x', gF x' ^ p) + (∑ x', gT x' ^ p))) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg hu₀ _) (Real.rpow_nonneg hu₁ _)) hup_le (by positivity))
            (hC 0)
      _ = (∏ j : Fin (R + 1), C j) * (∑ x : Fin (R + 1) → Bool, g x ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hP_nn _)
            (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hg _) _)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hg _) _)),
            ← Real.rpow_mul hP_nn, mul_one_div_cancel hp.ne', Real.rpow_one,
            ← mul_assoc, ← Fin.prod_univ_succ, hsum_split (fun x ↦ g x ^ p)]

/-- Bilinear form bound obtained by combining `tensor_lp_lqp_norm_le` with Hölder's inequality. -/
theorem tensor_bilinear_le {p p' : ℝ} (hpq : p.HolderConjugate p')
    {R : ℕ} (t C : Fin R → ℝ) (ht : ∀ j, 0 ≤ t j) (hC : ∀ j, 0 ≤ C j)
    (hstep : ∀ j u₀ u₁, 0 ≤ u₀ → 0 ≤ u₁ →
      ((u₀ + t j * u₁) ^ p' + (t j * u₀ + u₁) ^ p') ^ (1 / p') ≤
        C j * (u₀ ^ p + u₁ ^ p) ^ (1 / p))
    (g : (Fin R → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : Fin R → Bool, ∑ y : Fin R → Bool,
        g x * g y * (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) ≤
      (∏ j : Fin R, C j) * (∑ x : Fin R → Bool, g x ^ p) ^ (2 / p) := by
  let Tg := fun x : Fin R → Bool ↦
    ∑ y : Fin R → Bool, (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) * g y
  have hTg_nn : ∀ x, 0 ≤ Tg x := fun _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact zero_le_one; exact ht j]) (hg y)
  rw [show ∑ x, ∑ y, g x * g y * (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) =
      ∑ x, g x * Tg x from Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
  have hS_nn : 0 ≤ ∑ x : Fin R → Bool, g x ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hg _) _
  have hp_pos : 0 < p := hpq.pos
  calc ∑ x, g x * Tg x
      ≤ (∑ x, g x ^ p) ^ (1 / p) * (∑ x, Tg x ^ p') ^ (1 / p') :=
        Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq
          (fun x _ ↦ hg x) (fun x _ ↦ hTg_nn x)
    _ ≤ (∑ x, g x ^ p) ^ (1 / p) * ((∏ j, C j) * (∑ x, g x ^ p) ^ (1 / p)) := by
        gcongr; exact tensor_lp_lqp_norm_le hp_pos
          (Real.holderConjugate_iff.mp hpq.symm).1.le R t C ht hC hstep g hg
    _ = (∏ j, C j) * (∑ x, g x ^ p) ^ (2 / p) := by
        rw [show (∑ x, g x ^ p) ^ (1 / p) * ((∏ j, C j) * (∑ x, g x ^ p) ^ (1 / p)) =
            (∏ j, C j) * ((∑ x, g x ^ p) ^ (1 / p) * (∑ x, g x ^ p) ^ (1 / p)) by ring,
          ← Real.rpow_add' hS_nn (by positivity)]; congr 2; ring

/-- Indicator specialization of `tensor_bilinear_le` to a subset `E ⊆ (Fin R → Bool)`. -/
theorem tensor_indicator_sum_le {p p' : ℝ} (hpq : p.HolderConjugate p')
    {R : ℕ} (t C : Fin R → ℝ) (ht : ∀ j, 0 ≤ t j) (hC : ∀ j, 0 ≤ C j)
    (hstep : ∀ j u₀ u₁, 0 ≤ u₀ → 0 ≤ u₁ →
      ((u₀ + t j * u₁) ^ p' + (t j * u₀ + u₁) ^ p') ^ (1 / p') ≤
        C j * (u₀ ^ p + u₁ ^ p) ^ (1 / p))
    (E : Finset (Fin R → Bool)) :
    ∑ x ∈ E, ∑ y ∈ E, (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) ≤
      (∏ j : Fin R, C j) * (E.card : ℝ) ^ (2 / p) := by
  classical
  let g : (Fin R → Bool) → ℝ := fun x ↦ if x ∈ E then 1 else 0
  have hbil := tensor_bilinear_le hpq t C ht hC hstep g
    (fun x ↦ by dsimp [g]; split_ifs <;> norm_num)
  rw [show ∑ x : Fin R → Bool, ∑ y : Fin R → Bool,
      g x * g y * (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) =
      ∑ x ∈ E, ∑ y ∈ E, (∏ j : Fin R, if x j = y j then (1 : ℝ) else t j) by
        rw [← Finset.sum_subset (Finset.subset_univ E) (fun x _ hx ↦ by simp [g, hx])]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ E) (fun y _ hy ↦ by simp [g, hy])]
        exact Finset.sum_congr rfl fun y hy ↦ by simp [g, hx, hy],
    show ∑ x : Fin R → Bool, g x ^ p = (E.card : ℝ) by
      rw [← Finset.sum_subset (Finset.subset_univ E)
        (fun x _ hx ↦ by simp [g, hx, Real.zero_rpow hpq.pos.ne']),
        Finset.sum_congr rfl fun x hx ↦ show g x ^ p = 1 by simp [g, hx]]; simp] at hbil
  exact hbil

/-! ### 3. Trivial and Sharp 2×2 Matrix $\ell^p \to \ell^{p'}$ Bounds -/

private lemma rpow_add_rpow_inv_le_of_le {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hrs : r ≤ s) : (a ^ s + b ^ s) ^ (1 / s) ≤ (a ^ r + b ^ r) ^ (1 / r) := by
  have hs : 0 < s := hr.trans_le hrs
  have h1 := Real.rpow_add_le_add_rpow (Real.rpow_nonneg ha s) (Real.rpow_nonneg hb s)
    (by positivity : (0 : ℝ) ≤ r / s) ((div_le_one hs).mpr hrs)
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_div_cancel₀ _ hs.ne'] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / r)
  rwa [← Real.rpow_mul (by positivity), show r / s * (1 / r) = 1 / s by field_simp] at h2

/-- Universal 2×2 matrix $\ell^p \to \ell^{p'}$ operator-norm bound `C(t) = exp t` for all `t ≥ 0`
and all `0 < δ < 1`, where `p = 2 / (1 + δ)` and `p' = 2 / (1 - δ)`. -/
theorem twoByTwo_lp_lqp_le_exp {δ t : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ht : 0 ≤ t)
    {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) :
    ((u₀ + t * u₁) ^ (2 / (1 - δ)) + (t * u₀ + u₁) ^ (2 / (1 - δ))) ^ (1 / (2 / (1 - δ))) ≤
      Real.exp t * (u₀ ^ (2 / (1 + δ)) + u₁ ^ (2 / (1 + δ))) ^ (1 / (2 / (1 + δ))) := by
  have hp_le2 : 2 / (1 + δ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2_le_p' : (2 : ℝ) ≤ 2 / (1 - δ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hsq : (u₀ + t * u₁) ^ (2 : ℝ) + (t * u₀ + u₁) ^ (2 : ℝ) ≤
      ((1 + t) ^ (2 : ℝ)) * (u₀ ^ (2 : ℝ) + u₁ ^ (2 : ℝ)) := by
    norm_cast; nlinarith [sq_nonneg (u₀ - u₁)]
  calc _ ≤ ((u₀ + t * u₁) ^ (2 : ℝ) + (t * u₀ + u₁) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        rpow_add_rpow_inv_le_of_le (by positivity) (by positivity) two_pos h2_le_p'
    _ ≤ ((1 + t) ^ (2 : ℝ) * (u₀ ^ (2 : ℝ) + u₁ ^ (2 : ℝ))) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsq (by positivity)
    _ = (1 + t) * (u₀ ^ (2 : ℝ) + u₁ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]; norm_num
    _ ≤ Real.exp t * (u₀ ^ (2 / (1 + δ)) + u₁ ^ (2 / (1 + δ))) ^ (1 / (2 / (1 + δ))) :=
        mul_le_mul (by linarith [Real.add_one_le_exp t])
          (rpow_add_rpow_inv_le_of_le hu₀ hu₁ (by positivity) hp_le2)
          (by positivity) (Real.exp_pos t).le

private lemma one_add_rpow_le_quadratic {s r : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hr₀ : 2 ≤ r) (hr₁ : r ≤ 5 / 2) : (1 + s) ^ r ≤ 1 + r * s + 3 * s ^ 2 := by
  set α : ℝ := r - 2; have hα₀ : 0 ≤ α := by linarith
  have hbern : (1 + s) ^ α ≤ 1 + α * s := by
    rcases eq_or_lt_of_le hα₀ with hα0 | hαpos
    · simp [← hα0]
    · have hhc : (1 / α).HolderConjugate (1 / (1 - α)) :=
        Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hαpos]; linarith,
          by field_simp [hαpos.ne', (by linarith : 1 - α ≠ 0)]; ring⟩
      have hy := Real.young_inequality_of_nonneg (a := (1 + s) ^ α) (b := 1) (by positivity)
        zero_le_one hhc
      rw [mul_one, ← Real.rpow_mul (by linarith), mul_one_div_cancel hαpos.ne', Real.rpow_one,
        Real.one_rpow, show (1 + s) / (1 / α) = α * (1 + s) by field_simp,
        show 1 / (1 / (1 - α)) = 1 - α by field_simp] at hy; linarith
  rw [show r = (2 : ℝ) + α by ring, Real.rpow_add (by linarith),
    show (1 + s) ^ (2 : ℝ) = (1 + s) ^ 2 by norm_cast]
  exact (mul_le_mul_of_nonneg_left hbern (sq_nonneg _)).trans
    (by nlinarith [sq_nonneg s, mul_nonneg hα₀ (sq_nonneg s)])

private lemma exp_neg_le_one_sub_add_half_sq {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x * x / 2 - Real.exp (-x)
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (by fun_prop) fun x _ ↦ by
      have hd : HasDerivAt f (-1 + x + Real.exp (-x)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t * t / 2) (-1 + x) x := by
          convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
            (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2) using 1
          · funext t; rfl
          · simp
        convert h1.sub (hasDerivAt_neg x).exp using 1; ring
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-x)]
  have h0 : f 0 ≤ f z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp [f] at h0; norm_num at h0; nlinarith [sq z]

private lemma log_one_add_ge_div {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + y)⁻¹ by positivity)
  rw [Real.log_inv] at h1; linarith [show 1 - (1 + y)⁻¹ = y / (1 + y) by field_simp; ring]

private lemma one_sub_exp_neg_ge_div {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  rw [Real.exp_neg]; linarith [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]

private lemma linear_sub_rpow_le_cubic {δ p p' t c k u : ℝ} (hp : p = 2 / (1 + δ))
    (hp' : p' = 2 / (1 - δ)) (hδ₀ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (ht₀ : 0 < t)
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hck : c ≤ k) (hu : 0 ≤ u) :
    k * t * u - c * u ^ p ≤ ((k / c) ^ 3 / 2) * t ^ p' := by
  have hk₀ : 0 < k := hc₀.trans_le hck
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hp_ge1 : 1 ≤ p := by rw [hp, le_div_iff₀ (by linarith)]; linarith
  have hp'_gt2 : 2 < p' := by rw [hp', lt_div_iff₀ (by linarith)]; linarith
  have hp'_le3 : p' ≤ 3 := by rw [hp', div_le_iff₀ (by linarith)]; linarith
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by rw [hp, one_lt_div (by linarith)]; linarith, by rw [hp, hp']; field_simp; ring⟩
  set γ : ℝ := (p * c) ^ (1 / p)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (mul_pos hp_pos hc₀) _
  have hc_le_γ : c ≤ γ :=
    (Real.rpow_one c).symm.trans_le
      ((Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁ (by rw [div_le_one hp_pos]; linarith)).trans
        (Real.rpow_le_rpow hc₀.le (by nlinarith) (by positivity)))
  have hy := Real.young_inequality_of_nonneg (a := γ * u) (b := k * t / γ)
    (mul_nonneg hγ_pos.le hu) (by positivity) hpq
  rw [show γ * u * (k * t / γ) = k * t * u by field_simp, Real.mul_rpow hγ_pos.le hu,
    ← Real.rpow_mul (mul_pos hp_pos hc₀).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
    show p * c * u ^ p / p = c * u ^ p by field_simp] at hy
  have hbound : (k * t / γ) ^ p' / p' ≤ ((k / c) ^ 3 / 2) * t ^ p' := by
    rw [show k * t / γ = (k / γ) * t by ring, Real.mul_rpow (by positivity) ht₀.le,
      show (k / γ) ^ p' * t ^ p' / p' = ((k / γ) ^ p' / p') * t ^ p' by ring]
    gcongr
    calc (k / γ) ^ p' ≤ (k / c) ^ p' := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hk₀.le hc₀ hc_le_γ) (by linarith)
      _ ≤ (k / c) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_div hc₀).mpr hck) hp'_le3
      _ = (k / c) ^ 3 := by norm_cast
  linarith

private lemma twoByTwo_log_split {δ p' t u : ℝ} (hp' : p' = 2 / (1 - δ))
    (hδ₁ : δ < 1) (ht₀ : 0 < t) (hu₀ : 0 ≤ u) :
    (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') ≤
      t * u + (1 / p') * Real.log (1 + (u + t) ^ p') := by
  have hp'_pos : 0 < p' := by rw [hp']; positivity
  have hfac : (1 + t * u) ^ p' + (u + t) ^ p' =
      (1 + t * u) ^ p' * (1 + ((u + t) / (1 + t * u)) ^ p') := by
    rw [mul_add, mul_one, Real.div_rpow (by linarith) (by nlinarith),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by nlinarith) _).ne']
  rw [hfac, Real.log_mul (Real.rpow_pos_of_pos (by nlinarith) _).ne' (by positivity),
    Real.log_rpow (by nlinarith), mul_add, ← mul_assoc, one_div_mul_cancel hp'_pos.ne', one_mul]
  have h1 : Real.log (1 + t * u) ≤ t * u := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t * u by nlinarith)]
  have h2 : Real.log (1 + ((u + t) / (1 + t * u)) ^ p') ≤ Real.log (1 + (u + t) ^ p') :=
    Real.log_le_log (by positivity) (add_le_add_right
      (Real.rpow_le_rpow (by positivity) (div_le_self (by linarith) (by nlinarith)) hp'_pos.le) 1)
  nlinarith [show (0 : ℝ) ≤ 1 / p' by positivity]

private lemma twoByTwo_log_master {δ p p' t u : ℝ} (hp : p = 2 / (1 + δ)) (hp' : p' = 2 / (1 - δ))
    (hδ₁ : δ < 1) (ht₀ : 0 < t) (hu₀ : 0 ≤ u) :
    (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p) ≤
      t * u + ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) -
        (u ^ p - u ^ p') / (p' * (1 + u ^ p)) - δ * Real.log (1 + u ^ p) := by
  have hp'_pos : 0 < p' := by rw [hp']; positivity
  have hsplit := twoByTwo_log_split hp' hδ₁ ht₀ hu₀
  have hinv_diff : 1 / p - 1 / p' = δ := by rw [hp, hp']; field_simp; ring
  have hconc : Real.log (1 + (u + t) ^ p') - Real.log (1 + u ^ p) ≤
      ((u + t) ^ p' - u ^ p) / (1 + u ^ p) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (1 + (u + t) ^ p') / (1 + u ^ p) by positivity),
      show (1 + (u + t) ^ p') / (1 + u ^ p) - 1 =
        ((u + t) ^ p' - u ^ p) / (1 + u ^ p) by field_simp; ring]
  have h1p : (1 / p') * Real.log (1 + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p) =
      (1 / p') * (Real.log (1 + (u + t) ^ p') - Real.log (1 + u ^ p)) -
        δ * Real.log (1 + u ^ p) := by rw [← hinv_diff]; ring
  have hdiv : (1 / p') * (((u + t) ^ p' - u ^ p) / (1 + u ^ p)) =
      ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) -
        (u ^ p - u ^ p') / (p' * (1 + u ^ p)) := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hconc (show (0 : ℝ) ≤ 1 / p' by positivity)]

private lemma twoByTwo_case1 {δ p p' t u M : ℝ} (hp : p = 2 / (1 + δ)) (hp' : p' = 2 / (1 - δ))
    (hδ₀ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (ht₀ : 0 < t) (hu₀ : 0 ≤ u)
    (hM : 1 ≤ M) (huM : u ≤ M * t) (hMt : M * t ≤ 1 / 2) :
    (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p) ≤
      (27 / 2 + (M + 1) ^ 3 / 2) * t ^ p' := by
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hp_ge1 : 1 ≤ p := by rw [hp, le_div_iff₀ (by linarith)]; linarith
  have hp_lt2 : p < 2 := by rw [hp, div_lt_iff₀ (by linarith)]; linarith
  have hp'_gt2 : 2 < p' := by rw [hp', lt_div_iff₀ (by linarith)]; linarith
  have hp'_le3 : p' ≤ 3 := by rw [hp', div_le_iff₀ (by linarith)]; linarith
  have hlog_split := twoByTwo_log_split hp' (by linarith) ht₀ hu₀
  have hup_le : u ^ p ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_ge' hu₀ (by linarith) zero_le_one hp_ge1).trans
      (by rw [Real.rpow_one]; linarith)
  have hlog_sc : (1 / 3) * u ^ p ≤ (1 / p) * Real.log (1 + u ^ p) := by
    have hlog_low : (2 / 3) * u ^ p ≤ Real.log (1 + u ^ p) :=
      (show (2 / 3) * u ^ p ≤ u ^ p / (1 + u ^ p) by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.rpow_nonneg hu₀ p]).trans
        (log_one_add_ge_div (Real.rpow_nonneg hu₀ p))
    have h23 : (1 / 3 : ℝ) ≤ (1 / p) * (2 / 3) := by
      rw [show (1 / p) * (2 / 3) = 2 / (3 * p) by ring, le_div_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right h23 (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_low (by positivity))
  have hlog_hi : (1 / p') * Real.log (1 + (u + t) ^ p') ≤ ((M + 1) ^ 3 / 2) * t ^ p' := by
    have h1 : Real.log (1 + (u + t) ^ p') ≤ (M + 1) ^ 3 * t ^ p' :=
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (u + t) ^ p' by positivity)] :
        _ ≤ (u + t) ^ p').trans
      ((Real.rpow_le_rpow (by linarith) (by linarith) (by linarith) : _ ≤ ((M + 1) * t) ^ p').trans
        (by rw [Real.mul_rpow (by linarith) ht₀.le]; gcongr
            rw [← Real.rpow_natCast (M + 1) 3]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)))
    have hnn : 0 ≤ Real.log (1 + (u + t) ^ p') :=
      Real.log_nonneg (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ u + t) p'])
    exact (mul_le_mul (one_div_le_one_div_of_le two_pos hp'_gt2.le) h1 hnn
      (by norm_num)).trans (by ring_nf; rfl)
  have hy := linear_sub_rpow_le_cubic hp hp' hδ₀ hδ5 ht₀ (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num) (by norm_num : (1 / 3 : ℝ) ≤ 1) hu₀
  norm_num at hy; linarith

private lemma twoByTwo_diff_ut_le {δ p p' t u M : ℝ} (hp' : p' = 2 / (1 - δ))
    (hδ₀ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (ht₀ : 0 < t) (hM : 1 ≤ M) (hMu : M * t < u) (hu₁ : u ≤ 1) :
    ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) ≤ (1 + 3 / (2 * M)) * t * u := by
  have hp'_gt2 : 2 < p' := by rw [hp', lt_div_iff₀ (by linarith)]; linarith
  have hp'_le : p' ≤ 5 / 2 := by rw [hp', div_le_iff₀ (by linarith)]; linarith
  have htu : t < u := by nlinarith
  have hu_pos : 0 < u := ht₀.trans htu
  have h1 : (u + t) ^ p' ≤ u ^ p' * (1 + p' * (t / u) + 3 * (t / u) ^ 2) := by
    rw [show u + t = u * (1 + t / u) by field_simp, Real.mul_rpow hu_pos.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (one_add_rpow_le_quadratic (by positivity) ((div_le_one hu_pos).mpr htu.le)
        hp'_gt2.le hp'_le) (by positivity)
  have hup'_le : u ^ p' ≤ u ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ hp'_gt2.le).trans (by norm_cast)
  have h3 : (u + t) ^ p' - u ^ p' ≤ p' * t * u + 3 * t ^ 2 :=
    (by linarith : (u + t) ^ p' - u ^ p' ≤ u ^ p' * (p' * (t / u) + 3 * (t / u) ^ 2)).trans
      ((mul_le_mul_of_nonneg_right hup'_le (by positivity)).trans (by field_simp; rfl))
  have h5 : (p' * t * u + 3 * t ^ 2) / p' ≤ (1 + 3 / (2 * M)) * t * u := by
    rw [div_le_iff₀ (by linarith)]
    have h3t2 : 3 * t ^ 2 ≤ (3 / M) * t * u := by
      have htM : t ≤ u / M := by rw [le_div_iff₀ (by linarith)]; linarith
      exact (show 3 * t ^ 2 ≤ 3 * t * (u / M) by rw [sq, ← mul_assoc]; gcongr).trans
        (by ring_nf; rfl)
    have h3Mp' : (3 / M) * t * u ≤ (3 / (2 * M)) * t * u * p' := by
      rw [show (3 / M) * t * u = (3 / (2 * M)) * t * u * 2 by ring]
      exact mul_le_mul_of_nonneg_left hp'_gt2.le (by positivity)
    linarith [show (1 + 3 / (2 * M)) * t * u * p' = p' * t * u + (3 / (2 * M)) * t * u * p' by ring]
  exact (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (Real.rpow_le_rpow hu_pos.le (by linarith) (by linarith)))
    (by linarith) (by nlinarith [Real.rpow_nonneg hu_pos.le p])).trans
    ((div_le_div_of_nonneg_right h3 (by linarith)).trans h5)

private lemma rpow_sub_rpow_eq_mul_one_sub_exp {u p p' : ℝ} (hu_pos : 0 < u) :
    u ^ p - u ^ p' = u ^ p * (1 - Real.exp (-((p' - p) * Real.log (1 / u)))) := by
  have hexp : Real.exp (-((p' - p) * Real.log (1 / u))) = u ^ (p' - p) := by
    rw [Real.rpow_def_of_pos hu_pos]; congr 1
    rw [Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub]; ring
  rw [hexp, mul_sub, mul_one, ← Real.rpow_add hu_pos, add_sub_cancel]

private lemma twoByTwo_case2a {δ p p' t u ε₂ : ℝ} (hp : p = 2 / (1 + δ)) (hp' : p' = 2 / (1 - δ))
    (hδ₀ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (ht₀ : 0 < t) (hu_pos : 0 < u) (hu₁ : u ≤ 1) (hε₂₀ : 0 < ε₂)
    (hz : ε₂ < (p' - p) * Real.log (1 / u))
    (hdiff : ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) ≤ 2 * t * u) :
    (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p) ≤
      ((3 / (ε₂ / (5 * (1 + ε₂)))) ^ 3 / 2) * t ^ p' := by
  set α : ℝ := ε₂ / (5 * (1 + ε₂)); set z : ℝ := (p' - p) * Real.log (1 / u)
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hp'_gt2 : 2 < p' := by rw [hp', lt_div_iff₀ (by linarith)]; linarith
  have hp'_le : p' ≤ 5 / 2 := by rw [hp', div_le_iff₀ (by linarith)]; linarith
  have hα₀ : 0 < α := by positivity
  have hα_lt1 : α < 1 := by dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  have hneg_low : α * u ^ p ≤ (u ^ p - u ^ p') / (p' * (1 + u ^ p)) := by
    rw [rpow_sub_rpow_eq_mul_one_sub_exp hu_pos]
    have hexp_low : ε₂ / (1 + ε₂) ≤ 1 - Real.exp (-z) :=
      (one_sub_exp_neg_ge_div hε₂₀.le).trans (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)
    have hden : p' * (1 + u ^ p) ≤ 5 := by
      have : u ^ p ≤ 1 := Real.rpow_le_one hu_pos.le hu₁ hp_pos.le; nlinarith
    have hnum_nn : 0 ≤ u ^ p * (1 - Real.exp (-z)) :=
      mul_nonneg (by positivity) (by linarith [show (0 : ℝ) < ε₂ / (1 + ε₂) by positivity])
    rw [show α * u ^ p = (u ^ p * (ε₂ / (1 + ε₂))) / 5 by
      have : 1 + ε₂ ≠ 0 := by linarith
      dsimp [α]; field_simp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_low (by positivity))
      (by norm_num)).trans (div_le_div_of_nonneg_left hnum_nn (by positivity) hden)
  have hy := linear_sub_rpow_le_cubic hp hp' hδ₀ hδ5 ht₀ hα₀ hα_lt1.le (by linarith : α ≤ 3)
    hu_pos.le
  have hmaster := twoByTwo_log_master hp hp' (by linarith) ht₀ hu_pos.le
  have hlog_nn : 0 ≤ δ * Real.log (1 + u ^ p) :=
    mul_nonneg hδ₀.le (Real.log_nonneg (by linarith [Real.rpow_nonneg hu_pos.le p]))
  linarith

private lemma twoByTwo_case2b {ε δ p p' t u : ℝ} (hp : p = 2 / (1 + δ)) (hp' : p' = 2 / (1 - δ))
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) (hδ₀ : 0 < δ) (hδ_le : δ ≤ ε / 20)
    (ht₀ : 0 < t) (ht_half : t ≤ δ / 2) (hu_pos : 0 < u) (hu_le_η : u ≤ ε / 20)
    (hu_le_td : u ≤ (t / δ) ^ (1 - ε / 20)) (hz_le : (p' - p) * Real.log (1 / u) ≤ ε / 10)
    (hdiff : ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) ≤ (1 + 3 * ε / 40) * t * u) :
    (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p) ≤
      (1 + ε) * t ^ 2 / (2 * δ * Real.log (δ / t)) := by
  set η : ℝ := ε / 20; set z : ℝ := (p' - p) * Real.log (1 / u)
  have hη₀ : 0 < η := by positivity
  have hη_small : η < 1 / 200 := by dsimp [η]; linarith
  have hδ1 : δ < 1 := by linarith
  have hp_ge : 1 ≤ p := by rw [hp, le_div_iff₀ (by linarith)]; linarith
  have hp_lt2 : p < 2 := by rw [hp, div_lt_iff₀ (by linarith)]; linarith
  have hp'_gt2 : 2 < p' := by rw [hp', lt_div_iff₀ (by linarith)]; linarith
  have hdiff_div : (p' - p) / p' = 2 * δ / (1 + δ) := by
    have : 1 + δ ≠ 0 := by linarith
    have : 1 - δ ≠ 0 := by linarith
    rw [hp, hp']; field_simp; ring
  have hlog_δt_pos : 0 < Real.log (δ / t) := Real.log_pos (by rw [one_lt_div ht₀]; linarith)
  have hu₁ : u ≤ 1 := by linarith
  have hz_nn : 0 ≤ z := mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div hu_pos).mpr hu₁))
  have hexp_quad : z * (1 - η) ≤ 1 - Real.exp (-z) := by
    have hz2 : z ≤ 2 * η := by dsimp [z, η]; linarith
    nlinarith only [exp_neg_le_one_sub_add_half_sq hz_nn, hz_nn, hz2]
  have hlog_u_ge : (1 - η) * Real.log (δ / t) ≤ Real.log (1 / u) := by
    rw [← Real.log_rpow (div_pos hδ₀ ht₀)]
    refine Real.log_le_log (Real.rpow_pos_of_pos (div_pos hδ₀ ht₀) _) ((le_div_iff₀ hu_pos).mpr ?_)
    exact (mul_le_mul_of_nonneg_left hu_le_td (by positivity)).trans
      (by rw [← Real.mul_rpow (by positivity) (by positivity),
        show δ / t * (t / δ) = 1 by field_simp, Real.one_rpow])
  have hup_ge_u2 : u ^ 2 ≤ u ^ p :=
    (show u ^ 2 = u ^ (2 : ℝ) by norm_cast) ▸ Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ hp_lt2.le
  have h1up_le : 1 + u ^ p ≤ 1 + η := by
    linarith [(Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ hp_ge).trans (by simp : u ^ (1 : ℝ) ≤ u)]
  set κ : ℝ := (1 - η) ^ 2 / ((1 + δ) * (1 + η)); set Bcoef : ℝ := 2 * κ * δ * Real.log (δ / t)
  have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  have hBcoef_pos : 0 < Bcoef := by positivity
  have hneg_quad : Bcoef * u ^ 2 ≤ (u ^ p - u ^ p') / (p' * (1 + u ^ p)) := by
    rw [rpow_sub_rpow_eq_mul_one_sub_exp hu_pos]
    have h1 : 2 * δ / (1 + δ) * ((1 - η) ^ 2 * Real.log (δ / t)) ≤ (1 - Real.exp (-z)) / p' := by
      rw [← hdiff_div, show (p' - p) / p' * ((1 - η) ^ 2 * Real.log (δ / t)) =
        ((p' - p) * ((1 - η) * Real.log (δ / t)) * (1 - η)) / p' by ring]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_u_ge (by linarith)) (by linarith)) (by linarith)).trans
        (div_le_div_of_nonneg_right hexp_quad (by linarith))
    have h2 : Bcoef ≤ (1 - Real.exp (-z)) / (p' * (1 + u ^ p)) := by
      rw [show Bcoef = (2 * δ / (1 + δ) * ((1 - η) ^ 2 * Real.log (δ / t))) / (1 + η) by
        have : 1 + δ ≠ 0 := by linarith
        have : 1 + η ≠ 0 := by linarith
        dsimp [Bcoef, κ]; field_simp]
      exact (div_le_div_of_nonneg_right h1 (by linarith)).trans
        ((div_le_div_of_nonneg_left (div_nonneg (by nlinarith only [hexp_quad, hz_nn, hη_small])
          (by linarith)) (by positivity) h1up_le).trans (by rw [div_div]))
    calc Bcoef * u ^ 2 ≤ Bcoef * u ^ p := mul_le_mul_of_nonneg_left hup_ge_u2 hBcoef_pos.le
      _ ≤ ((1 - Real.exp (-z)) / (p' * (1 + u ^ p))) * u ^ p :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u ^ p * (1 - Real.exp (-z)) / (p' * (1 + u ^ p)) := by ring
  set Acoef : ℝ := 2 * (1 + 3 * ε / 80) * t
  have hcomp_sq : Acoef * u - Bcoef * u ^ 2 ≤ Acoef ^ 2 / (4 * Bcoef) := by
    have hsq : 0 ≤ Bcoef * (u - Acoef / (2 * Bcoef)) ^ 2 := by positivity
    linarith [show Acoef ^ 2 / (4 * Bcoef) - (Acoef * u - Bcoef * u ^ 2) =
      Bcoef * (u - Acoef / (2 * Bcoef)) ^ 2 by field_simp; ring]
  have hconst_le : (1 + 3 * ε / 80) ^ 2 / κ ≤ 1 + ε := by
    dsimp [κ]; rw [div_div_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith)),
      show ε = 20 * η by dsimp [η]; ring]
    have h1 : (1 + δ) * (1 + η) ≤ (1 + η) ^ 2 := by rw [sq]; gcongr
    have h2 : (1 + 3 * (20 * η) / 80) ^ 2 ≤ 1 + 2 * η := by nlinarith only [hη₀, hη_small]
    have hsq : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith only [hη₀, hη_small]
    have hlo : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith only [hη₀]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans
        (by nlinarith only [hη₀, hη_small, hsq, hlo]))
  have hmaster := twoByTwo_log_master hp hp' hδ1 ht₀ hu_pos.le
  have hlog_nn : 0 ≤ δ * Real.log (1 + u ^ p) :=
    mul_nonneg hδ₀.le (Real.log_nonneg (by linarith [Real.rpow_nonneg hu_pos.le p]))
  have hA_eq : t * u + (1 + 3 * ε / 40) * t * u = Acoef * u := by dsimp [Acoef]; ring
  calc (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') - (1 / p) * Real.log (1 + u ^ p)
      ≤ Acoef ^ 2 / (4 * Bcoef) := by linarith
    _ = ((1 + 3 * ε / 80) ^ 2 / κ) * (t ^ 2 / (2 * δ * Real.log (δ / t))) := by
        dsimp [Acoef, Bcoef]; field_simp; ring
    _ ≤ (1 + ε) * t ^ 2 / (2 * δ * Real.log (δ / t)) := by
        rw [mul_div_assoc (1 + ε)]; exact mul_le_mul_of_nonneg_right hconst_le (by positivity)

/-- Sharp 2×2 matrix $\ell^p \to \ell^{p'}$ operator-norm bound for small `t / δ`, where
`p = 2 / (1 + δ)` and `p' = 2 / (1 - δ)`. -/
theorem twoByTwo_lp_lqp_sharp {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 5),
      ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀, ∀ t ∈ Set.Ioc (0 : ℝ) (c * δ),
        ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 ≤ u₁ →
          ((u₀ + t * u₁) ^ (2 / (1 - δ)) + (t * u₀ + u₁) ^ (2 / (1 - δ))) ^
              (1 / (2 / (1 - δ))) ≤
            Real.exp ((1 + ε) * t ^ 2 / (2 * δ * Real.log (δ / t)) +
                C * t ^ (2 / (1 - δ))) *
              (u₀ ^ (2 / (1 + δ)) + u₁ ^ (2 / (1 + δ))) ^ (1 / (2 / (1 + δ))) := by
  set η : ℝ := ε / 20; set M : ℝ := 20 / ε; set ε₂ : ℝ := 2 * η
  have hη₀ : 0 < η := by positivity
  have hη_small : η < 1 / 200 := by dsimp [η]; linarith
  have hM_ge : 200 < M := by dsimp [M]; rw [lt_div_iff₀ hε₀]; linarith
  set ε₁ : ℝ := min η (Real.exp (-5 / η))
  have hε₁₀ : 0 < ε₁ := lt_min hη₀ (Real.exp_pos _)
  set α : ℝ := ε₂ / (5 * (1 + ε₂))
  have hlog_pos : 0 < Real.log (1 + ε₁ ^ 2) := Real.log_pos (by nlinarith only [hε₁₀])
  set c : ℝ := min (1 / 2) (min (1 / (2 * M)) (Real.log (1 + ε₁ ^ 2) / 4))
  have hc₀ : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set C : ℝ := max (27 / 2 + (M + 1) ^ 3 / 2) ((3 / α) ^ 3 / 2)
  refine ⟨c, hc₀, C, lt_of_lt_of_le (by positivity) (le_max_left _ _), η, ⟨hη₀, by linarith⟩, ?_⟩
  intro δ ⟨hδ₀, hδ_le⟩ t ⟨ht₀, ht_le⟩
  set p : ℝ := 2 / (1 + δ); set p' : ℝ := 2 / (1 - δ)
  have hδ5 : δ ≤ 1 / 5 := by linarith
  have hp_pos : 0 < p := by positivity
  have hp_ge : 1 ≤ p := by dsimp [p]; rw [le_div_iff₀ (by linarith)]; linarith
  have hp_lt2 : p < 2 := by dsimp [p]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hp'_gt2 : 2 < p' := by dsimp [p']; rw [lt_div_iff₀ (by linarith)]; linarith
  have ht_half : t ≤ δ / 2 := ht_le.trans (by
    have hc2 : c ≤ 1 / 2 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hc2 hδ₀.le])
  have hlog_δt_pos : 0 < Real.log (δ / t) := Real.log_pos (by rw [one_lt_div ht₀]; linarith)
  set B : ℝ := (1 + ε) * t ^ 2 / (2 * δ * Real.log (δ / t)) + C * t ^ p'
  have hB_main_nn : 0 ≤ (1 + ε) * t ^ 2 / (2 * δ * Real.log (δ / t)) := by positivity
  have hB_err_nn : 0 ≤ C * t ^ p' := by positivity
  have h1d : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (1 / p') * Real.log ((1 + t * u) ^ p' + (u + t) ^ p') -
        (1 / p) * Real.log (1 + u ^ p) ≤ B := by
    intro u hu₀ hu₁
    by_cases hcase1 : u ≤ M * t
    · have hMt : M * t ≤ 1 / 2 := by
        have hcM : c ≤ 1 / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
        calc M * t ≤ M * ((1 / (2 * M)) * (1 / 5)) :=
              mul_le_mul_of_nonneg_left (ht_le.trans (mul_le_mul hcM hδ5 hδ₀.le (by positivity)))
                (by linarith)
          _ = 1 / 10 := by field_simp; ring
          _ ≤ 1 / 2 := by norm_num
      exact (twoByTwo_case1 (p := p) (p' := p') rfl rfl hδ₀ hδ5 ht₀ hu₀ (by linarith) hcase1
        hMt).trans (by
          have hC1 : 27 / 2 + (M + 1) ^ 3 / 2 ≤ C := le_max_left _ _
          linarith [mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg ht₀.le p')])
    have hMu : M * t < u := not_le.mp hcase1
    have hu_pos : 0 < u := by nlinarith only [hMu, hM_ge, ht₀]
    have hmaster := twoByTwo_log_master (p := p) (p' := p') rfl rfl (by linarith) ht₀ hu₀
    have hdiff := twoByTwo_diff_ut_le (p := p) (p' := p') rfl hδ₀ hδ5 ht₀ (by linarith) hMu hu₁
    have h3M : 3 / (2 * M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hdiff2 : ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) ≤ 2 * t * u :=
      hdiff.trans (by nlinarith [mul_nonneg ht₀.le hu₀])
    have hup_sub_nn : 0 ≤ (u ^ p - u ^ p') / (p' * (1 + u ^ p)) :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ (by linarith)))
        (mul_nonneg (by linarith) (by linarith [Real.rpow_nonneg hu₀ p]))
    by_cases hcase4 : ε₁ ≤ u
    · have hlog_u : Real.log (1 + ε₁ ^ 2) ≤ Real.log (1 + u ^ p) :=
        Real.log_le_log (by positivity) (by
          have hu2 : u ^ 2 ≤ u ^ p := (show u ^ 2 = u ^ (2 : ℝ) by norm_cast) ▸
            Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ hp_lt2.le
          nlinarith only [hu2, hcase4, hε₁₀])
      have h4t : 4 * t ≤ δ * Real.log (1 + ε₁ ^ 2) := by
        have hcl : c ≤ Real.log (1 + ε₁ ^ 2) / 4 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [mul_le_mul_of_nonneg_right hcl hδ₀.le]
      have htu_le : 3 * t * u ≤ 4 * t := by nlinarith only [hu₁, ht₀]
      linarith [mul_le_mul_of_nonneg_left hlog_u hδ₀.le]
    have hu_lt_ε₁ : u < ε₁ := not_le.mp hcase4
    have hu_le_η : u ≤ η := hu_lt_ε₁.le.trans (min_le_left _ _)
    by_cases hcase3 : (t / δ) ^ (1 - η) < u
    · have h1mη : 0 < 1 - η := by linarith
      have ht_lt_u : t < δ * u ^ (1 / (1 - η)) := by
        have h1 := Real.rpow_lt_rpow (by positivity) hcase3 (by positivity : (0 : ℝ) < 1 / (1 - η))
        rw [← Real.rpow_mul (div_nonneg ht₀.le hδ₀.le), mul_one_div_cancel h1mη.ne',
          Real.rpow_one, div_lt_iff₀ hδ₀] at h1
        linarith
      have hexp : p + η ≤ 1 + 1 / (1 - η) := by
        have : 1 + η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1mη]; nlinarith only [hη₀]
        linarith
      have hε₁_pow : ε₁ ^ η ≤ 1 / 6 :=
        (Real.rpow_le_rpow hε₁₀.le (min_le_right _ _) hη₀.le).trans (by
          rw [← Real.exp_mul, div_mul_cancel₀ _ hη₀.ne', Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (5 : ℝ)]))
      have htu_bound : 3 * t * u ≤ (1 / 2) * δ * u ^ p := by
        calc 3 * t * u ≤ 3 * (δ * u ^ (1 / (1 - η))) * u := by gcongr
          _ = 3 * δ * u ^ (1 + 1 / (1 - η)) := by rw [Real.rpow_add hu_pos, Real.rpow_one]; ring
          _ ≤ 3 * δ * u ^ (p + η) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hu_pos hu₁ hexp) (by positivity)
          _ = 3 * δ * (u ^ p * u ^ η) := by rw [Real.rpow_add hu_pos]
          _ ≤ 3 * δ * (u ^ p * (1 / 6)) := by
              gcongr; exact (Real.rpow_le_rpow hu₀ hu_lt_ε₁.le hη₀.le).trans hε₁_pow
          _ = (1 / 2) * δ * u ^ p := by ring
      have hup_le : u ^ p ≤ 1 / 2 :=
        (Real.rpow_le_rpow_of_exponent_ge' hu₀ hu₁ zero_le_one hp_ge).trans
          (by rw [Real.rpow_one]; linarith)
      have hlog_low : (2 / 3) * u ^ p ≤ Real.log (1 + u ^ p) :=
        (show (2 / 3) * u ^ p ≤ u ^ p / (1 + u ^ p) by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hup_le, Real.rpow_nonneg hu₀ p]).trans
          (log_one_add_ge_div (Real.rpow_nonneg hu₀ p))
      linarith [mul_nonneg hδ₀.le (Real.rpow_nonneg hu₀ p),
        show (2 / 3) * δ * u ^ p ≤ δ * Real.log (1 + u ^ p) by
          rw [show (2 / 3) * δ * u ^ p = δ * ((2 / 3) * u ^ p) by ring]
          exact mul_le_mul_of_nonneg_left hlog_low hδ₀.le]
    have hu_le_td : u ≤ (t / δ) ^ (1 - η) := not_lt.mp hcase3
    by_cases hz : ε₂ < (p' - p) * Real.log (1 / u)
    · exact (twoByTwo_case2a (p := p) (p' := p') rfl rfl hδ₀ hδ5 ht₀ hu_pos hu₁ (by positivity) hz
        hdiff2).trans (by
          have hC2 : (3 / (ε₂ / (5 * (1 + ε₂)))) ^ 3 / 2 ≤ C := le_max_right _ _
          linarith [mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg ht₀.le p')])
    · have hz_le : (p' - p) * Real.log (1 / u) ≤ ε / 10 := by
        have := not_lt.mp hz; dsimp [ε₂, η] at this; linarith
      have hdiff' : ((u + t) ^ p' - u ^ p') / (p' * (1 + u ^ p)) ≤ (1 + 3 * ε / 40) * t * u := by
        rwa [show 3 / (2 * M) = 3 * ε / 40 by dsimp [M]; field_simp; ring] at hdiff
      exact (twoByTwo_case2b (p := p) (p' := p') rfl rfl hε₀ hε₁ hδ₀ hδ_le ht₀ ht_half hu_pos
        hu_le_η hu_le_td hz_le hdiff').trans (by linarith)
  have hordered : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ ≤ u₁ →
      ((u₀ + t * u₁) ^ p' + (t * u₀ + u₁) ^ p') ^ (1 / p') ≤
        Real.exp B * (u₀ ^ p + u₁ ^ p) ^ (1 / p) := fun u₀ u₁ hu₀ hu₀₁ ↦ by
    rcases eq_or_lt_of_le (hu₀.trans hu₀₁) with hu₁0 | hu₁_pos
    · have hu₀0 : u₀ = 0 := by linarith
      simp [← hu₁0, hu₀0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (by linarith : p' ≠ 0),
        Real.zero_rpow (inv_ne_zero hp_pos.ne'),
        Real.zero_rpow (inv_ne_zero (by linarith : p' ≠ 0))]
    · set u : ℝ := u₀ / u₁
      have hexp := Real.exp_le_exp.mpr
        (h1d u (div_nonneg hu₀ hu₁_pos.le) ((div_le_one hu₁_pos).mpr hu₀₁))
      have hA_pos : 0 < (1 + t * u) ^ p' + (u + t) ^ p' := by positivity
      have hC_pos : 0 < 1 + u ^ p := by positivity
      rw [Real.exp_sub, mul_comm (1 / p'), mul_comm (1 / p), Real.exp_mul, Real.exp_mul,
        Real.exp_log hA_pos, Real.exp_log hC_pos,
        div_le_iff₀ (Real.rpow_pos_of_pos hC_pos _)] at hexp
      rw [show ((u₀ + t * u₁) ^ p' + (t * u₀ + u₁) ^ p') ^ (1 / p') =
            u₁ * ((1 + t * u) ^ p' + (u + t) ^ p') ^ (1 / p') by
          rw [show (u₀ + t * u₁) ^ p' + (t * u₀ + u₁) ^ p' =
              u₁ ^ p' * ((1 + t * u) ^ p' + (u + t) ^ p') by
            rw [show u₀ + t * u₁ = u₁ * (u + t) by dsimp [u]; field_simp,
              show t * u₀ + u₁ = u₁ * (1 + t * u) by dsimp [u]; field_simp; ring,
              Real.mul_rpow hu₁_pos.le (by positivity), Real.mul_rpow hu₁_pos.le (by positivity)]
            ring, Real.mul_rpow (by positivity) hA_pos.le, ← Real.rpow_mul hu₁_pos.le,
            mul_one_div_cancel (by linarith : p' ≠ 0), Real.rpow_one],
        show (u₀ ^ p + u₁ ^ p) ^ (1 / p) = u₁ * (1 + u ^ p) ^ (1 / p) by
          rw [show u₀ ^ p + u₁ ^ p = u₁ ^ p * (1 + u ^ p) by
            conv_lhs => rw [show u₀ = u₁ * u by dsimp [u]; field_simp]
            rw [Real.mul_rpow hu₁_pos.le (by positivity)]; ring,
            Real.mul_rpow (by positivity) hC_pos.le, ← Real.rpow_mul hu₁_pos.le,
            mul_one_div_cancel hp_pos.ne', Real.rpow_one]]
      nlinarith only [hexp, hu₁_pos]
  intro u₀ u₁ hu₀ hu₁
  rcases le_total u₀ u₁ with hle | hle
  · exact hordered u₀ u₁ hu₀ hle
  · simpa only [add_comm] using hordered u₁ u₀ hu₁ hle

/-! ### 4. Elementary Iterated-Log, Harmonic-Sum, and Binomial-Tail Helpers -/

section ElementaryHelpers

/-- Threshold `N₀` ensuring `N`, `ln N`, `ln₂ N`, `ln₃ N` exceed `max M 2`. -/
theorem exists_large_N (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 : ℝ) < (N : ℝ) ∧ 1 < Real.log N ∧ 1 < Real.log (Real.log N) ∧
        max M 2 ≤ Real.log (Real.log (Real.log N)) ∧
        Real.exp (Real.log (Real.log (Real.log N))) = Real.log (Real.log N) ∧
        Real.exp (Real.log (Real.log N)) = Real.log N ∧
        Real.exp (Real.log N) = (N : ℝ) := by
  set m : ℝ := max M 2
  refine ⟨Nat.ceil (Real.exp (Real.exp (Real.exp m))) + 1, fun N hN ↦ ?_⟩
  have hN_ge : Real.exp (Real.exp (Real.exp m)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge
  have hL₁_ge : Real.exp (Real.exp m) ≤ Real.log N :=
    (Real.le_log_iff_exp_le hN_pos).mpr hN_ge
  have hL₁_pos : 0 < Real.log N := lt_of_lt_of_le (Real.exp_pos _) hL₁_ge
  have hL₂_ge : Real.exp m ≤ Real.log (Real.log N) :=
    (Real.le_log_iff_exp_le hL₁_pos).mpr hL₁_ge
  have hL₂_pos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (Real.exp_pos _) hL₂_ge
  have hL₃_ge : m ≤ Real.log (Real.log (Real.log N)) :=
    (Real.le_log_iff_exp_le hL₂_pos).mpr hL₂_ge
  have hm2 : 2 ≤ m := le_max_right M 2
  have hexp2 : (1 : ℝ) < Real.exp m := by
    linarith [Real.add_one_lt_exp (by linarith : m ≠ 0)]
  have hexp_exp2 : (1 : ℝ) < Real.exp (Real.exp m) := by
    linarith [Real.add_one_lt_exp (by linarith : Real.exp m ≠ 0)]
  have hexp_exp_exp2 : (1 : ℝ) < Real.exp (Real.exp (Real.exp m)) := by
    linarith [Real.add_one_lt_exp (by linarith : Real.exp (Real.exp m) ≠ 0)]
  exact ⟨by linarith, by linarith, by linarith, hL₃_ge,
    Real.exp_log hL₂_pos, Real.exp_log hL₁_pos, Real.exp_log hN_pos⟩

/-- Elementary bound `ln x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [show x = Real.sqrt x ^ 2 from (Real.sq_sqrt hx.le).symm, Real.log_pow]; norm_num
  linarith

/-- Upper bound `∑_{k=1}^K 1/k ≤ ln K + 1`. -/
theorem sum_Icc_inv_le_log_add_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ Real.log K + 1 := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    linarith

/-- Lower bound `ln(K + 2) ≤ ∑_{k=1}^{K+1} 1/k`. -/
theorem log_add_two_le_sum_Icc_inv (K : ℕ) :
    Real.log ((K + 2 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (K + 1), ((k : ℝ))⁻¹ := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢; linarith
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm3_pos hm2_pos)
    rw [Real.log_div hm3_pos.ne' hm2_pos.ne'] at hlog
    have hstep : ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = (((m + 2 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    linarith

/-- Elementary bound `∑_{k=1}^K 1/k^2 ≤ 2`. -/
theorem sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hmain : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - ((m : ℝ))⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hdiff : ((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ =
            ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        rw [hdiff]
        exact inv_anti₀ (mul_pos hk_pos hk1_pos) (by push_cast; nlinarith)
      linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hpos : (0 : ℝ) ≤ ((K : ℝ))⁻¹ := by positivity
    linarith [hmain K hK]

/-- Elementary bound `∑_{k=1}^K (ln k)/k^2 ≤ 4`. -/
theorem sum_Icc_log_div_sq_le_four (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 4 := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 4 - 4 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hdiff_sq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; push_cast; ring
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
      have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
        calc Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
          _ ≤ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (log_le_two_sqrt hk1_pos) (sq_nonneg _)
          _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              field_simp [hk1_pos.ne', hsk1_pos.ne']; nlinarith
      have htele : 2 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
        have hsub : 4 / Real.sqrt (k : ℝ) - 4 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
            4 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
          field_simp [hsk_pos.ne', hsk1_pos.ne', hsum_pos.ne']; nlinarith
        rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le]
      linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hpos : 0 ≤ 4 / Real.sqrt (K : ℝ) := by positivity
    linarith [hmain K hK]

/-- Binomial tail bound `∑_{j ≤ ⌊Θ⌋} C(M, j) ≤ exp(Θ (ln(M/Θ) + 1))`. -/
theorem sum_choose_le_exp {M : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hΘM : Θ ≤ (M : ℝ)) :
    ∑ j ∈ Finset.range (Nat.floor Θ + 1), (M.choose j : ℝ) ≤
      Real.exp (Θ * (Real.log ((M : ℝ) / Θ) + 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hΘ hΘM
  set x : ℝ := Θ / (M : ℝ)
  have hx_pos : 0 < x := div_pos hΘ hM_pos
  have hx_le : x ≤ 1 := (div_le_one hM_pos).mpr hΘM
  set t : ℕ := Nat.floor Θ
  have ht_le_Θ : (t : ℝ) ≤ Θ := Nat.floor_le hΘ.le
  have ht_le_M : t ≤ M := Nat.floor_le_of_le hΘM
  have hstep1 : x ^ t * ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) ≤ Real.exp Θ := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (t + 1), x ^ t * (M.choose j : ℝ)
      _ ≤ ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj; rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hx_pos.le hx_le (by omega)) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ ↦ by positivity
      _ = (x + 1) ^ M := by
          rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      _ ≤ (Real.exp x) ^ M := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) M
      _ = Real.exp ((M : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp Θ := by rw [show (M : ℝ) * x = Θ from mul_div_cancel₀ Θ hM_pos.ne']
  have hinv : (x ^ t)⁻¹ = Real.exp ((t : ℝ) * Real.log ((M : ℝ) / Θ)) := by
    rw [← inv_pow, show x⁻¹ = (M : ℝ) / Θ by simp [x],
      Real.exp_nat_mul, Real.exp_log (div_pos hM_pos hΘ)]
  have hle_exp : ∑ j ∈ Finset.range (t + 1), (M.choose j : ℝ) ≤
      Real.exp ((t : ℝ) * Real.log ((M : ℝ) / Θ) + Θ) := by
    rw [Real.exp_add, ← hinv]
    exact (le_inv_mul_iff₀ (pow_pos hx_pos t)).mpr hstep1
  refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) / Θ) := Real.log_nonneg ((one_le_div hΘ).mpr hΘM)
  nlinarith

end ElementaryHelpers

end Papers.arxiv_2609_18452

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14471.CoeffDefs
public import Papers.arxiv_2609_14471.CoprimeHarmonic
public import Papers.arxiv_2609_14471.ShortIntervalExpSum

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Euler Products and Coefficient Main Terms for `arXiv:2609.14471`

This module proves absolute summability of the untangled series for $S_{\mathrm{main}}^{(i)}$,
establishes the exact decomposition $S^{(i)} = S_{\mathrm{main}}^{(i)} + E_1^{(i)} + E_2^{(i)}$
(Definition 6.8), and proves Proposition 6.9 in Section 6B of Qijun Gu and Minh Quang Nguyễn's
conditional power-saving bound for Sárközy's theorem on shifted primes (`arXiv:2609.14471v4`,
`conditional_paper_v4.tex`, lines 1117–1200) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.summable_abs_mainTermOne`,
  `Papers.arxiv_2609_14471.summable_mainTermOne`,
  `Papers.arxiv_2609_14471.summable_coeffSErrTwo_term`,
  `Papers.arxiv_2609_14471.summable_abs_mainTermTwo`,
  `Papers.arxiv_2609_14471.summable_mainTermTwo`,
  `Papers.arxiv_2609_14471.summable_coeffSErrTwoTwo_term`:
  Absolute summability of the untruncated series and truncation-tail sums in Definition 6.8.
- `Papers.arxiv_2609_14471.coeffSMainOne_eq`, `Papers.arxiv_2609_14471.coeffSMainTwo_eq`:
  Euler-product formulas for $S_{\mathrm{main}}^{(1)}$ and $S_{\mathrm{main}}^{(2)}$
  (Proposition 6.9).
- `Papers.arxiv_2609_14471.coeffSOne_eq_add_err`,
  `Papers.arxiv_2609_14471.coeffSTwo_eq_add_err`:
  Exact decompositions $S^{(i)}(q_1, q_2, q_3) = S_{\mathrm{main}}^{(i)} + E_1^{(i)} + E_2^{(i)}$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6 (lines 1117–1200):
  `\label{def:main and error terms for S coeffs}` and `\label{prop:main terms for S}`.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Local Euler factors and $2 \times 2 \times 2$ Boolean cube sums -/

private noncomputable def eulerFactorC (p : ℕ) : ℝ :=
  1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)

private lemma eulerTermC_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hnum : 0 ≤ 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 := by nlinarith
  positivity

private lemma eulerTermC_le_inv_sq {p : ℕ} (hp : 2 ≤ p) :
    (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) ≤
      20 / ((p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_sq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hnum : 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 ≤ 5 * (p : ℝ) ^ 2 := by linarith
  have hden_pos : 0 < (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / 4) := by positivity
  calc (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      ≤ (5 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / 4)) :=
        div_le_div₀ (by positivity) hnum hden_pos
          (mul_le_mul_of_nonneg_left hp1_sq (sq_nonneg _))
    _ = 20 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']; ring

private lemma summable_eulerTermC (q : ℕ) :
    Summable (fun p : Nat.Primes ↦
      if ¬((p : ℕ) ∣ q) then
        (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2)
      else 0) := by
  have hnat : Summable (fun n : ℕ ↦ (20 : ℝ) / (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).const_smul 20).congr fun n ↦ by
      simp [div_eq_mul_inv]
  have hsub : Summable (fun p : Nat.Primes ↦ (20 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := hnat.subtype _
  refine hsub.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerTermC_nonneg p.2.two_le]
  · by_cases hp : (p : ℕ) ∣ q
    · simp only [hp, not_true_eq_false, ↓reduceIte]; positivity
    · simp only [hp, not_false_eq_true, ↓reduceIte]; exact eulerTermC_le_inv_sq p.2.two_le

private lemma multipliable_eulerC (q : ℕ) :
    Multipliable (fun p : Nat.Primes ↦
      if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1) := by
  refine (Real.multipliable_one_add_of_summable (summable_eulerTermC q)).congr fun p ↦ ?_
  by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerFactorC]

private noncomputable def localMainFactor (q₁ q₂ q₃ p : ℕ) (u v r : Bool) : ℝ :=
  ((-1 : ℝ) ^ (u.toNat + v.toNat + r.toNat)) *
    ((if p ∣ q₁ then (-1 : ℝ) / ((p : ℝ) - 1)
      else ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (if u || v then 1 else 0)) *
     (if p ∣ q₂ then (-1 : ℝ) / ((p : ℝ) - 1)
      else ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (if u || r then 1 else 0)) *
     (if p ∣ q₃ then localFactorXi (q₃.factorization p) p
      else (localFactorXi 1 p) ^ (if v || r then 1 else 0)))

private lemma sum_cube_bool_eval (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
      ((-1 : ℝ) ^ (u.toNat + v.toNat + r.toNat)) *
        ((if u || v then a₁ else a₀) *
         (if u || r then b₁ else b₀) *
         (if v || r then c₁ else c₀))) =
      a₀ * b₀ * c₀ - a₀ * b₁ * c₁ - a₁ * b₀ * c₁ - a₁ * b₁ * c₀ + 2 * a₁ * b₁ * c₁ := by
  simp only [Fintype.sum_bool, Bool.toNat_false, Bool.toNat_true, Bool.false_or,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma localMainFactor_sum_cases {q₁ q₂ q₃ p : ℕ} (hp : p.Prime)
    (h12 : ¬(p ∣ q₁ ∧ p ∣ q₂)) (h23 : ¬(p ∣ q₂ ∧ p ∣ q₃)) (h13 : ¬(p ∣ q₁ ∧ p ∣ q₃)) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localMainFactor q₁ q₂ q₃ p u v r) =
      if p ∣ q₁ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
      else if p ∣ q₂ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
      else if p ∣ q₃ then ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
        localFactorXi (q₃.factorization p) p
      else eulerFactorC p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hxi : localFactorXi 1 p = 1 - (1 - 1 / (p : ℝ)) ^ 3 := localFactorXi_one p hp.ne_zero
  have hrew : (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localMainFactor q₁ q₂ q₃ p u v r) =
      ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, ((-1 : ℝ) ^ (u.toNat + v.toNat + r.toNat)) *
        ((if u || v then (-1 : ℝ) / ((p : ℝ) - 1)
          else if p ∣ q₁ then (-1 : ℝ) / ((p : ℝ) - 1) else 1) *
         (if u || r then (-1 : ℝ) / ((p : ℝ) - 1)
          else if p ∣ q₂ then (-1 : ℝ) / ((p : ℝ) - 1) else 1) *
         (if v || r then if p ∣ q₃ then localFactorXi (q₃.factorization p) p
            else localFactorXi 1 p
          else if p ∣ q₃ then localFactorXi (q₃.factorization p) p else 1)) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [localMainFactor]
    cases u <;> cases v <;> cases r <;> split_ifs <;> simp
  rw [hrew, sum_cube_bool_eval]
  by_cases h1 : p ∣ q₁
  · have h2 : ¬p ∣ q₂ := fun hm ↦ h12 ⟨h1, hm⟩
    have h3 : ¬p ∣ q₃ := fun hm ↦ h13 ⟨h1, hm⟩
    simp only [h1, h2, h3, ↓reduceIte]; rw [hxi]; field_simp [hp_ne, hp1_ne]; ring
  · by_cases h2 : p ∣ q₂
    · have h3 : ¬p ∣ q₃ := fun hm ↦ h23 ⟨h2, hm⟩
      simp only [h1, h2, h3, ↓reduceIte]; rw [hxi]; field_simp [hp_ne, hp1_ne]; ring
    · by_cases h3 : p ∣ q₃
      · simp only [h1, h2, h3, ↓reduceIte]; field_simp [hp_ne, hp1_ne]; ring
      · simp only [h1, h2, h3, ↓reduceIte, eulerFactorC]; rw [hxi]; field_simp [hp_ne, hp1_ne]; ring

private lemma sum_abs_localMainFactor_not_dvd {q₁ q₂ q₃ p : ℕ} (hp : p.Prime)
    (h1 : ¬p ∣ q₁) (h2 : ¬p ∣ q₂) (h3 : ¬p ∣ q₃) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p u v r|) ≤
      1 + 16 / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hxi_nn : 0 ≤ localFactorXi 1 p := localFactorXi_nonneg 1 p
  have hxi_le : localFactorXi 1 p ≤ 3 / (p : ℝ) := by
    rw [localFactorXi_one p hp.ne_zero]
    have h3 : 0 ≤ 3 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
      linarith
    have hid : (1 - 1 / (p : ℝ)) ^ 3 - (1 - 3 / (p : ℝ)) =
        (1 / (p : ℝ)) ^ 2 * (3 - 1 / (p : ℝ)) := by ring
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  have habs_val : ∀ u v r : Bool,
      |localMainFactor q₁ q₂ q₃ p u v r| =
        (((p : ℝ) - 1)⁻¹ ^ (if u || v then 1 else 0)) *
        (((p : ℝ) - 1)⁻¹ ^ (if u || r then 1 else 0)) *
        ((localFactorXi 1 p) ^ (if v || r then 1 else 0)) := fun u v r ↦ by
    rw [localMainFactor, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h)), abs_mul, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_pow, abs_pow,
      abs_div, abs_neg, abs_one, abs_of_pos hp1_pos, abs_of_nonneg hxi_nn, one_div]
  have hsum_eq :
      (∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
        (((p : ℝ) - 1)⁻¹ ^ (if u || v then 1 else 0)) *
        (((p : ℝ) - 1)⁻¹ ^ (if u || r then 1 else 0)) *
        ((localFactorXi 1 p) ^ (if v || r then 1 else 0))) =
      1 + (1 + (2 * (p : ℝ) + 2) * localFactorXi 1 p) / ((p : ℝ) - 1) ^ 2 := by
    simp only [Fintype.sum_bool, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
      pow_zero, pow_one]
    field_simp [hp1_pos.ne']
    ring
  simp_rw [habs_val]
  rw [hsum_eq]
  have hnum : (1 + (2 * (p : ℝ) + 2) * localFactorXi 1 p) ≤ 16 := by
    have hmul : (2 * (p : ℝ) + 2) * localFactorXi 1 p ≤ (2 * (p : ℝ) + 2) * (3 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hxi_le (by positivity)
    have hfrac : (2 * (p : ℝ) + 2) * (3 / (p : ℝ)) = 6 + 6 / (p : ℝ) := by
      field_simp [hp_pos.ne']; ring
    have h6p : 6 / (p : ℝ) ≤ 3 := (div_le_iff₀ hp_pos).mpr (by linarith)
    linarith
  linarith [div_le_div_of_nonneg_right hnum (sq_nonneg ((p : ℝ) - 1))]

/-! ### Smooth squarefree box parametrization and product interchange -/

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) : p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp [Finset.mem_insert]

private def smoothSqFree (M : ℕ) : Finset ℕ :=
  (Nat.primesLE M).powerset.image fun S ↦ ∏ p ∈ S, p

private lemma mem_smoothSqFree_iff {M n : ℕ} :
    n ∈ smoothSqFree M ↔ 1 ≤ n ∧ Squarefree n ∧ n.primeFactors ⊆ Nat.primesLE M := by
  rw [smoothSqFree, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS hp)
    have hpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos
    have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS_prime
    have hsq : Squarefree (∏ p ∈ S, p) := hpf ▸ Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    exact ⟨hpos, hsq, hpf.symm ▸ hS⟩
  · rintro ⟨_, hsq, hsub⟩
    exact ⟨n.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hsq⟩

private lemma smoothSqFree_of_bool_mem (M : ℕ) (f : ↥(Nat.primesLE M) → Bool) :
    (∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1) ∈ smoothSqFree M := by
  rw [mem_smoothSqFree_iff]
  let S := (Nat.primesLE M).filter (fun p ↦ ∃ h : p ∈ Nat.primesLE M, f ⟨p, h⟩ = true)
  have hprod : (∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1) = ∏ p ∈ S, p := by
    have h1 : (∏ p : ↥(Nat.primesLE M), if f p = true then (p : ℕ) else 1) =
        ∏ p ∈ (Nat.primesLE M).attach, if f p = true then (p : ℕ) else 1 :=
      Finset.prod_coe_sort_eq_attach (Nat.primesLE M) (fun p ↦ if f p = true then (p : ℕ) else 1)
    rw [h1, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨p.2, p.2, by simpa using hp.2⟩
    · rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hmem, hf⟩
      exact ⟨⟨p, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simpa using hf⟩, rfl⟩
  have hS_sub : S ⊆ Nat.primesLE M := Finset.filter_subset _ _
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS_sub hp)
  have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS_prime
  have hsq : Squarefree (∏ p ∈ S, p) := hpf ▸ Nat.squarefree_prod_primeFactors _
  rw [hprod]
  exact ⟨Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos, hsq, hpf.symm ▸ hS_sub⟩

private def smoothSqFreeEquiv (M : ℕ) : (↥(Nat.primesLE M) → Bool) ≃ ↥(smoothSqFree M) where
  toFun f := ⟨∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1, smoothSqFree_of_bool_mem M f⟩
  invFun n p := decide ((p : ℕ) ∣ (n : ℕ))
  left_inv f := by
    ext p
    have hmem : (p : ℕ) ∣ (∏ q : ↥(Nat.primesLE M), if f q then (q : ℕ) else 1) ↔
        f p = true := by
      have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primesLE p.2
      rw [prime_dvd_finset_prod_iff hp_prime]
      constructor
      · rintro ⟨q, _, hq⟩
        by_cases hfq : f q = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hfq))] at hq
          have hqp : q = p := Subtype.ext
            ((Nat.prime_dvd_prime_iff_eq hp_prime (Nat.prime_of_mem_primesLE q.2)).mp hq).symm
          exact hqp ▸ hfq
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hfq h))] at hq
          exact absurd hq hp_prime.not_dvd_one
      · intro hfp
        exact ⟨p, Finset.mem_univ p, by simp [hfp]⟩
    by_cases hfp : f p = true
    · simp only [hfp, decide_eq_true_eq]
      exact hmem.mpr hfp
    · have hfalse : f p = false := Bool.eq_false_iff.mpr hfp
      rw [hfalse, decide_eq_false_iff_not]
      exact mt hmem.mp hfp
  right_inv n := by
    ext
    obtain ⟨hn1, hsq, hsub⟩ := mem_smoothSqFree_iff.mp n.2
    have hpf : (n : ℕ).primeFactors =
        (Nat.primesLE M).filter (fun p ↦ p ∣ (n : ℕ)) := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub (Nat.mem_primeFactors.mpr h), h.2.1⟩,
        fun ⟨hm, hdn⟩ ↦ ⟨(Nat.mem_primesLE.mp hm).2, hdn, by omega⟩⟩
    have hprod_eq : (∏ p : ↥(Nat.primesLE M),
          if decide ((p : ℕ) ∣ (n : ℕ)) = true then (p : ℕ) else 1) =
        ∏ p ∈ (n : ℕ).primeFactors, p := by
      have h1 : (∏ p : ↥(Nat.primesLE M),
            if decide ((p : ℕ) ∣ (n : ℕ)) = true then (p : ℕ) else 1) =
          ∏ p ∈ (Nat.primesLE M).attach,
            if (p : ℕ) ∣ (n : ℕ) then (p : ℕ) else 1 := by
        rw [Finset.prod_coe_sort_eq_attach (Nat.primesLE M)
          (fun p ↦ if decide ((p : ℕ) ∣ (n : ℕ)) = true then (p : ℕ) else 1)]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp
      rw [h1, ← Finset.prod_filter, hpf]
      refine Finset.prod_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hp ⊢; exact ⟨p.2, hp.2⟩
      · rw [Finset.mem_filter] at hp
        exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp.2⟩, rfl⟩
    change (∏ p : ↥(Nat.primesLE M),
        if decide ((p : ℕ) ∣ (n : ℕ)) = true then (p : ℕ) else 1) = (n : ℕ)
    rw [hprod_eq, Nat.prod_primeFactors_of_squarefree hsq]

private lemma prod_dvd_smoothSqFree_equiv {M : ℕ} (f : ↥(Nat.primesLE M) → Bool)
    (p : ↥(Nat.primesLE M)) :
    ((p : ℕ) ∣ ((smoothSqFreeEquiv M f : ℕ))) ↔ f p = true := by
  have h := congrArg (· = true) (congrFun ((smoothSqFreeEquiv M).left_inv f) p)
  simpa [smoothSqFreeEquiv] using h

private lemma factorization_smoothSqFree_equiv {M : ℕ} (f : ↥(Nat.primesLE M) → Bool)
    (p : ℕ) :
    ((smoothSqFreeEquiv M f : ℕ)).factorization p =
      if hp : p ∈ Nat.primesLE M then if f ⟨p, hp⟩ then 1 else 0 else 0 := by
  set n : ℕ := (smoothSqFreeEquiv M f : ℕ)
  obtain ⟨_, hsq, hsub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M f).2
  by_cases hp : p ∈ Nat.primesLE M
  · simp only [hp, ↓reduceDIte]
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hdvd_iff : p ∣ n ↔ f ⟨p, hp⟩ = true := prod_dvd_smoothSqFree_equiv f ⟨p, hp⟩
    by_cases hfp : f ⟨p, hp⟩ = true
    · simp only [hfp, ↓reduceIte]
      exact Nat.factorization_eq_one_of_squarefree hsq hp_prime (hdvd_iff.mpr hfp)
    · simp only [hfp]
      exact Nat.factorization_eq_zero_of_not_dvd (mt hdvd_iff.mp hfp)
  · simp only [hp, ↓reduceDIte]
    by_contra hne
    exact hp (hsub (Finsupp.mem_support_iff.mpr hne))

private lemma cardFactors_eq_primeFactors_card_of_squarefree {n : ℕ} (hn : 1 ≤ n)
    (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega)).mpr
    hsq).symm

private lemma prod_primeFactors_lcm3_eq {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (natLcm3 a b c).primeFactors = a.primeFactors ∪ b.primeFactors ∪ c.primeFactors := by
  have hbc : Nat.lcm b c ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have habc : natLcm3 a b c ≠ 0 := Nat.lcm_ne_zero (by omega) hbc
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hmul : p ∣ a * (b * c) :=
      hdvd.trans ((Nat.lcm_dvd_mul a (Nat.lcm b c)).trans
        (mul_dvd_mul_left a (Nat.lcm_dvd_mul b c)))
    rcases hp.dvd_mul.mp hmul with hpa | hpbc
    · exact Or.inl (Or.inl ⟨hp, hpa, by omega⟩)
    · rcases hp.dvd_mul.mp hpbc with hpb | hpc
      · exact Or.inl (Or.inr ⟨hp, hpb, by omega⟩)
      · exact Or.inr ⟨hp, hpc, by omega⟩
  · rintro ((⟨hp, hpa, _⟩ | ⟨hp, hpb, _⟩) | ⟨hp, hpc, _⟩)
    · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a _), habc⟩
    · exact ⟨hp, hpb.trans ((Nat.dvd_lcm_left b c).trans (Nat.dvd_lcm_right a _)), habc⟩
    · exact ⟨hp, hpc.trans ((Nat.dvd_lcm_right b c).trans (Nat.dvd_lcm_right a _)), habc⟩

private lemma moebius_div_totient_lcm3_eq_prod {q M : ℕ}
    (hq : 1 ≤ q) (hq_sq : Squarefree q) (hq_sub : q.primeFactors ⊆ Nat.primesLE M)
    (fu fv : ↥(Nat.primesLE M) → Bool) :
    (ArithmeticFunction.moebius (natLcm3 q (smoothSqFreeEquiv M fu : ℕ)
      (smoothSqFreeEquiv M fv : ℕ)) : ℝ) /
      ((natLcm3 q (smoothSqFreeEquiv M fu : ℕ)
        (smoothSqFreeEquiv M fv : ℕ)).totient : ℝ) =
      ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∣ q then (-1 : ℝ) / ((p : ℝ) - 1)
        else ((-1 : ℝ) / ((p : ℝ) - 1)) ^ (if fu p || fv p then 1 else 0) := by
  set U := (smoothSqFreeEquiv M fu : ℕ)
  set V := (smoothSqFreeEquiv M fv : ℕ)
  obtain ⟨hu1, hu_sq, hu_sub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M fu).2
  obtain ⟨hv1, hv_sq, hv_sub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M fv).2
  set L := natLcm3 q U V
  have hL_pos : 1 ≤ L := one_le_natLcm3 hq hu1 hv1
  have hL_sq : Squarefree L := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega)]
    intro p
    dsimp only [L]
    rw [natLcm3_def, Nat.factorization_lcm (by omega) (Nat.lcm_ne_zero (by omega) (by omega)),
      Nat.factorization_lcm (by omega) (by omega)]
    simp only [Finsupp.sup_apply]
    exact sup_le (hq_sq.natFactorization_le_one p)
      (sup_le (hu_sq.natFactorization_le_one p) (hv_sq.natFactorization_le_one p))
  have hL_sub : L.primeFactors ⊆ Nat.primesLE M := by
    rw [prod_primeFactors_lcm3_eq hq hu1 hv1]
    exact Finset.union_subset (Finset.union_subset hq_sub hu_sub) hv_sub
  have hL_mem_iff : ∀ p : ↥(Nat.primesLE M),
      (p : ℕ) ∈ L.primeFactors ↔ ((p : ℕ) ∣ q ∨ fu p = true ∨ fv p = true) := fun p ↦ by
    rw [prod_primeFactors_lcm3_eq hq hu1 hv1, Finset.mem_union, Finset.mem_union,
      Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
      Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equiv fu p,
      prod_dvd_smoothSqFree_equiv fv p]
    simp [Nat.prime_of_mem_primesLE p.2, or_assoc]
  have hmu : (ArithmeticFunction.moebius L : ℝ) = ∏ _p ∈ L.primeFactors, (-1 : ℝ) := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hL_sq,
      cardFactors_eq_primeFactors_card_of_squarefree hL_pos hL_sq]
    push_cast; simp [Finset.prod_const]
  have htot : (L.totient : ℝ) = ∏ p ∈ L.primeFactors, ((p : ℝ) - 1) := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors L)
    rw [Nat.prod_primeFactors_of_squarefree hL_sq] at h1
    push_cast at h1
    have hprod_cast : ∏ p ∈ L.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ L.primeFactors, ((p : ℝ) - 1) :=
      Finset.prod_congr rfl fun p hp ↦ by
        exact_mod_cast Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
    rw [hprod_cast, mul_comm (L : ℝ)] at h1
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) h1
  rw [hmu, htot, ← Finset.prod_div_distrib]
  have hattach : (∏ p ∈ L.primeFactors, (-1 : ℝ) / ((p : ℝ) - 1)) =
      ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∈ L.primeFactors then (-1 : ℝ) / ((p : ℝ) - 1) else 1 := by
    rw [Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ if p ∈ L.primeFactors then (-1 : ℝ) / ((p : ℝ) - 1) else 1), ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hL_sub h, h⟩, fun h ↦ h.2⟩
  rw [hattach]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hmem : (p : ℕ) ∈ L.primeFactors
  · have hq_or : (p : ℕ) ∣ q ∨ fu p = true ∨ fv p = true := (hL_mem_iff p).mp hmem
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
    by_cases hq_p : (p : ℕ) ∣ q
    · simp [hq_p]
    · have hor : (fu p || fv p) = true := by simpa [Bool.or_eq_true] using hq_or.resolve_left hq_p
      simp [hq_p, hor]
  · have hnot : ¬((p : ℕ) ∣ q ∨ fu p = true ∨ fv p = true) := mt (hL_mem_iff p).mpr hmem
    push Not at hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
    simp [hnot.1, Bool.eq_false_iff.mpr hnot.2.1, Bool.eq_false_iff.mpr hnot.2.2]

private lemma gammaApprox_lcm3_eq_prod {q₃ M : ℕ}
    (hq₃ : 1 ≤ q₃) (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M)
    (fv fr : ↥(Nat.primesLE M) → Bool) :
    gammaApprox (natLcm3 q₃ (smoothSqFreeEquiv M fr : ℕ)
      (smoothSqFreeEquiv M fv : ℕ)) =
      (Real.log 2) ^ 3 * ∏ p : ↥(Nat.primesLE M),
        (if (p : ℕ) ∣ q₃ then localFactorXi (q₃.factorization p) p
          else (localFactorXi 1 p) ^ (if fv p || fr p then 1 else 0)) := by
  set V := (smoothSqFreeEquiv M fv : ℕ)
  set R := (smoothSqFreeEquiv M fr : ℕ)
  obtain ⟨hv1, _, hv_sub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M fv).2
  obtain ⟨hr1, _, hr_sub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M fr).2
  set L := natLcm3 q₃ R V
  have hL1 : 1 ≤ L := one_le_natLcm3 hq₃ hr1 hv1
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL1
  have hL_sub : L.primeFactors ⊆ Nat.primesLE M := by
    rw [prod_primeFactors_lcm3_eq hq₃ hr1 hv1]
    exact Finset.union_subset (Finset.union_subset hq₃_sub hr_sub) hv_sub
  rw [gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hL0 h))]
  congr 1
  have hprod_attach :
      (∏ p ∈ L.primeFactors, localFactorXi (L.factorization p) p) =
        ∏ p : ↥(Nat.primesLE M),
          if (p : ℕ) ∈ L.primeFactors then localFactorXi (L.factorization p) p else 1 := by
    rw [Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ if p ∈ L.primeFactors then localFactorXi (L.factorization p) p else 1),
      ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hL_sub h, h⟩, fun h ↦ h.2⟩
  rw [hprod_attach]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp_prime := Nat.prime_of_mem_primesLE p.2
  have hfacL : L.factorization p =
      max (q₃.factorization p) (max (R.factorization p) (V.factorization p)) := by
    dsimp only [L]
    rw [natLcm3_def, Nat.factorization_lcm (by omega) (Nat.lcm_ne_zero (by omega) (by omega)),
      Nat.factorization_lcm (by omega) (by omega)]; rfl
  have hv_fac : V.factorization p = if fv p then 1 else 0 := by
    simp only [V, factorization_smoothSqFree_equiv fv p, p.2, ↓reduceDIte]
  have hr_fac : R.factorization p = if fr p then 1 else 0 := by
    simp only [R, factorization_smoothSqFree_equiv fr p, p.2, ↓reduceDIte]
  have hp_mem_L : (p : ℕ) ∈ L.primeFactors ↔ (p : ℕ) ∣ q₃ ∨ fr p = true ∨ fv p = true := by
    rw [prod_primeFactors_lcm3_eq hq₃ hr1 hv1, Finset.mem_union, Finset.mem_union,
      Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
      Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equiv fr p,
      prod_dvd_smoothSqFree_equiv fv p]
    simp [hp_prime, or_assoc]
  by_cases hq3_p : (p : ℕ) ∣ q₃
  · have hmem : (p : ℕ) ∈ L.primeFactors := hp_mem_L.mpr (Or.inl hq3_p)
    have hq3_ge1 : 1 ≤ q₃.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization (by omega)).mp hq3_p
    have hv_le1 : V.factorization p ≤ 1 := by rw [hv_fac]; split_ifs <;> omega
    have hr_le1 : R.factorization p ≤ 1 := by rw [hr_fac]; split_ifs <;> omega
    have hmax : L.factorization p = q₃.factorization p := by rw [hfacL]; omega
    simp [hq3_p, hmem, hmax]
  · have hq3_0 : q₃.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hq3_p
    simp only [hq3_p, ↓reduceIte]
    by_cases hor : (fv p || fr p) = true
    · have hor' : fv p = true ∨ fr p = true := by simpa [Bool.or_eq_true] using hor
      have hmem : (p : ℕ) ∈ L.primeFactors := hp_mem_L.mpr (Or.inr hor'.symm)
      have hmax : L.factorization p = 1 := by
        rw [hfacL, hq3_0, hv_fac, hr_fac]
        rcases hor' with h | h <;> simp [h] <;> split_ifs <;> omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hor)), pow_one, hmax]
    · have hfalse : fv p = false ∧ fr p = false := by
        cases hfv : fv p <;> cases hfr : fr p <;> simp_all
      have hnot : (p : ℕ) ∉ L.primeFactors := fun h ↦ by
        rcases hp_mem_L.mp h with h1 | h2 | h3
        · exact hq3_p h1
        · rw [hfalse.2] at h2; cases h2
        · rw [hfalse.1] at h3; cases h3
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hfalse.1, hfalse.2]
      simp

private lemma moebius_smoothSqFree_eq_prod {M : ℕ} (f : ↥(Nat.primesLE M) → Bool) :
    (ArithmeticFunction.moebius (smoothSqFreeEquiv M f : ℕ) : ℝ) =
      ∏ p : ↥(Nat.primesLE M), (-1 : ℝ) ^ (if f p then 1 else 0) := by
  set n := (smoothSqFreeEquiv M f : ℕ)
  obtain ⟨hn1, hsq, hsub⟩ := mem_smoothSqFree_iff.mp (smoothSqFreeEquiv M f).2
  have hmu : (ArithmeticFunction.moebius n : ℝ) = ∏ _p ∈ n.primeFactors, (-1 : ℝ) := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
      cardFactors_eq_primeFactors_card_of_squarefree hn1 hsq]
    push_cast; simp [n, Finset.prod_const]
  rw [hmu]
  have hprod_eq : (∏ _p ∈ n.primeFactors, (-1 : ℝ)) =
      ∏ p : ↥(Nat.primesLE M), if (p : ℕ) ∈ n.primeFactors then (-1 : ℝ) else 1 := by
    rw [Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ if p ∈ n.primeFactors then (-1 : ℝ) else 1), ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
  rw [hprod_eq]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hiff : (p : ℕ) ∈ n.primeFactors ↔ f p = true := by
    rw [Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equiv f p]
    simp [Nat.prime_of_mem_primesLE p.2]
  by_cases hfp : f p = true <;> simp [hiff, hfp]

private lemma mainTermOne_smoothSqFree_eq_prod {q₁ q₂ q₃ M : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hq₁_sub : q₁.primeFactors ⊆ Nat.primesLE M)
    (hq₂_sub : q₂.primeFactors ⊆ Nat.primesLE M)
    (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M)
    (fu fv fr : ↥(Nat.primesLE M) → Bool) :
    mainTermOne q₁ q₂ q₃
        ((smoothSqFreeEquiv M fu : ℕ), (smoothSqFreeEquiv M fv : ℕ),
          (smoothSqFreeEquiv M fr : ℕ)) =
      (Real.log 2) ^ 3 * ∏ p : ↥(Nat.primesLE M),
        localMainFactor q₁ q₂ q₃ p.1 (fu p) (fv p) (fr p) := by
  rw [mainTermOne_def, moebius_smoothSqFree_eq_prod fu, moebius_smoothSqFree_eq_prod fv,
    moebius_smoothSqFree_eq_prod fr,
    moebius_div_totient_lcm3_eq_prod hq₁ hq₁_sq hq₁_sub fu fv,
    moebius_div_totient_lcm3_eq_prod hq₂ hq₂_sq hq₂_sub fu fr,
    gammaApprox_lcm3_eq_prod hq₃ hq₃_sub fv fr]
  rw [show ∀ A B C D E F : ℝ, A * B * C * D * E * ((Real.log 2) ^ 3 * F) =
      (Real.log 2) ^ 3 * (A * B * C * (D * E * F)) by intros; ring]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [localMainFactor]
  have hpow : (-1 : ℝ) ^ (if fu p = true then 1 else 0) *
      (-1 : ℝ) ^ (if fv p = true then 1 else 0) *
      (-1 : ℝ) ^ (if fr p = true then 1 else 0) =
      (-1 : ℝ) ^ ((fu p).toNat + (fv p).toNat + (fr p).toNat) := by
    cases fu p <;> cases fv p <;> cases fr p <;> norm_num
  rw [hpow]

private lemma sum_smoothSqFree_triple_eq_prod {M : ℕ}
    (G : ↥(Nat.primesLE M) → Bool → Bool → Bool → ℝ)
    (F : ℕ × ℕ × ℕ → ℝ)
    (hF : ∀ fu fv fr : ↥(Nat.primesLE M) → Bool,
      F ((smoothSqFreeEquiv M fu : ℕ), (smoothSqFreeEquiv M fv : ℕ),
          (smoothSqFreeEquiv M fr : ℕ)) =
        ∏ p : ↥(Nat.primesLE M), G p (fu p) (fv p) (fr p)) :
    (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M, F (u, v, r)) =
      ∏ p : ↥(Nat.primesLE M), ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, G p u v r := by
  let eqv := smoothSqFreeEquiv M
  have hstep1 :
      (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M, F (u, v, r)) =
        ∑ fu : ↥(Nat.primesLE M) → Bool, ∑ fv : ↥(Nat.primesLE M) → Bool,
          ∑ fr : ↥(Nat.primesLE M) → Bool, F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ)) := by
    rw [← Finset.sum_coe_sort (smoothSqFree M)
        (fun u ↦ ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M, F (u, v, r)),
      ← Fintype.sum_equiv eqv
        (fun fu ↦ ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M, F ((eqv fu : ℕ), v, r))
        (fun u ↦ ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M, F ((u : ℕ), v, r))
        (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun fu _ ↦ ?_
    rw [← Finset.sum_coe_sort (smoothSqFree M)
        (fun v ↦ ∑ r ∈ smoothSqFree M, F ((eqv fu : ℕ), v, r)),
      ← Fintype.sum_equiv eqv
        (fun fv ↦ ∑ r ∈ smoothSqFree M, F ((eqv fu : ℕ), (eqv fv : ℕ), r))
        (fun v ↦ ∑ r ∈ smoothSqFree M, F ((eqv fu : ℕ), (v : ℕ), r))
        (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun fv _ ↦ ?_
    rw [← Finset.sum_coe_sort (smoothSqFree M)
        (fun r ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), r)),
      ← Fintype.sum_equiv eqv
        (fun fr ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ)))
        (fun r ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), (r : ℕ)))
        (fun _ ↦ rfl)]
  let e : (↥(Nat.primesLE M) → Bool × Bool × Bool) ≃
      ((↥(Nat.primesLE M) → Bool) × (↥(Nat.primesLE M) → Bool) × (↥(Nat.primesLE M) → Bool)) :=
    { toFun := fun g ↦ (fun p ↦ (g p).1, fun p ↦ (g p).2.1, fun p ↦ (g p).2.2)
      invFun := fun t p ↦ (t.1 p, t.2.1 p, t.2.2 p)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hstep2 :
      (∑ fu : ↥(Nat.primesLE M) → Bool, ∑ fv : ↥(Nat.primesLE M) → Bool,
          ∑ fr : ↥(Nat.primesLE M) → Bool, F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ))) =
        ∑ g : ↥(Nat.primesLE M) → Bool × Bool × Bool,
          ∏ p : ↥(Nat.primesLE M), G p (g p).1 (g p).2.1 (g p).2.2 := by
    have hinner : ∀ fu : ↥(Nat.primesLE M) → Bool,
        (∑ fv : ↥(Nat.primesLE M) → Bool, ∑ fr : ↥(Nat.primesLE M) → Bool,
          F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ))) =
        ∑ q : (↥(Nat.primesLE M) → Bool) × (↥(Nat.primesLE M) → Bool),
          F ((eqv fu : ℕ), (eqv q.1 : ℕ), (eqv q.2 : ℕ)) := fun fu ↦
      (Fintype.sum_prod_type' (fun fv fr ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ)))).symm
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type',
      ← Fintype.sum_equiv e (fun g ↦ ∏ p, G p (g p).1 (g p).2.1 (g p).2.2)
        (fun t ↦ F ((eqv t.1 : ℕ), (eqv t.2.1 : ℕ), (eqv t.2.2 : ℕ)))
        (fun g ↦ (hF (fun p ↦ (g p).1) (fun p ↦ (g p).2.1) (fun p ↦ (g p).2.2)).symm)]
  have hstep3 :
      (∑ g : ↥(Nat.primesLE M) → Bool × Bool × Bool,
          ∏ p : ↥(Nat.primesLE M), G p (g p).1 (g p).2.1 (g p).2.2) =
        ∏ p : ↥(Nat.primesLE M), ∑ t : Bool × Bool × Bool, G p t.1 t.2.1 t.2.2 :=
    (Fintype.prod_sum (fun p (t : Bool × Bool × Bool) ↦ G p t.1 t.2.1 t.2.2)).symm
  rw [hstep1, hstep2, hstep3]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type (fun t : Bool × Bool × Bool ↦ G p t.1 t.2.1 t.2.2)]
  refine Finset.sum_congr rfl fun u _ ↦
    Fintype.sum_prod_type (fun q : Bool × Bool ↦ G p u q.1 q.2)

/-! ### Absolute summability of `mainTermOne`, `mainTermTwo`, and truncation tails -/

private lemma mainTermOne_eq_zero_of_bad {q₁ q₂ q₃ : ℕ}
    (hbad : q₁ = 0 ∨ q₂ = 0 ∨ q₃ = 0 ∨ ¬Squarefree q₁ ∨ ¬Squarefree q₂) (p : ℕ × ℕ × ℕ) :
    mainTermOne q₁ q₂ q₃ p = 0 := by
  rw [mainTermOne_def]
  rcases hbad with rfl | rfl | rfl | hnsq1 | hnsq2
  · simp [natLcm3_def]
  · simp [natLcm3_def]
  · simp [natLcm3_def]
  · have hns : ¬Squarefree (natLcm3 q₁ p.1 p.2.1) := fun hsq ↦
      hnsq1 (hsq.squarefree_of_dvd (natLcm3_def q₁ p.1 p.2.1 ▸ Nat.dvd_lcm_left q₁ _))
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  · have hns : ¬Squarefree (natLcm3 q₂ p.1 p.2.2) := fun hsq ↦
      hnsq2 (hsq.squarefree_of_dvd (natLcm3_def q₂ p.1 p.2.2 ▸ Nat.dvd_lcm_left q₂ _))
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

private lemma mainTermOne_ne_zero_props {q₁ q₂ q₃ : ℕ} {p : ℕ × ℕ × ℕ}
    (hne : mainTermOne q₁ q₂ q₃ p ≠ 0) :
    1 ≤ q₁ ∧ 1 ≤ q₂ ∧ 1 ≤ q₃ ∧ Squarefree q₁ ∧ Squarefree q₂ ∧
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ Squarefree p.1 ∧ Squarefree p.2.1 ∧ Squarefree p.2.2 := by
  have hgood : ¬(q₁ = 0 ∨ q₂ = 0 ∨ q₃ = 0 ∨ ¬Squarefree q₁ ∨ ¬Squarefree q₂) := fun hb ↦
    hne (mainTermOne_eq_zero_of_bad hb p)
  push Not at hgood
  have h1 : p.1 ≠ 0 := by rintro h; apply hne; simp [mainTermOne_def, h]
  have h2 : p.2.1 ≠ 0 := by rintro h; apply hne; simp [mainTermOne_def, h]
  have h3 : p.2.2 ≠ 0 := by rintro h; apply hne; simp [mainTermOne_def, h]
  have hs1 : Squarefree p.1 := by
    by_contra hc; apply hne
    simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
  have hs2 : Squarefree p.2.1 := by
    by_contra hc; apply hne
    simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
  have hs3 : Squarefree p.2.2 := by
    by_contra hc; apply hne
    simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
  exact ⟨Nat.pos_of_ne_zero hgood.1, Nat.pos_of_ne_zero hgood.2.1, Nat.pos_of_ne_zero hgood.2.2.1,
    hgood.2.2.2.1, hgood.2.2.2.2, Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2,
    Nat.pos_of_ne_zero h3, hs1, hs2, hs3⟩

private lemma prod_primesLE_not_dvd_bound {q₁ q₂ q₃ M : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq₃ : 1 ≤ q₃) (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hq₁_sub : q₁.primeFactors ⊆ Nat.primesLE M)
    (hq₂_sub : q₂.primeFactors ⊆ Nat.primesLE M)
    (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M) :
    (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
        |mainTermOne q₁ q₂ q₃ (u, v, r)|) ≤
      (Real.log 2) ^ 3 *
        (∏ p ∈ (Nat.primesLE M).filter (fun p ↦ p ∣ q₁ * q₂ * q₃),
          ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p u v r|) *
        Real.exp (∑' n : ℕ, 16 / ((n : ℝ) + 1) ^ 2) := by
  have hsum_eq := sum_smoothSqFree_triple_eq_prod
    (fun p u v r ↦ |localMainFactor q₁ q₂ q₃ p.1 u v r|)
    (fun x ↦ |mainTermOne q₁ q₂ q₃ x| / (Real.log 2) ^ 3)
    (fun fu fv fr ↦ by
      rw [mainTermOne_smoothSqFree_eq_prod hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hq₁_sub hq₂_sub hq₃_sub,
        abs_mul, abs_of_nonneg (pow_nonneg (Real.log_nonneg (by norm_num)) 3),
        Finset.abs_prod, mul_div_cancel_left₀ _ (pow_pos (Real.log_pos one_lt_two) 3).ne'])
  have hlog3_pos : 0 < (Real.log 2) ^ 3 := pow_pos (Real.log_pos one_lt_two) 3
  have hbox_eq : (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
        |mainTermOne q₁ q₂ q₃ (u, v, r)|) =
      (Real.log 2) ^ 3 * ∏ p : ↥(Nat.primesLE M),
        ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p.1 u v r| := by
    have h1 := congrArg ((Real.log 2) ^ 3 * ·) hsum_eq
    rw [Finset.mul_sum] at h1
    have h2 : ∑ u ∈ smoothSqFree M, (Real.log 2) ^ 3 *
        ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
          |mainTermOne q₁ q₂ q₃ (u, v, r)| / (Real.log 2) ^ 3 =
        ∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
          |mainTermOne q₁ q₂ q₃ (u, v, r)| := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact mul_div_cancel₀ _ hlog3_pos.ne'
    rw [← h2, h1]
  rw [hbox_eq, Finset.prod_coe_sort (Nat.primesLE M)
    (fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p u v r|)]
  set f : ℕ → ℝ := fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p u v r|
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE M) (fun p ↦ p ∣ q₁ * q₂ * q₃) f]
  have htail_le : (∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃), f p) ≤
      Real.exp (∑' n : ℕ, 16 / ((n : ℝ) + 1) ^ 2) := by
    set S := (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃)
    have hS_le : ∏ p ∈ S, f p ≤ ∏ p ∈ S, Real.exp (16 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ hf_nn p) fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hp_pr := Nat.prime_of_mem_primesLE hp.1
      have hnd1 : ¬p ∣ q₁ := fun h ↦ hp.2 ((h.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
      have hnd2 : ¬p ∣ q₂ := fun h ↦ hp.2 ((h.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
      have hnd3 : ¬p ∣ q₃ := fun h ↦ hp.2 (h.trans (dvd_mul_left _ _))
      refine (sum_abs_localMainFactor_not_dvd hp_pr hnd1 hnd2 hnd3).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp (16 / ((p : ℝ) - 1) ^ 2)
    rw [← Real.exp_sum] at hS_le
    refine hS_le.trans (Real.exp_le_exp.mpr ?_)
    have hsumm : Summable (fun n : ℕ ↦ 16 / ((n : ℝ) + 1) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr one_lt_two).const_smul (16 : ℝ)
      have hshift : Summable (fun n : ℕ ↦ (16 : ℝ) • ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        (summable_nat_add_iff 1).mpr h
      exact hshift.congr fun n ↦ by push_cast; simp [div_eq_mul_inv]
    have h1 : ∑ p ∈ S, 16 / ((p : ℝ) - 1) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 M, 16 / (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_injOn (· - 1) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
      · intro a ha b hb h
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE] at ha hb
        have ha2 := ha.1.2.two_le; have hb2 := hb.1.2.two_le; dsimp only at h; omega
      · refine Finset.image_subset_iff.mpr fun p hp ↦ ?_
        rw [Finset.mem_filter, Nat.mem_primesLE] at hp
        exact Finset.mem_Icc.mpr ⟨by have := hp.1.2.two_le; omega, by have := hp.1.1; omega⟩
      · intro p hp
        rw [Finset.mem_filter, Nat.mem_primesLE] at hp
        rw [Nat.cast_sub hp.1.2.one_le, Nat.cast_one]
    have h2 : ∑ n ∈ Finset.Icc 1 M, 16 / (n : ℝ) ^ 2 =
        ∑ k ∈ Finset.range M, 16 / ((k : ℝ) + 1) ^ 2 := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only; omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Nat.cast_sub hn.1, Nat.cast_one, sub_add_cancel]
    exact h1.trans_eq h2 |>.trans <| hsumm.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
  rw [mul_assoc ((Real.log 2) ^ 3)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htail_le (Finset.prod_nonneg fun _ _ ↦ hf_nn _)) hlog3_pos.le

/-- Absolute summability of the untangled main-term series `mainTermOne`. -/
theorem summable_abs_mainTermOne (q₁ q₂ q₃ : ℕ) :
    Summable (fun p : ℕ × ℕ × ℕ ↦ |mainTermOne q₁ q₂ q₃ p|) := by
  by_cases hbad : q₁ = 0 ∨ q₂ = 0 ∨ q₃ = 0 ∨ ¬Squarefree q₁ ∨ ¬Squarefree q₂
  · exact (summable_zero).congr fun p ↦ by simp [mainTermOne_eq_zero_of_bad hbad p]
  push Not at hbad
  rcases hbad with ⟨hq1_0, hq2_0, hq3_0, hq1_sq, hq2_sq⟩
  have hq1 : 1 ≤ q₁ := Nat.pos_of_ne_zero hq1_0
  have hq2 : 1 ≤ q₂ := Nat.pos_of_ne_zero hq2_0
  have hq3 : 1 ≤ q₃ := Nat.pos_of_ne_zero hq3_0
  let S₀ := (q₁ * q₂ * q₃).primeFactors
  let B : ℝ := (Real.log 2) ^ 3 *
    (∏ p ∈ S₀, ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, |localMainFactor q₁ q₂ q₃ p u v r|) *
    Real.exp (∑' n : ℕ, 16 / ((n : ℝ) + 1) ^ 2)
  refine summable_of_sum_le (c := B) (fun _ ↦ abs_nonneg _) fun F ↦ ?_
  let F' := F.filter (fun p ↦ mainTermOne q₁ q₂ q₃ p ≠ 0)
  have hF_eq : ∑ p ∈ F, |mainTermOne q₁ q₂ q₃ p| = ∑ p ∈ F', |mainTermOne q₁ q₂ q₃ p| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h, abs_zero]
  let M : ℕ := max (q₁ * q₂ * q₃) (F'.sup fun p ↦ max p.1 (max p.2.1 p.2.2))
  have hsub_q : ∀ {q : ℕ}, 1 ≤ q → q ∣ q₁ * q₂ * q₃ → q.primeFactors ⊆ Nat.primesLE M := by
    intro q hq hdvd p hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)).trans
      ((Nat.le_of_dvd (by positivity) hdvd).trans (le_max_left _ _)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hF'_sub : F' ⊆ smoothSqFree M ×ˢ (smoothSqFree M ×ˢ smoothSqFree M) := by
    intro ⟨u, v, r⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hsup : max u (max v r) ≤ M :=
      (Finset.le_sup hp (f := fun p : ℕ × ℕ × ℕ ↦ max p.1 (max p.2.1 p.2.2))).trans
        (le_max_right _ _)
    obtain ⟨_, _, _, _, _, hu1, hv1, hr1, hsu, hsv, hsr⟩ := mainTermOne_ne_zero_props hp'.2
    have hmem : ∀ {x : ℕ}, 1 ≤ x → Squarefree x → x ≤ M → x ∈ smoothSqFree M := by
      intro x hx1 hsx hxM
      refine mem_smoothSqFree_iff.mpr ⟨hx1, hsx, fun p hp ↦ ?_⟩
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.le_of_dvd hx1 (Nat.dvd_of_mem_primeFactors hp)).trans hxM,
        Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.mem_product.mpr ⟨hmem hu1 hsu ((le_max_left u (max v r)).trans hsup),
      Finset.mem_product.mpr
        ⟨hmem hv1 hsv (((le_max_left v r).trans (le_max_right u _)).trans hsup),
         hmem hr1 hsr (((le_max_right v r).trans (le_max_right u _)).trans hsup)⟩⟩
  have hflt_sub : (Nat.primesLE M).filter (fun p ↦ p ∣ q₁ * q₂ * q₃) = S₀ := by
    ext p; simp only [S₀, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, by positivity⟩,
      fun ⟨hp, hdvd, _⟩ ↦
        ⟨⟨(Nat.le_of_dvd (by positivity) hdvd).trans (le_max_left _ _), hp⟩, hdvd⟩⟩
  have hbd := prod_primesLE_not_dvd_bound hq1 hq2 hq3 hq1_sq hq2_sq
    (hsub_q hq1 ((dvd_mul_right q₁ q₂).trans (dvd_mul_right _ _)))
    (hsub_q hq2 ((dvd_mul_left q₂ q₁).trans (dvd_mul_right _ _)))
    (hsub_q hq3 (dvd_mul_left q₃ _))
  rw [hflt_sub] at hbd
  calc ∑ p ∈ F, |mainTermOne q₁ q₂ q₃ p|
      = ∑ p ∈ F', |mainTermOne q₁ q₂ q₃ p| := hF_eq
    _ ≤ ∑ p ∈ smoothSqFree M ×ˢ (smoothSqFree M ×ˢ smoothSqFree M), |mainTermOne q₁ q₂ q₃ p| :=
        Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ ↦ abs_nonneg _
    _ = ∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
          |mainTermOne q₁ q₂ q₃ (u, v, r)| := by simp_rw [Finset.sum_product]
    _ ≤ B := hbd

/-- Summability of `mainTermOne`. -/
theorem summable_mainTermOne (q₁ q₂ q₃ : ℕ) : Summable (mainTermOne q₁ q₂ q₃) :=
  (summable_abs_mainTermOne q₁ q₂ q₃).of_abs

/-- Summability of the tail-truncation summand in $E_2^{(1)}(q_1, q_2, q_3)$. -/
theorem summable_coeffSErrTwo_term (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
        mainTermOne q₁ q₂ q₃ p
      else 0) :=
  (summable_abs_mainTermOne q₁ q₂ q₃).of_norm_bounded (fun p ↦ by
    split_ifs <;> simp [Real.norm_eq_abs])

private lemma mainTermTwo_eq_eighth_of_odd {q₁ q₂ q₃ : ℕ} (_hq₁ : Odd q₁) (_hq₂ : Odd q₂)
    (hq₃ : Odd q₃) (p : ℕ × ℕ × ℕ) :
    mainTermTwo q₁ q₂ q₃ p =
      if Odd p.1 ∧ Odd p.2.1 ∧ Odd p.2.2 then (1 / 8 : ℝ) * mainTermOne q₁ q₂ q₃ p else 0 := by
  rw [mainTermTwo_def]
  split_ifs with h
  · have hodd_κ : Odd (natLcm3 q₃ p.2.2 p.2.1) :=
      Odd.of_dvd_nat (hq₃.mul (h.2.2.mul h.2.1))
        (natLcm3_def q₃ p.2.2 p.2.1 ▸ (Nat.lcm_dvd_mul _ _).trans
          (mul_dvd_mul_left q₃ (Nat.lcm_dvd_mul _ _)))
    rw [gammaApprox_two_mul_of_odd hodd_κ, mainTermOne_def]; ring
  · rfl

/-- Absolute summability of `mainTermTwo`. -/
theorem summable_abs_mainTermTwo (q₁ q₂ q₃ : ℕ) :
    Summable (fun p : ℕ × ℕ × ℕ ↦ |mainTermTwo q₁ q₂ q₃ p|) := by
  have hdom : ∀ p : ℕ × ℕ × ℕ, |mainTermTwo q₁ q₂ q₃ p| ≤ 2 * |mainTermOne q₁ q₂ q₃ p| := fun p ↦ by
    rw [mainTermTwo_def]
    split_ifs with h
    · rw [mainTermOne_def]
      have hga_le : |gammaApprox (natLcm3 q₃ p.2.2 p.2.1) -
          gammaApprox (2 * natLcm3 q₃ p.2.2 p.2.1)| ≤
          2 * |gammaApprox (natLcm3 q₃ p.2.2 p.2.1)| := by
        set κ := natLcm3 q₃ p.2.2 p.2.1
        have hnn1 := gammaApprox_nonneg κ
        have hnn2 := gammaApprox_nonneg (2 * κ)
        have h2le : gammaApprox (2 * κ) ≤ gammaApprox κ := by
          by_cases hκ : κ = 0
          · simp [hκ]
          · have h2κ : 2 * κ ≠ 0 := by omega
            rw [gammaApprox_def, ite_eq_right_iff.mpr (fun hf ↦ False.elim (h2κ hf)),
              gammaApprox_def, ite_eq_right_iff.mpr (fun hf ↦ False.elim (hκ hf))]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.log_nonneg (by norm_num)) 3)
            by_cases h2dvd : 2 ∣ κ
            · have hpf : (2 * κ).primeFactors = κ.primeFactors := by
                ext r; simp only [Nat.mem_primeFactors]; constructor
                · rintro ⟨hr, hdr, _⟩
                  rcases hr.dvd_mul.mp hdr with h2r | hdr'
                  · rw [(Nat.dvd_prime Nat.prime_two).mp h2r |>.resolve_left hr.ne_one]
                    exact ⟨Nat.prime_two, h2dvd, hκ⟩
                  · exact ⟨hr, hdr', hκ⟩
                · rintro ⟨hr, hdr, _⟩; exact ⟨hr, hdr.trans (dvd_mul_left κ 2), h2κ⟩
              rw [hpf]
              refine Finset.prod_le_prod₀ (fun r _ ↦ localFactorXi_nonneg _ r) fun r _ ↦ ?_
              have hfac :
                  (2 * κ).factorization r = κ.factorization r + (if r = 2 then 1 else 0) := by
                rw [Nat.factorization_mul (by decide) hκ, Finsupp.add_apply,
                  Nat.Prime.factorization Nat.prime_two]
                by_cases hr2 : r = 2
                · subst hr2; simp [add_comm]
                · simp [hr2, Finsupp.single_eq_of_ne hr2]
              by_cases hr2 : r = 2
              · subst hr2
                rw [hfac, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), localFactorXi_def,
                  localFactorXi_def]
                set k := κ.factorization 2
                have hk3 : k + 1 + 2 = k + 3 := by omega
                have hch : ((k + 3).choose 2 : ℝ) = ((k + 2).choose 2 : ℝ) + (k + 2 : ℝ) := by
                  exact_mod_cast (by
                    rw [show k + 3 = (k + 2) + 1 by ring, show (2 : ℕ) = 1 + 1 by rfl,
                      Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
                    (k + 3).choose 2 = (k + 2).choose 2 + (k + 2))
                have hpow3 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 2) * 2 := by rw [pow_succ]
                rw [hk3]; norm_num [hch, hpow3]
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hc2 : (0 : ℝ) ≤ ((k + 2).choose 2 : ℝ) := Nat.cast_nonneg _
                nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 2) by positivity]
              · rw [hfac, ite_eq_right_iff.mpr (fun h ↦ False.elim (hr2 h)), add_zero]
            · have h2nmem : 2 ∉ κ.primeFactors := fun hm ↦ h2dvd (Nat.dvd_of_mem_primeFactors hm)
              have hpf : (2 * κ).primeFactors = insert 2 κ.primeFactors := by
                rw [Nat.primeFactors_mul (by decide) hκ, Nat.Prime.primeFactors Nat.prime_two,
                  Finset.singleton_union]
              have hfac2 : (2 * κ).factorization 2 = 1 := by
                rw [Nat.factorization_mul (by decide) hκ, Finsupp.add_apply,
                  Nat.Prime.factorization_self Nat.prime_two,
                  Nat.factorization_eq_zero_of_not_dvd h2dvd, add_zero]
              rw [hpf, Finset.prod_insert h2nmem, hfac2, localFactorXi_one_two]
              have hrest : (∏ r ∈ κ.primeFactors, localFactorXi ((2 * κ).factorization r) r) =
                  ∏ r ∈ κ.primeFactors, localFactorXi (κ.factorization r) r := by
                refine Finset.prod_congr rfl fun r hr ↦ ?_
                have hr2 : r ≠ 2 := fun hf ↦ h2nmem (hf ▸ hr)
                rw [Nat.factorization_mul (by decide) hκ, Finsupp.add_apply,
                  Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add]
              rw [hrest]
              nlinarith [Finset.prod_nonneg fun r (_ : r ∈ κ.primeFactors) ↦
                localFactorXi_nonneg (κ.factorization r) r]
        rw [abs_of_nonneg (sub_nonneg.mpr h2le), abs_of_nonneg hnn1]; linarith
      rw [abs_mul]; conv_rhs => rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hga_le (abs_nonneg _)).trans_eq ?_; ring
    · simp
  exact ((summable_abs_mainTermOne q₁ q₂ q₃).mul_left 2).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) hdom

/-- Summability of `mainTermTwo`. -/
theorem summable_mainTermTwo (q₁ q₂ q₃ : ℕ) : Summable (mainTermTwo q₁ q₂ q₃) :=
  (summable_abs_mainTermTwo q₁ q₂ q₃).of_abs

/-- Summability of the tail-truncation summand in $E_2^{(2)}(q_1, q_2, q_3)$. -/
theorem summable_coeffSErrTwoTwo_term (R Q : ℝ) (q₁ q₂ q₃ : ℕ) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
        mainTermTwo q₁ q₂ q₃ p
      else 0) :=
  (summable_abs_mainTermTwo q₁ q₂ q₃).of_norm_bounded (fun p ↦ by
    split_ifs <;> simp [Real.norm_eq_abs])

/-! ### Proposition 6.9 -/

private lemma prod_localMainFactor_cases_eq {q₁ q₂ q₃ : ℕ} {P : Finset ℕ}
    (hP_pr : ∀ p ∈ P, p.Prime)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂) (hq₃_1 : 1 ≤ q₃)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    (hq₁_sub : q₁.primeFactors ⊆ P) (hq₂_sub : q₂.primeFactors ⊆ P)
    (hq₃_sub : q₃.primeFactors ⊆ P) :
    (∏ p ∈ P,
      (if p ∣ q₁ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
       else if p ∣ q₂ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
       else if p ∣ q₃ then ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
         localFactorXi (q₃.factorization p) p
       else eulerFactorC p)) =
      multFuncH (q₁ * q₂) * multFuncK q₃ *
        ∏ p ∈ P.filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃), eulerFactorC p := by
  have hq₁ : q₁ ≠ 0 := hq₁_sq.ne_zero
  have hq₂ : q₂ ≠ 0 := hq₂_sq.ne_zero
  have hq₃ : q₃ ≠ 0 := by omega
  let g : ℕ → ℝ := fun p ↦
    if p ∣ q₁ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
    else if p ∣ q₂ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
    else if p ∣ q₃ then ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
      localFactorXi (q₃.factorization p) p
    else eulerFactorC p
  change (∏ p ∈ P, g p) = _
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p ↦ p ∣ q₁ * q₂ * q₃) g]
  have hpart : P.filter (fun p ↦ p ∣ q₁ * q₂ * q₃) =
      q₁.primeFactors ∪ q₂.primeFactors ∪ q₃.primeFactors := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpP, hd⟩
      have hp := hP_pr p hpP
      rcases hp.dvd_mul.mp hd with hd12 | hd3
      · rcases hp.dvd_mul.mp hd12 with hd1 | hd2
        · exact Or.inl (Or.inl ⟨hp, hd1, hq₁⟩)
        · exact Or.inl (Or.inr ⟨hp, hd2, hq₂⟩)
      · exact Or.inr ⟨hp, hd3, hq₃⟩
    · rintro ((⟨hp, hd1, _⟩ | ⟨hp, hd2, _⟩) | ⟨hp, hd3, _⟩)
      · exact ⟨hq₁_sub (Nat.mem_primeFactors.mpr ⟨hp, hd1, hq₁⟩),
          (hd1.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)⟩
      · exact ⟨hq₂_sub (Nat.mem_primeFactors.mpr ⟨hp, hd2, hq₂⟩),
          (hd2.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)⟩
      · exact ⟨hq₃_sub (Nat.mem_primeFactors.mpr ⟨hp, hd3, hq₃⟩), hd3.trans (dvd_mul_left _ _)⟩
  have hd12 : Disjoint q₁.primeFactors q₂.primeFactors := hc12.disjoint_primeFactors
  have hd12_3 : Disjoint (q₁.primeFactors ∪ q₂.primeFactors) q₃.primeFactors :=
    Finset.disjoint_union_left.mpr ⟨hc13.disjoint_primeFactors, hc23.disjoint_primeFactors⟩
  have hprod_split : (∏ p ∈ P.filter (fun p ↦ p ∣ q₁ * q₂ * q₃), g p) =
      multFuncH (q₁ * q₂) * multFuncK q₃ := by
    rw [hpart, Finset.prod_union hd12_3, Finset.prod_union hd12]
    have hp1 : ∏ p ∈ q₁.primeFactors, g p = multFuncH q₁ := by
      rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq₁ h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq₁_sq))]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp [g, Nat.dvd_of_mem_primeFactors hp]
    have hp2 : ∏ p ∈ q₂.primeFactors, g p = multFuncH q₂ := by
      rw [multFuncH_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq₂ h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq₂_sq))]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hd2 : p ∣ q₂ := Nat.dvd_of_mem_primeFactors hp
      have hnd1 : ¬p ∣ q₁ := fun hd1 ↦
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hc12 ▸ Nat.dvd_gcd hd1 hd2)
      simp [g, hnd1, hd2]
    have hp3 : ∏ p ∈ q₃.primeFactors, g p = multFuncK q₃ := by
      rw [multFuncK_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq₃ h))]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hd3 : p ∣ q₃ := Nat.dvd_of_mem_primeFactors hp
      have hnd1 : ¬p ∣ q₁ := fun hd1 ↦
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hc13 ▸ Nat.dvd_gcd hd1 hd3)
      have hnd2 : ¬p ∣ q₂ := fun hd2 ↦
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one (hc23 ▸ Nat.dvd_gcd hd2 hd3)
      simp [g, hnd1, hnd2, hd3]
    rw [hp1, hp2, hp3, multFuncH_mul_of_coprime hc12]
  have hprod_tail : (∏ p ∈ P.filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃), g p) =
      ∏ p ∈ P.filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃), eulerFactorC p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnd := (Finset.mem_filter.mp hp).2
    have h1 : ¬p ∣ q₁ := fun h ↦ hnd ((h.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
    have h2 : ¬p ∣ q₂ := fun h ↦ hnd ((h.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
    have h3 : ¬p ∣ q₃ := fun h ↦ hnd (h.trans (dvd_mul_left _ _))
    simp [g, h1, h2, h3]
  rw [hprod_split, hprod_tail]

private lemma sum_smoothSqFree_mainTermOne_eq_prod {q₁ q₂ q₃ M : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    (hq₁_sub : q₁.primeFactors ⊆ Nat.primesLE M)
    (hq₂_sub : q₂.primeFactors ⊆ Nat.primesLE M)
    (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M) :
    (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
        mainTermOne q₁ q₂ q₃ (u, v, r)) =
      (Real.log 2) ^ 3 * multFuncH (q₁ * q₂) * multFuncK q₃ *
        ∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q₁ * q₂ * q₃), eulerFactorC p := by
  have hlog3 : 0 < (Real.log 2) ^ 3 := pow_pos (Real.log_pos one_lt_two) 3
  have hsum := sum_smoothSqFree_triple_eq_prod
    (fun p u v r ↦ localMainFactor q₁ q₂ q₃ p.1 u v r)
    (fun x ↦ mainTermOne q₁ q₂ q₃ x / (Real.log 2) ^ 3)
    (fun fu fv fr ↦ by
      rw [mainTermOne_smoothSqFree_eq_prod hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hq₁_sub hq₂_sub hq₃_sub,
        mul_div_cancel_left₀ _ hlog3.ne'])
  have hbox : (∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
        mainTermOne q₁ q₂ q₃ (u, v, r)) =
      (Real.log 2) ^ 3 * ∏ p ∈ Nat.primesLE M,
        (if p ∣ q₁ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
         else if p ∣ q₂ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
         else if p ∣ q₃ then ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
           localFactorXi (q₃.factorization p) p
         else eulerFactorC p) := by
    have h1 := congrArg ((Real.log 2) ^ 3 * ·) hsum
    rw [Finset.mul_sum] at h1
    have h2 : ∑ u ∈ smoothSqFree M, (Real.log 2) ^ 3 *
        ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
          mainTermOne q₁ q₂ q₃ (u, v, r) / (Real.log 2) ^ 3 =
        ∑ u ∈ smoothSqFree M, ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
          mainTermOne q₁ q₂ q₃ (u, v, r) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact mul_div_cancel₀ _ hlog3.ne'
    rw [← h2, h1]; congr 1
    rw [Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localMainFactor q₁ q₂ q₃ p u v r)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primesLE hp
    exact localMainFactor_sum_cases hp_pr
      (fun ⟨h1, h2⟩ ↦ hp_pr.not_dvd_one (hc12 ▸ Nat.dvd_gcd h1 h2))
      (fun ⟨h2, h3⟩ ↦ hp_pr.not_dvd_one (hc23 ▸ Nat.dvd_gcd h2 h3))
      (fun ⟨h1, h3⟩ ↦ hp_pr.not_dvd_one (hc13 ▸ Nat.dvd_gcd h1 h3))
  rw [hbox, prod_localMainFactor_cases_eq (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)
    hq₁_sq hq₂_sq hq₃ hc12 hc23 hc13 hq₁_sub hq₂_sub hq₃_sub]
  ring

private def primesLEFinset (M : ℕ) : Finset Nat.Primes :=
  (Nat.primesLE M).attach.map
    ⟨fun p : ↥(Nat.primesLE M) ↦ (⟨p.1, Nat.prime_of_mem_primesLE p.2⟩ : Nat.Primes),
     fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)⟩

private lemma mem_primesLEFinset {M : ℕ} {p : Nat.Primes} :
    p ∈ primesLEFinset M ↔ (p : ℕ) ≤ M := by
  rw [primesLEFinset, Finset.mem_map]
  constructor
  · rintro ⟨⟨q, hq⟩, _, heq⟩
    have hqp : q = (p : ℕ) := congrArg (fun x : Nat.Primes ↦ (x : ℕ)) heq
    exact hqp ▸ (Nat.mem_primesLE.mp hq).1
  · intro hM
    exact ⟨⟨(p : ℕ), Nat.mem_primesLE.mpr ⟨hM, p.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma prod_primesLEFinset {M q : ℕ} (g : ℕ → ℝ) :
    (∏ p ∈ primesLEFinset M, if ¬((p : ℕ) ∣ q) then g (p : ℕ) else 1) =
      ∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q), g p := by
  rw [primesLEFinset, Finset.prod_map]
  refine (Finset.prod_attach (Nat.primesLE M) (fun p ↦ if ¬p ∣ q then g p else 1)).trans ?_
  exact (Finset.prod_filter (s := Nat.primesLE M) (fun p ↦ ¬p ∣ q) g).symm

private lemma dist_mul_tprod_lt {coeff ε : ℝ} {s : Finset Nat.Primes} {f : Nat.Primes → ℝ}
    (hs : dist (∏ p ∈ s, f p) (∏' p : Nat.Primes, f p) < ε / (2 * (|coeff| + 1))) :
    dist (coeff * ∏ p ∈ s, f p) (coeff * ∏' p : Nat.Primes, f p) < ε / 2 := by
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  calc |coeff| * dist (∏ p ∈ s, f p) (∏' p : Nat.Primes, f p)
      ≤ |coeff| * (ε / (2 * (|coeff| + 1))) := mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)
    _ < (|coeff| + 1) * (ε / (2 * (|coeff| + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (dist_nonneg.trans_lt hs)
    _ = ε / 2 := by field_simp [show |coeff| + 1 ≠ 0 by positivity]

private lemma tprod_eulerFactorC_eq (q : ℕ) :
    (∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then
        1 + (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) else 1) =
      ∏' p : Nat.Primes, if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1 :=
  tprod_congr fun p ↦ by by_cases hp : (p : ℕ) ∣ q <;> simp [hp, eulerFactorC]

/-- Proposition 6.9 (`\label{prop:main terms for S}`, first part):
for $q_1, q_2, q_3 \ge 1$ pairwise coprime with $q_1, q_2$ squarefree,
$S_{\mathrm{main}}^{(1)}(q_1, q_2, q_3) = C(q_1 q_2 q_3)\, h(q_1 q_2)\, k(q_3)$. -/
theorem coeffSMainOne_eq {q₁ q₂ q₃ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃) :
    coeffSMainOne q₁ q₂ q₃ =
      eulerConstC (q₁ * q₂ * q₃) * multFuncH (q₁ * q₂) * multFuncK q₃ := by
  let q := q₁ * q₂ * q₃
  let f : Nat.Primes → ℝ := fun p ↦ if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1
  have hmult : Multipliable f := multipliable_eulerC q
  have hsum : Summable (mainTermOne q₁ q₂ q₃) := summable_mainTermOne q₁ q₂ q₃
  let coeff : ℝ := (Real.log 2) ^ 3 * multFuncH (q₁ * q₂) * multFuncK q₃
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε / 2) (half_pos hε)
  obtain ⟨s₀, hs₀⟩ :=
    Metric.tendsto_atTop.mp hmult.hasProd (ε / (2 * (|coeff| + 1))) (by positivity)
  let M : ℕ := max q (max (F₀.sup fun p ↦ max p.1 (max p.2.1 p.2.2)) (s₀.sup (· : Nat.Primes → ℕ)))
  have hsub_q : ∀ {r : ℕ}, 1 ≤ r → r ∣ q → r.primeFactors ⊆ Nat.primesLE M := fun hr hdr p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)).trans
      ((Nat.le_of_dvd (by positivity) hdr).trans (le_max_left _ _)),
      Nat.prime_of_mem_primeFactors hp⟩
  let T_M := smoothSqFree M ×ˢ (smoothSqFree M ×ˢ smoothSqFree M)
  have hF_sum : dist (∑ x ∈ F₀ ∪ T_M, mainTermOne q₁ q₂ q₃ x) (coeffSMainOne q₁ q₂ q₃) < ε / 2 :=
    hF₀ (F₀ ∪ T_M) Finset.subset_union_left
  have hF_eq : ∑ x ∈ F₀ ∪ T_M, mainTermOne q₁ q₂ q₃ x = ∑ x ∈ T_M, mainTermOne q₁ q₂ q₃ x := by
    refine (Finset.sum_subset Finset.subset_union_right fun x hx hnot ↦ ?_).symm
    by_contra hne
    obtain ⟨_, _, _, _, _, h1, h2, h3, hs1, hs2, hs3⟩ := mainTermOne_ne_zero_props hne
    have hsup : max x.1 (max x.2.1 x.2.2) ≤ M :=
      (Finset.le_sup ((Finset.mem_union.mp hx).resolve_right hnot)
        (f := fun p : ℕ × ℕ × ℕ ↦ max p.1 (max p.2.1 p.2.2))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hmem : ∀ {y : ℕ}, 1 ≤ y → Squarefree y → y ≤ M → y ∈ smoothSqFree M := fun hy hsy hyM ↦
      mem_smoothSqFree_iff.mpr ⟨hy, hsy, fun p hp ↦ Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hy (Nat.dvd_of_mem_primeFactors hp)).trans hyM,
         Nat.prime_of_mem_primeFactors hp⟩⟩
    exact hnot (Finset.mem_product.mpr ⟨hmem h1 hs1 (by omega),
      Finset.mem_product.mpr ⟨hmem h2 hs2 (by omega), hmem h3 hs3 (by omega)⟩⟩)
  let s : Finset Nat.Primes := primesLEFinset M
  have hs₀_sub : s₀ ⊆ s := fun p hp ↦ mem_primesLEFinset.mpr <|
    (Finset.le_sup hp (f := (· : Nat.Primes → ℕ))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hT_M_eq : ∑ x ∈ T_M, mainTermOne q₁ q₂ q₃ x = coeff * ∏ p ∈ s, f p := by
    change _ = coeff * ∏ p ∈ primesLEFinset M, if ¬((p : ℕ) ∣ q) then eulerFactorC (p : ℕ) else 1
    rw [prod_primesLEFinset]; simp_rw [T_M, Finset.sum_product]
    exact sum_smoothSqFree_mainTermOne_eq_prod hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13
      (hsub_q hq₁ ((dvd_mul_right q₁ q₂).trans (dvd_mul_right _ _)))
      (hsub_q hq₂ ((dvd_mul_left q₂ q₁).trans (dvd_mul_right _ _)))
      (hsub_q hq₃ (dvd_mul_left q₃ _))
  have hrhs : eulerConstC q * multFuncH (q₁ * q₂) * multFuncK q₃ =
      coeff * ∏' p : Nat.Primes, f p := by
    rw [eulerConstC_def, tprod_eulerFactorC_eq]; dsimp only [coeff, f, q]; ring
  rw [hrhs]; rw [hF_eq, hT_M_eq] at hF_sum
  exact (le_trans (dist_triangle_left _ _ _)
    (add_le_add hF_sum.le (dist_mul_tprod_lt (hs₀ s hs₀_sub)).le)).trans_eq (add_halves ε)

/-- Proposition 6.9 (`\label{prop:main terms for S}`, second part):
for odd pairwise coprime $q_1, q_2, q_3 \ge 1$ with $q_1, q_2$ squarefree,
$S_{\mathrm{main}}^{(2)}(q_1, q_2, q_3) = \frac{1}{14} S_{\mathrm{main}}^{(1)}(q_1, q_2, q_3)$. -/
theorem coeffSMainTwo_eq {q₁ q₂ q₃ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₃_odd : Odd q₃)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃) :
    coeffSMainTwo q₁ q₂ q₃ = (1 / 14 : ℝ) * coeffSMainOne q₁ q₂ q₃ := by
  let q := q₁ * q₂ * q₃
  have hq_odd : Odd q := (hq₁_odd.mul hq₂_odd).mul hq₃_odd
  let f : Nat.Primes → ℝ := fun p ↦ if ¬((p : ℕ) ∣ q) then eulerFactorC p else 1
  have hmult : Multipliable f := multipliable_eulerC q
  have hsum2 : Summable (mainTermTwo q₁ q₂ q₃) := summable_mainTermTwo q₁ q₂ q₃
  have hmain1 := coeffSMainOne_eq hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13
  let coeff : ℝ := (1 / 14 : ℝ) * ((Real.log 2) ^ 3 * multFuncH (q₁ * q₂) * multFuncK q₃)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsum2.hasSum (ε / 4) (by positivity)
  obtain ⟨s₀, hs₀⟩ :=
    Metric.tendsto_atTop.mp hmult.hasProd (ε / (2 * (|coeff| + 1))) (by positivity)
  let M : ℕ := max (max 2 q)
    (max (F₀.sup fun p ↦ max p.1 (max p.2.1 p.2.2)) (s₀.sup (· : Nat.Primes → ℕ)))
  have h2M : 2 ≤ M := (le_max_left 2 q).trans (le_max_left _ _)
  have hsub_q : ∀ {r : ℕ}, 1 ≤ r → r ∣ q → r.primeFactors ⊆ Nat.primesLE M := fun hr hdr p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)).trans
      ((Nat.le_of_dvd (by positivity) hdr).trans ((le_max_right 2 q).trans (le_max_left _ _))),
      Nat.prime_of_mem_primeFactors hp⟩
  let T_M := smoothSqFree M ×ˢ (smoothSqFree M ×ˢ smoothSqFree M)
  have hF_sum : dist (∑ x ∈ F₀ ∪ T_M, mainTermTwo q₁ q₂ q₃ x) (∑' x, mainTermTwo q₁ q₂ q₃ x) <
      ε / 4 := hF₀ (F₀ ∪ T_M) Finset.subset_union_left
  have hF_eq : ∑ x ∈ F₀ ∪ T_M, mainTermTwo q₁ q₂ q₃ x = ∑ x ∈ T_M, mainTermTwo q₁ q₂ q₃ x := by
    refine (Finset.sum_subset Finset.subset_union_right fun x hx hnot ↦ ?_).symm
    by_contra hne
    rw [mainTermTwo_eq_eighth_of_odd hq₁_odd hq₂_odd hq₃_odd] at hne
    split_ifs at hne with _
    · obtain ⟨_, _, _, _, _, h1, h2, h3, hs1, hs2, hs3⟩ :=
        @mainTermOne_ne_zero_props q₁ q₂ q₃ x (fun h0 ↦ hne (by rw [h0, mul_zero]))
      have hsup : max x.1 (max x.2.1 x.2.2) ≤ M :=
        (Finset.le_sup ((Finset.mem_union.mp hx).resolve_right hnot)
          (f := fun p : ℕ × ℕ × ℕ ↦ max p.1 (max p.2.1 p.2.2))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hmem : ∀ {y : ℕ}, 1 ≤ y → Squarefree y → y ≤ M → y ∈ smoothSqFree M := fun hy hsy hyM ↦
        mem_smoothSqFree_iff.mpr ⟨hy, hsy, fun p hp ↦ Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hy (Nat.dvd_of_mem_primeFactors hp)).trans hyM,
           Nat.prime_of_mem_primeFactors hp⟩⟩
      exact hnot (Finset.mem_product.mpr ⟨hmem h1 hs1 (by omega),
        Finset.mem_product.mpr ⟨hmem h2 hs2 (by omega), hmem h3 hs3 (by omega)⟩⟩)
    · exact absurd rfl hne
  have h2_mem_LE : 2 ∈ Nat.primesLE M := Nat.mem_primesLE.mpr ⟨h2M, Nat.prime_two⟩
  let s : Finset Nat.Primes := primesLEFinset M
  have hs₀_sub : s₀ ⊆ s := fun p hp ↦ mem_primesLEFinset.mpr <|
    (Finset.le_sup hp (f := (· : Nat.Primes → ℕ))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hprod_s_eq : (∏ p ∈ s, f p) =
      (7 / 2 : ℝ) * ∏ p ∈ ((Nat.primesLE M).erase 2).filter (fun p ↦ ¬p ∣ q), eulerFactorC p := by
    change (∏ p ∈ primesLEFinset M, if ¬((p : ℕ) ∣ q) then eulerFactorC (p : ℕ) else 1) = _
    rw [prod_primesLEFinset]
    have h2_in : 2 ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q) :=
      Finset.mem_filter.mpr ⟨h2_mem_LE, hq_odd.not_two_dvd_nat⟩
    rw [← Finset.mul_prod_erase ((Nat.primesLE M).filter (fun p ↦ ¬p ∣ q)) eulerFactorC h2_in]
    rw [show eulerFactorC 2 = 7 / 2 by rw [eulerFactorC]; norm_num]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]; tauto
  let G₂ : ↥(Nat.primesLE M) → Bool → Bool → Bool → ℝ := fun p u v r ↦
    if (p : ℕ) = 2 then if !u && !v && !r then 1 else 0 else localMainFactor q₁ q₂ q₃ p.1 u v r
  have hlog3 : 0 < (Real.log 2) ^ 3 := pow_pos (Real.log_pos one_lt_two) 3
  have hF2 : ∀ fu fv fr : ↥(Nat.primesLE M) → Bool,
      (if Odd (smoothSqFreeEquiv M fu : ℕ) ∧ Odd (smoothSqFreeEquiv M fv : ℕ) ∧
          Odd (smoothSqFreeEquiv M fr : ℕ) then
        (1 / 8 : ℝ) * mainTermOne q₁ q₂ q₃ ((smoothSqFreeEquiv M fu : ℕ),
          (smoothSqFreeEquiv M fv : ℕ), (smoothSqFreeEquiv M fr : ℕ)) else 0) /
          ((Real.log 2) ^ 3 / 8) =
        ∏ p : ↥(Nat.primesLE M), G₂ p (fu p) (fv p) (fr p) := fun fu fv fr ↦ by
    have hodd_iff : ∀ f : ↥(Nat.primesLE M) → Bool,
        Odd (smoothSqFreeEquiv M f : ℕ) ↔ f ⟨2, h2_mem_LE⟩ = false := fun f ↦ by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd, prod_dvd_smoothSqFree_equiv f ⟨2, h2_mem_LE⟩]
      cases f ⟨2, h2_mem_LE⟩ <;> simp
    simp only [hodd_iff fu, hodd_iff fv, hodd_iff fr]
    by_cases h2f : fu ⟨2, h2_mem_LE⟩ = false ∧ fv ⟨2, h2_mem_LE⟩ = false ∧
        fr ⟨2, h2_mem_LE⟩ = false
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2f)),
        mainTermOne_smoothSqFree_eq_prod hq₁ hq₂ hq₃ hq₁_sq hq₂_sq
          (hsub_q hq₁ ((dvd_mul_right q₁ q₂).trans (dvd_mul_right _ _)))
          (hsub_q hq₂ ((dvd_mul_left q₂ q₁).trans (dvd_mul_right _ _)))
          (hsub_q hq₃ (dvd_mul_left q₃ _))]
      rw [show (1 / 8 : ℝ) * ((Real.log 2) ^ 3 *
          ∏ p : ↥(Nat.primesLE M), localMainFactor q₁ q₂ q₃ p.1 (fu p) (fv p) (fr p)) /
          ((Real.log 2) ^ 3 / 8) =
          ∏ p : ↥(Nat.primesLE M), localMainFactor q₁ q₂ q₃ p.1 (fu p) (fv p) (fr p) by
        field_simp [hlog3.ne']]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases hp2 : (p : ℕ) = 2
      · have hp_eq : p = (⟨2, h2_mem_LE⟩ : ↥(Nat.primesLE M)) := Subtype.ext hp2
        simp only [G₂, ↓reduceIte, hp_eq, h2f.1, h2f.2.1, h2f.2.2, localMainFactor]
        simp [hq₁_odd.not_two_dvd_nat, hq₂_odd.not_two_dvd_nat, hq₃_odd.not_two_dvd_nat]
      · simp only [G₂, hp2, ↓reduceIte]
    · have hzero : (∏ p : ↥(Nat.primesLE M), G₂ p (fu p) (fv p) (fr p)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨2, h2_mem_LE⟩) (by
          dsimp only [G₂]; simp only [↓reduceIte]; split_ifs with h
          · exfalso; apply h2f
            simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
            exact ⟨h.1.1, h.1.2, h.2⟩
          · rfl)
      rw [hzero]; simp [h2f]
  have hsum_T_M := sum_smoothSqFree_triple_eq_prod G₂
    (fun x ↦ mainTermTwo q₁ q₂ q₃ x / ((Real.log 2) ^ 3 / 8))
    (fun fu fv fr ↦ by
      simp_rw [mainTermTwo_eq_eighth_of_odd hq₁_odd hq₂_odd hq₃_odd]; exact hF2 fu fv fr)
  have hT_M_eq2 : 2 * (∑ x ∈ T_M, mainTermTwo q₁ q₂ q₃ x) = coeff * ∏ p ∈ s, f p := by
    have h1 : (∑ x ∈ T_M, mainTermTwo q₁ q₂ q₃ x) =
        ((Real.log 2) ^ 3 / 8) * ∏ p : ↥(Nat.primesLE M),
          ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, G₂ p u v r := by
      have hm := congrArg (((Real.log 2) ^ 3 / 8) * ·) hsum_T_M
      rw [Finset.mul_sum] at hm
      have h2 : ∑ u ∈ smoothSqFree M, ((Real.log 2) ^ 3 / 8) *
          ∑ v ∈ smoothSqFree M, ∑ r ∈ smoothSqFree M,
            mainTermTwo q₁ q₂ q₃ (u, v, r) / ((Real.log 2) ^ 3 / 8) =
          ∑ x ∈ T_M, mainTermTwo q₁ q₂ q₃ x := by
        simp_rw [T_M, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_cancel₀ _ (by positivity)
      rw [← h2, hm]
    rw [h1, Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
        if p = 2 then if !u && !v && !r then 1 else 0 else localMainFactor q₁ q₂ q₃ p u v r)]
    have h2_term : ∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
        (if (2 : ℕ) = 2 then if !u && !v && !r then (1 : ℝ) else 0
         else localMainFactor q₁ q₂ q₃ 2 u v r) = 1 := by
      simp only [↓reduceIte, Fintype.sum_bool, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true]
      norm_num
    rw [← Finset.mul_prod_erase (Nat.primesLE M) _ h2_mem_LE, h2_term, one_mul]
    have hnot2_sub : ∀ {r : ℕ}, r ∣ q → r.primeFactors ⊆ (Nat.primesLE M).erase 2 := fun hdr p hp ↦
      Finset.mem_erase.mpr ⟨fun hp2 ↦ hq_odd.not_two_dvd_nat
        ((hp2 ▸ Nat.dvd_of_mem_primeFactors hp).trans hdr),
        hsub_q (Nat.pos_of_ne_zero (fun h0 ↦ by
          subst h0; exact hq_odd.pos.ne' (zero_dvd_iff.mp hdr))) hdr hp⟩
    have her_eq : ∏ p ∈ (Nat.primesLE M).erase 2,
        (∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
          if p = 2 then if !u && !v && !r then (1 : ℝ) else 0
          else localMainFactor q₁ q₂ q₃ p u v r) =
        ∏ p ∈ (Nat.primesLE M).erase 2,
          (if p ∣ q₁ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
           else if p ∣ q₂ then -(((p : ℝ) - 1) / (p : ℝ) ^ 2)
           else if p ∣ q₃ then ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2) *
             localFactorXi (q₃.factorization p) p
           else eulerFactorC p) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_pr := Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hp).2
      simp only [hp_ne2, ↓reduceIte]
      exact localMainFactor_sum_cases hp_pr
        (fun ⟨h1, h2⟩ ↦ hp_pr.not_dvd_one (hc12 ▸ Nat.dvd_gcd h1 h2))
        (fun ⟨h2, h3⟩ ↦ hp_pr.not_dvd_one (hc23 ▸ Nat.dvd_gcd h2 h3))
        (fun ⟨h1, h3⟩ ↦ hp_pr.not_dvd_one (hc13 ▸ Nat.dvd_gcd h1 h3))
    rw [her_eq, prod_localMainFactor_cases_eq
      (fun _ hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hp).2)
      hq₁_sq hq₂_sq hq₃ hc12 hc23 hc13
      (hnot2_sub ((dvd_mul_right q₁ q₂).trans (dvd_mul_right _ _)))
      (hnot2_sub ((dvd_mul_left q₂ q₁).trans (dvd_mul_right _ _)))
      (hnot2_sub (dvd_mul_left q₃ _)), hprod_s_eq]
    dsimp only [coeff, q]; ring
  have hrhs : (1 / 14 : ℝ) * coeffSMainOne q₁ q₂ q₃ = coeff * ∏' p : Nat.Primes, f p := by
    rw [hmain1, eulerConstC_def, tprod_eulerFactorC_eq]; dsimp only [coeff, f, q]; ring
  rw [coeffSMainTwo_def, hrhs]
  have h1 : dist (2 * ∑' x, mainTermTwo q₁ q₂ q₃ x) (coeff * ∏ p ∈ s, f p) < ε / 2 := by
    rw [← hF_eq] at hT_M_eq2
    rw [← hT_M_eq2, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pos]
    calc 2 * |∑' x, mainTermTwo q₁ q₂ q₃ x - ∑ x ∈ F₀ ∪ T_M, mainTermTwo q₁ q₂ q₃ x|
        = 2 * dist (∑ x ∈ F₀ ∪ T_M, mainTermTwo q₁ q₂ q₃ x) (∑' x, mainTermTwo q₁ q₂ q₃ x) := by
          rw [Real.dist_eq, abs_sub_comm]
      _ < 2 * (ε / 4) := mul_lt_mul_of_pos_left hF_sum two_pos
      _ = ε / 2 := by ring
  exact (le_trans (dist_triangle _ (coeff * ∏ p ∈ s, f p) _)
    (add_le_add h1.le (dist_mul_tprod_lt (hs₀ s hs₀_sub)).le)).trans_eq (add_halves ε)

/-! ### Exact decomposition $S^{(i)} = S_{\mathrm{main}}^{(i)} + E_1^{(i)} + E_2^{(i)}$ -/

/-- Exact decomposition $S^{(1)}(q_1, q_2, q_3) = S_{\mathrm{main}}^{(1)}(q_1, q_2, q_3) +
E_1^{(1)}(q_1, q_2, q_3) + E_2^{(1)}(q_1, q_2, q_3)$ (Definition 6.8). -/
theorem coeffSOne_eq_add_err {R Q : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (T : ℝ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (q₃ : ℕ) :
    coeffSOne R Q T q₁ q₂ q₃ =
      coeffSMainOne q₁ q₂ q₃ + coeffSErrOne R Q T q₁ q₂ q₃ + coeffSErrTwo R Q q₁ q₂ q₃ := by
  let f_in : ℕ × ℕ × ℕ → ℝ := fun p ↦
    if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q then
      mainTermOne q₁ q₂ q₃ p else 0
  let B := Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊R⌋₊ ×ˢ Finset.Icc 1 ⌊Q⌋₊)
  have hzero : ∀ p : ℕ × ℕ × ℕ, p ∉ B → f_in p = 0 := fun ⟨u, v, r⟩ hp ↦ by
    by_contra hne; dsimp only [f_in] at hne; split_ifs at hne with hc
    · obtain ⟨_, _, _, _, _, hu1, hv1, hr1, _, _, _⟩ := mainTermOne_ne_zero_props hne
      have hL1 := one_le_natLcm3 hq₁ hu1 hv1; have hL2 := one_le_natLcm3 hq₂ hu1 hr1
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, Nat.le_floor <|
          (Nat.cast_le.mpr (Nat.le_of_dvd hL1 (natLcm3_dvd_iff.mp dvd_rfl).2.1)).trans hc.1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, Nat.le_floor <|
          (Nat.cast_le.mpr (Nat.le_of_dvd hL1 (natLcm3_dvd_iff.mp dvd_rfl).2.2)).trans hc.1⟩,
          Finset.mem_Icc.mpr ⟨hr1, Nat.le_floor <|
          (Nat.cast_le.mpr (Nat.le_of_dvd hL2 (natLcm3_dvd_iff.mp dvd_rfl).2.2)).trans hc.2⟩⟩⟩)
    · exact absurd rfl hne
  have htsum_eq : ∑' p : ℕ × ℕ × ℕ, f_in p =
      ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
        f_in (u, v, r) := by rw [tsum_eq_sum hzero]; dsimp only [B]; simp_rw [Finset.sum_product]
  have hsub_tsum :
      coeffSMainOne q₁ q₂ q₃ + coeffSErrTwo R Q q₁ q₂ q₃ = ∑' p : ℕ × ℕ × ℕ, f_in p := by
    rw [coeffSMainOne_def, coeffSErrTwo_def, ← sub_eq_add_neg,
      ← (summable_mainTermOne q₁ q₂ q₃).tsum_sub (summable_coeffSErrTwo_term R Q q₁ q₂ q₃)]
    exact tsum_congr fun p ↦ by dsimp only [f_in]; split_ifs <;> ring
  have hdiff_fin : coeffSOne R Q T q₁ q₂ q₃ - coeffSErrOne R Q T q₁ q₂ q₃ =
      ∑ u ∈ Finset.Icc 1 ⌊R⌋₊, ∑ v ∈ Finset.Icc 1 ⌊R⌋₊, ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊,
        f_in (u, v, r) := by
    rw [coeffSOne_eq_alt hR hQ T hq₁ hq₂ q₃, coeffSErrOne_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [f_in]; rw [mainTermOne_def, natLcm3_comm_right q₃ r v]; split_ifs <;> ring
  linarith

/-- Exact decomposition $S^{(2)}(q_1, q_2, q_3) = S_{\mathrm{main}}^{(2)}(q_1, q_2, q_3) +
E_1^{(2)}(q_1, q_2, q_3) + E_2^{(2)}(q_1, q_2, q_3)$ (Definition 6.8). -/
theorem coeffSTwo_eq_add_err {R Q : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (T : ℝ)
    {q₁ q₂ q₃ : ℕ} (hq₁ : Odd q₁) (hq₂ : Odd q₂) (hq₃ : Odd q₃) :
    coeffSTwo R Q T q₁ q₂ q₃ =
      coeffSMainTwo q₁ q₂ q₃ + coeffSErrOneTwo R Q T q₁ q₂ q₃ + coeffSErrTwoTwo R Q q₁ q₂ q₃ := by
  have hq₁_1 : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
  have hq₂_1 : 1 ≤ q₂ := by rcases hq₂ with ⟨k, rfl⟩; omega
  let f_in : ℕ × ℕ × ℕ → ℝ := fun p ↦
    if (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2 then
      mainTermTwo q₁ q₂ q₃ p else 0
  let B := ((Finset.Icc 1 ⌊R / 2⌋₊).filter Odd) ×ˢ
    (((Finset.Icc 1 ⌊R / 2⌋₊).filter Odd) ×ˢ ((Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd))
  have hzero : ∀ p : ℕ × ℕ × ℕ, p ∉ B → f_in p = 0 := fun ⟨u, v, r⟩ hp ↦ by
    by_contra hne; dsimp only [f_in] at hne; split_ifs at hne with hc
    · rw [mainTermTwo_def] at hne; split_ifs at hne with hodd
      · have hu1 : u ≠ 0 := by rintro h; apply hne; simp [h]
        have hv1 : v ≠ 0 := by rintro h; apply hne; simp [h]
        have hr1 : r ≠ 0 := by rintro h; apply hne; simp [h]
        have hL1 := one_le_natLcm3 hq₁_1 (Nat.pos_of_ne_zero hu1) (Nat.pos_of_ne_zero hv1)
        have hL2 := one_le_natLcm3 hq₂_1 (Nat.pos_of_ne_zero hu1) (Nat.pos_of_ne_zero hr1)
        exact hp (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu1, Nat.le_floor <|
              (Nat.cast_le.mpr (Nat.le_of_dvd hL1 (natLcm3_dvd_iff.mp dvd_rfl).2.1)).trans hc.1⟩,
              hodd.1⟩,
           Finset.mem_product.mpr
             ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv1, Nat.le_floor <|
                (Nat.cast_le.mpr (Nat.le_of_dvd hL1 (natLcm3_dvd_iff.mp dvd_rfl).2.2)).trans hc.1⟩,
                hodd.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr1, Nat.le_floor <|
                (Nat.cast_le.mpr (Nat.le_of_dvd hL2 (natLcm3_dvd_iff.mp dvd_rfl).2.2)).trans hc.2⟩,
                hodd.2.2⟩⟩⟩)
      · exact absurd rfl hne
    · exact absurd rfl hne
  have htsum_eq : ∑' p : ℕ × ℕ × ℕ, f_in p =
      ∑ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd, ∑ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd, f_in (u, v, r) := by
    rw [tsum_eq_sum hzero]; dsimp only [B]; simp_rw [Finset.sum_product]
  have hsub_tsum : coeffSMainTwo q₁ q₂ q₃ + coeffSErrTwoTwo R Q q₁ q₂ q₃ =
      2 * ∑' p : ℕ × ℕ × ℕ, f_in p := by
    rw [coeffSMainTwo_def, coeffSErrTwoTwo_def, ← sub_eq_add_neg, ← mul_sub,
      ← (summable_mainTermTwo q₁ q₂ q₃).tsum_sub (summable_coeffSErrTwoTwo_term R Q q₁ q₂ q₃)]
    congr 1; exact tsum_congr fun p ↦ by dsimp only [f_in]; split_ifs <;> ring
  have hdiff_fin : coeffSTwo R Q T q₁ q₂ q₃ - coeffSErrOneTwo R Q T q₁ q₂ q₃ =
      2 * ∑ u ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd, ∑ v ∈ (Finset.Icc 1 ⌊R / 2⌋₊).filter Odd,
        ∑ r ∈ (Finset.Icc 1 ⌊Q / 2⌋₊).filter Odd, f_in (u, v, r) := by
    rw [coeffSTwo_eq_alt hR hQ T hq₁ hq₂ hq₃, coeffSErrOneTwo_def, ← mul_sub]
    congr 1; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hodd : Odd (u, v, r).1 ∧ Odd (u, v, r).2.1 ∧ Odd (u, v, r).2.2 :=
      ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hr).2⟩
    dsimp only [f_in]; rw [mainTermTwo_def]
    simp only [hodd, and_self, ↓reduceIte, natLcm3_comm_right q₃ r v]; split_ifs <;> ring
  linarith

end Papers.arxiv_2609_14471

end

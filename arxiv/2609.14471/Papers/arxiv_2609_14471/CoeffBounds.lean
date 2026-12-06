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

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2609_14471.CoeffEuler
import Papers.arxiv_2609_14471.CoprimeHarmonic
import Papers.arxiv_2609_14471.ShortIntervalExpSum

/-!
# Tail-Truncation Error Bounds for `arXiv:2609.14471`

This module formalizes Proposition 6.11 from Section 6C of Qijun Gu and
Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted primes
(`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 1243–1309), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.abs_coeffSErrTwo_le`,
  `Papers.arxiv_2609_14471.abs_coeffSErrTwo_le_of_le`,
  `Papers.arxiv_2609_14471.abs_coeffSErrTwoTwo_le`,
  `Papers.arxiv_2609_14471.abs_coeffSErrTwoTwo_le_of_le`:
  Repaired Proposition 6.11 upper bounds replacing $q_3^\varepsilon$ with $q^\varepsilon$, giving
  $|E_2^{(i)}(q_1, q_2, q_3)| \ll_{\theta, \varepsilon} \frac{q^\varepsilon}{q}
  \left(\left(\frac{q_1}{R}\right)^\theta + \left(\frac{q_2}{Q}\right)^\theta\right)
  \ll \frac{q^\varepsilon}{q} \left(\frac{q}{Q}\right)^\theta$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6C (lines 1243–1309):
  `\label{bound on E(2)}`.

## Formalization Notes

- Proposition 6.11 (`\label{bound on E(2)}`, lines 1246 and 1250) claims
  $|E_2^{(i)}(q_1, q_2, q_3)| \ll_{\theta, \varepsilon} \frac{q_3^\varepsilon}{q}
  ((q_1/R)^\theta + (q_2/Q)^\theta)$. Explicit counterexamples to the $q_3^\varepsilon$ bound
  when $q_3 = 1$ are formalized in `CoeffErrTwoCounterexample.lean`. Replacing $q_3^\varepsilon$
  by $q^\varepsilon$ restores the bound established here.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Smooth squarefree box parametrization and local factorization -/

private def smoothSqFreeB (M : ℕ) : Finset ℕ :=
  (Nat.primesLE M).powerset.image fun S ↦ ∏ p ∈ S, p

private lemma mem_smoothSqFreeB_iff {M n : ℕ} :
    n ∈ smoothSqFreeB M ↔ 1 ≤ n ∧ Squarefree n ∧ n.primeFactors ⊆ Nat.primesLE M := by
  rw [smoothSqFreeB, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS hp)
    have hpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS_pr p hp).pos
    have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS_pr
    have hsq : Squarefree (∏ p ∈ S, p) := hpf ▸ Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    exact ⟨hpos, hsq, hpf.symm ▸ hS⟩
  · rintro ⟨_, hsq, hsub⟩
    exact ⟨n.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hsq⟩

private lemma smoothSqFreeB_of_bool_mem (M : ℕ) (f : ↥(Nat.primesLE M) → Bool) :
    (∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1) ∈ smoothSqFreeB M := by
  rw [mem_smoothSqFreeB_iff]
  let S := (Nat.primesLE M).filter (fun p ↦ ∃ h : p ∈ Nat.primesLE M, f ⟨p, h⟩ = true)
  have hprod : (∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1) = ∏ p ∈ S, p := by
    have h1 : (∏ p : ↥(Nat.primesLE M), if f p = true then (p : ℕ) else 1) =
        ∏ p ∈ (Nat.primesLE M).attach, if f p = true then (p : ℕ) else 1 :=
      Finset.prod_coe_sort_eq_attach (Nat.primesLE M)
        (fun p ↦ if f p = true then (p : ℕ) else 1)
    rw [h1, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨p.2, p.2, by simpa using hp.2⟩
    · rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hmem, hf⟩
      exact ⟨⟨p, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simpa using hf⟩, rfl⟩
  have hS_sub : S ⊆ Nat.primesLE M := Finset.filter_subset _ _
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS_sub hp)
  have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hS_pr
  have hsq : Squarefree (∏ p ∈ S, p) := hpf ▸ Nat.squarefree_prod_primeFactors _
  rw [hprod]
  exact ⟨Finset.prod_pos fun p hp ↦ (hS_pr p hp).pos, hsq, hpf.symm ▸ hS_sub⟩

private lemma prime_dvd_finset_prod_iffB {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) : p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp [Finset.mem_insert]

private def smoothSqFreeEquivB (M : ℕ) : (↥(Nat.primesLE M) → Bool) ≃ ↥(smoothSqFreeB M) where
  toFun f :=
    ⟨∏ p : ↥(Nat.primesLE M), if f p then (p : ℕ) else 1, smoothSqFreeB_of_bool_mem M f⟩
  invFun n p := decide ((p : ℕ) ∣ (n : ℕ))
  left_inv f := by
    ext p
    have hmem : (p : ℕ) ∣ (∏ q : ↥(Nat.primesLE M), if f q then (q : ℕ) else 1) ↔
        f p = true := by
      have hp_pr := Nat.prime_of_mem_primesLE p.2
      rw [prime_dvd_finset_prod_iffB hp_pr Finset.univ]
      constructor
      · rintro ⟨q, _, hq⟩
        by_cases hfq : f q = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hfq))] at hq
          have hqp : q = p := Subtype.ext
            ((Nat.prime_dvd_prime_iff_eq hp_pr (Nat.prime_of_mem_primesLE q.2)).mp hq).symm
          exact hqp ▸ hfq
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hfq h))] at hq
          exact absurd hq hp_pr.not_dvd_one
      · intro hfp
        exact ⟨p, Finset.mem_univ p, by simp [hfp]⟩
    by_cases hfp : f p = true
    · simp only [hfp, decide_eq_true_eq]; exact hmem.mpr hfp
    · have hfalse : f p = false := Bool.eq_false_iff.mpr hfp
      rw [hfalse, decide_eq_false_iff_not]
      exact mt hmem.mp hfp
  right_inv n := by
    ext
    obtain ⟨hn1, hsq, hsub⟩ := mem_smoothSqFreeB_iff.mp n.2
    have hpf : (n : ℕ).primeFactors = (Nat.primesLE M).filter (fun p ↦ p ∣ (n : ℕ)) := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter]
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
      refine Finset.prod_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hp ⊢; exact ⟨p.2, hp.2⟩
      · rw [Finset.mem_filter] at hp
        exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp.2⟩, rfl⟩
    change (∏ p : ↥(Nat.primesLE M),
        if decide ((p : ℕ) ∣ (n : ℕ)) = true then (p : ℕ) else 1) = (n : ℕ)
    rw [hprod_eq, Nat.prod_primeFactors_of_squarefree hsq]

private lemma prod_dvd_smoothSqFree_equivB {M : ℕ} (f : ↥(Nat.primesLE M) → Bool)
    (p : ↥(Nat.primesLE M)) :
    (p : ℕ) ∣ (smoothSqFreeEquivB M f : ℕ) ↔ f p = true := by
  have h := congrArg (· = true) (congrFun ((smoothSqFreeEquivB M).left_inv f) p)
  simpa [smoothSqFreeEquivB] using h

private lemma factorization_smoothSqFree_equivB {M : ℕ} (f : ↥(Nat.primesLE M) → Bool) (p : ℕ) :
    ((smoothSqFreeEquivB M f : ℕ)).factorization p =
      if hp : p ∈ Nat.primesLE M then if f ⟨p, hp⟩ then 1 else 0 else 0 := by
  set n : ℕ := (smoothSqFreeEquivB M f : ℕ)
  obtain ⟨_, hsq, hsub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M f).2
  by_cases hp : p ∈ Nat.primesLE M
  · simp only [hp, ↓reduceDIte]
    have hp_pr := Nat.prime_of_mem_primesLE hp
    have hdvd_iff : p ∣ n ↔ f ⟨p, hp⟩ = true := prod_dvd_smoothSqFree_equivB f ⟨p, hp⟩
    by_cases hfp : f ⟨p, hp⟩ = true
    · simp only [hfp, ↓reduceIte]
      exact Nat.factorization_eq_one_of_squarefree hsq hp_pr (hdvd_iff.mpr hfp)
    · simp only [hfp, Bool.false_eq_true, ↓reduceIte]
      exact Nat.factorization_eq_zero_of_not_dvd (mt hdvd_iff.mp hfp)
  · simp only [hp, ↓reduceDIte]
    by_contra hne
    exact hp (hsub (Finsupp.mem_support_iff.mpr hne))

private lemma sum_smoothSqFreeB_triple_eq_prod {M : ℕ}
    (G : ↥(Nat.primesLE M) → Bool → Bool → Bool → ℝ)
    (F : ℕ × ℕ × ℕ → ℝ)
    (hF : ∀ fu fv fr : ↥(Nat.primesLE M) → Bool,
      F ((smoothSqFreeEquivB M fu : ℕ), (smoothSqFreeEquivB M fv : ℕ),
          (smoothSqFreeEquivB M fr : ℕ)) =
        ∏ p : ↥(Nat.primesLE M), G p (fu p) (fv p) (fr p)) :
    (∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M, F (u, v, r)) =
      ∏ p : ↥(Nat.primesLE M), ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, G p u v r := by
  let eqv := smoothSqFreeEquivB M
  have hstep1 :
      (∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M, F (u, v, r)) =
        ∑ fu : ↥(Nat.primesLE M) → Bool, ∑ fv : ↥(Nat.primesLE M) → Bool,
          ∑ fr : ↥(Nat.primesLE M) → Bool, F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ)) := by
    rw [← Finset.sum_coe_sort (smoothSqFreeB M)
        (fun u ↦ ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M, F (u, v, r)),
      ← Fintype.sum_equiv eqv
        (fun fu ↦ ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M, F ((eqv fu : ℕ), v, r))
        (fun u ↦ ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M, F ((u : ℕ), v, r))
        (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun fu _ ↦ ?_
    rw [← Finset.sum_coe_sort (smoothSqFreeB M)
        (fun v ↦ ∑ r ∈ smoothSqFreeB M, F ((eqv fu : ℕ), v, r)),
      ← Fintype.sum_equiv eqv
        (fun fv ↦ ∑ r ∈ smoothSqFreeB M, F ((eqv fu : ℕ), (eqv fv : ℕ), r))
        (fun v ↦ ∑ r ∈ smoothSqFreeB M, F ((eqv fu : ℕ), (v : ℕ), r))
        (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun fv _ ↦ ?_
    rw [← Finset.sum_coe_sort (smoothSqFreeB M)
        (fun r ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), r)),
      ← Fintype.sum_equiv eqv
        (fun fr ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), (eqv fr : ℕ)))
        (fun r ↦ F ((eqv fu : ℕ), (eqv fv : ℕ), (r : ℕ)))
        (fun _ ↦ rfl)]
  let e : (↥(Nat.primesLE M) → Bool × Bool × Bool) ≃
      ((↥(Nat.primesLE M) → Bool) × (↥(Nat.primesLE M) → Bool) ×
        (↥(Nat.primesLE M) → Bool)) :=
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

private lemma natLcm3_primeFactors_eq {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (natLcm3 a b c).primeFactors = a.primeFactors ∪ b.primeFactors ∪ c.primeFactors := by
  have hbc : Nat.lcm b c ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have habc : natLcm3 a b c ≠ 0 := by rw [natLcm3_def]; exact Nat.lcm_ne_zero (by omega) hbc
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hmul : p ∣ a * (b * c) := by
      rw [natLcm3_def] at hdvd
      exact hdvd.trans ((Nat.lcm_dvd_mul a (Nat.lcm b c)).trans
        (mul_dvd_mul_left a (Nat.lcm_dvd_mul b c)))
    rcases hp.dvd_mul.mp hmul with hpa | hpbc
    · exact Or.inl (Or.inl ⟨hp, hpa, by omega⟩)
    · rcases hp.dvd_mul.mp hpbc with hpb | hpc
      · exact Or.inl (Or.inr ⟨hp, hpb, by omega⟩)
      · exact Or.inr ⟨hp, hpc, by omega⟩
  · rintro ((⟨hp, hpa, _⟩ | ⟨hp, hpb, _⟩) | ⟨hp, hpc, _⟩)
    · exact ⟨hp, hpa.trans (natLcm3_dvd_iff.mp dvd_rfl).1, habc⟩
    · exact ⟨hp, hpb.trans (natLcm3_dvd_iff.mp dvd_rfl).2.1, habc⟩
    · exact ⟨hp, hpc.trans (natLcm3_dvd_iff.mp dvd_rfl).2.2, habc⟩

private lemma natLcm3_squarefree_of_squarefree {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hsa : Squarefree a) (hsb : Squarefree b) (hsc : Squarefree c) :
    Squarefree (natLcm3 a b c) := by
  have hpos := one_le_natLcm3 ha hb hc
  rw [Nat.squarefree_iff_factorization_le_one (by omega)]
  intro p
  rw [natLcm3_def, Nat.factorization_lcm (by omega) (Nat.lcm_ne_zero (by omega) (by omega)),
    Nat.factorization_lcm (by omega) (by omega)]
  simp only [Finsupp.sup_apply]
  exact sup_le (hsa.natFactorization_le_one p)
    (sup_le (hsb.natFactorization_le_one p) (hsc.natFactorization_le_one p))

private lemma abs_moebius_eq_one_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  simp [abs_pow]

private lemma abs_moebius_div_totient_lcm3B_eq_prod {q M : ℕ}
    (hq : 1 ≤ q) (hq_sq : Squarefree q) (hq_sub : q.primeFactors ⊆ Nat.primesLE M)
    (fu fv : ↥(Nat.primesLE M) → Bool) :
    |(ArithmeticFunction.moebius
          (natLcm3 q (smoothSqFreeEquivB M fu : ℕ) (smoothSqFreeEquivB M fv : ℕ)) : ℝ) /
        ((natLcm3 q (smoothSqFreeEquivB M fu : ℕ)
          (smoothSqFreeEquivB M fv : ℕ)).totient : ℝ)| =
      ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∣ q ∨ (fu p || fv p) then 1 / ((p : ℝ) - 1) else 1 := by
  set U := (smoothSqFreeEquivB M fu : ℕ)
  set V := (smoothSqFreeEquivB M fv : ℕ)
  obtain ⟨hu1, hu_sq, hu_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fu).2
  obtain ⟨hv1, hv_sq, hv_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fv).2
  set L := natLcm3 q U V
  have hL1 : 1 ≤ L := one_le_natLcm3 hq hu1 hv1
  have hL_sq : Squarefree L := natLcm3_squarefree_of_squarefree hq hu1 hv1 hq_sq hu_sq hv_sq
  have hL_sub : L.primeFactors ⊆ Nat.primesLE M := by
    rw [natLcm3_primeFactors_eq hq hu1 hv1]
    exact Finset.union_subset (Finset.union_subset hq_sub hu_sub) hv_sub
  have hL_mem_iff : ∀ p : ↥(Nat.primesLE M),
      (p : ℕ) ∈ L.primeFactors ↔ ((p : ℕ) ∣ q ∨ (fu p || fv p) = true) := fun p ↦ by
    rw [natLcm3_primeFactors_eq hq hu1 hv1, Finset.mem_union, Finset.mem_union,
      Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
      Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equivB fu p,
      prod_dvd_smoothSqFree_equivB fv p]
    simp [Nat.prime_of_mem_primesLE p.2, Bool.or_eq_true, or_assoc]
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
  have htot_pos : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL1)
  rw [abs_div, abs_moebius_eq_one_of_squarefree hL_sq, abs_of_pos htot_pos, htot, one_div,
    ← Finset.prod_inv_distrib]
  have hattach : (∏ p ∈ L.primeFactors, ((p : ℝ) - 1)⁻¹) =
      ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∈ L.primeFactors then 1 / ((p : ℝ) - 1) else 1 := by
    rw [Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ if p ∈ L.primeFactors then 1 / ((p : ℝ) - 1) else 1), ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun p _ ↦ by rw [one_div]
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hL_sub h, h⟩, fun h ↦ h.2⟩
  rw [hattach]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hmem : (p : ℕ) ∈ L.primeFactors
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((hL_mem_iff p).mp hmem)))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem ((hL_mem_iff p).mpr h)))]

private lemma lcm3B_rpow_eq_prod {q M : ℕ} (θ : ℝ)
    (hq : 1 ≤ q) (hq_sq : Squarefree q) (hq_sub : q.primeFactors ⊆ Nat.primesLE M)
    (fu fv : ↥(Nat.primesLE M) → Bool) :
    ((natLcm3 q (smoothSqFreeEquivB M fu : ℕ) (smoothSqFreeEquivB M fv : ℕ) : ℝ)) ^ θ =
      ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∣ q ∨ (fu p || fv p) then (p : ℝ) ^ θ else 1 := by
  set U := (smoothSqFreeEquivB M fu : ℕ)
  set V := (smoothSqFreeEquivB M fv : ℕ)
  obtain ⟨hu1, hu_sq, hu_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fu).2
  obtain ⟨hv1, hv_sq, hv_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fv).2
  set L := natLcm3 q U V
  have hL_sq : Squarefree L := natLcm3_squarefree_of_squarefree hq hu1 hv1 hq_sq hu_sq hv_sq
  have hL_sub : L.primeFactors ⊆ Nat.primesLE M := by
    rw [natLcm3_primeFactors_eq hq hu1 hv1]
    exact Finset.union_subset (Finset.union_subset hq_sub hu_sub) hv_sub
  have hL_mem_iff : ∀ p : ↥(Nat.primesLE M),
      (p : ℕ) ∈ L.primeFactors ↔ ((p : ℕ) ∣ q ∨ (fu p || fv p) = true) := fun p ↦ by
    rw [natLcm3_primeFactors_eq hq hu1 hv1, Finset.mem_union, Finset.mem_union,
      Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
      Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equivB fu p,
      prod_dvd_smoothSqFree_equivB fv p]
    simp [Nat.prime_of_mem_primesLE p.2, Bool.or_eq_true, or_assoc]
  have hL_prod : (L : ℝ) = ∏ p : ↥(Nat.primesLE M),
      if (p : ℕ) ∣ q ∨ (fu p || fv p) then (p : ℝ) else 1 := by
    have h1 : (L : ℝ) = ∏ p ∈ L.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hL_sq]
    rw [h1]
    have hattach : (∏ p ∈ L.primeFactors, (p : ℝ)) =
        ∏ p : ↥(Nat.primesLE M), if (p : ℕ) ∈ L.primeFactors then (p : ℝ) else 1 := by
      rw [Finset.prod_coe_sort (Nat.primesLE M)
        (fun p ↦ if p ∈ L.primeFactors then (p : ℝ) else 1), ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hL_sub h, h⟩, fun h ↦ h.2⟩
    rw [hattach]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hmem : (p : ℕ) ∈ L.primeFactors
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((hL_mem_iff p).mp hmem)))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem ((hL_mem_iff p).mpr h)))]
  rw [hL_prod, ← Real.finsetProd_rpow _ _ (fun p _ ↦ by split_ifs <;> positivity)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

private lemma gammaApprox_lcm3B_eq_prod {q₃ M : ℕ}
    (hq₃ : 1 ≤ q₃) (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M)
    (fv fr : ↥(Nat.primesLE M) → Bool) :
    gammaApprox (natLcm3 q₃ (smoothSqFreeEquivB M fr : ℕ) (smoothSqFreeEquivB M fv : ℕ)) =
      (Real.log 2) ^ 3 * ∏ p : ↥(Nat.primesLE M),
        if (p : ℕ) ∣ q₃ then localFactorXi (q₃.factorization p) p
        else if fv p || fr p then localFactorXi 1 p else 1 := by
  set V := (smoothSqFreeEquivB M fv : ℕ)
  set R := (smoothSqFreeEquivB M fr : ℕ)
  obtain ⟨hv1, _, hv_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fv).2
  obtain ⟨hr1, _, hr_sub⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fr).2
  set L := natLcm3 q₃ R V
  have hL1 : 1 ≤ L := one_le_natLcm3 hq₃ hr1 hv1
  have hL0 : L ≠ 0 := by omega
  have hL_sub : L.primeFactors ⊆ Nat.primesLE M := by
    rw [natLcm3_primeFactors_eq hq₃ hr1 hv1]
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
    simp only [V, factorization_smoothSqFree_equivB fv p, p.2, ↓reduceDIte]
  have hr_fac : R.factorization p = if fr p then 1 else 0 := by
    simp only [R, factorization_smoothSqFree_equivB fr p, p.2, ↓reduceDIte]
  have hp_mem_L : (p : ℕ) ∈ L.primeFactors ↔ (p : ℕ) ∣ q₃ ∨ fr p = true ∨ fv p = true := by
    rw [natLcm3_primeFactors_eq hq₃ hr1 hv1, Finset.mem_union, Finset.mem_union,
      Nat.mem_primeFactors_of_ne_zero (by omega), Nat.mem_primeFactors_of_ne_zero (by omega),
      Nat.mem_primeFactors_of_ne_zero (by omega), prod_dvd_smoothSqFree_equivB fr p,
      prod_dvd_smoothSqFree_equivB fv p]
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
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hor)), hmax]
    · have hfalse : fv p = false ∧ fr p = false := by
        cases hfv : fv p <;> cases hfr : fr p <;> simp_all
      have hnot : (p : ℕ) ∉ L.primeFactors := fun h ↦ by
        rcases hp_mem_L.mp h with h1 | h2 | h3
        · exact hq3_p h1
        · rw [hfalse.2] at h2; cases h2
        · rw [hfalse.1] at h3; cases h3
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hfalse.1, hfalse.2]
      simp

/-! ### Local Rankin factors and four prime cases -/

private noncomputable def localRankinFactor (q₁ q₂ q₃ : ℕ) (θ : ℝ) (p : ℕ)
    (u v r : Bool) : ℝ :=
  (if p ∣ q₁ ∨ (u || v) then (p : ℝ) ^ θ / ((p : ℝ) - 1) else 1) *
    (if p ∣ q₂ ∨ (u || r) then 1 / ((p : ℝ) - 1) else 1) *
    (if p ∣ q₃ then localFactorXi (q₃.factorization p) p
     else if v || r then localFactorXi 1 p else 1)

private lemma localRankinFactor_nonneg {q₁ q₂ q₃ p : ℕ} (hp : p.Prime) (θ : ℝ)
    (u v r : Bool) : 0 ≤ localRankinFactor q₁ q₂ q₃ θ p u v r := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  dsimp only [localRankinFactor]
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs
    · exact localFactorXi_nonneg _ _
    · exact localFactorXi_nonneg _ _
    · exact zero_le_one

private lemma mainTermOne_mul_lcm_rpow_smoothSqFreeB_eq_prod {q₁ q₂ q₃ M : ℕ} (θ : ℝ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hq₁_sub : q₁.primeFactors ⊆ Nat.primesLE M)
    (hq₂_sub : q₂.primeFactors ⊆ Nat.primesLE M)
    (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M)
    (fu fv fr : ↥(Nat.primesLE M) → Bool) :
    |mainTermOne q₁ q₂ q₃ ((smoothSqFreeEquivB M fu : ℕ), (smoothSqFreeEquivB M fv : ℕ),
        (smoothSqFreeEquivB M fr : ℕ))| *
      ((natLcm3 q₁ (smoothSqFreeEquivB M fu : ℕ)
          (smoothSqFreeEquivB M fv : ℕ) : ℝ)) ^ θ =
      (Real.log 2) ^ 3 * ∏ p : ↥(Nat.primesLE M),
        localRankinFactor q₁ q₂ q₃ θ p.1 (fu p) (fv p) (fr p) := by
  obtain ⟨_, hu_sq, _⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fu).2
  obtain ⟨_, hv_sq, _⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fv).2
  obtain ⟨_, hr_sq, _⟩ := mem_smoothSqFreeB_iff.mp (smoothSqFreeEquivB M fr).2
  rw [mainTermOne_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_moebius_eq_one_of_squarefree hu_sq, abs_moebius_eq_one_of_squarefree hv_sq,
    abs_moebius_eq_one_of_squarefree hr_sq, one_mul, one_mul, one_mul,
    abs_moebius_div_totient_lcm3B_eq_prod hq₁ hq₁_sq hq₁_sub fu fv,
    abs_moebius_div_totient_lcm3B_eq_prod hq₂ hq₂_sq hq₂_sub fu fr,
    abs_of_nonneg (gammaApprox_nonneg _),
    gammaApprox_lcm3B_eq_prod hq₃ hq₃_sub fv fr,
    lcm3B_rpow_eq_prod θ hq₁ hq₁_sq hq₁_sub fu fv]
  have hreord : ∀ A B C D : ℝ,
      (A * B * ((Real.log 2) ^ 3 * C)) * D = (Real.log 2) ^ 3 * ((A * D) * B * C) := by
    intros; ring
  rw [hreord]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [localRankinFactor]
  by_cases h1 : (p : ℕ) ∣ q₁ ∨ (fu p || fv p) = true
  · simp only [h1, ↓reduceIte]; ring
  · simp only [h1, ↓reduceIte, mul_one]

private lemma localFactorXi_one_le_three_div {p : ℕ} (hp : p.Prime) :
    localFactorXi 1 p ≤ 3 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [localFactorXi_one p hp.ne_zero]
  have h3 : 0 ≤ 3 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp.one_le) hp_pos.le
    linarith
  have hid : (1 - 1 / (p : ℝ)) ^ 3 - (1 - 3 / (p : ℝ)) =
      (1 / (p : ℝ)) ^ 2 * (3 - 1 / (p : ℝ)) := by ring
  nlinarith [sq_nonneg (1 / (p : ℝ))]

private lemma inv_sub_one_le_two_div {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  rw [div_le_div_iff₀ hp1 hp_pos]
  linarith

private lemma rpow_theta_div_sub_one_le_two_div {p : ℕ} (hp : p.Prime) (θ : ℝ) :
    (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 * (p : ℝ) ^ θ / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  calc (p : ℝ) ^ θ / ((p : ℝ) - 1)
      = (p : ℝ) ^ θ * (1 / ((p : ℝ) - 1)) := by ring
    _ ≤ (p : ℝ) ^ θ * (2 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sub_one_le_two_div hp) (by positivity)
    _ = 2 * (p : ℝ) ^ θ / (p : ℝ) := by ring

private lemma rpow_theta_div_sub_one_le_two {p : ℕ} (hp : p.Prime)
    {θ : ℝ} (hθ1 : θ < 1) :
    (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_le : (p : ℝ) ^ θ ≤ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) hθ1.le
  rw [div_le_iff₀ hp1]
  linarith

private lemma sum_localRankinFactor_not_dvd {q₁ q₂ q₃ p : ℕ} (hp : p.Prime)
    {θ : ℝ} (hθ0 : 0 < θ)
    (h1 : ¬p ∣ q₁) (h2 : ¬p ∣ q₂) (h3 : ¬p ∣ q₃) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r) ≤
      1 + 32 * (p : ℝ) ^ (θ - 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hθ_ge1 : 1 ≤ (p : ℝ) ^ θ := Real.one_le_rpow (by linarith) hθ0.le
  have hinv_le : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := inv_sub_one_le_two_div hp
  have hmul : (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 * (p : ℝ) ^ θ / (p : ℝ) :=
    rpow_theta_div_sub_one_le_two_div hp θ
  have hxi_nn : 0 ≤ localFactorXi 1 p := localFactorXi_nonneg 1 p
  have hxi_le1 : localFactorXi 1 p ≤ 1 := localFactorXi_le_one 1 p
  have hxi_le3 : localFactorXi 1 p ≤ 3 / (p : ℝ) := localFactorXi_one_le_three_div hp
  have hrpow_sub2 : (p : ℝ) ^ θ / (p : ℝ) ^ 2 = (p : ℝ) ^ (θ - 2) := by
    rw [Real.rpow_sub hp_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have h1_le_theta : 1 / (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (θ - 2) := by
    rw [← hrpow_sub2]
    exact div_le_div_of_nonneg_right hθ_ge1 hp2_pos.le
  have t1 : (1 / ((p : ℝ) - 1)) * localFactorXi 1 p ≤ 6 * (p : ℝ) ^ (θ - 2) := by
    calc (1 / ((p : ℝ) - 1)) * localFactorXi 1 p
        ≤ (2 / (p : ℝ)) * (3 / (p : ℝ)) :=
          mul_le_mul hinv_le hxi_le3 hxi_nn (by positivity)
      _ = 6 * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ 6 * (p : ℝ) ^ (θ - 2) := mul_le_mul_of_nonneg_left h1_le_theta (by norm_num)
  have t2 : ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * localFactorXi 1 p ≤ 6 * (p : ℝ) ^ (θ - 2) := by
    calc ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * localFactorXi 1 p
        ≤ (2 * (p : ℝ) ^ θ / (p : ℝ)) * (3 / (p : ℝ)) :=
          mul_le_mul hmul hxi_le3 hxi_nn (by positivity)
      _ = 6 * ((p : ℝ) ^ θ / (p : ℝ) ^ 2) := by ring
      _ = 6 * (p : ℝ) ^ (θ - 2) := by rw [hrpow_sub2]
  have t3 : ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (θ - 2) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have htheta_nn : 0 ≤ 2 * (p : ℝ) ^ θ / (p : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hp_pos.le θ)) hp_pos.le
    calc ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1))
        ≤ (2 * (p : ℝ) ^ θ / (p : ℝ)) * (2 / (p : ℝ)) :=
          mul_le_mul hmul hinv_le (div_nonneg zero_le_one hp1.le) htheta_nn
      _ = 4 * ((p : ℝ) ^ θ / (p : ℝ) ^ 2) := by ring
      _ = 4 * (p : ℝ) ^ (θ - 2) := by rw [hrpow_sub2]
  have t4 : ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) * localFactorXi 1 p ≤
      4 * (p : ℝ) ^ (θ - 2) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hnn : 0 ≤ ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hp_pos.le θ) hp1.le)
        (div_nonneg zero_le_one hp1.le)
    exact (mul_le_of_le_one_right hnn hxi_le1).trans t3
  simp only [localRankinFactor, h1, h2, h3, false_or, ↓reduceIte,
    Fintype.sum_bool, Bool.false_or, Bool.true_or, Bool.false_eq_true]
  simp only [mul_one, one_mul]
  linarith

private lemma sum_localRankinFactor_dvd_q1 {q₁ q₂ q₃ p : ℕ} (hp : p.Prime) (θ : ℝ)
    (h1 : p ∣ q₁) (h2 : ¬p ∣ q₂) (h3 : ¬p ∣ q₃) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r) ≤
      16 * ((p : ℝ) ^ θ / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hinv_le1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hp1
  have hinv_le2 : (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 * ((p : ℝ) ^ θ / (p : ℝ)) :=
    (rpow_theta_div_sub_one_le_two_div hp θ).trans_eq (by ring)
  have hterm : ∀ u v r : Bool,
      localRankinFactor q₁ q₂ q₃ θ p u v r ≤ 2 * ((p : ℝ) ^ θ / (p : ℝ)) := fun u v r ↦ by
    dsimp only [localRankinFactor]
    simp only [h1, h2, h3, true_or, false_or, ↓reduceIte]
    have hf2 : (if u || r then 1 / ((p : ℝ) - 1) else 1) ≤ 1 := by
      split_ifs <;> [exact hinv_le1; exact le_rfl]
    have hf3 : (if v || r then localFactorXi 1 p else 1) ≤ 1 := by
      split_ifs <;> [exact localFactorXi_le_one 1 p; exact le_rfl]
    have hf2_nn : 0 ≤ (if u || r then 1 / ((p : ℝ) - 1) else 1) := by split_ifs <;> positivity
    have hf3_nn : 0 ≤ (if v || r then localFactorXi 1 p else 1) := by
      split_ifs <;> [exact localFactorXi_nonneg 1 p; exact zero_le_one]
    calc ((p : ℝ) ^ θ / ((p : ℝ) - 1)) * (if u || r then 1 / ((p : ℝ) - 1) else 1) *
          (if v || r then localFactorXi 1 p else 1)
        ≤ (2 * ((p : ℝ) ^ θ / (p : ℝ))) * 1 * 1 :=
          mul_le_mul (mul_le_mul hinv_le2 hf2 hf2_nn (by positivity)) hf3 hf3_nn (by positivity)
      _ = 2 * ((p : ℝ) ^ θ / (p : ℝ)) := by ring
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    Finset.sum_le_sum fun r _ ↦ hterm u v r).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  ring

private lemma sum_localRankinFactor_dvd_q2 {q₁ q₂ q₃ p : ℕ} (hp : p.Prime)
    {θ : ℝ} (hθ1 : θ < 1)
    (h1 : ¬p ∣ q₁) (h2 : p ∣ q₂) (h3 : ¬p ∣ q₃) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r) ≤
      32 / (p : ℝ) := by
  have hinv_le : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := inv_sub_one_le_two_div hp
  have hrp_le : (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 := rpow_theta_div_sub_one_le_two hp hθ1
  have hterm : ∀ u v r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r ≤ 4 / (p : ℝ) := fun u v r ↦ by
    dsimp only [localRankinFactor]
    simp only [h1, h2, h3, true_or, false_or, ↓reduceIte]
    have hf1 : (if u || v then (p : ℝ) ^ θ / ((p : ℝ) - 1) else 1) ≤ 2 := by
      split_ifs <;> [exact hrp_le; exact one_le_two]
    have hf3 : (if v || r then localFactorXi 1 p else 1) ≤ 1 := by
      split_ifs <;> [exact localFactorXi_le_one 1 p; exact le_rfl]
    have hf3_nn : 0 ≤ (if v || r then localFactorXi 1 p else 1) := by
      split_ifs <;> [exact localFactorXi_nonneg 1 p; exact zero_le_one]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    calc (if u || v then (p : ℝ) ^ θ / ((p : ℝ) - 1) else 1) * (1 / ((p : ℝ) - 1)) *
          (if v || r then localFactorXi 1 p else 1)
        ≤ 2 * (2 / (p : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul hf1 hinv_le (by positivity) zero_le_two) hf3 hf3_nn
            (by positivity)
      _ = 4 / (p : ℝ) := by ring
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    Finset.sum_le_sum fun r _ ↦ hterm u v r).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  ring

private lemma localFactorXi_le_seven_sq_div_pow {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    localFactorXi ℓ p ≤ 7 * ((ℓ : ℝ) + 1) ^ 2 / (p : ℝ) ^ ℓ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hrel := localFactorTheta_eq_mul_localFactorXi ℓ hp.two_le
  have htheta : localFactorTheta ℓ p ≤ 7 * (ℓ : ℝ) ^ 2 := localFactorTheta_le hℓ hp.two_le
  have hp_sq_le : ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
  have hxi_eq : localFactorXi ℓ p =
      (((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ (ℓ + 2)) * localFactorTheta ℓ p := by
    rw [hrel]; field_simp [hp_pos.ne', hp1_pos.ne']
  have htheta_nn : 0 ≤ localFactorTheta ℓ p :=
    (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_localFactorTheta hℓ hp.two_le)
  have h7 : 7 * (ℓ : ℝ) ^ 2 ≤ 7 * ((ℓ : ℝ) + 1) ^ 2 := by
    have hℓ_nn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; nlinarith
  calc localFactorXi ℓ p
      = (((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ (ℓ + 2)) * localFactorTheta ℓ p := hxi_eq
    _ ≤ ((p : ℝ) ^ 2 / (p : ℝ) ^ (ℓ + 2)) * (7 * ((ℓ : ℝ) + 1) ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hp_sq_le (by positivity)) (htheta.trans h7)
          htheta_nn (by positivity)
    _ = 7 * ((ℓ : ℝ) + 1) ^ 2 / (p : ℝ) ^ ℓ := by
        rw [pow_add]; field_simp [hp_pos.ne']

private lemma sum_localRankinFactor_dvd_q3 {q₁ q₂ q₃ p : ℕ} (hq₃ : 1 ≤ q₃) (hp : p.Prime)
    {θ : ℝ} (hθ1 : θ < 1)
    (h1 : ¬p ∣ q₁) (h2 : ¬p ∣ q₂) (h3 : p ∣ q₃) :
    (∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r) ≤
      112 * ((q₃.factorization p : ℝ) + 1) ^ 2 / (p : ℝ) ^ (q₃.factorization p) := by
  have hℓ : 1 ≤ q₃.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp h3
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hinv_le1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hp1
  have hrp_le : (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 := rpow_theta_div_sub_one_le_two hp hθ1
  have hxi_bd := localFactorXi_le_seven_sq_div_pow hp hℓ
  have hxi_nn := localFactorXi_nonneg (q₃.factorization p) p
  have hterm : ∀ u v r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r ≤
      14 * ((q₃.factorization p : ℝ) + 1) ^ 2 / (p : ℝ) ^ (q₃.factorization p) := fun u v r ↦ by
    dsimp only [localRankinFactor]
    simp only [h1, h2, h3, false_or, ↓reduceIte]
    have hf1 : (if u || v then (p : ℝ) ^ θ / ((p : ℝ) - 1) else 1) ≤ 2 := by
      split_ifs <;> [exact hrp_le; exact one_le_two]
    have hf2 : (if u || r then 1 / ((p : ℝ) - 1) else 1) ≤ 1 := by
      split_ifs <;> [exact hinv_le1; exact le_rfl]
    have hf2_nn : 0 ≤ (if u || r then 1 / ((p : ℝ) - 1) else 1) := by split_ifs <;> positivity
    calc (if u || v then (p : ℝ) ^ θ / ((p : ℝ) - 1) else 1) *
          (if u || r then 1 / ((p : ℝ) - 1) else 1) *
          localFactorXi (q₃.factorization p) p
        ≤ (2 * 1) * (7 * ((q₃.factorization p : ℝ) + 1) ^ 2 / (p : ℝ) ^ (q₃.factorization p)) :=
          mul_le_mul (mul_le_mul hf1 hf2 hf2_nn zero_le_two) hxi_bd hxi_nn (by positivity)
      _ = 14 * ((q₃.factorization p : ℝ) + 1) ^ 2 / (p : ℝ) ^ (q₃.factorization p) := by ring
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    Finset.sum_le_sum fun r _ ↦ hterm u v r).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  ring

/-! ### Global Rankin series summability and upper bound -/

private noncomputable def rankinTailConst (θ : ℝ) : ℝ :=
  Real.exp (∑' n : ℕ, 32 * ((n : ℝ) + 1) ^ (θ - 2))

private noncomputable def rankinConst (θ ε : ℝ) : ℝ :=
  (Real.log 2) ^ 3 * rankinTailConst θ * (Nat.divisorRpowBoundConst (ε / 9)) ^ 9

private lemma rankinConst_pos {θ ε : ℝ} (hε : 0 < ε) : 0 < rankinConst θ ε :=
  mul_pos (mul_pos (pow_pos (Real.log_pos one_lt_two) 3) (Real.exp_pos _))
    (pow_pos (Nat.divisorRpowBoundConst_pos (by positivity)) 9)

private lemma summable_rankinTail {θ : ℝ} (hθ1 : θ < 1) :
    Summable (fun n : ℕ ↦ 32 * ((n : ℝ) + 1) ^ (θ - 2)) := by
  have hp : 1 < 2 - θ := by linarith
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 - θ))⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 - θ))⁻¹) :=
    (summable_nat_add_iff 1).mpr h1
  refine (h2.mul_left 32).congr fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  rw [← Real.rpow_neg hn.le]
  ring_nf

private lemma prod_primesLE_localRankin_le {q₁ q₂ q₃ M : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    (hq₁_sub : q₁.primeFactors ⊆ Nat.primesLE M)
    (hq₂_sub : q₂.primeFactors ⊆ Nat.primesLE M)
    (hq₃_sub : q₃.primeFactors ⊆ Nat.primesLE M)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M,
        |mainTermOne q₁ q₂ q₃ (u, v, r)| * (natLcm3 q₁ u v : ℝ) ^ θ) ≤
      (Real.log 2) ^ 3 * rankinTailConst θ *
        (((q₁ * q₂ * q₃).divisors.card : ℝ) ^ 9 *
          ((q₁ : ℝ) ^ θ / ((q₁ * q₂ * q₃ : ℕ) : ℝ))) := by
  set q := q₁ * q₂ * q₃
  have hlog3 : 0 < (Real.log 2) ^ 3 := pow_pos (Real.log_pos one_lt_two) 3
  have hsum_eq := sum_smoothSqFreeB_triple_eq_prod
    (fun p u v r ↦ localRankinFactor q₁ q₂ q₃ θ p.1 u v r)
    (fun x ↦ (|mainTermOne q₁ q₂ q₃ x| * (natLcm3 q₁ x.1 x.2.1 : ℝ) ^ θ) / (Real.log 2) ^ 3)
    (fun fu fv fr ↦ by
      rw [mainTermOne_mul_lcm_rpow_smoothSqFreeB_eq_prod θ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq
          hq₁_sub hq₂_sub hq₃_sub,
        mul_div_cancel_left₀ _ hlog3.ne'])
  have hbox_eq :
      (∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M,
          |mainTermOne q₁ q₂ q₃ (u, v, r)| * (natLcm3 q₁ u v : ℝ) ^ θ) =
        (Real.log 2) ^ 3 * ∏ p ∈ Nat.primesLE M,
          ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r := by
    have h1 := congrArg ((Real.log 2) ^ 3 * ·) hsum_eq
    rw [Finset.mul_sum] at h1
    have h2 : ∑ u ∈ smoothSqFreeB M, (Real.log 2) ^ 3 *
        ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M,
          (|mainTermOne q₁ q₂ q₃ (u, v, r)| * (natLcm3 q₁ u v : ℝ) ^ θ) / (Real.log 2) ^ 3 =
        ∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M,
          |mainTermOne q₁ q₂ q₃ (u, v, r)| * (natLcm3 q₁ u v : ℝ) ^ θ := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact mul_div_cancel₀ _ hlog3.ne'
    rw [← h2, h1, Finset.prod_coe_sort (Nat.primesLE M)
      (fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool, localRankinFactor q₁ q₂ q₃ θ p u v r)]
  set f : ℕ → ℝ := fun p ↦ ∑ u : Bool, ∑ v : Bool, ∑ r : Bool,
    localRankinFactor q₁ q₂ q₃ θ p u v r
  have hf_nn : ∀ p ∈ Nat.primesLE M, 0 ≤ f p := fun p hp ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      localRankinFactor_nonneg (Nat.prime_of_mem_primesLE hp) θ _ _ _
  have htail_le :
      (∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q), f p) ≤ rankinTailConst θ := by
    set S := (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q)
    have hS_le : ∏ p ∈ S, f p ≤ ∏ p ∈ S, Real.exp (32 * (p : ℝ) ^ (θ - 2)) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1) fun p hp ↦ ?_
      have hp_f := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primesLE hp_f.1
      have hnd1 : ¬p ∣ q₁ :=
        fun h ↦ hp_f.2 ((h.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
      have hnd2 : ¬p ∣ q₂ :=
        fun h ↦ hp_f.2 ((h.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
      have hnd3 : ¬p ∣ q₃ := fun h ↦ hp_f.2 (h.trans (dvd_mul_left _ _))
      refine (sum_localRankinFactor_not_dvd hp_pr hθ0 hnd1 hnd2 hnd3).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp (32 * (p : ℝ) ^ (θ - 2))
    rw [← Real.exp_sum] at hS_le
    refine hS_le.trans (Real.exp_le_exp.mpr ?_)
    have h1 : ∑ p ∈ S, 32 * (p : ℝ) ^ (θ - 2) ≤
        ∑ n ∈ Finset.Icc 1 M, 32 * (n : ℝ) ^ (θ - 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
      have hm := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hm.2.one_le, hm.1⟩
    have h2 : ∑ n ∈ Finset.Icc 1 M, 32 * (n : ℝ) ^ (θ - 2) =
        ∑ k ∈ Finset.range M, 32 * ((k : ℝ) + 1) ^ (θ - 2) := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only; omega
      · intro n hn; rw [Finset.mem_Icc] at hn
        rw [Nat.cast_sub hn.1, Nat.cast_one, sub_add_cancel]
    exact h1.trans_eq h2 |>.trans
      ((summable_rankinTail hθ1).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity)
  have hpart : (Nat.primesLE M).filter (fun p ↦ p ∣ q) =
      q₁.primeFactors ∪ q₂.primeFactors ∪ q₃.primeFactors := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp_LE, hd⟩
      have hp := Nat.prime_of_mem_primesLE hp_LE
      rcases hp.dvd_mul.mp hd with hd12 | hd3
      · rcases hp.dvd_mul.mp hd12 with hd1 | hd2
        · exact Or.inl (Or.inl ⟨hp, hd1, by omega⟩)
        · exact Or.inl (Or.inr ⟨hp, hd2, by omega⟩)
      · exact Or.inr ⟨hp, hd3, by omega⟩
    · rintro ((⟨hp, hd1, _⟩ | ⟨hp, hd2, _⟩) | ⟨hp, hd3, _⟩)
      · exact ⟨hq₁_sub (Nat.mem_primeFactors.mpr ⟨hp, hd1, by omega⟩),
          (hd1.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)⟩
      · exact ⟨hq₂_sub (Nat.mem_primeFactors.mpr ⟨hp, hd2, by omega⟩),
          (hd2.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)⟩
      · exact ⟨hq₃_sub (Nat.mem_primeFactors.mpr ⟨hp, hd3, by omega⟩), hd3.trans (dvd_mul_left _ _)⟩
  have hd12 : Disjoint q₁.primeFactors q₂.primeFactors := hc12.disjoint_primeFactors
  have hd12_3 : Disjoint (q₁.primeFactors ∪ q₂.primeFactors) q₃.primeFactors :=
    Finset.disjoint_union_left.mpr ⟨hc13.disjoint_primeFactors, hc23.disjoint_primeFactors⟩
  have hq₁_prod : (∏ p ∈ q₁.primeFactors, f p) ≤
      16 ^ q₁.primeFactors.card * ((q₁ : ℝ) ^ θ / (q₁ : ℝ)) := by
    calc (∏ p ∈ q₁.primeFactors, f p)
        ≤ ∏ p ∈ q₁.primeFactors, (16 * ((p : ℝ) ^ θ / (p : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (hq₁_sub hp)) fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hd1 : p ∣ q₁ := Nat.dvd_of_mem_primeFactors hp
          have hnd2 : ¬p ∣ q₂ := fun h ↦ hp_pr.not_dvd_one (hc12 ▸ Nat.dvd_gcd hd1 h)
          have hnd3 : ¬p ∣ q₃ := fun h ↦ hp_pr.not_dvd_one (hc13 ▸ Nat.dvd_gcd hd1 h)
          exact sum_localRankinFactor_dvd_q1 hp_pr θ hd1 hnd2 hnd3
      _ = 16 ^ q₁.primeFactors.card * ((∏ p ∈ q₁.primeFactors, (p : ℝ) ^ θ) /
            (∏ p ∈ q₁.primeFactors, (p : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib]
      _ = 16 ^ q₁.primeFactors.card * ((q₁ : ℝ) ^ θ / (q₁ : ℝ)) := by
          have hq1_id : (∏ p ∈ q₁.primeFactors, (p : ℝ)) = (q₁ : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq₁_sq]
          rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), hq1_id]
  have hq₂_prod : (∏ p ∈ q₂.primeFactors, f p) ≤ 32 ^ q₂.primeFactors.card / (q₂ : ℝ) := by
    calc (∏ p ∈ q₂.primeFactors, f p)
        ≤ ∏ p ∈ q₂.primeFactors, (32 / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (hq₂_sub hp)) fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hd2 : p ∣ q₂ := Nat.dvd_of_mem_primeFactors hp
          have hnd1 : ¬p ∣ q₁ := fun h ↦ hp_pr.not_dvd_one (hc12 ▸ Nat.dvd_gcd h hd2)
          have hnd3 : ¬p ∣ q₃ := fun h ↦ hp_pr.not_dvd_one (hc23 ▸ Nat.dvd_gcd hd2 h)
          exact sum_localRankinFactor_dvd_q2 hp_pr hθ1 hnd1 hd2 hnd3
      _ = 32 ^ q₂.primeFactors.card / (∏ p ∈ q₂.primeFactors, (p : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
      _ = 32 ^ q₂.primeFactors.card / (q₂ : ℝ) := by
          have hq2_id : (∏ p ∈ q₂.primeFactors, (p : ℝ)) = (q₂ : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq₂_sq]
          rw [hq2_id]
  have hq₃_prod : (∏ p ∈ q₃.primeFactors, f p) ≤
      112 ^ q₃.primeFactors.card * (q₃.divisors.card : ℝ) ^ 2 / (q₃ : ℝ) := by
    calc (∏ p ∈ q₃.primeFactors, f p)
        ≤ ∏ p ∈ q₃.primeFactors,
            (112 * ((q₃.factorization p : ℝ) + 1) ^ 2 / (p : ℝ) ^ (q₃.factorization p)) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (hq₃_sub hp)) fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hd3 : p ∣ q₃ := Nat.dvd_of_mem_primeFactors hp
          have hnd1 : ¬p ∣ q₁ := fun h ↦ hp_pr.not_dvd_one (hc13 ▸ Nat.dvd_gcd h hd3)
          have hnd2 : ¬p ∣ q₂ := fun h ↦ hp_pr.not_dvd_one (hc23 ▸ Nat.dvd_gcd h hd3)
          exact sum_localRankinFactor_dvd_q3 hq₃ hp_pr hθ1 hnd1 hnd2 hd3
      _ = 112 ^ q₃.primeFactors.card *
            (∏ p ∈ q₃.primeFactors, ((q₃.factorization p : ℝ) + 1)) ^ 2 /
            (∏ p ∈ q₃.primeFactors, (p : ℝ) ^ (q₃.factorization p)) := by
          simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_pow]
      _ = 112 ^ q₃.primeFactors.card * (q₃.divisors.card : ℝ) ^ 2 / (q₃ : ℝ) := by
          have hcard : (q₃.divisors.card : ℝ) =
              ∏ p ∈ q₃.primeFactors, ((q₃.factorization p : ℝ) + 1) := by
            have := congrArg (Nat.cast : ℕ → ℝ) (Nat.card_divisors (by omega : q₃ ≠ 0))
            simpa [Nat.cast_prod] using this
          have hq3_id : (∏ p ∈ q₃.primeFactors, (p : ℝ) ^ (q₃.factorization p)) = (q₃ : ℝ) := by
            simp_rw [← Nat.cast_pow]
            rw [← Nat.cast_prod]
            exact congrArg (Nat.cast : ℕ → ℝ)
              (Nat.prod_primeFactors_pow_factorization (by omega : q₃ ≠ 0)).symm
          rw [hcard, hq3_id]
  have hcore : (∏ p ∈ (Nat.primesLE M).filter (fun p ↦ p ∣ q), f p) ≤
      (q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ)) := by
    rw [hpart, Finset.prod_union hd12_3, Finset.prod_union hd12]
    have hmul_p : ((∏ p ∈ q₁.primeFactors, f p) * (∏ p ∈ q₂.primeFactors, f p)) *
          (∏ p ∈ q₃.primeFactors, f p) ≤
        ((16 ^ q₁.primeFactors.card * ((q₁ : ℝ) ^ θ / (q₁ : ℝ))) *
          (32 ^ q₂.primeFactors.card / (q₂ : ℝ))) *
          (112 ^ q₃.primeFactors.card * (q₃.divisors.card : ℝ) ^ 2 / (q₃ : ℝ)) := by
      refine mul_le_mul (mul_le_mul hq₁_prod hq₂_prod
        (Finset.prod_nonneg fun p hp ↦ hf_nn p (hq₂_sub hp)) (by positivity))
        hq₃_prod (Finset.prod_nonneg fun p hp ↦ hf_nn p (hq₃_sub hp)) (by positivity)
    have hω_q : q₁.primeFactors.card + q₂.primeFactors.card + q₃.primeFactors.card =
        q.primeFactors.card := by
      have hq12 : (q₁ * q₂).primeFactors.card =
          q₁.primeFactors.card + q₂.primeFactors.card := by
        rw [Nat.primeFactors_mul (by omega) (by omega),
          Finset.card_union_of_disjoint hd12]
      have hq123 : q.primeFactors.card =
          (q₁ * q₂).primeFactors.card + q₃.primeFactors.card := by
        rw [show q = (q₁ * q₂) * q₃ from rfl,
          Nat.primeFactors_mul (by positivity) (by omega),
          Finset.card_union_of_disjoint (hc13.mul_left hc23).disjoint_primeFactors]
      omega
    have hconst_pow : (16 : ℝ) ^ q₁.primeFactors.card * 32 ^ q₂.primeFactors.card *
          112 ^ q₃.primeFactors.card ≤ (2 : ℝ) ^ (7 * q.primeFactors.card) := by
      calc (16 : ℝ) ^ q₁.primeFactors.card * 32 ^ q₂.primeFactors.card *
            112 ^ q₃.primeFactors.card
          ≤ ((2 : ℝ) ^ 7) ^ q₁.primeFactors.card * ((2 : ℝ) ^ 7) ^ q₂.primeFactors.card *
              ((2 : ℝ) ^ 7) ^ q₃.primeFactors.card := by gcongr <;> norm_num
        _ = (2 : ℝ) ^ (7 * (q₁.primeFactors.card + q₂.primeFactors.card +
              q₃.primeFactors.card)) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_add, mul_add]
        _ = (2 : ℝ) ^ (7 * q.primeFactors.card) := by rw [hω_q]
    have htwo_pow : (2 : ℝ) ^ (7 * q.primeFactors.card) ≤ (q.divisors.card : ℝ) ^ 7 := by
      rw [mul_comm 7, pow_mul]
      have h2 := Nat.two_pow_card_primeFactors_le_card_divisors (by positivity : q ≠ 0)
      have h2r : (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by exact_mod_cast h2
      exact pow_le_pow_left₀ (by positivity) h2r 7
    have hdiv3 : (q₃.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Nat.divisors_subset_of_dvd (by positivity : q ≠ 0) (dvd_mul_left q₃ (q₁ * q₂)))
    have hdiv_sq : (q₃.divisors.card : ℝ) ^ 2 ≤ (q.divisors.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv3 2
    refine hmul_p.trans ?_
    calc (16 ^ q₁.primeFactors.card * ((q₁ : ℝ) ^ θ / (q₁ : ℝ))) *
          (32 ^ q₂.primeFactors.card / (q₂ : ℝ)) *
          (112 ^ q₃.primeFactors.card * (q₃.divisors.card : ℝ) ^ 2 / (q₃ : ℝ))
        = (16 ^ q₁.primeFactors.card * 32 ^ q₂.primeFactors.card * 112 ^ q₃.primeFactors.card) *
            (q₃.divisors.card : ℝ) ^ 2 * ((q₁ : ℝ) ^ θ / (q : ℝ)) := by
          simp only [q, Nat.cast_mul]; ring
      _ ≤ (q.divisors.card : ℝ) ^ 7 * (q.divisors.card : ℝ) ^ 2 * ((q₁ : ℝ) ^ θ / (q : ℝ)) := by
          gcongr; exact hconst_pow.trans htwo_pow
      _ = (q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ)) := by ring
  rw [hbox_eq, ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE M) (fun p ↦ p ∣ q) f]
  have hprod_tail_nn : 0 ≤ ∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q), f p :=
    Finset.prod_nonneg fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1
  calc (Real.log 2) ^ 3 * ((∏ p ∈ (Nat.primesLE M).filter (fun p ↦ p ∣ q), f p) *
        (∏ p ∈ (Nat.primesLE M).filter (fun p ↦ ¬p ∣ q), f p))
      ≤ (Real.log 2) ^ 3 * (((q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ))) *
          rankinTailConst θ) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hcore htail_le hprod_tail_nn (by positivity)) hlog3.le
    _ = (Real.log 2) ^ 3 * rankinTailConst θ *
          ((q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ))) := by ring

private lemma summable_and_tsum_abs_mainTermOne_mul_lcm_le {q₁ q₂ q₃ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
        |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) ∧
      (∑' p : ℕ × ℕ × ℕ,
          |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) ≤
        rankinConst θ ε *
          (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε * ((q₁ : ℝ) ^ θ / ((q₁ * q₂ * q₃ : ℕ) : ℝ))) := by
  set q := q₁ * q₂ * q₃
  let B₀ : ℝ := (Real.log 2) ^ 3 * rankinTailConst θ *
    ((q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ)))
  have hfin : ∀ F : Finset (ℕ × ℕ × ℕ),
      ∑ p ∈ F, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ ≤ B₀ := fun F ↦ by
    let F' := F.filter (fun p ↦ mainTermOne q₁ q₂ q₃ p ≠ 0)
    have hF_eq : ∑ p ∈ F, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ =
        ∑ p ∈ F', |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with h
      · rfl
      · rw [not_not.mp h, abs_zero, zero_mul]
    let M : ℕ := max q (F'.sup fun p ↦ max p.1 (max p.2.1 p.2.2))
    have hsub_q : ∀ {r : ℕ}, 1 ≤ r → r ∣ q → r.primeFactors ⊆ Nat.primesLE M := fun hr hdr p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)).trans
        ((Nat.le_of_dvd (by positivity) hdr).trans (le_max_left _ _)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hF'_sub : F' ⊆ smoothSqFreeB M ×ˢ (smoothSqFreeB M ×ˢ smoothSqFreeB M) := by
      intro ⟨u, v, r⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have hsup : max u (max v r) ≤ M :=
        (Finset.le_sup hp (f := fun p : ℕ × ℕ × ℕ ↦ max p.1 (max p.2.1 p.2.2))).trans
          (le_max_right _ _)
      have hu1 : u ≠ 0 := fun h0 ↦ hp'.2 (by simp [mainTermOne_def, h0])
      have hv1 : v ≠ 0 := fun h0 ↦ hp'.2 (by simp [mainTermOne_def, h0])
      have hr1 : r ≠ 0 := fun h0 ↦ hp'.2 (by simp [mainTermOne_def, h0])
      have hsu : Squarefree u := by
        by_contra hc; apply hp'.2
        simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
      have hsv : Squarefree v := by
        by_contra hc; apply hp'.2
        simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
      have hsr : Squarefree r := by
        by_contra hc; apply hp'.2
        simp [mainTermOne_def, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]
      have hmem : ∀ {x : ℕ}, 1 ≤ x → Squarefree x → x ≤ M → x ∈ smoothSqFreeB M :=
        fun hx1 hsx hxM ↦ mem_smoothSqFreeB_iff.mpr ⟨hx1, hsx, fun p hp ↦ Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hx1 (Nat.dvd_of_mem_primeFactors hp)).trans hxM,
           Nat.prime_of_mem_primeFactors hp⟩⟩
      exact Finset.mem_product.mpr ⟨hmem (Nat.pos_of_ne_zero hu1) hsu
          ((le_max_left u (max v r)).trans hsup),
        Finset.mem_product.mpr
          ⟨hmem (Nat.pos_of_ne_zero hv1) hsv
              (((le_max_left v r).trans (le_max_right u _)).trans hsup),
           hmem (Nat.pos_of_ne_zero hr1) hsr
              (((le_max_right v r).trans (le_max_right u _)).trans hsup)⟩⟩
    calc ∑ p ∈ F, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ
        = ∑ p ∈ F', |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ := hF_eq
      _ ≤ ∑ p ∈ smoothSqFreeB M ×ˢ (smoothSqFreeB M ×ˢ smoothSqFreeB M),
            |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ ↦ by positivity
      _ = ∑ u ∈ smoothSqFreeB M, ∑ v ∈ smoothSqFreeB M, ∑ r ∈ smoothSqFreeB M,
            |mainTermOne q₁ q₂ q₃ (u, v, r)| * (natLcm3 q₁ u v : ℝ) ^ θ := by
          simp_rw [Finset.sum_product]
      _ ≤ B₀ := prod_primesLE_localRankin_le hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13
          (hsub_q hq₁ ((dvd_mul_right q₁ q₂).trans (dvd_mul_right _ _)))
          (hsub_q hq₂ ((dvd_mul_left q₂ q₁).trans (dvd_mul_right _ _)))
          (hsub_q hq₃ (dvd_mul_left q₃ _)) hθ0 hθ1
  have hsumm : Summable (fun p : ℕ × ℕ × ℕ ↦
      |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) :=
    summable_of_sum_le (c := B₀) (fun _ ↦ by positivity) hfin
  have htsum : ∑' p : ℕ × ℕ × ℕ,
      |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ ≤ B₀ :=
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin
  have hε9 : 0 < ε / 9 := by positivity
  have hdiv_bd : (q.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst (ε / 9) * (q : ℝ) ^ (ε / 9) :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε9 q
  have hdiv9 : (q.divisors.card : ℝ) ^ 9 ≤
      (Nat.divisorRpowBoundConst (ε / 9)) ^ 9 * (q : ℝ) ^ ε := by
    calc (q.divisors.card : ℝ) ^ 9
        ≤ (Nat.divisorRpowBoundConst (ε / 9) * (q : ℝ) ^ (ε / 9)) ^ 9 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_bd 9
      _ = (Nat.divisorRpowBoundConst (ε / 9)) ^ 9 * ((q : ℝ) ^ (ε / 9)) ^ (9 : ℕ) := by ring
      _ = (Nat.divisorRpowBoundConst (ε / 9)) ^ 9 * (q : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 9)) 9, ← Real.rpow_mul (Nat.cast_nonneg q)]
          congr 2; norm_num
  refine ⟨hsumm, htsum.trans ?_⟩
  have hconst_nn : 0 ≤ (Real.log 2) ^ 3 * rankinTailConst θ :=
    mul_nonneg (pow_nonneg (Real.log_nonneg (by norm_num)) 3) (Real.exp_pos _).le
  dsimp only [B₀]
  calc (Real.log 2) ^ 3 * rankinTailConst θ * ((q.divisors.card : ℝ) ^ 9 * ((q₁ : ℝ) ^ θ / (q : ℝ)))
      ≤ (Real.log 2) ^ 3 * rankinTailConst θ *
          (((Nat.divisorRpowBoundConst (ε / 9)) ^ 9 * (q : ℝ) ^ ε) * ((q₁ : ℝ) ^ θ / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdiv9 (by positivity)) hconst_nn
    _ = rankinConst θ ε * ((q : ℝ) ^ ε * ((q₁ : ℝ) ^ θ / (q : ℝ))) := by
        rw [rankinConst]; ring

private lemma mainTermOne_swap (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) :
    mainTermOne q₁ q₂ q₃ (p.1, p.2.2, p.2.1) = mainTermOne q₂ q₁ q₃ p := by
  simp only [mainTermOne_def]
  rw [natLcm3_comm_right q₃ p.2.1 p.2.2]
  ring

private lemma summable_and_tsum_abs_mainTermOne_mul_lcm_right_le {q₁ q₂ q₃ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hc12 : q₁.Coprime q₂) (hc23 : q₂.Coprime q₃) (hc13 : q₁.Coprime q₃)
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    Summable (fun p : ℕ × ℕ × ℕ ↦
        |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) ∧
      (∑' p : ℕ × ℕ × ℕ,
          |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) ≤
        rankinConst θ ε *
          (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε * ((q₂ : ℝ) ^ θ / ((q₁ * q₂ * q₃ : ℕ) : ℝ))) := by
  let e : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) := Equiv.prodCongrRight fun _ ↦ Equiv.prodComm ℕ ℕ
  obtain ⟨hs, hb⟩ := summable_and_tsum_abs_mainTermOne_mul_lcm_le hq₂ hq₁ hq₃ hq₂_sq hq₁_sq
    hc12.symm hc13 hc23 hθ0 hθ1 hε
  have hcomp_eq : (fun p : ℕ × ℕ × ℕ ↦
      |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) ∘ e =
      fun p : ℕ × ℕ × ℕ ↦ |mainTermOne q₂ q₁ q₃ p| * (natLcm3 q₂ p.1 p.2.1 : ℝ) ^ θ := by
    ext ⟨u, v, r⟩
    exact congrArg (· * (natLcm3 q₂ u v : ℝ) ^ θ)
      (congrArg abs (mainTermOne_swap q₁ q₂ q₃ (u, v, r)))
  have hsumm : Summable (fun p : ℕ × ℕ × ℕ ↦
      |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) :=
    e.summable_iff.mp (hcomp_eq ▸ hs)
  have heq_tsum : (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) =
      ∑' p : ℕ × ℕ × ℕ, |mainTermOne q₂ q₁ q₃ p| * (natLcm3 q₂ p.1 p.2.1 : ℝ) ^ θ := by
    rw [← e.tsum_eq]
    exact tsum_congr (fun p ↦ by simpa [Function.comp] using congrFun hcomp_eq p)
  rw [← heq_tsum, show q₂ * q₁ * q₃ = q₁ * q₂ * q₃ by ring] at hb
  exact ⟨hsumm, hb⟩

/-! ### Proposition 6.11: repaired upper bounds -/

private lemma abs_tsum_le_tsum_abs {ι : Type*} {f : ι → ℝ} (hf : Summable (fun x ↦ |f x|)) :
    |∑' x, f x| ≤ ∑' x, |f x| := by
  have hfn : Summable (fun x ↦ ‖f x‖) := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfn

private lemma coeffSErrTwo_pt_le {R Q θ : ℝ} (hR : 0 < R) (hQ : 0 < Q) (hθ0 : 0 < θ)
    (q₁ q₂ q₃ : ℕ) (p : ℕ × ℕ × ℕ) :
    |if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
        mainTermOne q₁ q₂ q₃ p else 0| ≤
      (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
        (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := by
  by_cases hcond : (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h hcond)), abs_zero]
    exact add_nonneg
      (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
        (Real.rpow_nonneg hR.le θ))
      (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
        (Real.rpow_nonneg hQ.le θ))
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
    have hrank : 1 ≤ (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
        (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ := by
      rw [← Real.div_rpow (Nat.cast_nonneg _) hR.le, ← Real.div_rpow (Nat.cast_nonneg _) hQ.le]
      rw [not_and_or, not_le, not_le] at hcond
      rcases hcond with h1 | h2
      · have : 1 ≤ ((natLcm3 q₁ p.1 p.2.1 : ℝ) / R) ^ θ :=
          Real.one_le_rpow ((one_le_div hR).mpr h1.le) hθ0.le
        linarith [Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg (natLcm3 q₂ p.1 p.2.2)) hQ.le) θ]
      · have : 1 ≤ ((natLcm3 q₂ p.1 p.2.2 : ℝ) / Q) ^ θ :=
          Real.one_le_rpow ((one_le_div hQ).mpr h2.le) hθ0.le
        linarith [Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg (natLcm3 q₁ p.1 p.2.1)) hR.le) θ]
    calc |mainTermOne q₁ q₂ q₃ p|
        = |mainTermOne q₁ q₂ q₃ p| * 1 := (mul_one _).symm
      _ ≤ |mainTermOne q₁ q₂ q₃ p| *
            ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
              (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ) :=
          mul_le_mul_of_nonneg_left hrank (abs_nonneg _)
      _ = (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
            (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := by ring

/-- Repaired Proposition 6.11 (`\label{bound on E(2)}`, first part):
for any $0 < \theta < 1$, $\varepsilon > 0$, there exists $C = C(\theta, \varepsilon) > 0$ such
that for all $R, Q > 0$ and pairwise coprime $q_1, q_2, q_3 \ge 1$ with $q_1, q_2$ squarefree,
$|E_2^{(1)}(q_1, q_2, q_3)| \le C \frac{q^\varepsilon}{q}
\left(\left(\frac{q_1}{R}\right)^\theta + \left(\frac{q_2}{Q}\right)^\theta\right)$,
where $q = q_1 q_2 q_3$ (correcting the factor $q_3^\varepsilon$ in the source paper to
$q^\varepsilon$). -/
theorem abs_coeffSErrTwo_le {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R Q : ℝ), 0 < R → 0 < Q →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ → Squarefree q₁ → Squarefree q₂ →
        q₁.Coprime q₂ → q₂.Coprime q₃ → q₁.Coprime q₃ →
        |coeffSErrTwo R Q q₁ q₂ q₃| ≤
          C * (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ) := by
  refine ⟨rankinConst θ ε, rankinConst_pos hε,
    fun R Q hR hQ q₁ q₂ q₃ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 ↦ ?_⟩
  set q := q₁ * q₂ * q₃
  obtain ⟨hs₁, hb₁⟩ := summable_and_tsum_abs_mainTermOne_mul_lcm_le
    hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 hθ0 hθ1 hε
  obtain ⟨hs₂, hb₂⟩ := summable_and_tsum_abs_mainTermOne_mul_lcm_right_le
    hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 hθ0 hθ1 hε
  let g : ℕ × ℕ × ℕ → ℝ := fun p ↦
    if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q) then
      mainTermOne q₁ q₂ q₃ p else 0
  let maj : ℕ × ℕ × ℕ → ℝ := fun p ↦
    (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
      (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ
  have hmaj_sum : Summable maj := (hs₁.div_const (R ^ θ)).add (hs₂.div_const (Q ^ θ))
  have hpt : ∀ p : ℕ × ℕ × ℕ, |g p| ≤ maj p := coeffSErrTwo_pt_le hR hQ hθ0 q₁ q₂ q₃
  have hg_abs_sum : Summable (fun p ↦ |g p|) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have hmaj_eq : ∑' p : ℕ × ℕ × ℕ, maj p =
      (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
        (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := by
    rw [(hs₁.div_const (R ^ θ)).tsum_add (hs₂.div_const (Q ^ θ)), tsum_div_const, tsum_div_const]
  rw [coeffSErrTwo_def, abs_neg]
  calc |∑' p : ℕ × ℕ × ℕ, g p|
      ≤ ∑' p : ℕ × ℕ × ℕ, |g p| := abs_tsum_le_tsum_abs hg_abs_sum
    _ ≤ ∑' p : ℕ × ℕ × ℕ, maj p := hg_abs_sum.tsum_le_tsum hpt hmaj_sum
    _ = (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
          (∑' p : ℕ × ℕ × ℕ,
            |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := hmaj_eq
    _ ≤ rankinConst θ ε * ((q : ℝ) ^ ε * ((q₁ : ℝ) ^ θ / (q : ℝ))) / R ^ θ +
          rankinConst θ ε * ((q : ℝ) ^ ε * ((q₂ : ℝ) ^ θ / (q : ℝ))) / Q ^ θ :=
        add_le_add
          (div_le_div_of_nonneg_right hb₁ (Real.rpow_nonneg hR.le θ))
          (div_le_div_of_nonneg_right hb₂ (Real.rpow_nonneg hQ.le θ))
    _ = rankinConst θ ε * ((q : ℝ) ^ ε / (q : ℝ)) * (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ) := by
        rw [Real.div_rpow (Nat.cast_nonneg q₁) hR.le, Real.div_rpow (Nat.cast_nonneg q₂) hQ.le]
        ring

/-- Repaired Proposition 6.11 (`\label{bound on E(2)}`, first-part $Q \ll R$ corollary):
for any $0 < \theta < 1$, $\varepsilon > 0$, $C_0 > 0$, there exists $C > 0$ such that
whenever $0 < Q \le C_0 R$, $|E_2^{(1)}(q_1, q_2, q_3)| \le C \frac{q^\varepsilon}{q}
\left(\frac{q}{Q}\right)^\theta$. -/
theorem abs_coeffSErrTwo_le_of_le {θ ε C₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R Q : ℝ), 0 < R → 0 < Q → Q ≤ C₀ * R →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ → Squarefree q₁ → Squarefree q₂ →
        q₁.Coprime q₂ → q₂.Coprime q₃ → q₁.Coprime q₃ →
        |coeffSErrTwo R Q q₁ q₂ q₃| ≤
          C * (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ * q₂ * q₃ : ℕ) : ℝ) / Q) ^ θ := by
  obtain ⟨C₁, hC₁, hb⟩ := abs_coeffSErrTwo_le hθ0 hθ1 hε
  refine ⟨C₁ * (C₀ ^ θ + 1), by positivity,
    fun R Q hR hQ hQR q₁ q₂ q₃ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 ↦ ?_⟩
  set q := q₁ * q₂ * q₃
  have hq1_le : (q₁ : ℝ) ≤ q := by
    exact_mod_cast Nat.le_mul_of_pos_right q₁ (by positivity : 0 < q₂ * q₃) |>.trans_eq (by ring)
  have hq2_le : (q₂ : ℝ) ≤ q := by
    exact_mod_cast Nat.le_mul_of_pos_right q₂ (by positivity : 0 < q₁ * q₃) |>.trans_eq (by ring)
  have h1 : (q₁ : ℝ) / R ≤ C₀ * ((q : ℝ) / Q) := by
    calc (q₁ : ℝ) / R ≤ (q : ℝ) / R := div_le_div_of_nonneg_right hq1_le hR.le
      _ = (q : ℝ) * (1 / R) := div_eq_mul_one_div _ _
      _ ≤ (q : ℝ) * (C₀ / Q) := mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ hR hQ).mpr (by linarith)) (Nat.cast_nonneg _)
      _ = C₀ * ((q : ℝ) / Q) := by ring
  have h1p : ((q₁ : ℝ) / R) ^ θ ≤ C₀ ^ θ * ((q : ℝ) / Q) ^ θ :=
    (Real.rpow_le_rpow (by positivity) h1 hθ0.le).trans_eq
      (Real.mul_rpow hC₀.le (by positivity))
  have h2p : ((q₂ : ℝ) / Q) ^ θ ≤ ((q : ℝ) / Q) ^ θ :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hq2_le hQ.le) hθ0.le
  refine (hb R Q hR hQ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13).trans ?_
  calc C₁ * ((q : ℝ) ^ ε / (q : ℝ)) * (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ)
      ≤ C₁ * ((q : ℝ) ^ ε / (q : ℝ)) * (C₀ ^ θ * ((q : ℝ) / Q) ^ θ + ((q : ℝ) / Q) ^ θ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1p h2p) (by positivity)
    _ = C₁ * (C₀ ^ θ + 1) * ((q : ℝ) ^ ε / (q : ℝ)) * ((q : ℝ) / Q) ^ θ := by ring

private lemma coeffSErrTwoTwo_pt_le {R Q θ : ℝ} (hR : 0 < R) (hQ : 0 < Q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {q₁ q₂ q₃ : ℕ} (hodd₃ : Odd q₃) (p : ℕ × ℕ × ℕ) :
    |if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
        mainTermTwo q₁ q₂ q₃ p else 0| ≤
      (1 / 2 : ℝ) * ((|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
        (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ) := by
  have h2pow_le : (2 : ℝ) ^ θ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1.le
  by_cases hcond : (natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h hcond)), abs_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
        (Real.rpow_nonneg hR.le θ))
      (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
        (Real.rpow_nonneg hQ.le θ)))
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), mainTermTwo_def]
    by_cases hodd : Odd p.1 ∧ Odd p.2.1 ∧ Odd p.2.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd))]
      have hodd_κ : Odd (natLcm3 q₃ p.2.2 p.2.1) :=
        Odd.of_dvd_nat (hodd₃.mul (hodd.2.2.mul hodd.2.1))
          (natLcm3_def q₃ p.2.2 p.2.1 ▸ (Nat.lcm_dvd_mul _ _).trans
            (mul_dvd_mul_left q₃ (Nat.lcm_dvd_mul _ _)))
      have hmt_eq : (ArithmeticFunction.moebius p.1 : ℝ) *
            (ArithmeticFunction.moebius p.2.1 : ℝ) * (ArithmeticFunction.moebius p.2.2 : ℝ) *
            ((ArithmeticFunction.moebius (natLcm3 q₁ p.1 p.2.1) : ℝ) /
              ((natLcm3 q₁ p.1 p.2.1).totient : ℝ)) *
            ((ArithmeticFunction.moebius (natLcm3 q₂ p.1 p.2.2) : ℝ) /
              ((natLcm3 q₂ p.1 p.2.2).totient : ℝ)) *
            (gammaApprox (natLcm3 q₃ p.2.2 p.2.1) - gammaApprox (2 * natLcm3 q₃ p.2.2 p.2.1)) =
          (1 / 8 : ℝ) * mainTermOne q₁ q₂ q₃ p := by
        rw [gammaApprox_two_mul_of_odd hodd_κ, mainTermOne_def]; ring
      rw [hmt_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      have hrank : 1 ≤ (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / (R / 2) ^ θ +
          (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / (Q / 2) ^ θ := by
        rw [← Real.div_rpow (Nat.cast_nonneg _) (by positivity),
          ← Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
        rw [not_and_or, not_le, not_le] at hcond
        rcases hcond with h1 | h2
        · have : 1 ≤ ((natLcm3 q₁ p.1 p.2.1 : ℝ) / (R / 2)) ^ θ :=
            Real.one_le_rpow ((one_le_div (by positivity)).mpr h1.le) hθ0.le
          linarith [Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg (natLcm3 q₂ p.1 p.2.2))
            (by positivity : 0 ≤ Q / 2)) θ]
        · have : 1 ≤ ((natLcm3 q₂ p.1 p.2.2 : ℝ) / (Q / 2)) ^ θ :=
            Real.one_le_rpow ((one_le_div (by positivity)).mpr h2.le) hθ0.le
          linarith [Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg (natLcm3 q₁ p.1 p.2.1))
            (by positivity : 0 ≤ R / 2)) θ]
      have hscale : (1 / 8 : ℝ) *
          ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / (R / 2) ^ θ +
            (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / (Q / 2) ^ θ) ≤
          (1 / 2 : ℝ) *
            ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
              (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ) := by
        have hdiv2 : ∀ x : ℝ, 0 < x → (x / 2) ^ θ = x ^ θ / (2 : ℝ) ^ θ := fun x hx ↦
          Real.div_rpow hx.le zero_le_two θ
        rw [hdiv2 R hR, hdiv2 Q hQ, div_div_eq_mul_div, div_div_eq_mul_div,
          mul_comm _ ((2 : ℝ) ^ θ), mul_comm _ ((2 : ℝ) ^ θ)]
        have hle2 : (2 : ℝ) ^ θ / 8 ≤ 1 / 2 := by linarith
        have hrhs_nn : 0 ≤ (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
            (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ :=
          add_nonneg
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) θ) (Real.rpow_nonneg hR.le θ))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) θ) (Real.rpow_nonneg hQ.le θ))
        calc (1 / 8 : ℝ) * ((2 : ℝ) ^ θ * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
              (2 : ℝ) ^ θ * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ)
            = ((2 : ℝ) ^ θ / 8) *
                ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
                  (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ) := by ring
          _ ≤ (1 / 2 : ℝ) *
                ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
                  (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ) :=
              mul_le_mul_of_nonneg_right hle2 hrhs_nn
      calc (1 / 8 : ℝ) * |mainTermOne q₁ q₂ q₃ p|
          = |mainTermOne q₁ q₂ q₃ p| * ((1 / 8 : ℝ) * 1) := by ring
        _ ≤ |mainTermOne q₁ q₂ q₃ p| * ((1 / 8 : ℝ) *
              ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / (R / 2) ^ θ +
                (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / (Q / 2) ^ θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrank (by norm_num))
              (abs_nonneg _)
        _ ≤ |mainTermOne q₁ q₂ q₃ p| * ((1 / 2 : ℝ) *
              ((natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ / R ^ θ +
                (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ / Q ^ θ)) :=
            mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
        _ = (1 / 2 : ℝ) *
              ((|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
                (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ) := by
            ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)), abs_zero]
      exact mul_nonneg (by norm_num) (add_nonneg
        (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
          (Real.rpow_nonneg hR.le θ))
        (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) θ))
          (Real.rpow_nonneg hQ.le θ)))

/-- Repaired Proposition 6.11 (`\label{bound on E(2)}`, second part):
for any $0 < \theta < 1$, $\varepsilon > 0$, there exists $C = C(\theta, \varepsilon) > 0$ such
that for all $R, Q > 0$ and odd pairwise coprime $q_1, q_2, q_3 \ge 1$ with $q_1, q_2$
squarefree, $|E_2^{(2)}(q_1, q_2, q_3)| \le C \frac{q^\varepsilon}{q}
\left(\left(\frac{q_1}{R}\right)^\theta + \left(\frac{q_2}{Q}\right)^\theta\right)$. -/
theorem abs_coeffSErrTwoTwo_le {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R Q : ℝ), 0 < R → 0 < Q →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ → Squarefree q₁ → Squarefree q₂ →
        Odd q₁ → Odd q₂ → Odd q₃ → q₁.Coprime q₂ → q₂.Coprime q₃ → q₁.Coprime q₃ →
        |coeffSErrTwoTwo R Q q₁ q₂ q₃| ≤
          C * (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ) := by
  refine ⟨rankinConst θ ε, rankinConst_pos hε,
    fun R Q hR hQ q₁ q₂ q₃ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq _ _ hodd₃ hc12 hc23 hc13 ↦ ?_⟩
  set q := q₁ * q₂ * q₃
  obtain ⟨hs₁, hb₁⟩ := summable_and_tsum_abs_mainTermOne_mul_lcm_le
    hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 hθ0 hθ1 hε
  obtain ⟨hs₂, hb₂⟩ := summable_and_tsum_abs_mainTermOne_mul_lcm_right_le
    hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hc12 hc23 hc13 hθ0 hθ1 hε
  let g : ℕ × ℕ × ℕ → ℝ := fun p ↦
    if ¬((natLcm3 q₁ p.1 p.2.1 : ℝ) ≤ R / 2 ∧ (natLcm3 q₂ p.1 p.2.2 : ℝ) ≤ Q / 2) then
      mainTermTwo q₁ q₂ q₃ p else 0
  let maj : ℕ × ℕ × ℕ → ℝ := fun p ↦
    (1 / 2 : ℝ) * ((|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
      (|mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ)
  have hmaj_sum : Summable maj :=
    ((hs₁.div_const (R ^ θ)).add (hs₂.div_const (Q ^ θ))).mul_left (1 / 2)
  have hpt : ∀ p : ℕ × ℕ × ℕ, |g p| ≤ maj p :=
    coeffSErrTwoTwo_pt_le hR hQ hθ0 hθ1 hodd₃
  have hg_abs_sum : Summable (fun p ↦ |g p|) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have hmaj_eq : 2 * ∑' p : ℕ × ℕ × ℕ, maj p =
      (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
        (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := by
    dsimp only [maj]
    rw [tsum_mul_left, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      (hs₁.div_const (R ^ θ)).tsum_add (hs₂.div_const (Q ^ θ)), tsum_div_const, tsum_div_const]
  rw [coeffSErrTwoTwo_def, abs_neg, abs_mul, abs_of_nonneg zero_le_two]
  calc 2 * |∑' p : ℕ × ℕ × ℕ, g p|
      ≤ 2 * ∑' p : ℕ × ℕ × ℕ, |g p| :=
        mul_le_mul_of_nonneg_left (abs_tsum_le_tsum_abs hg_abs_sum) zero_le_two
    _ ≤ 2 * ∑' p : ℕ × ℕ × ℕ, maj p :=
        mul_le_mul_of_nonneg_left (hg_abs_sum.tsum_le_tsum hpt hmaj_sum) zero_le_two
    _ = (∑' p : ℕ × ℕ × ℕ, |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₁ p.1 p.2.1 : ℝ) ^ θ) / R ^ θ +
          (∑' p : ℕ × ℕ × ℕ,
            |mainTermOne q₁ q₂ q₃ p| * (natLcm3 q₂ p.1 p.2.2 : ℝ) ^ θ) / Q ^ θ := hmaj_eq
    _ ≤ rankinConst θ ε * ((q : ℝ) ^ ε * ((q₁ : ℝ) ^ θ / (q : ℝ))) / R ^ θ +
          rankinConst θ ε * ((q : ℝ) ^ ε * ((q₂ : ℝ) ^ θ / (q : ℝ))) / Q ^ θ :=
        add_le_add
          (div_le_div_of_nonneg_right hb₁ (Real.rpow_nonneg hR.le θ))
          (div_le_div_of_nonneg_right hb₂ (Real.rpow_nonneg hQ.le θ))
    _ = rankinConst θ ε * ((q : ℝ) ^ ε / (q : ℝ)) * (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ) := by
        rw [Real.div_rpow (Nat.cast_nonneg q₁) hR.le, Real.div_rpow (Nat.cast_nonneg q₂) hQ.le]
        ring

/-- Repaired Proposition 6.11 (`\label{bound on E(2)}`, second-part $Q \ll R$ corollary):
for any $0 < \theta < 1$, $\varepsilon > 0$, $C_0 > 0$, there exists $C > 0$ such that
whenever $0 < Q \le C_0 R$ and $q_1, q_2, q_3$ are odd pairwise coprime with $q_1, q_2$
squarefree, $|E_2^{(2)}(q_1, q_2, q_3)| \le C \frac{q^\varepsilon}{q}
\left(\frac{q}{Q}\right)^\theta$. -/
theorem abs_coeffSErrTwoTwo_le_of_le {θ ε C₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R Q : ℝ), 0 < R → 0 < Q → Q ≤ C₀ * R →
      ∀ {q₁ q₂ q₃ : ℕ}, 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q₃ → Squarefree q₁ → Squarefree q₂ →
        Odd q₁ → Odd q₂ → Odd q₃ → q₁.Coprime q₂ → q₂.Coprime q₃ → q₁.Coprime q₃ →
        |coeffSErrTwoTwo R Q q₁ q₂ q₃| ≤
          C * (((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ ε / ((q₁ * q₂ * q₃ : ℕ) : ℝ)) *
            (((q₁ * q₂ * q₃ : ℕ) : ℝ) / Q) ^ θ := by
  obtain ⟨C₁, hC₁, hb⟩ := abs_coeffSErrTwoTwo_le hθ0 hθ1 hε
  refine ⟨C₁ * (C₀ ^ θ + 1), by positivity,
    fun R Q hR hQ hQR q₁ q₂ q₃ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hodd₁ hodd₂ hodd₃ hc12 hc23 hc13 ↦ ?_⟩
  set q := q₁ * q₂ * q₃
  have hq1_le : (q₁ : ℝ) ≤ q := by
    exact_mod_cast Nat.le_mul_of_pos_right q₁ (by positivity : 0 < q₂ * q₃) |>.trans_eq (by ring)
  have hq2_le : (q₂ : ℝ) ≤ q := by
    exact_mod_cast Nat.le_mul_of_pos_right q₂ (by positivity : 0 < q₁ * q₃) |>.trans_eq (by ring)
  have h1 : (q₁ : ℝ) / R ≤ C₀ * ((q : ℝ) / Q) := by
    calc (q₁ : ℝ) / R ≤ (q : ℝ) / R := div_le_div_of_nonneg_right hq1_le hR.le
      _ = (q : ℝ) * (1 / R) := div_eq_mul_one_div _ _
      _ ≤ (q : ℝ) * (C₀ / Q) := mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ hR hQ).mpr (by linarith)) (Nat.cast_nonneg _)
      _ = C₀ * ((q : ℝ) / Q) := by ring
  have h1p : ((q₁ : ℝ) / R) ^ θ ≤ C₀ ^ θ * ((q : ℝ) / Q) ^ θ :=
    (Real.rpow_le_rpow (by positivity) h1 hθ0.le).trans_eq
      (Real.mul_rpow hC₀.le (by positivity))
  have h2p : ((q₂ : ℝ) / Q) ^ θ ≤ ((q : ℝ) / Q) ^ θ :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hq2_le hQ.le) hθ0.le
  refine (hb R Q hR hQ hq₁ hq₂ hq₃ hq₁_sq hq₂_sq hodd₁ hodd₂ hodd₃ hc12 hc23 hc13).trans ?_
  calc C₁ * ((q : ℝ) ^ ε / (q : ℝ)) * (((q₁ : ℝ) / R) ^ θ + ((q₂ : ℝ) / Q) ^ θ)
      ≤ C₁ * ((q : ℝ) ^ ε / (q : ℝ)) * (C₀ ^ θ * ((q : ℝ) / Q) ^ θ + ((q : ℝ) / Q) ^ θ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1p h2p) (by positivity)
    _ = C₁ * (C₀ ^ θ + 1) * ((q : ℝ) ^ ε / (q : ℝ)) * ((q : ℝ) / Q) ^ θ := by ring

end Papers.arxiv_2609_14471

end

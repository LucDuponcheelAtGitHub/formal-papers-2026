module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_14471.CoprimeHarmonic

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2609_14471.FejerKernel

/-!
# Product Approximation for $\gamma(\kappa)$ in `arXiv:2609.14471v4`

This module formalizes Proposition 6.1 in Section 6
of `conditional_paper_v4.tex`, establishing the power-saving Euler-product approximation
$$\gamma(\kappa) = \widetilde{\gamma}(\kappa)
  + O_\theta\!\left(T^{-\theta}
    \left(\frac{2^\theta}{1 - 2^{\theta - 1}}\right)^{3\omega(\kappa)}\right)$$
for $0 < \theta < 1$, $\kappa \ge 1$, and $T \ge 1$ via prime-power factorization on $[T, 2T]^3$,
the coprime harmonic sum asymptotic (`coprimeHarmonicSum_sub_abs_le`), triple geometric tail
evaluation (`tsum_inv_rpow_cube_tail`), and Rankin's trick.

## Main declarations

- `Papers.arxiv_2609_14471.gammaSum_sub_gammaApprox_abs_le_explicit`:
  Explicit-constant form with $C_\theta = 72$.
- `Papers.arxiv_2609_14471.gammaSum_sub_gammaApprox_abs_le`:
  Existential constant form matching `\label{prop:product form for gamma(kappa)}`.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6, Proposition 6.1
  (`\label{prop:product form for gamma(kappa)}`, lines 1009–1070).
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Finite-product interchange for nonnegative `tsum`s -/

private lemma prod_le_pow_card {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ c) :
    ∏ x ∈ S, f x ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hle x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx)) hc

private lemma tsum_prod_pi_eq_prod_tsum {α β : Type*} (S : Finset α)
    (F : α → β → ℝ) (hnn : ∀ a ∈ S, ∀ b, 0 ≤ F a b) (hsum : ∀ a ∈ S, Summable (F a)) :
    Summable (fun e : ↥S → β ↦ ∏ a : ↥S, F a.1 (e a)) ∧
      (∑' e : ↥S → β, ∏ a : ↥S, F a.1 (e a)) = ∏ a ∈ S, ∑' b : β, F a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let d0 : ↥(∅ : Finset α) → β := fun a ↦ False.elim (Finset.notMem_empty a.1 a.2)
    have huniq : ∀ f : ↥(∅ : Finset α) → β, f = d0 :=
      fun _ ↦ funext fun a ↦ False.elim (Finset.notMem_empty a.1 a.2)
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_eq_single d0 (fun f hf ↦ absurd (huniq f) hf), Fintype.prod_empty, Finset.prod_empty]
  | @insert a s ha ih =>
    have hnn_s : ∀ x ∈ s, ∀ b, 0 ≤ F x b := fun x hx b ↦ hnn x (Finset.mem_insert_of_mem hx) b
    have hsum_s : ∀ x ∈ s, Summable (F x) := fun x hx ↦ hsum x (Finset.mem_insert_of_mem hx)
    obtain ⟨hs_sum, hs_eq⟩ := ih hnn_s hsum_s
    have ha_sum : Summable (F a) := hsum a (Finset.mem_insert_self a s)
    let eEquiv : (↥(insert a s) → β) ≃ β × (↥s → β) :=
      { toFun := fun f ↦
          (f ⟨a, Finset.mem_insert_self a s⟩, fun x ↦ f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun p x ↦
          if h : x.1 = a then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun f ↦ by
          ext x; dsimp only; split_ifs with h
          · congr 1; exact Subtype.ext h.symm
          · rfl
        right_inv := fun p ↦ by
          rcases p with ⟨p1, p2⟩
          refine Prod.ext ?_ ?_
          · simp
          · ext x; have hne : x.1 ≠ a := fun h ↦ ha (h ▸ x.2); simp [hne] }
    let u : Option ↥s ≃ ↥(insert a s) :=
      { toFun := fun o ↦ match o with
          | none => ⟨a, Finset.mem_insert_self a s⟩
          | some y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        invFun := fun x ↦
          if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y => have hne : y.1 ≠ a := fun h ↦ ha (h ▸ y.2); simp [hne]
        right_inv := fun x ↦ by
          ext
          by_cases h : x.1 = a <;> simp [h] }
    have hprod_split : ∀ p : β × (↥s → β),
        (∏ x : ↥(insert a s), F x.1 (eEquiv.symm p x)) =
          F a p.1 * ∏ y : ↥s, F y.1 (p.2 y) := by
      intro p
      rw [← Fintype.prod_equiv u (fun o ↦ F (u o).1 (eEquiv.symm p (u o)))
        (fun x ↦ F x.1 (eEquiv.symm p x)) (fun _ ↦ rfl), Fintype.prod_option]
      congr 1
      · simp [u, eEquiv]
      · refine Finset.prod_congr rfl fun y _ ↦ ?_
        have hne : y.1 ≠ a := fun h ↦ ha (h ▸ y.2)
        simp [u, eEquiv, hne]
    have hprod_sum : Summable (fun p : β × (↥s → β) ↦ F a p.1 * ∏ y : ↥s, F y.1 (p.2 y)) :=
      ha_sum.mul_of_nonneg hs_sum (hnn a (Finset.mem_insert_self a s))
        (fun e' ↦ Finset.prod_nonneg fun y _ ↦ hnn_s y.1 y.2 (e' y))
    have hsum_fin : Summable (fun e : ↥(insert a s) → β ↦ ∏ x : ↥(insert a s), F x.1 (e x)) := by
      rw [← eEquiv.symm.summable_iff]
      exact hprod_sum.congr fun p ↦ (hprod_split p).symm
    refine ⟨hsum_fin, ?_⟩
    rw [← eEquiv.symm.tsum_eq, tsum_congr hprod_split,
      ← ha_sum.tsum_mul_tsum hs_sum hprod_sum, hs_eq, Finset.prod_insert ha]

private lemma min_one_le_rpow {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    min 1 x ≤ x ^ θ := by
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hθ0.ne']
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hθ1.le
  · push Not at hx1
    rw [min_eq_left hx1.le]
    exact Real.one_le_rpow hx1.le hθ0.le

/-! ### Prime-power vector decomposition $P^{\mathbf{e}}$ on $[T, 2T]$ -/

private def powProd (S : Finset ℕ) (e : ↥S → ℕ) : ℕ :=
  ∏ p : ↥S, (p : ℕ) ^ e p

private lemma powProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ↥S → ℕ) :
    1 ≤ powProd S e := by
  rw [powProd]
  exact Finset.one_le_prod fun p _ ↦ Nat.one_le_pow (e p) p.1 (hS p.1 p.2).pos

private lemma powProd_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ↥S → ℕ) :
    powProd S e ≠ 0 := by
  have := powProd_pos hS e
  omega

private lemma powProd_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ↥S → ℕ)
    (q : ℕ) :
    (powProd S e).factorization q = if h : q ∈ S then e ⟨q, h⟩ else 0 := by
  rw [powProd]
  have hnz : ∀ p ∈ (Finset.univ : Finset ↥S), (p : ℕ) ^ e p ≠ 0 :=
    fun p _ ↦ pow_ne_zero (e p) (hS p.1 p.2).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  split_ifs with hq
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · exact Nat.factorization_pow_self (hS q hq)
    · intro p _ hpne
      have hp_prime := hS p.1 p.2
      have hne : q ≠ p.1 := fun h ↦ hpne (Subtype.ext h.symm)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization,
        Finsupp.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp_prime := hS p.1 p.2
    have hne : q ≠ p.1 := fun h ↦ hq (h ▸ p.2)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization,
      Finsupp.single_eq_of_ne hne, mul_zero]

private lemma powProd_factorization_of_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ↥S → ℕ)
    {q : ℕ} (hq : q ∈ S) :
    (powProd S e).factorization q = e ⟨q, hq⟩ := by
  simp [powProd_factorization hS, hq]

private def expVec (S : Finset ℕ) (n : ℕ) : ↥S → ℕ :=
  fun p ↦ n.factorization p.1

private lemma powProd_expVec_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    powProd S (expVec S n) ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (powProd_ne_zero hS _) hn]
  intro q
  rw [powProd_factorization hS]
  split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

private lemma coprime_div_powProd_expVec {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hn : n ≠ 0) :
    Nat.Coprime (n / powProd S (expVec S n)) (∏ p ∈ S, p) := by
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have hp_prime := hS p hp
  refine Nat.coprime_comm.mp (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
  have hdvd_pow := powProd_expVec_dvd hS hn
  have hdiv_ne : n / powProd S (expVec S n) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd_pow) (powProd_pos hS _)).ne'
  have hfac := (Nat.Prime.dvd_iff_one_le_factorization hp_prime hdiv_ne).mp hdvd
  rw [Nat.factorization_div hdvd_pow, Finsupp.tsub_apply,
    powProd_factorization_of_mem hS _ hp] at hfac
  simp [expVec] at hfac

private lemma expVec_powProd_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ↥S → ℕ) {m : ℕ}
    (hm : m ≠ 0) (hcop : Nat.Coprime m (∏ p ∈ S, p)) :
    expVec S (powProd S e * m) = e := by
  ext p
  simp only [expVec]
  rw [Nat.factorization_mul (powProd_ne_zero hS e) hm, Finsupp.add_apply,
    powProd_factorization_of_mem hS e p.2]
  have hp_not_dvd : ¬p.1 ∣ m :=
    (hS p.1 p.2).coprime_iff_not_dvd.mp
      (Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ p.2) hcop).symm
  rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd, add_zero]

private lemma factor_Icc_sum_eq {T : ℝ} (hT : 1 ≤ T) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊, F n =
      ∑ e ∈ Fintype.piFinset (fun _ : ↥S ↦ Finset.range (⌊2 * T⌋₊ + 1)),
        ∑ m ∈ (Finset.Icc (max 1 ⌈T / (powProd S e : ℝ)⌉₊)
          ⌊2 * (T / (powProd S e : ℝ))⌋₊).filter (Nat.Coprime · (∏ p ∈ S, p)),
          F (powProd S e * m) := by
  classical
  have hT_pos : 0 < T := by linarith
  set I : Finset ℕ := Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊
  have hmaps : ∀ n ∈ I, expVec S n ∈
      Fintype.piFinset (fun _ : ↥S ↦ Finset.range (⌊2 * T⌋₊ + 1)) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ ⌊2 * T⌋₊ := (Finset.mem_Icc.mp hn).2
    exact (Nat.factorization_lt p.1 (by omega : n ≠ 0)).trans_le (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  refine Finset.sum_nbij (fun n ↦ n / powProd S e) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn.1.1
    have hdvd : powProd S e ∣ n := hn.2 ▸ powProd_expVec_dvd hS (by omega)
    have hQ_pos : (0 : ℝ) < (powProd S e : ℝ) := Nat.cast_pos.mpr (powProd_pos hS e)
    have hm_eq : (powProd S e : ℝ) * ((n / powProd S e : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hn_ge : T ≤ (n : ℝ) :=
      (Nat.le_ceil T).trans (Nat.cast_le.mpr (le_trans (le_max_right 1 _) hn.1.1))
    have hn_le : (n : ℝ) ≤ 2 * T := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by linarith))
    have hTQ : 0 < T / (powProd S e : ℝ) := div_pos hT_pos hQ_pos
    refine ⟨⟨?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩,
      hn.2 ▸ coprime_div_powProd_expVec hS (by omega)⟩
    · rw [max_eq_right (Nat.one_le_ceil_iff.mpr hTQ)]
      exact Nat.ceil_le.mpr ((div_le_iff₀ hQ_pos).mpr (by linarith))
    · rw [show 2 * (T / (powProd S e : ℝ)) = (2 * T) / (powProd S e : ℝ) by ring,
        le_div_iff₀ hQ_pos]
      linarith
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have h1 : n₁ ≠ 0 := by have := le_trans (le_max_left _ _) hn₁.1.1; omega
    have h2 : n₂ ≠ 0 := by have := le_trans (le_max_left _ _) hn₂.1.1; omega
    dsimp only at heq
    have hdiv1 := Nat.mul_div_cancel' (hn₁.2 ▸ powProd_expVec_dvd hS h1)
    have hdiv2 := Nat.mul_div_cancel' (hn₂.2 ▸ powProd_expVec_dvd hS h2)
    rw [← hdiv1, ← hdiv2, heq]
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm.1.1
    have hQ_pos : (0 : ℝ) < (powProd S e : ℝ) := Nat.cast_pos.mpr (powProd_pos hS e)
    have hTQ : 0 < T / (powProd S e : ℝ) := div_pos hT_pos hQ_pos
    have hm_ge : T / (powProd S e : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right 1 _) hm.1.1))
    have hm_le : (m : ℝ) ≤ 2 * (T / (powProd S e : ℝ)) :=
      (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by positivity))
    have hmul_ge : T ≤ ((powProd S e * m : ℕ) : ℝ) := by
      push_cast; linarith [(div_le_iff₀ hQ_pos).mp hm_ge]
    have hmul_le : ((powProd S e * m : ℕ) : ℝ) ≤ 2 * T := by
      push_cast
      linarith [(le_div_iff₀ hQ_pos).mp (by linarith : (m : ℝ) / 2 ≤ T / (powProd S e : ℝ))]
    refine ⟨powProd S e * m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,
      (Nat.le_floor_iff (by linarith)).mpr hmul_le⟩,
      expVec_powProd_mul hS e (by omega) hm.2⟩),
      Nat.mul_div_cancel_left m (powProd_pos hS e)⟩
    rw [max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))]
    exact Nat.ceil_le.mpr hmul_ge
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn.1.1
    rw [Nat.mul_div_cancel' (hn.2 ▸ powProd_expVec_dvd hS (by omega))]

private lemma powProd_dvd_triple_iff {κ : ℕ} (hκ : 1 ≤ κ)
    {e₁ e₂ e₃ : ↥κ.primeFactors → ℕ} {m₁ m₂ m₃ : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₃ : m₃ ≠ 0)
    (hc₁ : Nat.Coprime m₁ (∏ p ∈ κ.primeFactors, p))
    (hc₂ : Nat.Coprime m₂ (∏ p ∈ κ.primeFactors, p))
    (hc₃ : Nat.Coprime m₃ (∏ p ∈ κ.primeFactors, p)) :
    κ ∣ (powProd κ.primeFactors e₁ * m₁) * (powProd κ.primeFactors e₂ * m₂) *
        (powProd κ.primeFactors e₃ * m₃) ↔
      ∀ p : ↥κ.primeFactors, κ.factorization p.1 ≤ e₁ p + e₂ p + e₃ p := by
  have hS : ∀ p ∈ κ.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hn₁ : powProd κ.primeFactors e₁ * m₁ ≠ 0 := mul_ne_zero (powProd_ne_zero hS e₁) hm₁
  have hn₂ : powProd κ.primeFactors e₂ * m₂ ≠ 0 := mul_ne_zero (powProd_ne_zero hS e₂) hm₂
  have hn₃ : powProd κ.primeFactors e₃ * m₃ ≠ 0 := mul_ne_zero (powProd_ne_zero hS e₃) hm₃
  rw [← Nat.factorization_le_iff_dvd (by omega : κ ≠ 0) (mul_ne_zero (mul_ne_zero hn₁ hn₂) hn₃)]
  have he₁ : ∀ p : ↥κ.primeFactors, (powProd κ.primeFactors e₁ * m₁).factorization p.1 = e₁ p :=
    fun p ↦ congrFun (expVec_powProd_mul hS e₁ hm₁ hc₁) p
  have he₂ : ∀ p : ↥κ.primeFactors, (powProd κ.primeFactors e₂ * m₂).factorization p.1 = e₂ p :=
    fun p ↦ congrFun (expVec_powProd_mul hS e₂ hm₂ hc₂) p
  have he₃ : ∀ p : ↥κ.primeFactors, (powProd κ.primeFactors e₃ * m₃).factorization p.1 = e₃ p :=
    fun p ↦ congrFun (expVec_powProd_mul hS e₃ hm₃ hc₃) p
  constructor
  · intro h p
    have hp := h p.1
    rw [Nat.factorization_mul (mul_ne_zero hn₁ hn₂) hn₃,
      Nat.factorization_mul hn₁ hn₂, Finsupp.add_apply, Finsupp.add_apply,
      he₁ p, he₂ p, he₃ p] at hp
    exact hp
  · intro h q
    by_cases hq : q ∈ κ.primeFactors
    · have hp := h ⟨q, hq⟩
      rw [Nat.factorization_mul (mul_ne_zero hn₁ hn₂) hn₃,
        Nat.factorization_mul hn₁ hn₂, Finsupp.add_apply, Finsupp.add_apply,
        he₁ ⟨q, hq⟩, he₂ ⟨q, hq⟩, he₃ ⟨q, hq⟩]
      exact hp
    · rw [Finsupp.notMem_support_iff.mp hq]
      exact Nat.zero_le _

/-! ### Decomposition over $\mathcal{D}(\kappa)$ and Euler-product evaluation -/

private abbrev ExpTriple (S : Finset ℕ) : Type :=
  (↥S → ℕ) × (↥S → ℕ) × (↥S → ℕ)

private def tripleExpCond (S : Finset ℕ) (k : ℕ → ℕ) (e : ExpTriple S) : Prop :=
  ∀ p : ↥S, k p.1 ≤ e.1 p + e.2.1 p + e.2.2 p

private noncomputable def powProdTripleInv (S : Finset ℕ) (e : ExpTriple S) : ℝ :=
  ((powProd S e.1 : ℝ) * (powProd S e.2.1 : ℝ) * (powProd S e.2.2 : ℝ))⁻¹

private noncomputable def condPowProdInv (S : Finset ℕ) (k : ℕ → ℕ) (e : ExpTriple S) : ℝ := by
  classical
  exact if tripleExpCond S k e then powProdTripleInv S e else 0

private lemma condPowProdInv_of_pos {S : Finset ℕ} {k : ℕ → ℕ} {e : ExpTriple S}
    (h : tripleExpCond S k e) :
    condPowProdInv S k e = powProdTripleInv S e := by
  classical
  simp [condPowProdInv, h]

private lemma condPowProdInv_of_neg {S : Finset ℕ} {k : ℕ → ℕ} {e : ExpTriple S}
    (h : ¬tripleExpCond S k e) :
    condPowProdInv S k e = 0 := by
  classical
  simp [condPowProdInv, h]

private noncomputable def gammaPiTerm (T : ℝ) (κ : ℕ) (e : ExpTriple κ.primeFactors) : ℝ :=
  condPowProdInv κ.primeFactors κ.factorization e *
    (coprimeHarmonicSum (T / (powProd κ.primeFactors e.1 : ℝ)) (∏ p ∈ κ.primeFactors, p) *
     coprimeHarmonicSum (T / (powProd κ.primeFactors e.2.1 : ℝ)) (∏ p ∈ κ.primeFactors, p) *
     coprimeHarmonicSum (T / (powProd κ.primeFactors e.2.2 : ℝ)) (∏ p ∈ κ.primeFactors, p))

private noncomputable def gammaMainTerm (κ : ℕ) (e : ExpTriple κ.primeFactors) : ℝ :=
  let P := ∏ p ∈ κ.primeFactors, p
  condPowProdInv κ.primeFactors κ.factorization e * (((P.totient : ℝ) / (P : ℝ)) * Real.log 2) ^ 3

private lemma gammaSum_eq_sum_piBox {κ : ℕ} (hκ : 1 ≤ κ) {T : ℝ} (hT : 1 ≤ T) :
    gammaSum T κ =
      ∑ e₁ ∈ Fintype.piFinset (fun _ : ↥κ.primeFactors ↦ Finset.range (⌊2 * T⌋₊ + 1)),
        ∑ e₂ ∈ Fintype.piFinset (fun _ : ↥κ.primeFactors ↦ Finset.range (⌊2 * T⌋₊ + 1)),
          ∑ e₃ ∈ Fintype.piFinset (fun _ : ↥κ.primeFactors ↦ Finset.range (⌊2 * T⌋₊ + 1)),
            gammaPiTerm T κ (e₁, e₂, e₃) := by
  classical
  have hT_pos : 0 < T := by linarith
  set S := κ.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  set P := ∏ p ∈ S, p
  set I := Finset.Icc (max 1 ⌈T⌉₊) ⌊2 * T⌋₊
  set S₃ := I ×ˢ (I ×ˢ I)
  set piBox := Fintype.piFinset (fun _ : ↥S ↦ Finset.range (⌊2 * T⌋₊ + 1))
  have hstep1 : gammaSum T κ =
      ∑ p ∈ S₃.filter (fun p ↦ κ ∣ p.1 * p.2.1 * p.2.2),
        ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ))⁻¹ := by
    rw [gammaSum_def]
    have hdisj : ((Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·) : Set ℕ).PairwiseDisjoint
        (fun d ↦ S₃.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    have hcov : ((Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·)).biUnion
        (fun d ↦ S₃.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)) =
        S₃.filter (fun p ↦ κ ∣ p.1 * p.2.1 * p.2.2) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨d, ⟨_, hdκ⟩, hpS, rfl⟩; exact ⟨hpS, hdκ⟩
      · rintro ⟨hpS, hpκ⟩
        have hp' := hpS
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
          Finset.mem_Icc] at hp'
        refine ⟨p.1 * p.2.1 * p.2.2, ⟨⟨?_, Nat.le_floor ?_⟩, hpκ⟩, hpS, rfl⟩
        · exact Nat.mul_pos (Nat.mul_pos (le_trans (le_max_left 1 _) hp'.1.1)
            (le_trans (le_max_left 1 _) hp'.2.1.1)) (le_trans (le_max_left 1 _) hp'.2.2.1)
        · have hp1_le : (p.1 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.1.2).trans (Nat.floor_le (by linarith))
          have hp2_le : (p.2.1 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.2.1.2).trans (Nat.floor_le (by linarith))
          have hp3_le : (p.2.2 : ℝ) ≤ 2 * T :=
            (Nat.cast_le.mpr hp'.2.2.2).trans (Nat.floor_le (by linarith))
          push_cast
          have h12 := mul_le_mul hp1_le hp2_le (Nat.cast_nonneg _) (by linarith)
          have h123 := mul_le_mul h12 hp3_le (Nat.cast_nonneg _) (by positivity)
          linarith
    have hfib : ∑ d ∈ (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·),
          (tripleDivisorRho T d : ℝ) / (d : ℝ) =
        ∑ d ∈ (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·),
          ∑ p ∈ S₃.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d),
            ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      rw [tripleDivisorRho_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h))]
      have hconst : ∑ p ∈ S₃.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d),
            ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ))⁻¹ =
          ∑ _p ∈ S₃.filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d), (d : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hcast : (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) = (d : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [hcast]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hfib, ← hcov, Finset.sum_biUnion hdisj]
  have hstep2 :
      (∑ p ∈ S₃.filter (fun p ↦ κ ∣ p.1 * p.2.1 * p.2.2),
          ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ))⁻¹) =
        ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ n₃ ∈ I,
          if κ ∣ n₁ * n₂ * n₃ then (n₁ : ℝ)⁻¹ * (n₂ : ℝ)⁻¹ * (n₃ : ℝ)⁻¹ else 0 := by
    rw [Finset.sum_filter]
    dsimp only [S₃]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₃ _ ↦ ?_
    split_ifs <;> simp [mul_inv_rev, mul_comm, mul_assoc]
  rw [hstep1, hstep2, factor_Icc_sum_eq hT hS]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  let J (e : ↥S → ℕ) := (Finset.Icc (max 1 ⌈T / (powProd S e : ℝ)⌉₊)
    ⌊2 * (T / (powProd S e : ℝ))⌋₊).filter (Nat.Coprime · P)
  have hsplit2 : ∀ m₁ ∈ J e₁,
      (∑ n₂ ∈ I, ∑ n₃ ∈ I,
        if κ ∣ (powProd S e₁ * m₁) * n₂ * n₃ then
          ((powProd S e₁ * m₁ : ℕ) : ℝ)⁻¹ * (n₂ : ℝ)⁻¹ * (n₃ : ℝ)⁻¹
        else 0) =
      ∑ e₂ ∈ piBox, ∑ m₂ ∈ J e₂, ∑ e₃ ∈ piBox, ∑ m₃ ∈ J e₃,
        if κ ∣ (powProd S e₁ * m₁) * (powProd S e₂ * m₂) * (powProd S e₃ * m₃) then
          ((powProd S e₁ * m₁ : ℕ) : ℝ)⁻¹ * ((powProd S e₂ * m₂ : ℕ) : ℝ)⁻¹ *
            ((powProd S e₃ * m₃ : ℕ) : ℝ)⁻¹
        else 0 := fun m₁ _ ↦ by
    rw [factor_Icc_sum_eq hT hS]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ factor_Icc_sum_eq hT hS _
  rw [Finset.sum_congr rfl hsplit2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  have hcomm1 : ∀ m₁ ∈ J e₁,
      (∑ m₂ ∈ J e₂, ∑ e₃ ∈ piBox, ∑ m₃ ∈ J e₃,
        if κ ∣ (powProd S e₁ * m₁) * (powProd S e₂ * m₂) * (powProd S e₃ * m₃) then
          ((powProd S e₁ * m₁ : ℕ) : ℝ)⁻¹ * ((powProd S e₂ * m₂ : ℕ) : ℝ)⁻¹ *
            ((powProd S e₃ * m₃ : ℕ) : ℝ)⁻¹
        else 0) =
      ∑ e₃ ∈ piBox, ∑ m₂ ∈ J e₂, ∑ m₃ ∈ J e₃,
        if κ ∣ (powProd S e₁ * m₁) * (powProd S e₂ * m₂) * (powProd S e₃ * m₃) then
          ((powProd S e₁ * m₁ : ℕ) : ℝ)⁻¹ * ((powProd S e₂ * m₂ : ℕ) : ℝ)⁻¹ *
            ((powProd S e₃ * m₃ : ℕ) : ℝ)⁻¹
        else 0 := fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl hcomm1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₃ _ ↦ ?_
  by_cases hcond : tripleExpCond κ.primeFactors κ.factorization (e₁, e₂, e₃)
  · rw [gammaPiTerm, condPowProdInv_of_pos hcond, powProdTripleInv]
    have heq_sum :
        (∑ m₁ ∈ J e₁, ∑ m₂ ∈ J e₂, ∑ m₃ ∈ J e₃,
          if κ ∣ (powProd S e₁ * m₁) * (powProd S e₂ * m₂) * (powProd S e₃ * m₃) then
            ((powProd S e₁ * m₁ : ℕ) : ℝ)⁻¹ * ((powProd S e₂ * m₂ : ℕ) : ℝ)⁻¹ *
              ((powProd S e₃ * m₃ : ℕ) : ℝ)⁻¹
          else 0) =
        ∑ m₁ ∈ J e₁, ∑ m₂ ∈ J e₂, ∑ m₃ ∈ J e₃,
          ((powProd S e₁ : ℝ) * (powProd S e₂ : ℝ) * (powProd S e₃ : ℝ))⁻¹ *
            ((m₁ : ℝ)⁻¹ * ((m₂ : ℝ)⁻¹ * (m₃ : ℝ)⁻¹)) := by
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦
        Finset.sum_congr rfl fun m₃ hm₃ ↦ ?_
      have hm₁' := Finset.mem_filter.mp hm₁
      have hm₂' := Finset.mem_filter.mp hm₂
      have hm₃' := Finset.mem_filter.mp hm₃
      have hm₁0 : m₁ ≠ 0 := by
        have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₁'.1).1; omega
      have hm₂0 : m₂ ≠ 0 := by
        have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₂'.1).1; omega
      have hm₃0 : m₃ ≠ 0 := by
        have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₃'.1).1; omega
      have hdvd := (powProd_dvd_triple_iff hκ hm₁0 hm₂0 hm₃0 hm₁'.2 hm₂'.2 hm₃'.2).mpr hcond
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdvd))]
      push_cast; ring
    rw [heq_sum]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc (∑ m₁ ∈ J e₁, (m₁ : ℝ)⁻¹),
      ← coprimeHarmonicSum_def, ← coprimeHarmonicSum_def, ← coprimeHarmonicSum_def]
  · rw [gammaPiTerm, condPowProdInv_of_neg hcond, zero_mul]
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
      Finset.sum_eq_zero fun m₃ hm₃ ↦ ?_
    have hm₁' := Finset.mem_filter.mp hm₁
    have hm₂' := Finset.mem_filter.mp hm₂
    have hm₃' := Finset.mem_filter.mp hm₃
    have hm₁0 : m₁ ≠ 0 := by
      have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₁'.1).1; omega
    have hm₂0 : m₂ ≠ 0 := by
      have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₂'.1).1; omega
    have hm₃0 : m₃ ≠ 0 := by
      have := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hm₃'.1).1; omega
    have hndvd : ¬(κ ∣ (powProd S e₁ * m₁) * (powProd S e₂ * m₂) * (powProd S e₃ * m₃)) :=
      fun h ↦ hcond ((powProd_dvd_triple_iff hκ hm₁0 hm₂0 hm₃0 hm₁'.2 hm₂'.2 hm₃'.2).mp h)
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hndvd h))

private lemma coprimeHarmonicSum_powProd_eq_zero_of_notMem {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {T : ℝ} (hT : 1 ≤ T) {e : ↥S → ℕ}
    (he : e ∉ Fintype.piFinset (fun _ : ↥S ↦ Finset.range (⌊2 * T⌋₊ + 1))) :
    coprimeHarmonicSum (T / (powProd S e : ℝ)) (∏ p ∈ S, p) = 0 := by
  have hT_pos : 0 < T := by linarith
  rw [Fintype.mem_piFinset] at he
  push Not at he
  obtain ⟨p, hp⟩ := he
  rw [Finset.mem_range, not_lt] at hp
  have hle1 : ⌊2 * T⌋₊ + 1 < 2 ^ (⌊2 * T⌋₊ + 1) := Nat.lt_two_pow_self
  have hle2 : 2 ^ (⌊2 * T⌋₊ + 1) ≤ 2 ^ e p := Nat.pow_le_pow_right (by decide) hp
  have hle3 : 2 ^ e p ≤ p.1 ^ e p := Nat.pow_le_pow_left (hS p.1 p.2).two_le (e p)
  have hle4 : p.1 ^ e p ≤ powProd S e :=
    Finset.single_le_prod (fun q _ ↦ Nat.one_le_pow _ _ (hS q.1 q.2).pos) (Finset.mem_univ p)
  have hgt_nat : ⌊2 * T⌋₊ + 1 < powProd S e :=
    lt_of_lt_of_le hle1 (le_trans hle2 (le_trans hle3 hle4))
  have hQ_pos : (0 : ℝ) < (powProd S e : ℝ) := Nat.cast_pos.mpr (powProd_pos hS e)
  have h2T_lt : 2 * T < (powProd S e : ℝ) := by
    have h1 : 2 * T < ((⌊2 * T⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (2 * T)
    exact h1.trans (by exact_mod_cast hgt_nat)
  have h2TQ_lt : 2 * (T / (powProd S e : ℝ)) < 1 := by
    rw [show 2 * (T / (powProd S e : ℝ)) = (2 * T) / (powProd S e : ℝ) by ring, div_lt_one hQ_pos]
    exact h2T_lt
  have hfl : ⌊2 * (T / (powProd S e : ℝ))⌋₊ = 0 := by
    have hlt : ⌊2 * (T / (powProd S e : ℝ))⌋₊ < 1 :=
      (Nat.floor_lt (by positivity)).mpr (by simpa using h2TQ_lt)
    omega
  rw [coprimeHarmonicSum_def, hfl]
  have h1 : 1 ≤ max 1 ⌈T / (powProd S e : ℝ)⌉₊ := le_max_left 1 _
  rw [Finset.Icc_eq_empty_of_lt (by omega)]
  simp

private lemma totient_prod_primeFactors_div_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) ^ 3 =
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ^ 3 := by
  have hP_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hinv := congrArg Inv.inv (Nat.div_totient_eq_prod_primeFactors hP_pos.ne')
  rw [inv_div, Nat.primeFactors_prod hS, ← Finset.prod_inv_distrib] at hinv
  rw [hinv, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p hp).pos
  congr 1; field_simp [hp_pos.ne']

private lemma prod_primeFactors_card_divisors_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).divisors.card : ℝ) = (2 : ℝ) ^ S.card := by
  set P : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  rw [Nat.card_divisors hP_pos.ne', Nat.primeFactors_prod hS, Nat.cast_prod]
  calc ∏ p ∈ S, ((P.factorization p + 1 : ℕ) : ℝ)
      = ∏ _p ∈ S, (2 : ℝ) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hnz : ∀ r ∈ S, r ≠ 0 := fun r hr ↦ (hS r hr).ne_zero
        have hpow : P.factorization p = 1 := by
          rw [Nat.factorization_prod_apply hnz, Finset.sum_eq_single p]
          · exact Nat.Prime.factorization_self (hS p hp)
          · intro r hr hrne
            rw [(hS r hr).factorization, Finsupp.single_eq_of_ne hrne.symm]
          · intro hnot; exact absurd hp hnot
        rw [hpow]; norm_num
    _ = (2 : ℝ) ^ S.card := by simp

private lemma powProdTripleInv_eq_prod {S : Finset ℕ} (e : ExpTriple S) :
    powProdTripleInv S e = ∏ p : ↥S, (p.1 : ℝ)⁻¹ ^ (e.1 p + e.2.1 p + e.2.2 p) := by
  simp only [powProdTripleInv, powProd, Nat.cast_prod, Nat.cast_pow, mul_inv,
    ← Finset.prod_inv_distrib]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← inv_pow, ← inv_pow, ← inv_pow, ← pow_add, ← pow_add]

private noncomputable def localTailTerm (k : ℕ → ℕ) (p : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  if k p ≤ t.1 + t.2.1 + t.2.2 then (p : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2) else 0

private def expTripleEquiv (S : Finset ℕ) : ExpTriple S ≃ (↥S → ℕ × ℕ × ℕ) where
  toFun e p := (e.1 p, e.2.1 p, e.2.2 p)
  invFun g := (fun p ↦ (g p).1, fun p ↦ (g p).2.1, fun p ↦ (g p).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma condPowProdInv_eq_prod_localTailTerm (S : Finset ℕ) (k : ℕ → ℕ) (e : ExpTriple S) :
    condPowProdInv S k e = ∏ p : ↥S, localTailTerm k p.1 (expTripleEquiv S e p) := by
  by_cases hc : tripleExpCond S k e
  · rw [condPowProdInv_of_pos hc, powProdTripleInv_eq_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp : k p.1 ≤ e.1 p + e.2.1 p + e.2.2 p := hc p
    simp [localTailTerm, expTripleEquiv, hp]
  · rw [condPowProdInv_of_neg hc]
    have hnot : ¬∀ p : ↥S, k p.1 ≤ e.1 p + e.2.1 p + e.2.2 p := hc
    push Not at hnot
    obtain ⟨p₀, hp₀⟩ := hnot
    refine (Finset.prod_eq_zero (Finset.mem_univ p₀) ?_).symm
    have hnl : ¬(k p₀.1 ≤ e.1 p₀ + e.2.1 p₀ + e.2.2 p₀) := not_le_of_gt hp₀
    simp [localTailTerm, expTripleEquiv, hnl]

private lemma tsum_condPowProdInv_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) :
    Summable (condPowProdInv S k) ∧
      (∑' e : ExpTriple S, condPowProdInv S k e) =
        ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹ ^ 3 * (p : ℝ)⁻¹ ^ (k p + 2) *
          (((k p + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
            ((k p + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1)) := by
  have hF_nn : ∀ p ∈ S, ∀ t : ℕ × ℕ × ℕ, 0 ≤ localTailTerm k p t := fun _ _ _ ↦ by
    dsimp [localTailTerm]; split_ifs <;> positivity
  have hF_sum : ∀ p ∈ S, Summable (localTailTerm k p) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hr0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine (summable_rpow_cube hr0 hr1).of_nonneg_of_le (hF_nn p hp) fun t ↦ ?_
    dsimp [localTailTerm]; split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _]
  obtain ⟨hpi_sum, hpi_eq⟩ := tsum_prod_pi_eq_prod_tsum S (localTailTerm k) hF_nn hF_sum
  have heqv_eq := condPowProdInv_eq_prod_localTailTerm S k
  let G : (↥S → ℕ × ℕ × ℕ) → ℝ := fun g ↦ ∏ p : ↥S, localTailTerm k p.1 (g p)
  have hcomp : Summable (G ∘ expTripleEquiv S) := (expTripleEquiv S).summable_iff.mpr hpi_sum
  have hsum : Summable (condPowProdInv S k) := hcomp.congr fun e ↦ (heqv_eq e).symm
  refine ⟨hsum, ?_⟩
  calc (∑' e : ExpTriple S, condPowProdInv S k e)
      = ∑' e : ExpTriple S, G (expTripleEquiv S e) := tsum_congr heqv_eq
    _ = ∑' g : ↥S → ℕ × ℕ × ℕ, G g := (expTripleEquiv S).tsum_eq G
    _ = ∏ p ∈ S, ∑' t : ℕ × ℕ × ℕ, localTailTerm k p t := hpi_eq
    _ = ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹ ^ 3 * (p : ℝ)⁻¹ ^ (k p + 2) *
          (((k p + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
            ((k p + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1)) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [show (∑' t : ℕ × ℕ × ℕ, localTailTerm k p t) =
            ∑' t : ℕ × ℕ × ℕ,
              if k p ≤ t.1 + t.2.1 + t.2.2 then (p : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2) else 0 from rfl,
          tsum_inv_rpow_cube_tail (by exact_mod_cast (hS p hp).one_lt) (k p)]
        push_cast
        rfl

private lemma gammaMainTerm_tsum_eq_gammaApprox {κ : ℕ} (hκ : 1 ≤ κ) :
    Summable (gammaMainTerm κ) ∧
      (∑' e : ExpTriple κ.primeFactors, gammaMainTerm κ e) = gammaApprox κ := by
  have hS : ∀ p ∈ κ.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  obtain ⟨hraw_sum, hraw_tsum⟩ := tsum_condPowProdInv_eq hS κ.factorization
  set P := ∏ p ∈ κ.primeFactors, p
  have hmain_eq : ∀ e, gammaMainTerm κ e =
      condPowProdInv κ.primeFactors κ.factorization e *
        (((P.totient : ℝ) / (P : ℝ)) * Real.log 2) ^ 3 := fun _ ↦ rfl
  refine ⟨(hraw_sum.mul_right _).congr (fun e ↦ (hmain_eq e).symm), ?_⟩
  rw [tsum_congr hmain_eq, tsum_mul_right, hraw_tsum]
  calc (∏ p ∈ κ.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹ ^ 3 * (p : ℝ)⁻¹ ^ (κ.factorization p + 2) *
          (((κ.factorization p + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
            ((κ.factorization p + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1))) *
        (((P.totient : ℝ) / (P : ℝ)) * Real.log 2) ^ 3
      = (Real.log 2) ^ 3 * ((((P.totient : ℝ) / (P : ℝ)) ^ 3) *
          ∏ p ∈ κ.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹ ^ 3 *
            (p : ℝ)⁻¹ ^ (κ.factorization p + 2) *
            (((κ.factorization p + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
              ((κ.factorization p + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1))) := by ring
    _ = (Real.log 2) ^ 3 * ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p := by
        rw [totient_prod_primeFactors_div_eq hS, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        have h1mp : 1 - (p : ℝ)⁻¹ ≠ 0 := by
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
          linarith
        rw [localFactorXi_def, show (p : ℝ)⁻¹ ^ (κ.factorization p + 2) =
          ((p : ℝ) ^ (κ.factorization p + 2))⁻¹ by rw [inv_pow]]
        have hpow_ne : (p : ℝ) ^ (κ.factorization p + 2) ≠ 0 := by positivity
        field_simp [h1mp, hpow_ne, hp1_ne]
    _ = gammaApprox κ := by
        rw [gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((by omega : κ ≠ 0) h))]

/-! ### Rankin's trick error estimate -/

private lemma rankin_pointwise_bound {P : ℕ} (hP : 1 ≤ P) (K : ℝ)
    (hPcard : (P.divisors.card : ℝ) = K) {T θ Q₁ Q₂ Q₃ : ℝ}
    (hT : 0 < T) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hQ₃ : 1 ≤ Q₃) :
    |(Q₁ * Q₂ * Q₃)⁻¹ *
        (coprimeHarmonicSum (T / Q₁) P * coprimeHarmonicSum (T / Q₂) P *
          coprimeHarmonicSum (T / Q₃) P) -
      (Q₁ * Q₂ * Q₃)⁻¹ * (((P.totient : ℝ) / (P : ℝ)) * Real.log 2) ^ 3| ≤
      24 * K ^ θ * T ^ (-θ) *
        (Q₁ ^ (θ - 1) * Q₂⁻¹ * Q₃⁻¹ + Q₁⁻¹ * Q₂ ^ (θ - 1) * Q₃⁻¹ +
          Q₁⁻¹ * Q₂⁻¹ * Q₃ ^ (θ - 1)) := by
  have hQ₁_pos : 0 < Q₁ := by linarith
  have hQ₂_pos : 0 < Q₂ := by linarith
  have hQ₃_pos : 0 < Q₃ := by linarith
  have hK_nn : 0 ≤ K := hPcard ▸ Nat.cast_nonneg _
  set L₁ := coprimeHarmonicSum (T / Q₁) P
  set L₂ := coprimeHarmonicSum (T / Q₂) P
  set L₃ := coprimeHarmonicSum (T / Q₃) P
  set M : ℝ := ((P.totient : ℝ) / (P : ℝ)) * Real.log 2
  have hL₂0 : 0 ≤ L₂ := coprimeHarmonicSum_nonneg _ _
  have hL₃0 : 0 ≤ L₃ := coprimeHarmonicSum_nonneg _ _
  have hL₂2 : L₂ ≤ 2 := coprimeHarmonicSum_le_two _ _
  have hL₃2 : L₃ ≤ 2 := coprimeHarmonicSum_le_two _ _
  have hM0 : 0 ≤ M := by positivity
  have hM2 : M ≤ 2 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have htot_le : (P.totient : ℝ) / (P : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hP)).mpr (by exact_mod_cast P.totient_le)
    have h1 : M ≤ 1 :=
      (mul_le_mul htot_le hlog2_le1 (Real.log_nonneg (by norm_num)) zero_le_one).trans_eq
        (one_mul 1)
    linarith
  have hdiff : ∀ Q : ℝ, 0 < Q →
      |coprimeHarmonicSum (T / Q) P - M| ≤ 6 * K ^ θ * T ^ (-θ) * Q ^ θ := by
    intro Q hQ
    have hbase := coprimeHarmonicSum_sub_abs_le hP (div_pos hT hQ)
    have hdiv_eq : (P.divisors.card : ℝ) / (T / Q) = K * Q / T := by
      rw [hPcard]; field_simp [hQ.ne', hT.ne']
    have hmin : min 1 ((P.divisors.card : ℝ) / (T / Q)) ≤ K ^ θ * T ^ (-θ) * Q ^ θ := by
      rw [hdiv_eq]
      refine (min_one_le_rpow (by positivity) hθ0 hθ1).trans_eq ?_
      rw [Real.div_rpow (by positivity) hT.le, Real.mul_rpow hK_nn hQ.le, Real.rpow_neg hT.le]
      ring
    calc |coprimeHarmonicSum (T / Q) P - M|
        ≤ 6 * min 1 ((P.divisors.card : ℝ) / (T / Q)) := hbase
      _ ≤ 6 * (K ^ θ * T ^ (-θ) * Q ^ θ) := mul_le_mul_of_nonneg_left hmin (by norm_num)
      _ = 6 * K ^ θ * T ^ (-θ) * Q ^ θ := by ring
  have htel : L₁ * L₂ * L₃ - M ^ 3 =
      (L₁ - M) * L₂ * L₃ + M * (L₂ - M) * L₃ + M * M * (L₃ - M) := by ring
  have hL₂L₃ : L₂ * L₃ ≤ 4 := by nlinarith
  have hML₃ : M * L₃ ≤ 4 := by nlinarith
  have hMM : M * M ≤ 4 := by nlinarith
  have h1 : |(L₁ - M) * L₂ * L₃| ≤ 4 * |L₁ - M| := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hL₂0 hL₃0), mul_comm]
    exact mul_le_mul_of_nonneg_right hL₂L₃ (abs_nonneg _)
  have h2 : |M * (L₂ - M) * L₃| ≤ 4 * |L₂ - M| := by
    rw [show M * (L₂ - M) * L₃ = (L₂ - M) * (M * L₃) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hM0 hL₃0), mul_comm]
    exact mul_le_mul_of_nonneg_right hML₃ (abs_nonneg _)
  have h3 : |M * M * (L₃ - M)| ≤ 4 * |L₃ - M| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hM0 hM0)]
    exact mul_le_mul_of_nonneg_right hMM (abs_nonneg _)
  have hprod_diff : |L₁ * L₂ * L₃ - M ^ 3| ≤ 4 * |L₁ - M| + 4 * |L₂ - M| + 4 * |L₃ - M| := by
    rw [htel]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hQ_rpow : ∀ Q : ℝ, 0 < Q → Q⁻¹ * Q ^ θ = Q ^ (θ - 1) := fun Q hQ ↦ by
    rw [← Real.rpow_neg_one Q, ← Real.rpow_add hQ]; ring_nf
  have hd1 := hdiff Q₁ hQ₁_pos
  have hd2 := hdiff Q₂ hQ₂_pos
  have hd3 := hdiff Q₃ hQ₃_pos
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Q₁ * Q₂ * Q₃)⁻¹)]
  calc (Q₁ * Q₂ * Q₃)⁻¹ * |L₁ * L₂ * L₃ - M ^ 3|
      ≤ (Q₁ * Q₂ * Q₃)⁻¹ * (4 * |L₁ - M| + 4 * |L₂ - M| + 4 * |L₃ - M|) :=
        mul_le_mul_of_nonneg_left hprod_diff (by positivity)
    _ ≤ (Q₁ * Q₂ * Q₃)⁻¹ * (4 * (6 * K ^ θ * T ^ (-θ) * Q₁ ^ θ) +
          4 * (6 * K ^ θ * T ^ (-θ) * Q₂ ^ θ) + 4 * (6 * K ^ θ * T ^ (-θ) * Q₃ ^ θ)) := by
        gcongr
    _ = 24 * K ^ θ * T ^ (-θ) * ((Q₁⁻¹ * Q₁ ^ θ * Q₂⁻¹ * Q₃⁻¹) +
          (Q₁⁻¹ * (Q₂⁻¹ * Q₂ ^ θ) * Q₃⁻¹) + (Q₁⁻¹ * Q₂⁻¹ * (Q₃⁻¹ * Q₃ ^ θ))) := by
        simp only [mul_inv]; ring
    _ = 24 * K ^ θ * T ^ (-θ) * (Q₁ ^ (θ - 1) * Q₂⁻¹ * Q₃⁻¹ +
          Q₁⁻¹ * Q₂ ^ (θ - 1) * Q₃⁻¹ + Q₁⁻¹ * Q₂⁻¹ * Q₃ ^ (θ - 1)) := by
        rw [hQ_rpow Q₁ hQ₁_pos, hQ_rpow Q₂ hQ₂_pos, hQ_rpow Q₃ hQ₃_pos]

private noncomputable def rankinTripleTerm (S : Finset ℕ) (θ : ℝ) (e : ExpTriple S) : ℝ :=
  (powProd S e.1 : ℝ) ^ (θ - 1) * (powProd S e.2.1 : ℝ)⁻¹ * (powProd S e.2.2 : ℝ)⁻¹ +
    (powProd S e.1 : ℝ)⁻¹ * (powProd S e.2.1 : ℝ) ^ (θ - 1) * (powProd S e.2.2 : ℝ)⁻¹ +
    (powProd S e.1 : ℝ)⁻¹ * (powProd S e.2.1 : ℝ)⁻¹ * (powProd S e.2.2 : ℝ) ^ (θ - 1)

private lemma rankin_triple_tsum_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Summable (rankinTripleTerm S θ) ∧
      (∑' e : ExpTriple S, rankinTripleTerm S θ e) ≤
        3 * ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * S.card) := by
  let fPow : (↥S → ℕ) → ℝ := fun e ↦ (powProd S e : ℝ) ^ (θ - 1)
  let fInv : (↥S → ℕ) → ℝ := fun e ↦ (powProd S e : ℝ)⁻¹
  have hfPow_eq : ∀ e, fPow e = ∏ p : ↥S, ((p.1 : ℝ) ^ (θ - 1)) ^ (e p) := fun e ↦ by
    dsimp [fPow, powProd]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _) (θ - 1) (e p)]
  have hfInv_eq : ∀ e, fInv e = ∏ p : ↥S, ((p.1 : ℝ)⁻¹) ^ (e p) := fun e ↦ by
    dsimp [fInv, powProd]
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.cast_pow, inv_pow]
  have h2_lt1 : (2 : ℝ) ^ (θ - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : θ - 1 < 0)
  have hc_nn : 0 ≤ (1 - (2 : ℝ) ^ (θ - 1))⁻¹ := inv_nonneg.mpr (by linarith)
  have hp_rpow_le : ∀ p ∈ S, (p : ℝ) ^ (θ - 1) ≤ (2 : ℝ) ^ (θ - 1) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hexp : θ - 1 = -(1 - θ) := by ring
    rw [hexp, Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by linarith))
  have hp_inv_le : ∀ p ∈ S, (p : ℝ)⁻¹ ≤ (2 : ℝ) ^ (θ - 1) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hinv_le : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (θ - 1) := by
      rw [← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact hinv_le.trans (hp_rpow_le p hp)
  have hfPow_geom : ∀ p ∈ S, Summable (fun k : ℕ ↦ ((p : ℝ) ^ (θ - 1)) ^ k) ∧
      (∑' k : ℕ, ((p : ℝ) ^ (θ - 1)) ^ k) ≤ (1 - (2 : ℝ) ^ (θ - 1))⁻¹ := fun p hp ↦ by
    have hr1 : (p : ℝ) ^ (θ - 1) < 1 := (hp_rpow_le p hp).trans_lt h2_lt1
    refine ⟨summable_geometric_of_lt_one (by positivity) hr1, ?_⟩
    rw [tsum_geometric_of_lt_one (by positivity) hr1]
    exact inv_anti₀ (by linarith) (by linarith [hp_rpow_le p hp])
  have hfInv_geom : ∀ p ∈ S, Summable (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) ∧
      (∑' k : ℕ, ((p : ℝ)⁻¹) ^ k) ≤ (1 - (2 : ℝ) ^ (θ - 1))⁻¹ := fun p hp ↦ by
    have hr1 : (p : ℝ)⁻¹ < 1 := (hp_inv_le p hp).trans_lt h2_lt1
    refine ⟨summable_geometric_of_lt_one (by positivity) hr1, ?_⟩
    rw [tsum_geometric_of_lt_one (by positivity) hr1]
    exact inv_anti₀ (by linarith) (by linarith [hp_inv_le p hp])
  obtain ⟨hPs, hPt⟩ := tsum_prod_pi_eq_prod_tsum S (fun p k ↦ ((p : ℝ) ^ (θ - 1)) ^ k)
    (fun _ _ _ ↦ by positivity) (fun p hp ↦ (hfPow_geom p hp).1)
  obtain ⟨hIs, hIt⟩ := tsum_prod_pi_eq_prod_tsum S (fun p k ↦ ((p : ℝ)⁻¹) ^ k)
    (fun _ _ _ ↦ by positivity) (fun p hp ↦ (hfInv_geom p hp).1)
  have hPow_sum : Summable fPow := hPs.congr fun e ↦ (hfPow_eq e).symm
  have hInv_sum : Summable fInv := hIs.congr fun e ↦ (hfInv_eq e).symm
  have hPow_le : (∑' e, fPow e) ≤ ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ S.card := by
    rw [tsum_congr hfPow_eq, hPt]
    exact prod_le_pow_card S _ _ hc_nn (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity)
      (fun p hp ↦ (hfPow_geom p hp).2)
  have hInv_le : (∑' e, fInv e) ≤ ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ S.card := by
    rw [tsum_congr hfInv_eq, hIt]
    exact prod_le_pow_card S _ _ hc_nn (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity)
      (fun p hp ↦ (hfInv_geom p hp).2)
  have htriple : ∀ (A B C : (↥S → ℕ) → ℝ), (∀ e, 0 ≤ A e) → (∀ e, 0 ≤ B e) →
      (∀ e, 0 ≤ C e) → Summable A → Summable B → Summable C →
      Summable (fun e : ExpTriple S ↦ A e.1 * B e.2.1 * C e.2.2) ∧
        (∑' e : ExpTriple S, A e.1 * B e.2.1 * C e.2.2) =
          (∑' e₁, A e₁) * (∑' e₂, B e₂) * (∑' e₃, C e₃) := by
    intro A B C hA0 hB0 hC0 hAs hBs hCs
    have hBCs : Summable (fun p : (↥S → ℕ) × (↥S → ℕ) ↦ B p.1 * C p.2) :=
      hBs.mul_of_nonneg hCs hB0 hC0
    have hABCs : Summable (fun e : ExpTriple S ↦ A e.1 * (B e.2.1 * C e.2.2)) :=
      hAs.mul_of_nonneg hBCs hA0 (fun p ↦ mul_nonneg (hB0 p.1) (hC0 p.2))
    refine ⟨hABCs.congr (fun _ ↦ by ring), ?_⟩
    calc ∑' e : ExpTriple S, A e.1 * B e.2.1 * C e.2.2
        = ∑' e : ExpTriple S, A e.1 * (B e.2.1 * C e.2.2) :=
          tsum_congr (fun _ ↦ mul_assoc _ _ _)
      _ = (∑' e₁, A e₁) * ∑' p : (↥S → ℕ) × (↥S → ℕ), B p.1 * C p.2 :=
          (hAs.tsum_mul_tsum hBCs hABCs).symm
      _ = (∑' e₁, A e₁) * ((∑' e₂, B e₂) * ∑' e₃, C e₃) := by
          rw [(hBs.tsum_mul_tsum hCs hBCs).symm]
      _ = (∑' e₁, A e₁) * (∑' e₂, B e₂) * (∑' e₃, C e₃) := by ring
  have hfP0 : ∀ e, 0 ≤ fPow e := fun _ ↦ by dsimp [fPow]; positivity
  have hfI0 : ∀ e, 0 ≤ fInv e := fun _ ↦ by dsimp [fInv]; positivity
  obtain ⟨hs1, ht1⟩ := htriple fPow fInv fInv hfP0 hfI0 hfI0 hPow_sum hInv_sum hInv_sum
  obtain ⟨hs2, ht2⟩ := htriple fInv fPow fInv hfI0 hfP0 hfI0 hInv_sum hPow_sum hInv_sum
  obtain ⟨hs3, ht3⟩ := htriple fInv fInv fPow hfI0 hfI0 hfP0 hInv_sum hInv_sum hPow_sum
  have hsum_all : Summable (rankinTripleTerm S θ) := (hs1.add hs2).add hs3
  refine ⟨hsum_all, ?_⟩
  have htsum_eq : (∑' e : ExpTriple S, rankinTripleTerm S θ e) =
      (∑' e, fPow e) * (∑' e, fInv e) * (∑' e, fInv e) +
      (∑' e, fInv e) * (∑' e, fPow e) * (∑' e, fInv e) +
      (∑' e, fInv e) * (∑' e, fInv e) * (∑' e, fPow e) := by
    change (∑' e : ExpTriple S,
      ((fPow e.1 * fInv e.2.1 * fInv e.2.2 + fInv e.1 * fPow e.2.1 * fInv e.2.2) +
        fInv e.1 * fInv e.2.1 * fPow e.2.2)) = _
    rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, ht1, ht2, ht3]
  rw [htsum_eq]
  have hnnP : 0 ≤ ∑' e, fPow e := tsum_nonneg hfP0
  have hnnI : 0 ≤ ∑' e, fInv e := tsum_nonneg hfI0
  have hprod1 : (∑' e, fPow e) * (∑' e, fInv e) * (∑' e, fInv e) ≤
      ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * S.card) := by
    calc (∑' e, fPow e) * (∑' e, fInv e) * (∑' e, fInv e)
        ≤ ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ S.card * ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ S.card *
            ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ S.card := by gcongr
      _ = ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * S.card) := by
          rw [← pow_add, ← pow_add, show S.card + S.card + S.card = 3 * S.card by ring]
  linarith [show (∑' e, fInv e) * (∑' e, fPow e) * (∑' e, fInv e) =
      (∑' e, fPow e) * (∑' e, fInv e) * (∑' e, fInv e) by ring,
    show (∑' e, fInv e) * (∑' e, fInv e) * (∑' e, fPow e) =
      (∑' e, fPow e) * (∑' e, fInv e) * (∑' e, fInv e) by ring]

/-! ### Main theorems for the product approximation of $\gamma(\kappa)$ -/

/-- Explicit-constant Euler-product approximation for $\gamma(\kappa)$:
for $0 < \theta < 1$, $\kappa \ge 1$, and $T \ge 1$,
$\left|\gamma(\kappa) - \widetilde{\gamma}(\kappa)\right|
  \le 72\, T^{-\theta} \left(\frac{2^\theta}{1 - 2^{\theta - 1}}\right)^{3\omega(\kappa)}$. -/
theorem gammaSum_sub_gammaApprox_abs_le_explicit {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {κ : ℕ} (hκ : 1 ≤ κ) {T : ℝ} (hT : 1 ≤ T) :
    |gammaSum T κ - gammaApprox κ| ≤
      72 * T ^ (-θ) * ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^ (3 * κ.primeFactors.card) := by
  classical
  have hT_pos : 0 < T := by linarith
  have hS : ∀ p ∈ κ.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  set piBox := Fintype.piFinset (fun _ : ↥κ.primeFactors ↦ Finset.range (⌊2 * T⌋₊ + 1))
  have hterm_zero_out : ∀ e : ExpTriple κ.primeFactors,
      e ∉ piBox ×ˢ (piBox ×ˢ piBox) → gammaPiTerm T κ e = 0 := by
    intro ⟨e₁, e₂, e₃⟩ he
    simp only [Finset.mem_product, not_and] at he
    dsimp only [gammaPiTerm]
    by_cases h1 : e₁ ∈ piBox
    · by_cases h2 : e₂ ∈ piBox
      · rw [coprimeHarmonicSum_powProd_eq_zero_of_notMem hS hT (he h1 h2), mul_zero, mul_zero]
      · rw [coprimeHarmonicSum_powProd_eq_zero_of_notMem hS hT h2, mul_zero, zero_mul, mul_zero]
    · rw [coprimeHarmonicSum_powProd_eq_zero_of_notMem hS hT h1, zero_mul, zero_mul, mul_zero]
  have hterm_sum : Summable (gammaPiTerm T κ) := summable_of_ne_finset_zero hterm_zero_out
  have hgamma_tsum : gammaSum T κ = ∑' e : ExpTriple κ.primeFactors, gammaPiTerm T κ e := by
    rw [tsum_eq_sum hterm_zero_out, gammaSum_eq_sum_piBox hκ hT,
      Finset.sum_product' (s := piBox) (t := piBox ×ˢ piBox)
        (f := fun e₁ q ↦ gammaPiTerm T κ (e₁, q.1, q.2))]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    exact (Finset.sum_product' (s := piBox) (t := piBox)
      (f := fun e₂ e₃ ↦ gammaPiTerm T κ (e₁, e₂, e₃))).symm
  obtain ⟨hmain_sum, hmain_tsum⟩ := gammaMainTerm_tsum_eq_gammaApprox hκ
  have hnorm_sum : Summable (fun e : ExpTriple κ.primeFactors ↦
      ‖gammaPiTerm T κ e - gammaMainTerm κ e‖) :=
    (hterm_sum.sub hmain_sum).norm
  have hP1 : 1 ≤ ∏ p ∈ κ.primeFactors, p := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hPcard : ((∏ p ∈ κ.primeFactors, p).divisors.card : ℝ) = (2 : ℝ) ^ κ.primeFactors.card :=
    prod_primeFactors_card_divisors_eq hS
  obtain ⟨hrank_sum, hrank_tsum⟩ := rankin_triple_tsum_le hS hθ0 hθ1
  set coeff : ℝ := 24 * ((2 : ℝ) ^ κ.primeFactors.card) ^ θ * T ^ (-θ)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  have herr_pt : ∀ e : ExpTriple κ.primeFactors,
      ‖gammaPiTerm T κ e - gammaMainTerm κ e‖ ≤
        coeff * rankinTripleTerm κ.primeFactors θ e := by
    intro ⟨e₁, e₂, e₃⟩
    rw [Real.norm_eq_abs]
    by_cases hc : tripleExpCond κ.primeFactors κ.factorization (e₁, e₂, e₃)
    · rw [gammaPiTerm, gammaMainTerm, condPowProdInv_of_pos hc, powProdTripleInv, rankinTripleTerm]
      exact rankin_pointwise_bound hP1 ((2 : ℝ) ^ κ.primeFactors.card) hPcard
        hT_pos hθ0 hθ1 (Nat.one_le_cast.mpr (powProd_pos hS e₁))
        (Nat.one_le_cast.mpr (powProd_pos hS e₂)) (Nat.one_le_cast.mpr (powProd_pos hS e₃))
    · rw [gammaPiTerm, gammaMainTerm, condPowProdInv_of_neg hc, rankinTripleTerm,
        zero_mul, zero_mul, sub_zero, abs_zero]
      exact mul_nonneg hcoeff_nn (by positivity)
  have h2th : ((2 : ℝ) ^ κ.primeFactors.card) ^ θ ≤
      ((2 : ℝ) ^ θ) ^ (3 * κ.primeFactors.card) := by
    have h1 : ((2 : ℝ) ^ κ.primeFactors.card) ^ θ = ((2 : ℝ) ^ θ) ^ κ.primeFactors.card := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ θ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [h1]
    exact pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hθ0.le) (by omega)
  have h2_lt1 : (2 : ℝ) ^ (θ - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : θ - 1 < 0)
  have h1m2_nn : 0 ≤ (1 - (2 : ℝ) ^ (θ - 1))⁻¹ := inv_nonneg.mpr (by linarith)
  calc |gammaSum T κ - gammaApprox κ|
      = ‖∑' e : ExpTriple κ.primeFactors, (gammaPiTerm T κ e - gammaMainTerm κ e)‖ := by
        rw [hgamma_tsum, ← hmain_tsum, ← hterm_sum.tsum_sub hmain_sum, Real.norm_eq_abs]
    _ ≤ ∑' e : ExpTriple κ.primeFactors, ‖gammaPiTerm T κ e - gammaMainTerm κ e‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' e : ExpTriple κ.primeFactors, coeff * rankinTripleTerm κ.primeFactors θ e :=
        hnorm_sum.tsum_le_tsum herr_pt (hrank_sum.mul_left coeff)
    _ = coeff * ∑' e : ExpTriple κ.primeFactors, rankinTripleTerm κ.primeFactors θ e :=
        tsum_mul_left
    _ ≤ coeff * (3 * ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * κ.primeFactors.card)) :=
        mul_le_mul_of_nonneg_left hrank_tsum hcoeff_nn
    _ = 72 * ((2 : ℝ) ^ κ.primeFactors.card) ^ θ * T ^ (-θ) *
          ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * κ.primeFactors.card) := by dsimp [coeff]; ring
    _ ≤ 72 * ((2 : ℝ) ^ θ) ^ (3 * κ.primeFactors.card) * T ^ (-θ) *
          ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * κ.primeFactors.card) := by gcongr
    _ = 72 * T ^ (-θ) * (((2 : ℝ) ^ θ) ^ (3 * κ.primeFactors.card) *
          ((1 - (2 : ℝ) ^ (θ - 1))⁻¹) ^ (3 * κ.primeFactors.card)) := by ring
    _ = 72 * T ^ (-θ) *
          ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^ (3 * κ.primeFactors.card) := by
        rw [← mul_pow, ← div_eq_mul_inv]

/-- Product approximation for $\gamma(\kappa)$:
for any $\theta \in (0, 1)$, there exists a constant $C_\theta > 0$ such that for all
$\kappa \ge 1$ and $T \ge 1$,
$\left|\gamma(\kappa) - \widetilde{\gamma}(\kappa)\right|
  \le C_\theta\, T^{-\theta} \left(\frac{2^\theta}{1 - 2^{\theta - 1}}\right)^{3\omega(\kappa)}$.
-/
theorem gammaSum_sub_gammaApprox_abs_le (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℕ), 1 ≤ κ → ∀ (T : ℝ), 1 ≤ T →
      |gammaSum T κ - gammaApprox κ| ≤
        C * T ^ (-θ) * ((2 : ℝ) ^ θ / (1 - (2 : ℝ) ^ (θ - 1))) ^ (3 * κ.primeFactors.card) :=
  ⟨72, by norm_num, fun _ hκ _ hT ↦ gammaSum_sub_gammaApprox_abs_le_explicit hθ0 hθ1 hκ hT⟩

end Papers.arxiv_2609_14471

end

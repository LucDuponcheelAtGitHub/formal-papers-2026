module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2610_39637.ThresholdLiteralRot

/-!
# Twisted Discrepancy Estimates for Dyadic-Three Rationals (`arXiv:2610.39637v1`, Subsection 6.3)

This module formalizes Subsection 6.3 (`sections/integers_A.tex`) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), developing
the rational perturbation machinery for the twisted discrepancy `S_{θ, 1/6}(M)`:

* The shifted sawtooth sequence `twistedTerm θ n = ρ(nθ - 1 / 6)` for `n : ℤ`, the twisted partial
  sum `twistedSumSix θ M = S_{θ, 1/6}(M)`, and the lowest-terms rational family
  `dyadicThreeRatSet` (`𝒬 = {a / q : q = 3 · 2^p, p ≥ 1, 0 < a < q, gcd(a, q) = 1}`).
* The dyadic block sum `dyadicDelta θ` (`Δ(θ)`), signed dyadic gain `dyadicGain θ` (`G(θ)`), and
  supremum interval discrepancy `intervalDiscrepancy θ` (`𝒟(θ)`).
* Periodicity, dyadic block invariance, and discrepancy bounds (`lem_TD0`), perturbed interval
  discrepancy bounds (`lem_TD1`), initial-segment stability (`lem_TD2`), dyadic-gain amplification
  (`lem_TD3`), and uniform logarithmic lower-bound transfer (`lem_TD4`) under standard Lean axioms.

## Source correspondence
* `sections/integers_A.tex` (`\label{IA:ssec:TD}`, lines 231–404):
  `\label{IA:lem:TD0}` (`lem_TD0`), `\label{IA:lem:TD1}` (`lem_TD1`), `\label{IA:lem:TD2}`
  (`lem_TD2`), `\label{IA:lem:TD3}` (`lem_TD3`), `\label{IA:lem:TD4}` (`lem_TD4`).

## Formalization Notes
None.
-/

public section

open Filter

namespace Papers.arxiv_2610_39637

/-! ### Shifted sawtooth terms and the rational family `𝒬` -/

/-- Shifted sawtooth sequence `r_θ(n) = ρ(nθ - 1 / 6)` for `θ : ℝ` and `n : ℤ`. -/
noncomputable def twistedTerm (θ : ℝ) (n : ℤ) : ℝ :=
  sawtoothHalf ((n : ℝ) * θ - 1 / 6)

lemma twistedTerm_def (θ : ℝ) (n : ℤ) :
    twistedTerm θ n = sawtoothHalf ((n : ℝ) * θ - 1 / 6) := by
  rfl

@[simp]
lemma twistedTerm_natCast (θ : ℝ) (n : ℕ) :
    twistedTerm θ (n : ℤ) = sawtoothHalf ((n : ℝ) * θ - 1 / 6) := by
  simp [twistedTerm_def]

/-- Pointwise bound `|r_θ(n)| ≤ 1 / 2`. -/
theorem abs_twistedTerm_le (θ : ℝ) (n : ℤ) : |twistedTerm θ n| ≤ 1 / 2 :=
  abs_sawtoothHalf_le _

/-- Specialised twisted discrepancy `S_θ(M) = S_{θ, 1/6}(M) = ∑_{1 ≤ n < M} ε(n) r_θ(n)`. -/
noncomputable def twistedSumSix (θ : ℝ) (M : ℕ) : ℝ :=
  twistedDiscrepancy θ (1 / 6) M

lemma twistedSumSix_def (θ : ℝ) (M : ℕ) :
    twistedSumSix θ M = twistedDiscrepancy θ (1 / 6) M := by
  rfl

/-- Representation of `twistedSumSix θ M` via `twistedSum` and `twistedTerm`. -/
theorem twistedSumSix_eq_twistedSum (θ : ℝ) (M : ℕ) :
    twistedSumSix θ M = twistedSum (fun n : ℕ ↦ twistedTerm θ (n : ℤ)) M := by
  rw [twistedSumSix_def, twistedDiscrepancy_def, twistedSum_def]
  simp_rw [twistedTerm_natCast]

/-- Rational `a / (3 · 2^p)` parametrized by dyadic exponent `p` and numerator `a`. -/
noncomputable def dyadicThreeRat (p a : ℕ) : ℝ :=
  (a : ℝ) / (3 * 2 ^ p : ℕ)

lemma dyadicThreeRat_def (p a : ℕ) :
    dyadicThreeRat p a = (a : ℝ) / (3 * 2 ^ p : ℕ) := by
  rfl

/-- Lowest-terms rational family `𝒬 = {a / q : q = 3 · 2^p, p ≥ 1, 0 < a < q, gcd(a, q) = 1}`. -/
def dyadicThreeRatSet : Set ℝ :=
  {θ : ℝ | ∃ p a : ℕ, 1 ≤ p ∧ 0 < a ∧ a < 3 * 2 ^ p ∧ Nat.Coprime a (3 * 2 ^ p) ∧
    θ = dyadicThreeRat p a}

lemma dyadicThreeRatSet_def :
    dyadicThreeRatSet =
      {θ : ℝ | ∃ p a : ℕ, 1 ≤ p ∧ 0 < a ∧ a < 3 * 2 ^ p ∧ Nat.Coprime a (3 * 2 ^ p) ∧
        θ = dyadicThreeRat p a} := by
  rfl

private lemma odd_of_coprime_three_mul_two_pow {p a : ℕ} (hp : 1 ≤ p)
    (hcop : Nat.Coprime a (3 * 2 ^ p)) : Odd a := by
  have hdvd : 2 ∣ 3 * 2 ^ p := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    refine ⟨3 * 2 ^ p', ?_⟩
    ring
  exact Nat.odd_iff.mpr (by
    have hc2 : Nat.Coprime a 2 := hcop.coprime_dvd_right hdvd
    by_contra h0
    have hev : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 : 2 ∣ 1 := by
      rw [← hc2.gcd_eq_one]
      exact Nat.dvd_gcd hev dvd_rfl
    omega)

private lemma eq_of_mul_two_pow_eq_of_odd {p a p' a' : ℕ} (ha : Odd a) (ha' : Odd a')
    (heq : a * 2 ^ p' = a' * 2 ^ p) : p = p' ∧ a = a' := by
  have hp_eq : p = p' := by
    rcases lt_trichotomy p p' with hlt | rfl | hgt
    · exfalso
      have hpow : 2 ^ p' = 2 ^ p * 2 ^ (p' - p) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← mul_assoc, mul_right_comm a (2 ^ p)] at heq
      have hmul : a * 2 ^ (p' - p) = a' :=
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ p) heq
      have hev : Even a' := by
        rw [← hmul]
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left a
      exact (Nat.not_even_iff_odd.mpr ha') hev
    · rfl
    · exfalso
      have hpow : 2 ^ p = 2 ^ p' * 2 ^ (p - p') := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← mul_assoc, mul_right_comm a' (2 ^ p')] at heq
      have hmul : a = a' * 2 ^ (p - p') :=
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ p') heq
      have hev : Even a := by
        rw [hmul]
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left a'
      exact (Nat.not_even_iff_odd.mpr ha) hev
  subst hp_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ p) heq⟩

/-- Uniqueness of `(p, a)` whenever `a` and `a'` are odd and `a / (3 · 2^p) = a' / (3 · 2^{p'})`. -/
theorem dyadicThreeRat_inj_of_odd {p a p' a' : ℕ} (ha : Odd a) (ha' : Odd a')
    (heq : dyadicThreeRat p a = dyadicThreeRat p' a') : p = p' ∧ a = a' := by
  rw [dyadicThreeRat_def, dyadicThreeRat_def,
    div_eq_div_iff (by positivity) (by positivity)] at heq
  have hnat : a * (3 * 2 ^ p') = a' * (3 * 2 ^ p) := by exact_mod_cast heq
  have hmul : a * 2 ^ p' = a' * 2 ^ p :=
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
      (by calc 3 * (a * 2 ^ p') = a * (3 * 2 ^ p') := by ring
            _ = a' * (3 * 2 ^ p) := hnat
            _ = 3 * (a' * 2 ^ p) := by ring)
  exact eq_of_mul_two_pow_eq_of_odd ha ha' hmul

/-- Dyadic exponent `p ≥ 1` of a rational `θ = a / (3 · 2^p) ∈ 𝒬` in lowest terms. -/
noncomputable def dyadicThreeExp (θ : ℝ) : ℕ := by
  classical exact if h : θ ∈ dyadicThreeRatSet then h.choose else 0

/-- Lowest-terms numerator `a` of a rational `θ = a / (3 · 2^p) ∈ 𝒬`. -/
noncomputable def dyadicThreeNum (θ : ℝ) : ℕ := by
  classical exact if h : θ ∈ dyadicThreeRatSet then h.choose_spec.choose else 0

/-- Lowest-terms denominator `q = 3 · 2^p` of a rational `θ = a / q ∈ 𝒬`. -/
noncomputable def dyadicThreeDen (θ : ℝ) : ℕ :=
  3 * 2 ^ dyadicThreeExp θ

lemma dyadicThreeDen_def (θ : ℝ) : dyadicThreeDen θ = 3 * 2 ^ dyadicThreeExp θ := by
  rfl

/-- Canonical lowest-terms properties of `(dyadicThreeExp θ, dyadicThreeNum θ)` for `θ ∈ 𝒬`. -/
theorem dyadicThreeRatSet_spec {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) :
    1 ≤ dyadicThreeExp θ ∧ 0 < dyadicThreeNum θ ∧ dyadicThreeNum θ < dyadicThreeDen θ ∧
      Nat.Coprime (dyadicThreeNum θ) (dyadicThreeDen θ) ∧ Odd (dyadicThreeNum θ) ∧
      θ = dyadicThreeRat (dyadicThreeExp θ) (dyadicThreeNum θ) := by
  classical
  have hex : ∃ p a : ℕ, 1 ≤ p ∧ 0 < a ∧ a < 3 * 2 ^ p ∧ Nat.Coprime a (3 * 2 ^ p) ∧
      θ = dyadicThreeRat p a := hθ
  have hexp : dyadicThreeExp θ = hex.choose := dite_eq_left hθ
  have hnum : dyadicThreeNum θ = hex.choose_spec.choose := dite_eq_left hθ
  obtain ⟨hp, ha0, haq, hcop, hθ_eq⟩ := hex.choose_spec.choose_spec
  rw [dyadicThreeDen_def, hexp, hnum]
  exact ⟨hp, ha0, haq, hcop, odd_of_coprime_three_mul_two_pow hp hcop, hθ_eq⟩

/-- Membership criterion for `dyadicThreeRat p a ∈ dyadicThreeRatSet`. -/
theorem dyadicThreeRat_mem_dyadicThreeRatSet {p a : ℕ} (hp : 1 ≤ p) (ha0 : 0 < a)
    (haq : a < 3 * 2 ^ p) (hcop : Nat.Coprime a (3 * 2 ^ p)) :
    dyadicThreeRat p a ∈ dyadicThreeRatSet :=
  ⟨p, a, hp, ha0, haq, hcop, rfl⟩

/-- Extraction of `(p, a, 3 · 2^p)` from `dyadicThreeRat p a` when `a` is coprime to `3 · 2^p`. -/
theorem dyadicThreeExp_num_den_eq {p a : ℕ} (hp : 1 ≤ p) (ha0 : 0 < a) (haq : a < 3 * 2 ^ p)
    (hcop : Nat.Coprime a (3 * 2 ^ p)) :
    dyadicThreeExp (dyadicThreeRat p a) = p ∧
      dyadicThreeNum (dyadicThreeRat p a) = a ∧
      dyadicThreeDen (dyadicThreeRat p a) = 3 * 2 ^ p := by
  have hmem := dyadicThreeRat_mem_dyadicThreeRatSet hp ha0 haq hcop
  obtain ⟨_, _, _, _, hodd', heq⟩ := dyadicThreeRatSet_spec hmem
  have hodd := odd_of_coprime_three_mul_two_pow hp hcop
  obtain ⟨hp_eq, ha_eq⟩ := dyadicThreeRat_inj_of_odd hodd hodd' heq
  exact ⟨hp_eq.symm, ha_eq.symm, by rw [dyadicThreeDen_def, hp_eq.symm]⟩

/-- Dyadic block sum `Δ(θ) = ∑_{2^p ≤ n < 2^{p+1}} r_θ(n)` for `θ ∈ 𝒬` with `q = 3 · 2^p`. -/
noncomputable def dyadicDelta (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico ((2 : ℕ) ^ dyadicThreeExp θ) (2 ^ (dyadicThreeExp θ + 1)),
    twistedTerm θ (n : ℤ)

lemma dyadicDelta_def (θ : ℝ) :
    dyadicDelta θ =
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ dyadicThreeExp θ) (2 ^ (dyadicThreeExp θ + 1)),
        twistedTerm θ (n : ℤ) := by
  rfl

/-- Signed dyadic block gain `G(θ) = (-1)^p Δ(θ)` for `θ ∈ 𝒬` with `q = 3 · 2^p`. -/
noncomputable def dyadicGain (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ dyadicThreeExp θ * dyadicDelta θ

lemma dyadicGain_def (θ : ℝ) :
    dyadicGain θ = (-1 : ℝ) ^ dyadicThreeExp θ * dyadicDelta θ := by
  rfl

/-- Supremum interval discrepancy `𝒟(θ) = sup_{u ≤ v} |∑_{u ≤ n < v} r_θ(n)|` over `u, v : ℤ`. -/
noncomputable def intervalDiscrepancy (θ : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ u v : ℤ, u ≤ v ∧ x = |∑ n ∈ Finset.Ico u v, twistedTerm θ n|}

lemma intervalDiscrepancy_def (θ : ℝ) :
    intervalDiscrepancy θ =
      sSup {x : ℝ | ∃ u v : ℤ, u ≤ v ∧ x = |∑ n ∈ Finset.Ico u v, twistedTerm θ n|} := by
  rfl

/-- Nonnegativity `0 ≤ 𝒟(θ)`. -/
theorem intervalDiscrepancy_nonneg (θ : ℝ) : 0 ≤ intervalDiscrepancy θ := by
  rw [intervalDiscrepancy_def]
  by_cases hbdd : BddAbove {x : ℝ | ∃ u v : ℤ, u ≤ v ∧ x = |∑ n ∈ Finset.Ico u v, twistedTerm θ n|}
  · exact le_csSup hbdd ⟨0, 0, le_rfl, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-! ### Integer interval-sum reduction and periodicity helpers -/

private lemma sum_Ico_int_eq_sum_range (f : ℤ → ℝ) (u : ℤ) (len : ℕ) :
    ∑ n ∈ Finset.Ico u (u + (len : ℤ)), f n = ∑ i ∈ Finset.range len, f (u + (i : ℤ)) := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hsplit : Finset.Ico u (u + ((len + 1 : ℕ) : ℤ)) =
        insert (u + (len : ℤ)) (Finset.Ico u (u + (len : ℤ))) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_Ico_nat_eq_int (f : ℤ → ℝ) (u v : ℕ) :
    ∑ n ∈ Finset.Ico u v, f (n : ℤ) = ∑ n ∈ Finset.Ico (u : ℤ) (v : ℤ), f n := by
  rcases le_or_gt u v with huv | hgt
  · obtain ⟨len, rfl⟩ : ∃ len : ℕ, v = u + len := ⟨v - u, by omega⟩
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    push_cast
    rw [sum_Ico_int_eq_sum_range]
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]

private lemma abs_sum_range_le_half (g : ℕ → ℝ) (hg : ∀ i : ℕ, |g i| ≤ 1 / 2) (len : ℕ) :
    |∑ i ∈ Finset.range len, g i| ≤ (len : ℝ) / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ hg i).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

private lemma sum_range_anti (g : ℕ → ℝ) (H : ℕ) (hg : ∀ i : ℕ, g (i + H) = -g i) :
    ∑ i ∈ Finset.range (2 * H), g i = 0 := by
  rw [two_mul, Finset.sum_range_add]
  have hneg : ∑ i ∈ Finset.range H, g (H + i) = -∑ i ∈ Finset.range H, g i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, hg]
  rw [hneg, add_neg_cancel]

private lemma sum_Ico_int_period_mul (f : ℤ → ℝ) (P : ℕ)
    (h0 : ∀ u : ℤ, ∑ n ∈ Finset.Ico u (u + (P : ℤ)), f n = 0) (u : ℤ) (k : ℕ) :
    ∑ n ∈ Finset.Ico u (u + (P : ℤ) * (k : ℤ)), f n = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcon : Finset.Ico u (u + (P : ℤ) * ((k + 1 : ℕ) : ℤ)) =
        Finset.Ico u (u + (P : ℤ) * (k : ℤ)) ∪
          Finset.Ico (u + (P : ℤ) * (k : ℤ)) (u + (P : ℤ) * (k : ℤ) + (P : ℤ)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_union]
      have hPk : (0 : ℤ) ≤ (P : ℤ) * (k : ℤ) := by positivity
      have heq : u + (P : ℤ) * ((k + 1 : ℕ) : ℤ) = u + (P : ℤ) * (k : ℤ) + (P : ℤ) := by
        push_cast
        ring
      rw [heq]
      omega
    have hdisj : Disjoint (Finset.Ico u (u + (P : ℤ) * (k : ℤ)))
        (Finset.Ico (u + (P : ℤ) * (k : ℤ)) (u + (P : ℤ) * (k : ℤ) + (P : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_Ico] at hz1 hz2
      omega
    rw [hcon, Finset.sum_union hdisj, ih, zero_add, h0]

private lemma interval_bound_of_period_int (f : ℤ → ℝ) (P : ℕ) (hP : 0 < P)
    (h0 : ∀ u : ℤ, ∑ n ∈ Finset.Ico u (u + (P : ℤ)), f n = 0) {β γ : ℝ} (hβ : 0 ≤ β)
    (hloc : ∀ (u : ℤ) (len : ℕ), len < P →
      |∑ n ∈ Finset.Ico u (u + (len : ℤ)), f n| ≤ (len : ℝ) * β + γ) :
    ∀ u v : ℤ, |∑ n ∈ Finset.Ico u v, f n| ≤ (P : ℝ) * β + γ := by
  intro u v
  have hγ : 0 ≤ γ := by simpa using hloc u 0 hP
  rcases le_or_gt u v with huv | hgt
  · set L : ℕ := (v - u).toNat
    have hv : v = u + (L : ℤ) := by omega
    set k : ℕ := L / P
    set rem : ℕ := L % P
    have hL_eq : L = P * k + rem := (Nat.div_add_mod L P).symm
    have hrem_lt : rem < P := Nat.mod_lt L hP
    set u' : ℤ := u + (P : ℤ) * (k : ℤ)
    have hsplit : Finset.Ico u v =
        Finset.Ico u u' ∪ Finset.Ico u' (u' + (rem : ℤ)) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_union, u']
      have hv' : v = u + (P : ℤ) * (k : ℤ) + (rem : ℤ) := by
        rw [hv, hL_eq]
        push_cast
        ring
      have hPk : (0 : ℤ) ≤ (P : ℤ) * (k : ℤ) := by positivity
      rw [hv']
      omega
    have hdisj : Disjoint (Finset.Ico u u') (Finset.Ico u' (u' + (rem : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_Ico] at hz1 hz2
      omega
    rw [hsplit, Finset.sum_union hdisj, sum_Ico_int_period_mul f P h0 u k, zero_add]
    refine (hloc u' rem hrem_lt).trans ?_
    have hrem_le : (rem : ℝ) ≤ (P : ℝ) := by exact_mod_cast hrem_lt.le
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
    positivity

/-! ### Lemma `lem_TD0`: periodicity, dyadic gain, and discrepancy of `θ ∈ 𝒬` -/

/-- Half-period antiperiodicity `r_θ(n + 3 · 2^{p-1}) = -r_θ(n)` for `θ = a / (3 · 2^p)` with `a`
odd and `p ≥ 1`. -/
theorem twistedTerm_antiperiodic {p a : ℕ} (hp : 1 ≤ p) (ha : Odd a) (n : ℤ) :
    twistedTerm (dyadicThreeRat p a) (n + (3 * 2 ^ (p - 1) : ℕ)) =
      -twistedTerm (dyadicThreeRat p a) n := by
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [twistedTerm_def, twistedTerm_def, dyadicThreeRat_def]
  have hshift :
      ((n + (3 * 2 ^ (p' + 1 - 1) : ℕ) : ℤ) : ℝ) *
          ((2 * j + 1 : ℕ) / (3 * 2 ^ (p' + 1) : ℕ)) - 1 / 6 =
        ((n : ℝ) * ((2 * j + 1 : ℕ) / (3 * 2 ^ (p' + 1) : ℕ)) - 1 / 6 + 1 / 2) +
          ((j : ℤ) : ℝ) := by
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hshift, sawtoothHalf_add_int, sawtoothHalf_add_half]

/-- Zero sum of `twistedTerm (dyadicThreeRat p a)` over any period of length `3 · 2^p` (`a` odd). -/
theorem sum_Ico_twistedTerm_period {p a : ℕ} (hp : 1 ≤ p) (ha : Odd a) (u : ℤ) :
    ∑ n ∈ Finset.Ico u (u + (3 * 2 ^ p : ℕ)), twistedTerm (dyadicThreeRat p a) n = 0 := by
  have htwo : 3 * 2 ^ p = 2 * (3 * 2 ^ (p - 1)) := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp [pow_succ]
    ring
  rw [htwo, sum_Ico_int_eq_sum_range]
  refine sum_range_anti (fun i ↦ twistedTerm (dyadicThreeRat p a) (u + i)) (3 * 2 ^ (p - 1)) ?_
  intro i
  have hadd : u + ((i + 3 * 2 ^ (p - 1) : ℕ) : ℤ) = (u + (i : ℤ)) + (3 * 2 ^ (p - 1) : ℕ) := by
    push_cast
    ring
  rw [hadd, twistedTerm_antiperiodic hp ha]

/-- Uniform bound `|∑_{u ≤ n < v} r_θ(n)| ≤ (3 · 2^p) / 2` for `θ = a / (3 · 2^p)` with `a` odd. -/
theorem abs_sum_Ico_twistedTerm_le {p a : ℕ} (hp : 1 ≤ p) (ha : Odd a) (u v : ℤ) :
    |∑ n ∈ Finset.Ico u v, twistedTerm (dyadicThreeRat p a) n| ≤ ((3 * 2 ^ p : ℕ) : ℝ) / 2 := by
  have h := interval_bound_of_period_int (twistedTerm (dyadicThreeRat p a)) (3 * 2 ^ p)
    (by positivity) (sum_Ico_twistedTerm_period hp ha) (β := 1 / 2) (γ := 0) (by norm_num)
    (fun u len _ ↦ by
      rw [sum_Ico_int_eq_sum_range]
      have hb := abs_sum_range_le_half (fun i ↦ twistedTerm (dyadicThreeRat p a) (u + i))
        (fun i ↦ abs_twistedTerm_le _ _) len
      linarith) u v
  linarith

/-- Boundedness above of the interval-sum set defining `intervalDiscrepancy θ` for `θ ∈ 𝒬`. -/
theorem bddAbove_intervalDiscrepancy_set {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) :
    BddAbove {x : ℝ | ∃ u v : ℤ, u ≤ v ∧ x = |∑ n ∈ Finset.Ico u v, twistedTerm θ n|} := by
  obtain ⟨hp, -, -, -, hodd, hθ_eq⟩ := dyadicThreeRatSet_spec hθ
  refine ⟨((dyadicThreeDen θ : ℕ) : ℝ) / 2, ?_⟩
  rintro x ⟨u, v, -, rfl⟩
  rw [dyadicThreeDen_def]
  conv_lhs => rw [hθ_eq]
  exact abs_sum_Ico_twistedTerm_le hp hodd u v

/-- Tautological upper bound `|∑_{u ≤ n < v} r_θ(n)| ≤ 𝒟(θ)` for `θ ∈ 𝒬` and all `u, v : ℤ`. -/
theorem abs_sum_Ico_le_intervalDiscrepancy {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) (u v : ℤ) :
    |∑ n ∈ Finset.Ico u v, twistedTerm θ n| ≤ intervalDiscrepancy θ := by
  rcases le_or_gt u v with huv | hgt
  · exact le_csSup (bddAbove_intervalDiscrepancy_set hθ) ⟨u, v, huv, rfl⟩
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact intervalDiscrepancy_nonneg θ

private lemma four_pow_eq_three_mul_add_one (s : ℕ) : ∃ k : ℕ, 4 ^ s = 3 * k + 1 := by
  refine ⟨4 ^ s / 3, ?_⟩
  have h1 : 4 ^ s % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 := Nat.div_add_mod (4 ^ s) 3
  omega

private lemma dyadic_block_sum_twistedTerm {p a : ℕ} (hp : 1 ≤ p) (ha : Odd a) (s : ℕ) :
    (∑ n ∈ Finset.Ico ((2 : ℕ) ^ (p + 2 * s)) (2 ^ (p + 2 * s + 1)),
        twistedTerm (dyadicThreeRat p a) (n : ℤ) =
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ p) (2 ^ (p + 1)),
        twistedTerm (dyadicThreeRat p a) (n : ℤ)) ∧
    (∑ n ∈ Finset.Ico ((2 : ℕ) ^ (p + 2 * s + 1)) (2 ^ (p + 2 * s + 2)),
        twistedTerm (dyadicThreeRat p a) (n : ℤ) =
      -∑ n ∈ Finset.Ico ((2 : ℕ) ^ p) (2 ^ (p + 1)),
        twistedTerm (dyadicThreeRat p a) (n : ℤ)) := by
  obtain ⟨k, hk⟩ := four_pow_eq_three_mul_add_one s
  set f : ℕ → ℝ := fun n ↦ twistedTerm (dyadicThreeRat p a) (n : ℤ)
  have e1 : 2 ^ (p + 2 * s) = 2 ^ p + 3 * 2 ^ p * k := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, hk]
    ring
  have e2 : 2 ^ (p + 2 * s + 1) = 2 ^ (p + 1) + 3 * 2 ^ p * (2 * k) := by
    rw [pow_succ, e1, pow_succ]
    ring
  have e3 : 2 ^ (p + 2 * s + 2) = 2 ^ p + 3 * 2 ^ p * (4 * k + 1) := by
    rw [show p + 2 * s + 2 = p + 2 * (s + 1) by ring, pow_add, pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num, pow_succ, hk]
    ring
  have hper_nat : ∀ u m : ℕ, ∑ n ∈ Finset.Ico u (u + 3 * 2 ^ p * m), f n = 0 := by
    intro u m
    dsimp only [f]
    rw [sum_Ico_nat_eq_int]
    push_cast
    exact sum_Ico_int_period_mul _ (3 * 2 ^ p) (sum_Ico_twistedTerm_period hp ha) u m
  have hD : ∀ N m : ℕ, ∑ n ∈ Finset.range (N + 3 * 2 ^ p * m), f n = ∑ n ∈ Finset.range N, f n := by
    intro N m
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N _), hper_nat, add_zero]
  have hsub : ∀ {u v : ℕ}, u ≤ v →
      ∑ n ∈ Finset.Ico u v, f n = ∑ n ∈ Finset.range v, f n - ∑ n ∈ Finset.range u, f n :=
    fun huv ↦ eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico f huv)
  have hpp : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 2 ^ (p + 2 * s) ≤ 2 ^ (p + 2 * s + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h23 : 2 ^ (p + 2 * s + 1) ≤ 2 ^ (p + 2 * s + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · change ∑ n ∈ Finset.Ico (2 ^ (p + 2 * s)) (2 ^ (p + 2 * s + 1)), f n =
      ∑ n ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), f n
    rw [hsub h12, hsub hpp, e1, e2, hD, hD]
  · change ∑ n ∈ Finset.Ico (2 ^ (p + 2 * s + 1)) (2 ^ (p + 2 * s + 2)), f n =
      -∑ n ∈ Finset.Ico (2 ^ p) (2 ^ (p + 1)), f n
    rw [hsub h23, hsub hpp, e2, e3, hD, hD]
    ring

/-- Periodicity, constant dyadic-block gain `G(θ)`, and dyadic decomposition of `S_θ(M)` for
`θ = a / q ∈ 𝒬` (Subsection 6.3, `lem_TD0`). -/
theorem lem_TD0 {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) :
    (∀ u : ℤ, ∑ n ∈ Finset.Ico u (u + (dyadicThreeDen θ : ℤ)), twistedTerm θ n = 0) ∧
      intervalDiscrepancy θ ≤ (dyadicThreeDen θ : ℝ) / 2 ∧
      (∀ j : ℕ, dyadicThreeExp θ ≤ j →
        ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), dyadicSign n * twistedTerm θ (n : ℤ) =
          dyadicGain θ) ∧
      (∀ j : ℕ, dyadicThreeExp θ ≤ j →
        twistedSumSix θ (2 ^ j) =
          twistedSumSix θ (2 ^ dyadicThreeExp θ) +
            ((j - dyadicThreeExp θ : ℕ) : ℝ) * dyadicGain θ) ∧
      (∀ j M : ℕ, 2 ^ j ≤ M → M ≤ 2 ^ (j + 1) →
        |twistedSumSix θ M - twistedSumSix θ (2 ^ j)| ≤ intervalDiscrepancy θ) := by
  obtain ⟨hp, -, -, -, hodd, hθ_eq⟩ := dyadicThreeRatSet_spec hθ
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = dyadicThreeNum θ := ⟨_, rfl⟩
  rw [← hp_def] at hp hθ_eq
  rw [← ha_def] at hodd hθ_eq
  have hden_eq : dyadicThreeDen θ = 3 * 2 ^ p := by rw [dyadicThreeDen_def, ← hp_def]
  have hpart1 : ∀ u : ℤ, ∑ n ∈ Finset.Ico u (u + (dyadicThreeDen θ : ℤ)), twistedTerm θ n = 0 := by
    intro u
    rw [hden_eq, hθ_eq]
    exact sum_Ico_twistedTerm_period hp hodd u
  have hpart1b : intervalDiscrepancy θ ≤ (dyadicThreeDen θ : ℝ) / 2 := by
    rw [intervalDiscrepancy_def]
    refine csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ ?_
    rintro x ⟨u, v, -, rfl⟩
    rw [hden_eq, hθ_eq]
    exact abs_sum_Ico_twistedTerm_le hp hodd u v
  have hpart2 : ∀ j : ℕ, p ≤ j →
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), dyadicSign n * twistedTerm θ (n : ℤ) =
        dyadicGain θ := by
    intro j hj
    have hsign : ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)),
        dyadicSign n * twistedTerm θ (n : ℤ) =
        (-1 : ℝ) ^ j * ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), twistedTerm θ (n : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
      rw [dyadicSign_of_mem_Ico hn1 hn2]
    rw [hsign, dyadicGain_def, dyadicDelta_def, ← hp_def, hθ_eq]
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = p + i := ⟨j - p, by omega⟩
    rcases Nat.even_or_odd i with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [← two_mul, (dyadic_block_sum_twistedTerm hp hodd s).1, pow_add, pow_mul]
      norm_num
    · rw [show p + (2 * s + 1) = p + 2 * s + 1 by ring,
        show p + 2 * s + 1 + 1 = p + 2 * s + 2 by ring,
        (dyadic_block_sum_twistedTerm hp hodd s).2]
      have hpow : (-1 : ℝ) ^ (p + 2 * s + 1) = -(-1 : ℝ) ^ p := by
        rw [pow_succ, pow_add, pow_mul]
        norm_num
      rw [hpow]
      ring
  have hpart3a : ∀ j : ℕ, p ≤ j →
      twistedSumSix θ (2 ^ j) = twistedSumSix θ (2 ^ p) + ((j - p : ℕ) : ℝ) * dyadicGain θ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hstep : twistedSumSix θ (2 ^ (j + 1)) = twistedSumSix θ (2 ^ j) + dyadicGain θ := by
        rw [twistedSumSix_eq_twistedSum, twistedSumSix_eq_twistedSum,
          twistedSum_dyadic _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)) le_rfl]
        congr 1
        rw [← hpart2 j hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
        rw [dyadicSign_of_mem_Ico hn1 hn2]
      rw [hstep, ih, show j + 1 - p = (j - p) + 1 by omega]
      push_cast
      ring
  have hpart3b : ∀ j M : ℕ, 2 ^ j ≤ M → M ≤ 2 ^ (j + 1) →
      |twistedSumSix θ M - twistedSumSix θ (2 ^ j)| ≤ intervalDiscrepancy θ := by
    intro j M h1 h2
    rw [twistedSumSix_eq_twistedSum, twistedSumSix_eq_twistedSum, twistedSum_dyadic _ h1 h2,
      add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      sum_Ico_nat_eq_int]
    exact abs_sum_Ico_le_intervalDiscrepancy hθ ((2 ^ j : ℕ) : ℤ) (M : ℤ)
  rw [← hp_def]
  exact ⟨hpart1, hpart1b, hpart2, hpart3a, hpart3b⟩

/-! ### Lemma `lem_TD1`: interval discrepancy of perturbed rationals -/

private lemma sum_range_mul_split (f : ℕ → ℝ) (q K : ℕ) :
    ∑ i ∈ Finset.range (q * K), f i =
      ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range q, f (q * k + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show q * (K + 1) = q * K + q by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_sawtoothHalf_pair_le (y₀ c : ℝ) (hc : 0 ≤ c) (K : ℕ) :
    |∑ k ∈ Finset.range K,
        (sawtoothHalf (y₀ + 2 * c * k) - sawtoothHalf (y₀ + 2 * c * k + c))| ≤
      4 * c * K + 1 := by
  set F : ℕ → ℝ := fun k ↦ ((⌊2 * (y₀ + 2 * c * k)⌋ : ℤ) : ℝ)
  have hstep : ∀ k : ℕ,
      |sawtoothHalf (y₀ + 2 * c * k) - sawtoothHalf (y₀ + 2 * c * k + c)| ≤ F (k + 1) - F k := by
    intro k
    refine (abs_sawtoothHalf_sub_le (by linarith)).trans ?_
    simp only [F]
    have hfl : ⌊2 * (y₀ + 2 * c * k + c)⌋ ≤ ⌊2 * (y₀ + 2 * c * ((k + 1 : ℕ) : ℝ))⌋ :=
      Int.floor_le_floor (by push_cast; nlinarith)
    have hfl_r : ((⌊2 * (y₀ + 2 * c * k + c)⌋ : ℤ) : ℝ) ≤
        ((⌊2 * (y₀ + 2 * c * ((k + 1 : ℕ) : ℝ))⌋ : ℤ) : ℝ) := by
      exact_mod_cast hfl
    push_cast at hfl_r ⊢
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_)
  rw [Finset.sum_range_sub F K]
  simp only [F]
  have h1 := Int.floor_le (2 * (y₀ + 2 * c * (K : ℝ)))
  have h2 := Int.lt_floor_add_one (2 * (y₀ + 2 * c * ((0 : ℕ) : ℝ)))
  push_cast at h1 h2 ⊢
  linarith

/-- General interval-sum bound for `θ' = a / (3 · 2^p) + b / (3 · 2^p · L)` over `len` consecutive
integers starting at `n₀ : ℤ`. -/
theorem abs_sum_Ico_perturbed_le {p a : ℕ} (hp : 1 ≤ p) (ha : Odd a) (b : ℕ) {L : ℝ}
    (hL : 0 < L) (n₀ : ℤ) (len : ℕ) :
    |∑ n ∈ Finset.Ico n₀ (n₀ + (len : ℤ)),
        twistedTerm (dyadicThreeRat p a + (b : ℝ) / ((3 * 2 ^ p : ℕ) * L)) n| ≤
      (len : ℝ) * b / L + (3 * 2 ^ p : ℕ) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨q, hq_def⟩ : ∃ q, q = 3 * 2 ^ (p' + 1) := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ H, H = 3 * 2 ^ p' := ⟨_, rfl⟩
  have hqH : q = H + H := by rw [hq_def, hH_def]; ring
  set θ' : ℝ := dyadicThreeRat (p' + 1) (2 * j + 1) + (b : ℝ) / ((q : ℝ) * L)
  set c : ℝ := (b : ℝ) / (2 * L)
  have hc : 0 ≤ c := by positivity
  set K : ℕ := len / q
  set rem : ℕ := len % q
  have hq0 : 0 < q := by rw [hq_def]; positivity
  have hlen_eq : len = q * K + rem := (Nat.div_add_mod len q).symm
  have hlen : q * K ≤ len := Nat.mul_div_le len q
  have hrem : rem < q := Nat.mod_lt len hq0
  rw [← hq_def]
  change |∑ n ∈ Finset.Ico n₀ (n₀ + (len : ℤ)), twistedTerm θ' n| ≤ (len : ℝ) * b / L + q
  rw [sum_Ico_int_eq_sum_range]
  conv_lhs => rw [hlen_eq, Finset.sum_range_add]
  have hR : |∑ i ∈ Finset.range rem, twistedTerm θ' (n₀ + ((q * K + i : ℕ) : ℤ))| ≤
      (q : ℝ) / 2 := by
    refine (abs_sum_range_le_half _ (fun _ ↦ abs_twistedTerm_le _ _) rem).trans ?_
    have hrem_r : (rem : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrem.le
    linarith
  have hkey : ∀ k s : ℕ,
      twistedTerm θ' (n₀ + ((q * k + s : ℕ) : ℤ)) +
        twistedTerm θ' (n₀ + ((q * k + (H + s) : ℕ) : ℤ)) =
      sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) -
        sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c) := by
    intro k s
    have hθq : (q : ℝ) * θ' = (2 * j + 1 : ℕ) + 2 * c := by
      simp only [θ', c, hq_def, dyadicThreeRat_def]
      push_cast
      field_simp
    have hθH : (H : ℝ) * θ' = (j : ℝ) + 1 / 2 + c := by
      simp only [θ', c, hH_def, hq_def, dyadicThreeRat_def]
      push_cast
      field_simp
      ring
    have hqk : (q : ℝ) * (k : ℝ) * θ' = ((2 * j + 1 : ℕ) + 2 * c) * (k : ℝ) := by
      rw [← hθq]
      ring
    have e1 : ((n₀ + ((q * k + s : ℕ) : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 =
        (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) +
          ((((2 * j + 1) * k : ℕ) : ℤ) : ℝ) := by
      push_cast at hqk ⊢
      linear_combination hqk
    have e2 : ((n₀ + ((q * k + (H + s) : ℕ) : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 =
        ((((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c) + 1 / 2) +
          ((((2 * j + 1) * k + j : ℕ) : ℤ) : ℝ) := by
      push_cast at hqk ⊢
      linear_combination hqk + hθH
    rw [twistedTerm_def, twistedTerm_def, e1, e2, sawtoothHalf_add_int, sawtoothHalf_add_int,
      sawtoothHalf_add_half]
    ring
  have hblocks : ∑ i ∈ Finset.range (q * K), twistedTerm θ' (n₀ + (i : ℤ)) =
      ∑ s ∈ Finset.range H, ∑ k ∈ Finset.range K,
        (sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) -
          sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c)) := by
    rw [sum_range_mul_split]
    have hinner : ∀ k ∈ Finset.range K,
        ∑ i ∈ Finset.range q, twistedTerm θ' (n₀ + ((q * k + i : ℕ) : ℤ)) =
          ∑ s ∈ Finset.range H,
            (sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) -
              sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c)) := by
      intro k _
      have hsplit_q : ∀ g : ℕ → ℝ,
          ∑ i ∈ Finset.range q, g i = ∑ s ∈ Finset.range H, (g s + g (H + s)) := by
        intro g
        rw [hqH, Finset.sum_range_add, ← Finset.sum_add_distrib]
      rw [hsplit_q]
      exact Finset.sum_congr rfl fun s _ ↦ hkey k s
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hblocks]
  have hB : |∑ s ∈ Finset.range H, ∑ k ∈ Finset.range K,
        (sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) -
          sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c))| ≤
      (H : ℝ) * (4 * c * K + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ ↦ sum_sawtoothHalf_pair_le _ c hc K).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcK : (H : ℝ) * (4 * c * K + 1) ≤ (len : ℝ) * b / L + (q : ℝ) / 2 := by
    have e : (H : ℝ) * (4 * c * K) = ((q * K : ℕ) : ℝ) * b / L := by
      simp only [c, hqH]
      push_cast
      field_simp
      ring
    have hlen' : ((q * K : ℕ) : ℝ) ≤ (len : ℝ) := by exact_mod_cast hlen
    have hmono : ((q * K : ℕ) : ℝ) * b / L ≤ (len : ℝ) * b / L := by gcongr
    have hH : (H : ℝ) = (q : ℝ) / 2 := by
      rw [hqH]
      push_cast
      ring
    nlinarith
  have habs := abs_add_le
    (∑ s ∈ Finset.range H, ∑ k ∈ Finset.range K,
      (sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k) -
        sawtoothHalf (((n₀ + (s : ℤ) : ℤ) : ℝ) * θ' - 1 / 6 + 2 * c * k + c)))
    (∑ i ∈ Finset.range rem, twistedTerm θ' (n₀ + ((q * K + i : ℕ) : ℤ)))
  linarith

/-- Shift identity `(a · 2^d + b) / (3 · 2^{p+d}) = a / (3 · 2^p) + b / (3 · 2^p · 2^d)`. -/
theorem dyadicThreeRat_shift (p a b d : ℕ) :
    dyadicThreeRat (p + d) (a * 2 ^ d + b) =
      dyadicThreeRat p a + (b : ℝ) / ((3 * 2 ^ p : ℕ) * (2 ^ d : ℝ)) := by
  rw [dyadicThreeRat_def, dyadicThreeRat_def, pow_add]
  push_cast
  field_simp

/-- Interval discrepancy bound for perturbed rationals `θ' = θ + b / (q L) ∈ 𝒬` with `L = 2^d`
(Subsection 6.3, `lem_TD1`). -/
theorem lem_TD1 {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) {d b : ℕ} (hd : 1 ≤ d) (hb_odd : Odd b)
    (hb_lt : b < 2 ^ d)
    (hθ' : θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ)) ∈ dyadicThreeRatSet) :
    (∀ u v : ℤ, u ≤ v → v - u ≤ (dyadicThreeDen θ : ℤ) * 2 ^ d →
      |∑ n ∈ Finset.Ico u v,
          twistedTerm (θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ))) n| ≤
        ((v - u : ℤ) : ℝ) * b / (2 ^ d : ℝ) + dyadicThreeDen θ) ∧
    intervalDiscrepancy (θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ))) ≤
      (dyadicThreeDen θ : ℝ) * (b + 1) := by
  obtain ⟨hp, -, haq, -, hodd, hθ_eq⟩ := dyadicThreeRatSet_spec hθ
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = dyadicThreeNum θ := ⟨_, rfl⟩
  rw [← hp_def] at hp hθ_eq
  rw [← ha_def] at haq hodd hθ_eq
  have hden_eq : dyadicThreeDen θ = 3 * 2 ^ p := by rw [dyadicThreeDen_def, ← hp_def]
  rw [hden_eq] at haq
  obtain ⟨θ', hθ'_def⟩ : ∃ θ' : ℝ,
      θ' = θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ)) := ⟨_, rfl⟩
  rw [← hθ'_def] at hθ' ⊢
  have hθ'_rat : θ' = dyadicThreeRat (p + d) (a * 2 ^ d + b) := by
    rw [hθ'_def, hden_eq, hθ_eq, dyadicThreeRat_shift]
  have hodd' : Odd (a * 2 ^ d + b) :=
    ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left a).add_odd hb_odd
  have ha'_lt : a * 2 ^ d + b < 3 * 2 ^ (p + d) := by
    have hle : (a + 1) * 2 ^ d ≤ 3 * 2 ^ p * 2 ^ d :=
      Nat.mul_le_mul_right (2 ^ d) haq
    calc
      a * 2 ^ d + b < a * 2 ^ d + 2 ^ d := Nat.add_lt_add_left hb_lt _
      _ = (a + 1) * 2 ^ d := by ring
      _ ≤ 3 * 2 ^ p * 2 ^ d := hle
      _ = 3 * 2 ^ (p + d) := by rw [pow_add]; ring
  have hden'_eq : dyadicThreeDen θ' = 3 * 2 ^ (p + d) := by
    obtain ⟨_, _, _, hcop'', hodd'', hθ'_spec⟩ := dyadicThreeRatSet_spec hθ'
    obtain ⟨hp'_eq, ha'_eq⟩ := dyadicThreeRat_inj_of_odd hodd' hodd'' (hθ'_rat.symm.trans hθ'_spec)
    have hcop' : Nat.Coprime (a * 2 ^ d + b) (3 * 2 ^ (p + d)) := by
      rw [ha'_eq, hp'_eq, ← dyadicThreeDen_def]
      exact hcop''
    rw [hθ'_rat]
    exact (dyadicThreeExp_num_den_eq (by omega) hodd'.pos ha'_lt hcop').2.2
  have hL : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hpart1 : ∀ u v : ℤ, u ≤ v → v - u ≤ (dyadicThreeDen θ : ℤ) * 2 ^ d →
      |∑ n ∈ Finset.Ico u v, twistedTerm θ' n| ≤
        ((v - u : ℤ) : ℝ) * b / (2 ^ d : ℝ) + dyadicThreeDen θ := by
    intro u v huv _
    set len : ℕ := (v - u).toNat
    have hv : v = u + (len : ℤ) := by omega
    have hlen_r : (len : ℝ) = ((v - u : ℤ) : ℝ) := by
      have hlen_z : (len : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hlen_z
    conv_lhs => rw [hv]
    rw [← hlen_r, hθ'_rat, dyadicThreeRat_shift, hden_eq]
    exact abs_sum_Ico_perturbed_le hp hodd b hL u len
  have hper' : ∀ u : ℤ, ∑ n ∈ Finset.Ico u (u + ((3 * 2 ^ (p + d) : ℕ) : ℤ)),
      twistedTerm θ' n = 0 := by
    intro u
    rw [← hden'_eq]
    exact (lem_TD0 hθ').1 u
  have hpart2 : intervalDiscrepancy θ' ≤ (dyadicThreeDen θ : ℝ) * (b + 1) := by
    rw [intervalDiscrepancy_def]
    refine csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ ?_
    rintro x ⟨u, v, -, rfl⟩
    have h := interval_bound_of_period_int (twistedTerm θ') (3 * 2 ^ (p + d))
      (by positivity) hper'
      (β := (b : ℝ) / (2 ^ d : ℝ)) (γ := (dyadicThreeDen θ : ℝ)) (by positivity)
      (fun u len hlen_lt ↦ by
        have hlen_le : (u + (len : ℤ)) - u ≤ (dyadicThreeDen θ : ℤ) * 2 ^ d := by
          have hqL : 3 * 2 ^ (p + d) = dyadicThreeDen θ * 2 ^ d := by
            rw [hden_eq, pow_add]
            ring
          have hle_nat : len ≤ dyadicThreeDen θ * 2 ^ d := by omega
          have hle_int : (len : ℤ) ≤ ((dyadicThreeDen θ * 2 ^ d : ℕ) : ℤ) := by
            exact_mod_cast hle_nat
          push_cast at hle_int
          omega
        simpa [add_sub_cancel_left, mul_div_assoc] using
          hpart1 u (u + (len : ℤ)) (by omega) hlen_le) u v
    refine h.trans (le_of_eq ?_)
    rw [hden_eq]
    push_cast
    rw [pow_add]
    field_simp
  exact ⟨hpart1, hpart2⟩

/-! ### Lemma `lem_TD2`: initial-segment agreement under small positive perturbations -/

private lemma floor_div_add_small (K : ℤ) {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / (Q : ℝ)) : ⌊(K : ℝ) / (Q : ℝ) + δ⌋ = ⌊(K : ℝ) / (Q : ℝ)⌋ := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  set m := ⌊(K : ℝ) / (Q : ℝ)⌋
  rw [Int.floor_eq_iff]
  refine ⟨by linarith [Int.floor_le ((K : ℝ) / (Q : ℝ))], ?_⟩
  have h1 : (K : ℝ) / (Q : ℝ) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h2 : (K : ℝ) < ((m : ℝ) + 1) * (Q : ℝ) := by rwa [div_lt_iff₀ hQ'] at h1
  have h3 : K + 1 ≤ (m + 1) * (Q : ℤ) := by
    have hlt_z : K < (m + 1) * (Q : ℤ) := by exact_mod_cast h2
    omega
  have h4 : (K : ℝ) + 1 ≤ ((m : ℝ) + 1) * (Q : ℝ) := by exact_mod_cast h3
  have h5 : (K : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) ≤ (m : ℝ) + 1 := by
    rw [← add_div, div_le_iff₀ hQ']
    exact h4
  linarith

/-- Initial-segment stability: if `θ = a / q ∈ 𝒬`, `θ ≤ θ'`, `0 ≤ n`, and `n (θ' - θ) < 1 / q`,
then `r_{θ'}(n) = r_θ(n)` (Subsection 6.3, `lem_TD2`). -/
theorem lem_TD2 {θ θ' : ℝ} (hθ : θ ∈ dyadicThreeRatSet) (hθ' : θ ≤ θ') {n : ℤ} (hn0 : 0 ≤ n)
    (hn : (n : ℝ) * (θ' - θ) < 1 / (dyadicThreeDen θ : ℝ)) :
    twistedTerm θ' n = twistedTerm θ n := by
  obtain ⟨hp, -, -, -, -, hθ_eq⟩ := dyadicThreeRatSet_spec hθ
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = dyadicThreeNum θ := ⟨_, rfl⟩
  rw [← hp_def] at hp hθ_eq
  rw [← ha_def] at hθ_eq
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [twistedTerm_def, twistedTerm_def, sawtoothHalf_eq_ite_even_floor,
    sawtoothHalf_eq_ite_even_floor]
  set K : ℤ := n * (a : ℤ) - 2 ^ p'
  have hz : 2 * ((n : ℝ) * θ - 1 / 6) = (K : ℝ) / (3 * 2 ^ p' : ℕ) := by
    rw [hθ_eq, hp', dyadicThreeRat_def]
    simp only [K]
    push_cast
    field_simp
    ring
  have hn_r : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
  have hδ0 : 0 ≤ 2 * ((n : ℝ) * (θ' - θ)) := by nlinarith
  have hδ : 2 * ((n : ℝ) * (θ' - θ)) < 1 / (3 * 2 ^ p' : ℕ) := by
    rw [dyadicThreeDen_def, ← hp_def, hp'] at hn
    have hden : ((3 * 2 ^ (p' + 1) : ℕ) : ℝ) = 2 * (3 * 2 ^ p' : ℕ) := by
      push_cast
      ring
    rw [hden] at hn
    have hpos : (0 : ℝ) < (3 * 2 ^ p' : ℕ) := by positivity
    rw [lt_div_iff₀ hpos]
    rw [lt_div_iff₀ (by positivity)] at hn
    linarith
  have hdecomp : 2 * ((n : ℝ) * θ' - 1 / 6) =
      (K : ℝ) / (3 * 2 ^ p' : ℕ) + 2 * ((n : ℝ) * (θ' - θ)) := by
    rw [← hz]
    ring
  rw [hdecomp, floor_div_add_small K (by positivity) hδ0 hδ, ← hz]

/-! ### Lemma `lem_TD3`: dyadic-gain amplification via multiplicative order modulo `3b` -/

/-- Perturbation numerator `b = (q - a) 2^m + 1` associated with `θ = a / q ∈ 𝒬` and `m : ℕ`. -/
noncomputable def dyadicPerturbNum (θ : ℝ) (m : ℕ) : ℕ :=
  (dyadicThreeDen θ - dyadicThreeNum θ) * 2 ^ m + 1

lemma dyadicPerturbNum_def (θ : ℝ) (m : ℕ) :
    dyadicPerturbNum θ m = (dyadicThreeDen θ - dyadicThreeNum θ) * 2 ^ m + 1 := by
  rfl

/-- Multiplicative order `R = ord_{3b}(2)` in `ZMod (3 * b)` for `b = dyadicPerturbNum θ m`. -/
noncomputable def dyadicPerturbOrder (θ : ℝ) (m : ℕ) : ℕ :=
  orderOf (2 : ZMod (3 * dyadicPerturbNum θ m))

lemma dyadicPerturbOrder_def (θ : ℝ) (m : ℕ) :
    dyadicPerturbOrder θ m = orderOf (2 : ZMod (3 * dyadicPerturbNum θ m)) := by
  rfl

/-- Perturbation exponent `d = m + 2 R t` for `R = dyadicPerturbOrder θ m`. -/
noncomputable def dyadicPerturbExp (θ : ℝ) (m t : ℕ) : ℕ :=
  m + 2 * dyadicPerturbOrder θ m * t

lemma dyadicPerturbExp_def (θ : ℝ) (m t : ℕ) :
    dyadicPerturbExp θ m t = m + 2 * dyadicPerturbOrder θ m * t := by
  rfl

/-- Perturbed rational `θ'_t = (a · 2^d + b) / (q · 2^d)` of Lemma `lem_TD3`. -/
noncomputable def dyadicPerturb (θ : ℝ) (m t : ℕ) : ℝ :=
  dyadicThreeRat (dyadicThreeExp θ + dyadicPerturbExp θ m t)
    (dyadicThreeNum θ * 2 ^ dyadicPerturbExp θ m t + dyadicPerturbNum θ m)

lemma dyadicPerturb_def (θ : ℝ) (m t : ℕ) :
    dyadicPerturb θ m t =
      dyadicThreeRat (dyadicThreeExp θ + dyadicPerturbExp θ m t)
        (dyadicThreeNum θ * 2 ^ dyadicPerturbExp θ m t + dyadicPerturbNum θ m) := by
  rfl

/-- Shift representation `θ'_t = θ + b / (q · 2^d)` for `θ ∈ 𝒬`. -/
theorem dyadicPerturb_eq_add {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) (m t : ℕ) :
    dyadicPerturb θ m t =
      θ + (dyadicPerturbNum θ m : ℝ) /
        ((dyadicThreeDen θ : ℝ) * (2 ^ dyadicPerturbExp θ m t : ℝ)) := by
  obtain ⟨-, -, -, -, -, hθ_eq⟩ := dyadicThreeRatSet_spec hθ
  rw [dyadicPerturb_def, dyadicThreeRat_shift, ← hθ_eq, dyadicThreeDen_def]

private lemma orderOf_two_zmod_pos_and_modEq {b : ℕ} (hb_odd : Odd b) :
    1 ≤ orderOf (2 : ZMod (3 * b)) ∧ 2 ^ orderOf (2 : ZMod (3 * b)) ≡ 1 [MOD 3 * b] := by
  have hb0 : 0 < b := hb_odd.pos
  have : NeZero (3 * b) := ⟨by omega⟩
  have hcop : Nat.Coprime 2 (3 * b) :=
    Nat.coprime_two_left.mpr ((odd_two_mul_add_one 1).mul hb_odd)
  let u : (ZMod (3 * b))ˣ := ZMod.unitOfCoprime 2 hcop
  have hpos : 0 < orderOf (2 : ZMod (3 * b)) := by
    change 0 < orderOf ((2 : ℕ) : ZMod (3 * b))
    rw [← ZMod.coe_unitOfCoprime 2 hcop, orderOf_units]
    exact (isOfFinOrder_of_finite u).orderOf_pos
  have hpow : ((2 ^ orderOf (2 : ZMod (3 * b)) : ℕ) : ZMod (3 * b)) = ((1 : ℕ) : ZMod (3 * b)) := by
    push_cast
    exact pow_orderOf_eq_one (2 : ZMod (3 * b))
  exact ⟨hpos, (ZMod.natCast_eq_natCast_iff _ _ _).mp hpow⟩

private noncomputable def blockPattern (v x : ℕ) : ℝ :=
  if v ≤ x ∧ x ≤ 4 * v then 1 / 2 else -1 / 2

private lemma sum_blockPattern (v : ℕ) :
    ∑ x ∈ Finset.range (6 * v + 1), blockPattern v x = 1 / 2 := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : v ≤ 6 * v + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : v ≤ 4 * v + 1) (by omega : 4 * v + 1 ≤ 6 * v + 1)]
  have h1 : ∑ x ∈ Finset.range v, blockPattern v x = ∑ _ ∈ Finset.range v, (-1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_range] at hx
      rw [blockPattern, ite_eq_right (by omega)]
  have h2 : ∑ x ∈ Finset.Ico v (4 * v + 1), blockPattern v x =
      ∑ _ ∈ Finset.Ico v (4 * v + 1), (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      rw [blockPattern, ite_eq_left ⟨hx.1, by omega⟩]
  have h3 : ∑ x ∈ Finset.Ico (4 * v + 1) (6 * v + 1), blockPattern v x =
      ∑ _ ∈ Finset.Ico (4 * v + 1) (6 * v + 1), (-1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      rw [blockPattern, ite_eq_right (by omega)]
  rw [h1, h2, h3]
  simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
  rw [show 4 * v + 1 - v = 3 * v + 1 by omega, show 6 * v + 1 - (4 * v + 1) = 2 * v by omega]
  push_cast
  ring

private lemma sum_mod_perm {U τ : ℕ} (hU : 0 < U) (hcop : Nat.Coprime τ U) (g : ℕ → ℝ)
    (n₁ : ℕ) :
    ∑ n ∈ Finset.Ico n₁ (n₁ + U), g (n * τ % U) = ∑ x ∈ Finset.range U, g x := by
  have hinj : Set.InjOn (fun n ↦ n * τ % U) (Finset.Ico n₁ (n₁ + U) : Set ℕ) := by
    intro n hn n' hn' hnn
    simp only [Finset.coe_Ico, Set.mem_Ico] at hn hn'
    have hmod : n * τ ≡ n' * τ [MOD U] := hnn
    have hmod' : n ≡ n' [MOD U] :=
      Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hcop) hmod
    rcases le_total n n' with h | h
    · have hdvd := (Nat.modEq_iff_dvd' h).mp hmod'
      have heq := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd := (Nat.modEq_iff_dvd' h).mp hmod'.symm
      have heq := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have himg : (Finset.Ico n₁ (n₁ + U)).image (fun n ↦ n * τ % U) = Finset.range U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hU)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico]
      omega
  rw [← himg, Finset.sum_image hinj]

private lemma twistedTerm_eq_blockPattern {a' N U τ v : ℕ} {θ' : ℝ}
    (hθ' : θ' = (a' : ℝ) / (3 * (N : ℝ)))
    (e1 : (a' : ℝ) * (U : ℝ) = (τ : ℝ) * (3 * (N : ℝ)) + 1) (hU6 : U = 6 * v + 1)
    {n : ℕ} (hn1 : N ≤ n) (hn2 : n < 2 * N) :
    twistedTerm θ' (n : ℤ) = blockPattern v (n * τ % U) := by
  have hU0 : 0 < U := by omega
  have hN0 : 0 < N := by omega
  set X := n * τ / U
  set Y := n * τ % U
  have hXY : U * X + Y = n * τ := Nat.div_add_mod _ _
  have hYU : Y < U := Nat.mod_lt _ hU0
  have e2 : (U : ℝ) * (X : ℝ) + (Y : ℝ) = (n : ℝ) * (τ : ℝ) := by exact_mod_cast hXY
  set z : ℝ := (n : ℝ) / (3 * (N : ℝ))
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU0
  have hz1 : 1 / 3 ≤ z := by
    simp only [z]
    rw [le_div_iff₀ (by positivity)]
    have hn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hz2 : z < 2 / 3 := by
    simp only [z]
    rw [div_lt_iff₀ (by positivity)]
    have hn_r : (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hn2
    linarith
  have hsplit : (n : ℝ) * θ' - 1 / 6 = (((Y : ℝ) + z) / (U : ℝ) - 1 / 6) + ((X : ℤ) : ℝ) := by
    rw [hθ']
    simp only [z]
    push_cast
    field_simp
    linear_combination 6 * ((n : ℝ) * e1 - 3 * (N : ℝ) * e2)
  rw [twistedTerm_natCast, hsplit, sawtoothHalf_add_int]
  have hY' : (Y : ℝ) ≤ (U : ℝ) - 1 := by
    have hle : Y + 1 ≤ U := hYU
    have hle_r : (Y : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hle
    linarith
  have hw1 : -1 / 2 ≤ ((Y : ℝ) + z) / (U : ℝ) - 1 / 6 := by
    have hnn : 0 ≤ ((Y : ℝ) + z) / (U : ℝ) := by positivity
    linarith
  have hw2 : ((Y : ℝ) + z) / (U : ℝ) - 1 / 6 < 1 := by
    have hlt1 : ((Y : ℝ) + z) / (U : ℝ) < 1 := by
      rw [div_lt_one hU']
      linarith
    linarith
  rw [sawtoothHalf_of_mem_Ico hw1 hw2, blockPattern]
  have hU6' : (U : ℝ) = 6 * (v : ℝ) + 1 := by exact_mod_cast hU6
  congr 1
  apply propext
  rw [sub_nonneg, sub_lt_iff_lt_add, le_div_iff₀ hU', div_lt_iff₀ hU', hU6']
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hc
      have hYv : Y + 1 ≤ v := by omega
      have hYv_r : (Y : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hYv
      nlinarith
    · by_contra hc
      have hvY : 4 * v + 1 ≤ Y := by omega
      have hvY_r : 4 * (v : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast hvY
      nlinarith
  · rintro ⟨h1, h2⟩
    have h1' : (v : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1
    have h2' : (Y : ℝ) ≤ 4 * (v : ℝ) := by exact_mod_cast h2
    constructor <;> nlinarith

private lemma sum_full_blocks_twistedTerm {a' N U τ v : ℕ} {θ' : ℝ}
    (hθ' : θ' = (a' : ℝ) / (3 * (N : ℝ)))
    (e1 : (a' : ℝ) * (U : ℝ) = (τ : ℝ) * (3 * (N : ℝ)) + 1) (hU6 : U = 6 * v + 1)
    (hcop : Nat.Coprime τ U) :
    ∑ n ∈ Finset.Ico N (N + U * (N / U)), twistedTerm θ' (n : ℤ) = ((N / U : ℕ) : ℝ) / 2 := by
  have hU0 : 0 < U := by omega
  have hblock : ∀ n₁ : ℕ, N ≤ n₁ → n₁ + U ≤ 2 * N →
      ∑ n ∈ Finset.Ico n₁ (n₁ + U), twistedTerm θ' (n : ℤ) = 1 / 2 := by
    intro n₁ h1 h2
    have hcongr : ∑ n ∈ Finset.Ico n₁ (n₁ + U), twistedTerm θ' (n : ℤ) =
        ∑ n ∈ Finset.Ico n₁ (n₁ + U), blockPattern v (n * τ % U) :=
      Finset.sum_congr rfl fun n hn ↦ by
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
        exact twistedTerm_eq_blockPattern hθ' e1 hU6 (by omega) (by omega)
    rw [hcongr, sum_mod_perm hU0 hcop, hU6, sum_blockPattern]
  set B := N / U
  have hUB : U * B ≤ N := Nat.mul_div_le N U
  have hfull : ∀ B' : ℕ, B' ≤ B →
      ∑ n ∈ Finset.Ico N (N + U * B'), twistedTerm θ' (n : ℤ) = (B' : ℝ) / 2 := by
    intro B' hB'
    induction B' with
    | zero => simp
    | succ B' ih =>
      have hle : U * (B' + 1) ≤ U * B := Nat.mul_le_mul_left U hB'
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right N (U * B')) (by nlinarith),
        ih (by omega), show N + U * (B' + 1) = N + U * B' + U by ring,
        hblock _ (by omega) (by nlinarith)]
      push_cast
      ring
  exact hfull B le_rfl

private lemma delta_lower_of_bezout {p a b d h m U τ v : ℕ} (hp : 1 ≤ p) (ha : Odd a)
    (hbU : b * U = h * 2 ^ d + 1)
    (ha'U : (a * 2 ^ d + b) * U = τ * (3 * 2 ^ (p + d)) + 1) (hU6 : U = 6 * v + 1)
    (hcop : Nat.Coprime τ U) (hU2m : U * 2 ^ m ≤ 2 * 2 ^ d) :
    ((3 * 2 ^ p : ℕ) * 2 ^ m / 12 : ℝ) - (h : ℝ) - (3 * 2 ^ p : ℕ) - 2 ≤
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (p + d)) (2 ^ (p + d + 1)),
        twistedTerm (dyadicThreeRat (p + d) (a * 2 ^ d + b)) (n : ℤ) := by
  have hU0 : 0 < U := by omega
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (p + d) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = a * 2 ^ d + b := ⟨_, rfl⟩
  rw [← ha'] at ha'U ⊢
  rw [← hN] at ha'U
  have hθ' : dyadicThreeRat (p + d) a' = (a' : ℝ) / (3 * (N : ℝ)) := by
    rw [dyadicThreeRat_def, hN]
    push_cast
    ring
  have e1 : (a' : ℝ) * (U : ℝ) = (τ : ℝ) * (3 * (N : ℝ)) + 1 := by exact_mod_cast ha'U
  have hfull := sum_full_blocks_twistedTerm hθ' e1 hU6 hcop
  have htwoN : 2 ^ (p + d + 1) = 2 * N := by
    rw [pow_succ, ← hN]
    ring
  rw [htwoN, ← hN]
  obtain ⟨B, hB⟩ : ∃ B, B = N / U := ⟨_, rfl⟩
  rw [← hB] at hfull
  have hUB : U * B ≤ N := by rw [hB]; exact Nat.mul_div_le N U
  have hlt : N < U * (B + 1) := by rw [hB]; exact Nat.lt_mul_div_succ N hU0
  rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right N (U * B)) (by omega : N + U * B ≤ 2 * N),
    hfull]
  have hrem_int := abs_sum_Ico_perturbed_le hp ha b (L := (2 ^ d : ℝ)) (by positivity)
    ((N + U * B : ℕ) : ℤ) (N - U * B)
  have hrem : |∑ n ∈ Finset.Ico (N + U * B) (2 * N),
      twistedTerm (dyadicThreeRat (p + d) a') (n : ℤ)| ≤
      ((N - U * B : ℕ) : ℝ) * b / (2 ^ d : ℝ) + (3 * 2 ^ p : ℕ) := by
    rw [sum_Ico_nat_eq_int, show ((2 * N : ℕ) : ℤ) = ((N + U * B : ℕ) : ℤ) + ((N - U * B : ℕ) : ℤ)
      by omega]
    simpa only [ha', dyadicThreeRat_shift] using hrem_int
  have hlenU : N - U * B < U := by
    rw [mul_add, mul_one] at hlt
    omega
  have hL' : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hbU' : (b : ℝ) * (U : ℝ) = (h : ℝ) * (2 ^ d : ℝ) + 1 := by exact_mod_cast hbU
  have hremb : ((N - U * B : ℕ) : ℝ) * b / (2 ^ d : ℝ) ≤ (h : ℝ) + 1 := by
    have hle_U : ((N - U * B : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hlenU.le
    rw [div_le_iff₀ hL']
    have hd1 : (1 : ℝ) ≤ (2 ^ d : ℝ) := one_le_pow₀ (by norm_num)
    nlinarith
  have hrem' : -((h : ℝ) + 1 + (3 * 2 ^ p : ℕ)) ≤
      ∑ n ∈ Finset.Ico (N + U * B) (2 * N), twistedTerm (dyadicThreeRat (p + d) a') (n : ℤ) := by
    have habs := neg_abs_le
      (∑ n ∈ Finset.Ico (N + U * B) (2 * N), twistedTerm (dyadicThreeRat (p + d) a') (n : ℤ))
    linarith
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU0
  have hBlow : (N : ℝ) / (U : ℝ) - 1 ≤ (B : ℝ) := by
    have hlt_r : (N : ℝ) < (U : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast hlt
    rw [div_sub_one hU'.ne', div_le_iff₀ hU']
    linarith
  have hmain : ((3 * 2 ^ p : ℕ) : ℝ) * 2 ^ m / 12 ≤ (N : ℝ) / (U : ℝ) / 2 := by
    have hNL : (N : ℝ) = 2 ^ p * 2 ^ d := by
      rw [hN, pow_add]
      push_cast
      ring
    have hU2m' : (U : ℝ) * 2 ^ m ≤ 2 * 2 ^ d := by exact_mod_cast hU2m
    rw [div_div, le_div_iff₀ (by positivity), hNL]
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p]
  linarith

private lemma modEq_one_extract {x n : ℕ} (hn : 1 < n) (hx : x ≡ 1 [MOD n]) :
    ∃ w : ℕ, x = n * w + 1 := by
  have h1 : x % n = 1 := by
    rw [hx]
    exact Nat.mod_eq_of_lt hn
  exact ⟨x / n, by have := Nat.div_add_mod x n; omega⟩

/-- Dyadic-gain amplification: for `θ = a / q ∈ 𝒬`, `m ≥ p` with `m ≡ p (mod 2)`, `b = h 2^m + 1`
(`h = q - a`), `R = ord_{3b}(2)`, and `t ∈ posNatSet` (`t ≥ 1`), the perturbed rational
`θ'_t = (a L + b) / (q L)` (`L = 2^{m + 2Rt}`) belongs to `𝒬` with lowest-terms denominator `q L`,
has `p + d` even, and satisfies `G(θ'_t) = Δ(θ'_t) ≥ q 2^m / 12 - h - q - 2`
(Subsection 6.3, `lem_TD3`). -/
theorem lem_TD3 {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) {m t : ℕ} (hm : dyadicThreeExp θ ≤ m)
    (hpar : m ≡ dyadicThreeExp θ [MOD 2]) (ht : t ∈ posNatSet) :
    1 ≤ dyadicPerturbOrder θ m ∧
      0 < dyadicPerturbNum θ m ∧
      dyadicPerturbNum θ m < 2 ^ dyadicPerturbExp θ m t ∧
      dyadicPerturb θ m t ∈ dyadicThreeRatSet ∧
      dyadicThreeExp (dyadicPerturb θ m t) = dyadicThreeExp θ + dyadicPerturbExp θ m t ∧
      dyadicThreeDen (dyadicPerturb θ m t) = dyadicThreeDen θ * 2 ^ dyadicPerturbExp θ m t ∧
      Even (dyadicThreeExp θ + dyadicPerturbExp θ m t) ∧
      dyadicGain (dyadicPerturb θ m t) = dyadicDelta (dyadicPerturb θ m t) ∧
      ((dyadicThreeDen θ : ℝ) * 2 ^ m) / 12 -
          ((dyadicThreeDen θ - dyadicThreeNum θ : ℕ) : ℝ) - (dyadicThreeDen θ : ℝ) - 2 ≤
        dyadicDelta (dyadicPerturb θ m t) := by
  obtain ⟨hp, -, haq, -, ha_odd, -⟩ := dyadicThreeRatSet_spec hθ
  have ht1 : 1 ≤ t := mem_posNatSet_iff.mp ht
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = dyadicThreeNum θ := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = dyadicThreeDen θ := ⟨_, rfl⟩
  rw [← hp_def] at hp hm hpar ⊢
  rw [← ha_def] at haq ha_odd ⊢
  rw [← hq_def] at haq ⊢
  have hq_exp : q = 3 * 2 ^ p := by rw [hq_def, dyadicThreeDen_def, ← hp_def]
  obtain ⟨h, hh_def⟩ : ∃ h, h = q - a := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, b = dyadicPerturbNum θ m := ⟨_, rfl⟩
  obtain ⟨R, hR_eq⟩ : ∃ R, R = dyadicPerturbOrder θ m := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, d = dyadicPerturbExp θ m t := ⟨_, rfl⟩
  rw [← hh_def, ← hb_eq, ← hR_eq, ← hd_eq]
  have hb_def : b = h * 2 ^ m + 1 := by
    rw [hb_eq, dyadicPerturbNum_def, ← hq_def, ← ha_def, ← hh_def]
  have hd_def : d = m + 2 * R * t := by
    rw [hd_eq, dyadicPerturbExp_def, ← hR_eq]
  obtain ⟨L, hL_def⟩ : ∃ L, L = 2 ^ d := ⟨_, rfl⟩
  have hha : h + a = q := by omega
  have hh1 : 1 ≤ h := by omega
  have hm1 : 1 ≤ m := le_trans hp hm
  have hb_odd : Odd b := by
    rw [hb_def]
    exact ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left h).add_one
  have h2m : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hb3 : 3 ≤ b := by
    rw [hb_def]
    nlinarith
  have hR_ord : R = orderOf (2 : ZMod (3 * b)) := by
    rw [hR_eq, dyadicPerturbOrder_def, ← hb_eq]
  obtain ⟨hR1, hR_mod⟩ := orderOf_two_zmod_pos_and_modEq hb_odd
  rw [← hR_ord] at hR1 hR_mod
  obtain ⟨w₀, hw₀⟩ := modEq_one_extract (by omega) hR_mod
  have hw₀1 : 1 ≤ w₀ := by
    rcases Nat.eq_zero_or_pos w₀ with h0 | h0
    · rw [h0] at hw₀
      have hR2 : 2 ≤ 2 ^ R := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR1
      omega
    · exact h0
  obtain ⟨w, hw⟩ : ∃ w : ℕ, 2 ^ (2 * R * t) = 3 * b * w + 1 := by
    have hpow_mod : 2 ^ (2 * R * t) ≡ 1 [MOD 3 * b] := by
      have hp2 := hR_mod.pow (2 * t)
      rwa [← pow_mul, one_pow, show R * (2 * t) = 2 * R * t by ring] at hp2
    exact modEq_one_extract (by omega) hpow_mod
  have hL_split : L = 2 ^ m * 2 ^ (2 * R * t) := by
    rw [hL_def, hd_def, pow_add]
  have hbL' : b < L := by
    have hRL : 2 ^ R ≤ L := by
      rw [hL_def]
      exact Nat.pow_le_pow_right (by norm_num) (by rw [hd_def]; nlinarith)
    nlinarith
  have hbL : b < 2 ^ d := by rwa [← hL_def]
  have ha'_lt : a * L + b < 3 * 2 ^ (p + d) := by
    have hqL : 3 * 2 ^ (p + d) = q * L := by
      rw [hq_exp, hL_def, pow_add]
      ring
    have hle : (a + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
    calc
      a * L + b < a * L + L := Nat.add_lt_add_left hbL' _
      _ = (a + 1) * L := by ring
      _ ≤ q * L := hle
      _ = 3 * 2 ^ (p + d) := hqL.symm
  set U := 1 + 3 * 2 ^ m * h * w
  have hbU : b * U = h * L + 1 := by
    simp only [hL_split, hw, U, hb_def]
    ring
  have h2mp : 2 ^ m = 2 ^ p * 2 ^ (m - p) := by
    rw [← pow_add]
    congr 1
    omega
  set τ := 1 + 2 ^ (m - p) * a * h * w
  have hτ : τ * q = a * U + h := by
    have h2mpZ : (2 : ℤ) ^ m = 2 ^ p * 2 ^ (m - p) := by exact_mod_cast h2mp
    have hhaZ : (h : ℤ) + (a : ℤ) = 3 * 2 ^ p := by
      have hha' : h + a = 3 * 2 ^ p := hha.trans hq_exp
      exact_mod_cast hha'
    zify [hq_exp]
    simp only [τ, U]
    push_cast
    linear_combination (-1 : ℤ) * hhaZ + (-3 * (a : ℤ) * (h : ℤ) * (w : ℤ)) * h2mpZ
  have ha'U : (a * L + b) * U = τ * (q * L) + 1 := by
    zify at hτ hbU ⊢
    linear_combination (L : ℤ) * hτ.symm + hbU
  have ha'_cop : Nat.Coprime (a * L + b) (3 * 2 ^ (p + d)) := by
    have hqL : 3 * 2 ^ (p + d) = q * L := by
      rw [hq_exp, hL_def, pow_add]
      ring
    rw [hqL]
    have h1 : Nat.gcd (a * L + b) (q * L) ∣ (a * L + b) * U :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd (a * L + b) (q * L) ∣ τ * (q * L) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    rw [ha'U] at h1
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)
  have hcop_τU : Nat.Coprime τ U := by
    have h1 : Nat.gcd τ U ∣ τ * (q * L) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd τ U ∣ (a * L + b) * U := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    rw [ha'U] at h2
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)
  have hp_d : 1 ≤ p + d := by omega
  have ha'_pos : 0 < a * L + b := by
    have hb0 := hb_odd.pos
    omega
  have hpert_rat : dyadicPerturb θ m t = dyadicThreeRat (p + d) (a * L + b) := by
    rw [dyadicPerturb_def, ← hp_def, ← ha_def, ← hb_eq, ← hd_eq, ← hL_def]
  have hmem' : dyadicPerturb θ m t ∈ dyadicThreeRatSet := by
    rw [hpert_rat]
    exact dyadicThreeRat_mem_dyadicThreeRatSet hp_d ha'_pos ha'_lt ha'_cop
  obtain ⟨hexp', -, hden'⟩ := dyadicThreeExp_num_den_eq hp_d ha'_pos ha'_lt ha'_cop
  rw [← hpert_rat] at hexp' hden'
  have hden_mul : dyadicThreeDen (dyadicPerturb θ m t) = q * 2 ^ d := by
    rw [hden', hq_exp, pow_add]
    ring
  have heven_pd : Even (p + d) := by
    rw [Nat.even_iff, hd_def]
    have hm_mod : m % 2 = p % 2 := hpar
    have hmul2 : (2 * R * t) % 2 = 0 := by
      rw [mul_assoc]
      simp
    omega
  have hgain_eq : dyadicGain (dyadicPerturb θ m t) = dyadicDelta (dyadicPerturb θ m t) := by
    rw [dyadicGain_def, hexp', heven_pd.neg_one_pow, one_mul]
  set v := 2 ^ (m - 1) * h * w
  have hU6 : U = 6 * v + 1 := by
    have h2m_pred : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only [U, v, h2m_pred]
    ring
  have hU2m : U * 2 ^ m ≤ 2 * 2 ^ d := by
    rw [← hL_def]
    have h2mL : 2 ^ m ≤ L := by
      rw [hL_def]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : U * 2 ^ m * b ≤ 2 * L * b := by
      calc
        U * 2 ^ m * b = h * L * 2 ^ m + 2 ^ m := by
          rw [mul_right_comm, mul_comm U b, hbU]
          ring
        _ ≤ h * L * 2 ^ m + h * L * 2 ^ m + 2 * L := by omega
        _ = 2 * L * b := by
          rw [hb_def]
          ring
    exact Nat.le_of_mul_le_mul_right hmul hb_odd.pos
  have hbU' : b * U = h * 2 ^ d + 1 := by rwa [← hL_def]
  have ha'U' : (a * 2 ^ d + b) * U = τ * (3 * 2 ^ (p + d)) + 1 := by
    rw [← hL_def, show 3 * 2 ^ (p + d) = q * L by rw [hq_exp, hL_def, pow_add]; ring]
    exact ha'U
  have hdelta_lb : ((q : ℝ) * 2 ^ m) / 12 - (h : ℝ) - (q : ℝ) - 2 ≤
      dyadicDelta (dyadicPerturb θ m t) := by
    rw [dyadicDelta_def, hexp', hpert_rat, hL_def]
    simpa only [hq_exp, mul_div_assoc] using
      delta_lower_of_bezout hp ha_odd hbU' ha'U' hU6 hcop_τU hU2m
  exact ⟨hR1, hb_odd.pos, hbL, hmem', hexp', hden_mul, heven_pd, hgain_eq, hdelta_lb⟩

/-! ### Lemma `lem_TD4` and the one-step inductive perturbation theorem -/

private lemma pert_agree_below_two_pow {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) (m t ℓ : ℕ)
    (hbℓ : 2 * dyadicPerturbNum θ m ≤ 2 ^ ℓ) (hℓd : ℓ ≤ dyadicPerturbExp θ m t) :
    ∀ n : ℤ, 0 ≤ n → n < (2 : ℤ) ^ (dyadicPerturbExp θ m t - ℓ) →
      twistedTerm (dyadicPerturb θ m t) n = twistedTerm θ n := by
  intro n hn0 hn
  obtain ⟨b, hb_eq⟩ : ∃ b, b = dyadicPerturbNum θ m := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, d = dyadicPerturbExp θ m t := ⟨_, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q, q = dyadicThreeDen θ := ⟨_, rfl⟩
  rw [← hb_eq] at hbℓ
  rw [← hd_eq] at hℓd hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    obtain ⟨hp, -⟩ := dyadicThreeRatSet_spec hθ
    rw [hq_eq, dyadicThreeDen_def]
    positivity
  have hshift := dyadicPerturb_eq_add hθ m t
  rw [← hb_eq, ← hd_eq, ← hq_eq] at hshift
  have hle : θ ≤ dyadicPerturb θ m t := by
    rw [hshift]
    have hnn : (0 : ℝ) ≤ (b : ℝ) / ((q : ℝ) * (2 ^ d : ℝ)) := by positivity
    linarith
  refine lem_TD2 hθ hle hn0 ?_
  rw [← hq_eq, hshift, add_sub_cancel_left]
  have hn_r : (n : ℝ) < (2 : ℝ) ^ (d - ℓ) := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - ℓ) * (2 : ℝ) ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  have hbℓ_r : 2 * (b : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hbℓ
  rw [hpow, mul_div_assoc', div_lt_div_iff₀ (by positivity) hq_pos]
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
    positivity
  · have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hb_le : (b : ℝ) ≤ (2 : ℝ) ^ ℓ := by linarith
    calc
      (n : ℝ) * (b : ℝ) * (q : ℝ) < (2 : ℝ) ^ (d - ℓ) * (b : ℝ) * (q : ℝ) := by gcongr
      _ ≤ (2 : ℝ) ^ (d - ℓ) * (2 : ℝ) ^ ℓ * (q : ℝ) := by gcongr
      _ = 1 * ((q : ℝ) * ((2 : ℝ) ^ (d - ℓ) * (2 : ℝ) ^ ℓ)) := by ring

/-- Uniform logarithmic lower-bound transfer across large perturbations `θ'_t` (`t → ∞`) when
`G(θ) > c log 2` and `(q 2^m) / 12 - h - q - 2 ≥ c log 2` (Subsection 6.3, `lem_TD4`). -/
theorem lem_TD4 {θ : ℝ} (hθ : θ ∈ dyadicThreeRatSet) {c : ℝ} (hc : 0 ≤ c) {N₀ X₀ : ℕ}
    (hG : c * Real.log 2 < dyadicGain θ)
    (hS : ∀ M : ℕ, N₀ ≤ M → c * Real.log (M : ℝ) ≤ twistedSumSix θ M)
    {m : ℕ} (hm : dyadicThreeExp θ ≤ m) (hpar : m ≡ dyadicThreeExp θ [MOD 2])
    (hm_gain : c * Real.log 2 ≤
      ((dyadicThreeDen θ : ℝ) * 2 ^ m) / 12 -
        ((dyadicThreeDen θ - dyadicThreeNum θ : ℕ) : ℝ) - (dyadicThreeDen θ : ℝ) - 2) :
    ∀ᶠ t : ℕ in atTop,
      (∀ n : ℤ, 0 ≤ n → n < (X₀ : ℤ) →
        twistedTerm (dyadicPerturb θ m t) n = twistedTerm θ n) ∧
      (∀ M : ℕ, N₀ ≤ M →
        c * Real.log (M : ℝ) ≤ twistedSumSix (dyadicPerturb θ m t) M) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨p, hp_def⟩ : ∃ p, p = dyadicThreeExp θ := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, q = dyadicThreeDen θ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = dyadicPerturbNum θ m := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = dyadicPerturbOrder θ m := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ, ℓ = b + 1 := ⟨_, rfl⟩
  have hbℓ : 2 * dyadicPerturbNum θ m ≤ 2 ^ ℓ := by
    rw [← hb_def, hℓ_def, pow_succ]
    have hlt := Nat.lt_two_pow_self (n := b)
    omega
  set B₀ : ℝ := (q : ℝ) * ((b : ℝ) + 1)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  set g : ℝ := dyadicGain θ - c * Real.log 2
  have hg : 0 < g := by simp only [g]; linarith
  set K₁ : ℝ := (p : ℝ) * dyadicGain θ + c * ((p : ℝ) + (ℓ : ℝ) + 1) * Real.log 2 +
    B₀ * (1 + (p : ℝ) + (ℓ : ℝ)) - twistedSumSix θ (2 ^ p)
  set T₀ : ℕ := max X₀ N₀ + ⌈K₁ / g⌉₊ + p + ℓ + 1
  rw [eventually_atTop]
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have ht_pos : t ∈ posNatSet := mem_posNatSet_iff.mpr (by omega)
  obtain ⟨hR1, _, hbL, hmem', hexp', _, _, hgain_eq, hdelta_lb⟩ := lem_TD3 hθ hm hpar ht_pos
  obtain ⟨d, hd_def⟩ : ∃ d, d = dyadicPerturbExp θ m t := ⟨_, rfl⟩
  rw [← hR_def] at hR1
  rw [← hb_def, ← hd_def] at hbL
  rw [← hp_def, ← hd_def] at hexp'
  have hd_formula : d = m + 2 * R * t := by rw [hd_def, dyadicPerturbExp_def, ← hR_def]
  have hdt : t ≤ d := by rw [hd_formula]; nlinarith
  have hℓd : ℓ ≤ d := by omega
  have hJp : p ≤ d - ℓ := by omega
  have hJmax : max X₀ N₀ ≤ d - ℓ := by omega
  have h2J_gt : max X₀ N₀ < 2 ^ (d - ℓ) :=
    lt_of_le_of_lt hJmax (Nat.lt_two_pow_self (n := d - ℓ))
  have hℓd' : ℓ ≤ dyadicPerturbExp θ m t := by rwa [← hd_def]
  have hagree := pert_agree_below_two_pow hθ m t ℓ hbℓ hℓd'
  rw [← hd_def] at hagree
  have hpart1 : ∀ n : ℤ, 0 ≤ n → n < (X₀ : ℤ) →
      twistedTerm (dyadicPerturb θ m t) n = twistedTerm θ n := by
    intro n hn0 hnX
    refine hagree n hn0 ?_
    have hX_lt : X₀ < 2 ^ (d - ℓ) := lt_of_le_of_lt (le_max_left X₀ N₀) h2J_gt
    have hX_z : (X₀ : ℤ) < (2 : ℤ) ^ (d - ℓ) := by exact_mod_cast hX_lt
    exact lt_trans hnX hX_z
  refine ⟨hpart1, ?_⟩
  obtain ⟨θ', hθ'_def⟩ : ∃ θ', θ' = dyadicPerturb θ m t := ⟨_, rfl⟩
  rw [← hθ'_def] at hmem' hexp' hgain_eq hdelta_lb hagree ⊢
  have hb_odd : Odd b := by
    obtain ⟨hp_pos, -⟩ := dyadicThreeRatSet_spec hθ
    have hm1 : 1 ≤ m := le_trans hp_pos hm
    rw [hb_def, dyadicPerturbNum_def]
    exact ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left _).add_one
  have hd1 : 1 ≤ d := by omega
  have hθ'_shift : θ' = θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ)) := by
    rw [hθ'_def, dyadicPerturb_eq_add hθ m t, ← hb_def, ← hd_def]
  have hD_θ' : intervalDiscrepancy θ' ≤ B₀ := by
    have hmem_shift : θ + (b : ℝ) / ((dyadicThreeDen θ : ℝ) * (2 ^ d : ℝ)) ∈ dyadicThreeRatSet := by
      rwa [← hθ'_shift]
    have htd1 := (lem_TD1 hθ hd1 hb_odd hbL hmem_shift).2
    rwa [← hθ'_shift, ← hq_def] at htd1
  have hB_nat : ∀ u v : ℕ, |∑ n ∈ Finset.Ico u v, twistedTerm θ' (n : ℤ)| ≤ B₀ := by
    intro u v
    rw [sum_Ico_nat_eq_int]
    exact (abs_sum_Ico_le_intervalDiscrepancy hmem' u v).trans hD_θ'
  have hSeq : ∀ M : ℕ, M ≤ 2 ^ (d - ℓ) → twistedSumSix θ' M = twistedSumSix θ M := by
    intro M hM
    rw [twistedSumSix_eq_twistedSum, twistedSumSix_eq_twistedSum]
    refine twistedSum_congr fun n _ hnM ↦ hagree n (Int.natCast_nonneg n) ?_
    have hn_lt : n < 2 ^ (d - ℓ) := lt_of_lt_of_le hnM hM
    exact_mod_cast hn_lt
  have hPhi : c * (((p + d : ℕ) : ℝ) + 1) * Real.log 2 + B₀ +
      ((p + ℓ : ℕ) : ℝ) * B₀ ≤
        twistedSumSix θ (2 ^ p) + ((d - ℓ - p : ℕ) : ℝ) * dyadicGain θ := by
    have hJ : K₁ / g ≤ ((d - ℓ : ℕ) : ℝ) - (p : ℝ) := by
      have h1 := Nat.le_ceil (K₁ / g)
      have h2 : ⌈K₁ / g⌉₊ + p ≤ d - ℓ := by omega
      have h2_r : ((⌈K₁ / g⌉₊ + p : ℕ) : ℝ) ≤ ((d - ℓ : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2_r
      linarith
    rw [div_le_iff₀ hg] at hJ
    have e1 : ((d - ℓ - p : ℕ) : ℝ) = ((d - ℓ : ℕ) : ℝ) - (p : ℝ) := Nat.cast_sub hJp
    have e2 : ((p + d : ℕ) : ℝ) = ((d - ℓ : ℕ) : ℝ) + (p : ℝ) + (ℓ : ℝ) := by
      rw [Nat.cast_sub hℓd]
      push_cast
      ring
    have e3 : ((p + ℓ : ℕ) : ℝ) = (p : ℝ) + (ℓ : ℝ) := by push_cast; rfl
    rw [e1, e2, e3]
    simp only [K₁, g] at hJ ⊢
    nlinarith
  have htd0_θ := (lem_TD0 hθ).2.2.2.1
  rw [← hp_def] at htd0_θ
  have hJP : d - ℓ ≤ p + d := by omega
  have hPJ : p + d - (d - ℓ) = p + ℓ := by omega
  have hcaseB : ∀ M : ℕ, 2 ^ (d - ℓ) ≤ M → M ≤ 2 ^ (p + d) →
      c * (((p + d : ℕ) : ℝ) + 1) * Real.log 2 + B₀ ≤ twistedSumSix θ' M := by
    intro M h1 h2
    have hblk := twistedSum_sub_le (fun n : ℕ ↦ twistedTerm θ' (n : ℤ)) hB_nat hJP h1 h2
    rw [← twistedSumSix_eq_twistedSum, ← twistedSumSix_eq_twistedSum, hPJ,
      hSeq _ le_rfl, htd0_θ (d - ℓ) hJp] at hblk
    have habs := neg_abs_le
      (twistedSumSix θ' M - (twistedSumSix θ (2 ^ p) + ((d - ℓ - p : ℕ) : ℝ) * dyadicGain θ))
    linarith
  intro M hM
  rcases le_or_gt M (2 ^ (d - ℓ)) with h1 | h1
  · rw [hSeq M h1]
    exact hS M hM
  rcases le_or_gt M (2 ^ (p + d)) with h2 | h2
  · have hM_lb := hcaseB M h1.le h2
    have hlog : Real.log (M : ℝ) ≤ ((p + d : ℕ) : ℝ) * Real.log 2 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have h0M : 0 < M := lt_of_le_of_lt (Nat.zero_le _) h1
        exact_mod_cast h0M
      have hle := Real.log_le_log hM_pos (by exact_mod_cast h2 : (M : ℝ) ≤ (2 : ℝ) ^ (p + d))
      rwa [Real.log_pow] at hle
    have hstep1 : c * Real.log (M : ℝ) ≤ c * (((p + d : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog hc
    nlinarith
  · have htd0_θ' := (lem_TD0 hmem').2.2.2.1
    rw [hexp'] at htd0_θ'
    have hG_θ' : c * Real.log 2 ≤ dyadicGain θ' := by
      rw [hgain_eq]
      exact hm_gain.trans hdelta_lb
    rw [twistedSumSix_eq_twistedSum]
    refine twistedSum_growth (fun n : ℕ ↦ twistedTerm θ' (n : ℤ)) hB_nat (p + d)
      (fun j hj ↦ ?_) hc hG_θ' ?_ M h2.le
    · rw [← twistedSumSix_eq_twistedSum, ← twistedSumSix_eq_twistedSum]
      exact htd0_θ' j hj
    · rw [← twistedSumSix_eq_twistedSum]
      exact hcaseB (2 ^ (p + d)) (Nat.pow_le_pow_right (by norm_num) hJP) le_rfl

end Papers.arxiv_2610_39637

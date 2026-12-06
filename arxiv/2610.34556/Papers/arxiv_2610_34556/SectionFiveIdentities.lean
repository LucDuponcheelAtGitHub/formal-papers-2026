module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Shiu, "Admissible sets of integers
   in imaginary quadratic fields of class number 1", arXiv:2610.34556,
   https://arxiv.org/abs/2610.34556. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2610_34556.QuadraticModels

import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail

/-!
# Origin Disc Lattice Counts, Hypergeometric Sums, and Mertens Subsidiary Terms

This module formalizes the exact Section 5 counts, combinatorial identities, and Mertens subsidiary
functions from Daniel Shiu's *Admissible sets of integers in imaginary quadratic fields of class
number 1* (`arXiv:2610.34556`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* **Origin disc lattice-point count**: establishes the exact origin norm-disc element count
  $1 + w \cdot \#\{I \neq 0 : \mathcal{N}I < A\}$ ($0 < A$) in principal ideal rings of integers
  with finite unit group (`card_normDiscSet_zero_eq`, `card_strictNormDisc_zero_eq`), together with
  compiling disproofs of the unshifted $w \sum_{I} 1$ formulas on `heegnerField 4`
  (`card_strictNormDisc_zero_heegner_four_ne`).
* **Hypergeometric normalization**: proves the Vandermonde identity (`hypergeometric_choose_sum`)
  and probability-mass normalization (`hypergeometric_pmf_sum_eq_one`).
* **Mertens subsidiary functions $A_K(x)$ and $F_K(x)$**: defines `shiuAdvantageA` and
  `shiuErrorF`, proves `Summable` for the infinite `tsum` in `shiuErrorF K x`
  (`summable_shiuErrorF_term`), proves both the single-factor expansion
  (`shiuErrorF_eulerFactor_eq_neg_tsum`) and the global double-series identity
  (`shiuErrorF_eq_neg_tsum`), and evaluates $A_{\mathbb{Q}(i)}(4) / \log 4 = -3/4 \neq -1/2$
  (`shiuAdvantageA_heegnerField_four_at_four`).

## Main declarations

* `Papers.arxiv_2610_34556.card_normDiscSet_zero_eq`,
  `Papers.arxiv_2610_34556.card_strictNormDisc_zero_eq`,
  `Papers.arxiv_2610_34556.card_strictNormDisc_zero_heegner_four_ne`: exact origin norm-disc
  element counts and `heegnerField 4` counterexample to the omitted-zero formula.
* `Papers.arxiv_2610_34556.hypergeometric_choose_sum`,
  `Papers.arxiv_2610_34556.hypergeometric_pmf_sum_eq_one`: Vandermonde hypergeometric sum.
* `Papers.arxiv_2610_34556.shiuAdvantageA`,
  `Papers.arxiv_2610_34556.shiuAdvantageA_eq_sum`,
  `Papers.arxiv_2610_34556.shiuErrorF`,
  `Papers.arxiv_2610_34556.summable_shiuErrorF_term`,
  `Papers.arxiv_2610_34556.shiuErrorF_eulerFactor_eq_neg_tsum`,
  `Papers.arxiv_2610_34556.shiuErrorF_eq_neg_tsum`, and
  `Papers.arxiv_2610_34556.shiuAdvantageA_heegnerField_four_at_four`: Mertens subsidiary terms,
  summability, double-series identity, and exact Table 3 evaluation at $\Delta = -4$, $x = 4$.

## Source correspondence

* Section 5 (`admissible_gauss.tex`, lines 310--365): Equation `(6)` (`\label{eq:candidates}`)
  candidate count (`card_strictNormDisc_zero_eq`), hypergeometric distribution normalization
  (`hypergeometric_choose_sum`, `hypergeometric_pmf_sum_eq_one`), Mertens error terms $F_K(x)$ and
  $A_K(x)$ (`shiuErrorF`, `summable_shiuErrorF_term`, `shiuErrorF_eq_neg_tsum`,
  `shiuAdvantageA`), and Figure 8 / Table 3 (`\label{tab:advantage}`) entry at $\Delta = -4$,
  $x = 4$ (`shiuAdvantageA_heegnerField_four_at_four`).

## Formalization notes

* Section 5 (`admissible_gauss.tex`, line 313 and line 352): in Equation `(6)` (line 313), the
  strict origin disc $\{\eta \in \mathcal{O}_K : |\mathcal{N}(\eta)| < A\}$ ($A > 0$) also contains
  $0$, giving exact count $1 + w \sum_{0 \neq I : \mathcal{N}I < A} 1$
  (`card_strictNormDisc_zero_eq`, with disproof `card_strictNormDisc_zero_heegner_four_ne`). In
  Figure 8 (line 352), the row $\Delta = -4$ lists $A_K(4) / \log 4 = -0.5$; because $2$ ramifies in
  $\mathbb{Z}[i]$ into the single prime ideal $\langle 1 + i \rangle$ of norm $2$, the exact value
  is $((\log 2)/2 - \log 4) / \log 4 = -3/4 = -0.75$ (`shiuAdvantageA_heegnerField_four_at_four`).
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2610_34556

private theorem natAbs_norm_int_unit_sec5 {K : Type*} [Field K] (u : (𝓞 K)ˣ) :
    (Algebra.norm ℤ (u : 𝓞 K)).natAbs = 1 := by
  have hmul : Algebra.norm ℤ (u : 𝓞 K) * Algebra.norm ℤ (↑u⁻¹ : 𝓞 K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have habs := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul] at habs
  exact Nat.eq_one_of_mul_eq_one_right habs

/-- Exact element count of the closed origin norm disc `normDiscSet K 0 A` in any number field `K`
whose ring of integers `𝓞 K` is a principal ideal ring with finite unit group `(𝓞 K)ˣ`: the disc
contains `0` together with `Nat.card (𝓞 K)ˣ` generators for each nonzero ideal of absolute norm at
most `A`. -/
theorem card_normDiscSet_zero_eq (K : Type*) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] [Finite (𝓞 K)ˣ] (A : ℕ) :
    Nat.card {η : 𝓞 K // (Algebra.norm ℤ η).natAbs ≤ A} =
      1 + Nat.card (𝓞 K)ˣ *
        Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ A} := by
  classical
  let Ideals := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ A}
  have hfin_set : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I ≤ A}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) A).subset fun _ hI => hI.2
  have _ : Finite Ideals := hfin_set.to_subtype
  let _ : Fintype Ideals := Fintype.ofFinite Ideals
  let _ : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
  have hgen : ∀ I : Ideals, ∃ g : 𝓞 K, Ideal.span ({g} : Set (𝓞 K)) = I.1 ∧
      g ≠ 0 ∧ (Algebra.norm ℤ g).natAbs ≤ A := by
    intro I
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I.1
    rw [Ideal.submodule_span_eq] at hg
    refine ⟨g, hg.symm, fun hg0 => I.2.1 (by simpa [hg0] using hg), ?_⟩
    rw [← Ideal.absNorm_span_singleton, ← hg]; exact I.2.2
  choose g hg_span hg_ne hg_norm using hgen
  let e : Unit ⊕ ((𝓞 K)ˣ × Ideals) ≃ {η : 𝓞 K // (Algebra.norm ℤ η).natAbs ≤ A} :=
    Equiv.ofBijective
      (Sum.elim (fun _ => ⟨0, by simp⟩)
        (fun p => ⟨(p.1 : 𝓞 K) * g p.2, by
          rw [map_mul, Int.natAbs_mul, natAbs_norm_int_unit_sec5 p.1, one_mul]
          exact hg_norm p.2⟩))
      ⟨by
        rintro (_ | ⟨u₁, I₁⟩) (_ | ⟨u₂, I₂⟩) heq
        · rfl
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at heq
          exact False.elim (mul_ne_zero u₂.ne_zero (hg_ne I₂) heq.symm)
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at heq
          exact False.elim (mul_ne_zero u₁.ne_zero (hg_ne I₁) heq)
        · simp only [Sum.elim_inr, Subtype.mk.injEq] at heq
          have hI : I₁ = I₂ := Subtype.ext (by
            rw [← hg_span I₁, ← Ideal.span_singleton_mul_left_unit u₁.isUnit, heq,
              Ideal.span_singleton_mul_left_unit u₂.isUnit, hg_span I₂])
          subst hI
          exact congrArg Sum.inr
            (Prod.ext (Units.ext (mul_right_cancel₀ (hg_ne I₁) heq)) rfl),
      fun η => by
        rcases eq_or_ne η.1 0 with h0 | hne
        · exact ⟨Sum.inl (), Subtype.ext h0.symm⟩
        · let I : Ideals := ⟨Ideal.span ({η.1} : Set (𝓞 K)),
            Ideal.span_singleton_eq_bot.not.mpr hne,
            by rw [Ideal.absNorm_span_singleton]; exact η.2⟩
          obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hg_span I)
          exact ⟨Sum.inr (u, I), Subtype.ext (by simpa [mul_comm] using hu)⟩⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_unique, Nat.card_prod]

/-- Exact element count of the strict origin norm disc `{η : 𝓞 K // |N(η)| < A}` (`0 < A`) in a
number field `K` whose ring of integers `𝓞 K` is a principal ideal ring with finite unit group:
`Nat.card {η : 𝓞 K // (Algebra.norm ℤ η).natAbs < A} = 1 + Nat.card (𝓞 K)ˣ * Nat.card {I ≠ ⊥ //
Ideal.absNorm I < A}`. -/
theorem card_strictNormDisc_zero_eq (K : Type*) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] [Finite (𝓞 K)ˣ] {A : ℕ} (hA : 0 < A) :
    Nat.card {η : 𝓞 K // (Algebra.norm ℤ η).natAbs < A} =
      1 + Nat.card (𝓞 K)ˣ *
        Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I < A} := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  have h1 : ({η : 𝓞 K // (Algebra.norm ℤ η).natAbs < B + 1}) ≃
      {η : 𝓞 K // (Algebra.norm ℤ η).natAbs ≤ B} :=
    ⟨fun η => ⟨η.1, Nat.lt_succ_iff.mp η.2⟩, fun η => ⟨η.1, Nat.lt_succ_iff.mpr η.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h2 : ({I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I < B + 1}) ≃
      {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ B} :=
    ⟨fun I => ⟨I.1, I.2.1, Nat.lt_succ_iff.mp I.2.2⟩,
      fun I => ⟨I.1, I.2.1, Nat.lt_succ_iff.mpr I.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr h1, Nat.card_congr h2, card_normDiscSet_zero_eq]

/-- Counterexample in the Gaussian field `heegnerField 4` (`w = 4`) refuting the unshifted formula
`w * #{I : Ideal (𝓞 K) // ...}` in Equation `(6)`: for every `0 < A`, the strict origin norm disc
cardinality is congruent to `1 (mod 4)` and therefore equals neither
`w * #{I ≠ ⊥ // Ideal.absNorm I < A}` nor `w * #{I // Ideal.absNorm I < A}` (both `≡ 0 (mod 4)`). -/
theorem card_strictNormDisc_zero_heegner_four_ne {A : ℕ} (hA : 0 < A) :
    Nat.card {η : 𝓞 (heegnerField 4) // (Algebra.norm ℤ η).natAbs < A} ≠
      Nat.card (𝓞 (heegnerField 4))ˣ *
        Nat.card {I : Ideal (𝓞 (heegnerField 4)) // I ≠ ⊥ ∧ Ideal.absNorm I < A} ∧
    Nat.card {η : 𝓞 (heegnerField 4) // (Algebra.norm ℤ η).natAbs < A} ≠
      Nat.card (𝓞 (heegnerField 4))ˣ *
        Nat.card {I : Ideal (𝓞 (heegnerField 4)) // Ideal.absNorm I < A} := by
  let _ : IsPrincipalIdealRing (𝓞 (heegnerField 4)) :=
    isPrincipalIdealRing_ringOfIntegers_heegnerField (Δ := 4) (by simp)
  rw [card_strictNormDisc_zero_eq (heegnerField 4) hA, card_units_heegnerField_four]
  omega

/-- Combinatorial Vandermonde identity underlying the hypergeometric distribution of admissible
residue classes: when `φ ≤ N`, the sum of `φ.choose k * (N - φ).choose (r - k)` over
`k ∈ Finset.range (r + 1)` equals `N.choose r`. -/
theorem hypergeometric_choose_sum {N φ r : ℕ} (hφ : φ ≤ N) :
    ∑ k ∈ Finset.range (r + 1), Nat.choose φ k * Nat.choose (N - φ) (r - k) = Nat.choose N r := by
  calc
    ∑ k ∈ Finset.range (r + 1), Nat.choose φ k * Nat.choose (N - φ) (r - k)
      = Nat.choose (φ + (N - φ)) r := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = Nat.choose N r := by rw [Nat.add_sub_of_le hφ]

/-- Normalization of the hypergeometric probability mass function on reduced residue classes: for
`φ ≤ N` and `r ≤ N`, the probabilities `(φ.choose k * (N - φ).choose (r - k)) / N.choose r` sum to
`1` over `k ∈ Finset.range (r + 1)`. -/
theorem hypergeometric_pmf_sum_eq_one {N φ r : ℕ} (hφ : φ ≤ N) (hr : r ≤ N) :
    ∑ k ∈ Finset.range (r + 1),
      ((Nat.choose φ k : ℝ) * (Nat.choose (N - φ) (r - k) : ℝ)) / (Nat.choose N r : ℝ) = 1 := by
  rw [← Finset.sum_div]
  have hsum : ∑ k ∈ Finset.range (r + 1),
      (Nat.choose φ k : ℝ) * (Nat.choose (N - φ) (r - k) : ℝ) = (Nat.choose N r : ℝ) := by
    exact_mod_cast hypergeometric_choose_sum hφ
  have hpos : (0 : ℝ) < (Nat.choose N r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  rw [hsum, div_self hpos.ne']

/-- For every number field `K` and bound `x : ℝ`, the subtype of nonzero prime ideals `P` of `𝓞 K`
with `(Ideal.absNorm P : ℝ) < x` is finite. -/
theorem finite_primeIdeals_absNorm_lt (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    Finite {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x} := by
  have hfin : {P : Ideal (𝓞 K) | Ideal.absNorm P ≤ Nat.ceil x}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) (Nat.ceil x)
  have hsub : {P : Ideal (𝓞 K) | P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x} ⊆
      {P : Ideal (𝓞 K) | Ideal.absNorm P ≤ Nat.ceil x} := fun _ hP => by
    have hle_real : (Ideal.absNorm _ : ℝ) ≤ (Nat.ceil x : ℝ) := hP.2.2.le.trans (Nat.le_ceil x)
    exact_mod_cast hle_real
  exact (hfin.subset hsub).to_subtype

/-- The Mertens advantage function `A_K(x)` of a number field `K`, defined as the sum over nonzero
prime ideals `P` of `𝓞 K` with `(Ideal.absNorm P : ℝ) < x` of `(log N(P)) / N(P)`, minus
`log x`. -/
noncomputable def shiuAdvantageA (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  (∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x},
    Real.log (Ideal.absNorm P.1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) - Real.log x

/-- Definitional equality for `shiuAdvantageA`. -/
theorem shiuAdvantageA_def (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    shiuAdvantageA K x =
      (∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x},
        Real.log (Ideal.absNorm P.1 : ℝ) / (Ideal.absNorm P.1 : ℝ)) - Real.log x := by
  rfl

/-- Explicit `Finset` evaluation formula for `shiuAdvantageA K x`. -/
theorem shiuAdvantageA_eq_sum {K : Type*} [Field K] [NumberField K] (x : ℝ)
    (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ P : Ideal (𝓞 K), P ∈ s ↔ P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x) :
    shiuAdvantageA K x =
      (∑ P ∈ s, Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)) - Real.log x := by
  classical
  let Sub := {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < x}
  let e : Sub ≃ {P // P ∈ s} :=
    ⟨fun P => ⟨P.1, (hs P.1).mpr P.2⟩, fun P => ⟨P.1, (hs P.1).mp P.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype Sub := Fintype.ofEquiv {P // P ∈ s} e.symm
  rw [shiuAdvantageA_def, tsum_fintype]
  congr 1
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The Mertens higher-power tail function `F_K(x)` of a number field `K`, defined as the sum over
nonzero prime ideals `P` of `𝓞 K` with `x < (Ideal.absNorm P : ℝ)` of
`1 / N(P) + log (1 - 1 / N(P))`. -/
noncomputable def shiuErrorF (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)},
    (1 / (Ideal.absNorm P.1 : ℝ) + Real.log (1 - 1 / (Ideal.absNorm P.1 : ℝ)))

/-- Definitional equality for `shiuErrorF`. -/
theorem shiuErrorF_def (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    shiuErrorF K x =
      ∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)},
        (1 / (Ideal.absNorm P.1 : ℝ) + Real.log (1 - 1 / (Ideal.absNorm P.1 : ℝ))) := by
  rfl

/-- Summability of the infinite prime-ideal series defining `shiuErrorF K x`, deduced from
`TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow` at `s = 1`. -/
theorem summable_shiuErrorF_term (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    Summable fun P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)} =>
      1 / (Ideal.absNorm P.1 : ℝ) + Real.log (1 - 1 / (Ideal.absNorm P.1 : ℝ)) := by
  let f : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)} →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    fun P => ⟨P.1, P.2.2.1, P.2.1⟩
  have hf_inj : Function.Injective f := fun P Q h => by
    have h' := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
    exact Subtype.ext h'
  have hsum := (TauCeti.summable_neg_log_one_sub_sub_absNorm_rpow (K := K) (s := 1)
    (by norm_num)).comp_injective hf_inj
  have hneg := hsum.neg
  refine hneg.congr fun P => ?_
  simp only [Function.comp_apply, f, Real.rpow_neg_one, one_div]
  ring

private theorem two_le_absNorm_of_ne_bot_isPrime {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) (hPrime : P.IsPrime) :
    (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
  have _ : P.IsMaximal := hPrime.isMaximal hP
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have h2 : 2 ≤ Ideal.absNorm P := by
    rw [hnorm]
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  exact_mod_cast h2

/-- Euler-factor logarithmic power-series expansion for each summand of `shiuErrorF`: for every
real `N ≥ 2`, `1 / N + log (1 - 1 / N) = - ∑'_{n=0}^∞ 1 / ((n + 2) * N ^ (n + 2))`. -/
theorem shiuErrorF_eulerFactor_eq_neg_tsum {N : ℝ} (hN : 2 ≤ N) :
    1 / N + Real.log (1 - 1 / N) =
      -∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) * N ^ (n + 2)) := by
  have hN_pos : 0 < N := by linarith
  have habs : |(1 / N : ℝ)| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hN_pos), div_lt_one hN_pos]; linarith
  have hshift := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one habs)
  simp only [Finset.sum_range_one, zero_add, pow_one] at hshift
  have htsum := hshift.tsum_eq
  have hcongr : (∑' b : ℕ, (1 / N) ^ (b + 1 + 1) / (((b + 1 : ℕ) : ℝ) + 1)) =
      ∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) * N ^ (n + 2)) := tsum_congr fun n => by
    have hn2 : n + 1 + 1 = n + 2 := rfl
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hn2, one_div_pow, div_div, mul_comm (N ^ (n + 2))]
  rw [hcongr] at htsum
  have h0 : (1 / N) / ((0 : ℕ) + 1 : ℝ) = 1 / N := by norm_num
  linarith

/-- Global double-series identity for `shiuErrorF K x`:
`shiuErrorF K x = - ∑'_{P : N(P) > x} ∑'_{n=0}^∞ 1 / ((n + 2) * N(P) ^ (n + 2))`. -/
theorem shiuErrorF_eq_neg_tsum (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    shiuErrorF K x =
      -∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)},
        ∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) * (Ideal.absNorm P.1 : ℝ) ^ (n + 2)) := by
  rw [shiuErrorF_def]
  have hcongr :
      (∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)},
        (1 / (Ideal.absNorm P.1 : ℝ) + Real.log (1 - 1 / (Ideal.absNorm P.1 : ℝ)))) =
      ∑' P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime ∧ x < (Ideal.absNorm P : ℝ)},
        -(∑' n : ℕ, 1 / (((n + 2 : ℕ) : ℝ) * (Ideal.absNorm P.1 : ℝ) ^ (n + 2))) :=
    tsum_congr fun P =>
      shiuErrorF_eulerFactor_eq_neg_tsum (two_le_absNorm_of_ne_bot_isPrime P.2.1 P.2.2.1)
  rw [hcongr, tsum_neg]

/-- Exact evaluation of `A_K(4) / log 4` for the Gaussian field `heegnerField 4` (`ℚ(i)`): because
`2` ramifies into the single prime ideal `⟨1 + i⟩` of norm `2` and `3` is inert of norm `9 > 4`,
`shiuAdvantageA (heegnerField 4) 4 / Real.log 4 = -3 / 4` (and in particular `≠ -1 / 2`). -/
theorem shiuAdvantageA_heegnerField_four_at_four :
    shiuAdvantageA (heegnerField 4) 4 / Real.log 4 = -3 / 4 ∧
      shiuAdvantageA (heegnerField 4) 4 / Real.log 4 ≠ -1 / 2 := by
  classical
  let e := ringOfIntegersFourEquivGaussianInt
  let π₂ : 𝓞 (heegnerField 4) := e.symm ⟨1, 1⟩
  let P₂ : Ideal (𝓞 (heegnerField 4)) := Ideal.span ({π₂} : Set (𝓞 (heegnerField 4)))
  have hnorm_π₂ : (Algebra.norm ℤ π₂).natAbs = 2 := by
    dsimp only [π₂, e]; rw [norm_ringOfIntegersFourEquivGaussianInt_symm]; decide
  have hpr_π₂ : Prime π₂ :=
    NumberField.RingOfIntegers.prime_of_natPrime_natAbs_norm (hnorm_π₂.symm ▸ Nat.prime_two)
  have hP₂_ne : P₂ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpr_π₂.ne_zero
  have hP₂_prime : P₂.IsPrime := (Ideal.span_singleton_prime hpr_π₂.ne_zero).mpr hpr_π₂
  have hP₂_norm : Ideal.absNorm P₂ = 2 := by
    dsimp only [P₂]; rw [Ideal.absNorm_span_singleton, hnorm_π₂]
  have hunique : ∀ P : Ideal (𝓞 (heegnerField 4)),
      P ∈ ({P₂} : Finset (Ideal (𝓞 (heegnerField 4)))) ↔
        P ≠ ⊥ ∧ P.IsPrime ∧ (Ideal.absNorm P : ℝ) < 4 := by
    intro P
    rw [Finset.mem_singleton]
    refine ⟨fun h => by subst h; exact ⟨hP₂_ne, hP₂_prime, by rw [hP₂_norm]; norm_num⟩, ?_⟩
    rintro ⟨hP_ne, hP_pr, hP_lt⟩
    obtain ⟨π, hπ⟩ :=
      (isPrincipalIdealRing_ringOfIntegers_heegnerField (Δ := 4) (by simp)).principal P
    rw [Ideal.submodule_span_eq] at hπ
    have hπ0 : π ≠ 0 := by rintro rfl; exact hP_ne (by simpa using hπ)
    have hpr_π : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ hP_pr)
    have hlt_nat : (Algebra.norm ℤ π).natAbs < 4 := by
      rw [hπ, Ideal.absNorm_span_singleton] at hP_lt; exact_mod_cast hP_lt
    have hge_two : 2 ≤ (Algebra.norm ℤ π).natAbs := by
      have hnu : ¬ IsUnit π := hpr_π.not_isUnit
      rw [isUnit_iff_natAbs_norm_eq_one_of_discr_neg (finrank_heegnerField 4)
        (discr_heegnerField_neg (by simp))] at hnu
      have hne0 := Int.natAbs_ne_zero.mpr ((norm_int_eq_zero_iff π).not.mpr hπ0)
      omega
    let z : GaussianInt := e π
    have hqz : z.re ^ 2 + z.im ^ 2 = Algebra.norm ℤ π := by
      simpa [z, e] using (norm_ringOfIntegersFourEquivGaussianInt_symm (e π)).symm
    have hnn : 0 ≤ Algebra.norm ℤ π := by rw [← hqz]; positivity
    have hz_bounds : 2 ≤ z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 ≤ 3 := by omega
    have ha : -1 ≤ z.re ∧ z.re ≤ 1 :=
      ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
    have hb : -1 ≤ z.im ∧ z.im ≤ 1 :=
      ⟨by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩
    have ha_cases : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
    have hb_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
    have hdvd_z : (⟨1, 1⟩ : GaussianInt) ∣ z := by
      refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
      rcases ha_cases with ha1 | ha0 | ha1 <;> rcases hb_cases with hb1 | hb0 | hb1
      · ext <;> simp [ha1, hb1]
      · exfalso; rw [ha1, hb0] at hz_bounds; omega
      · ext <;> simp [ha1, hb1]
      · exfalso; rw [ha0, hb1] at hz_bounds; omega
      · exfalso; rw [ha0, hb0] at hz_bounds; omega
      · exfalso; rw [ha0, hb1] at hz_bounds; omega
      · ext <;> simp [ha1, hb1]
      · exfalso; rw [ha1, hb0] at hz_bounds; omega
      · ext <;> simp [ha1, hb1]
    obtain ⟨c, hc⟩ := hdvd_z
    have hdvd_π : π₂ ∣ π := ⟨e.symm c, by simpa [π₂, z, map_mul] using congrArg e.symm hc⟩
    have hle_ideal : P ≤ P₂ := by
      rw [hπ, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]; exact hdvd_π
    exact (hP_pr.isMaximal hP_ne).eq_of_le hP₂_prime.ne_top hle_ideal
  have heval : shiuAdvantageA (heegnerField 4) 4 / Real.log 4 = -3 / 4 := by
    rw [shiuAdvantageA_eq_sum 4 {P₂} hunique, Finset.sum_singleton, hP₂_norm]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    rw [hlog4]
    field_simp [hlog2_ne]
    ring
  exact ⟨heval, by rw [heval]; norm_num⟩

end Papers.arxiv_2610_34556

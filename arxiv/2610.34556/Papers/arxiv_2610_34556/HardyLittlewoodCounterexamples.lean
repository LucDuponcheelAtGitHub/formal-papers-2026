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

public import PaperLib.NumberTheory.BoundedPrimeGaps.NumberFieldAdmissible
public import Papers.arxiv_2610_34556.QuadraticModels

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Counterexamples to the Extended Second Hardy–Littlewood Conjecture

This module formalizes the number-field second Hardy–Littlewood results and small-disc
admissible-set verifications and obstructions from Sections 1 and 4 of Daniel Shiu's *Admissible
sets of integers in imaginary quadratic fields of class number 1* (`arXiv:2610.34556`), strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* **Extended second Hardy–Littlewood conjecture and Hensley–Richards bridge**: defines
  `ExtendedSecondHardyLittlewood K` asserting that whenever $\pi(0, A) > 0$, every closed norm disc
  of radius $A$ centred at $\xi \in \mathcal{O}_K$ satisfies $\pi(\xi, A) \le \pi(0, A)$, proves
  refutation from an explicit witness (`not_extendedSecondHardyLittlewood_of_witness`), and proves
  conditional incompatibility with `NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture K`
  whenever an ideal-admissible subset of the origin norm disc has cardinality exceeding $\pi(0, A)$
  (`not_extendedSecondHardyLittlewood_of_isIdealAdmissible_of_firstHL`).
* **Explicit small-disc admissible sets and unconditional counterexamples**: verifies ideal
  admissibility and closed-norm-disc containment for Shiu's dense admissible sets across all eight
  imaginary quadratic fields $\mathbb{Q}(\sqrt{-\Delta})$ with
  $\Delta \in \{3, 4, 7, 8, 19, 43, 67, 163\}$, evaluates $\pi(0, A_0)$ and $\pi(\xi, A_0)$ at the
  explicit shifts $\xi$, and proves Shiu's unconditional refutation across all eight fields
  (`theorem_three`).
* **Generator-sign discrepancy at $\Delta = 7$ and small-disc obstruction at $\Delta = 11$**:
  documents and proves that under the $(+)$-generator $\beta_7 = (1 + \sqrt{-7})/2$ written in
  earlier paragraphs of Section 4, $5 + 4\beta_7$ has composite norm $77$ and $3 + 2\beta_7$ lies
  at norm distance $16 > 8$ (`delta_seven_plus_sign_erratum`), whereas under
  $\alpha_7 = (-1 + \sqrt{-7})/2$ (`shiuOrder 7`) all seven shifted elements lie in the radius-$8$
  disc and are prime; and proves exhaustively that in $\mathbb{Q}(\sqrt{-11})$ for
  $A_0 \in \{3, 4, 5\}$, every ideal-admissible subset of the origin norm disc has cardinality
  strictly smaller than $\pi(0, A_0)$ (`delta_eleven_no_dense_admissible`).

## Main declarations

* `Papers.arxiv_2610_34556.ExtendedSecondHardyLittlewood`,
  `Papers.arxiv_2610_34556.extendedSecondHardyLittlewood_def`,
  `Papers.arxiv_2610_34556.extendedSecondHardyLittlewood_iff`,
  `Papers.arxiv_2610_34556.not_extendedSecondHardyLittlewood_of_witness`,
  `Papers.arxiv_2610_34556.not_extendedSecondHardyLittlewood_of_isIdealAdmissible_of_firstHL`:
  the extended second Hardy–Littlewood conjecture predicate and its unconditional and
  Hensley–Richards refutation principles.
* `Papers.arxiv_2610_34556.admissibleDiscSetThree`,
  `Papers.arxiv_2610_34556.admissibleDiscSetFour`,
  `Papers.arxiv_2610_34556.admissibleDiscSetSeven`,
  `Papers.arxiv_2610_34556.admissibleDiscSetEight`,
  `Papers.arxiv_2610_34556.admissibleDiscSetNineteen`,
  `Papers.arxiv_2610_34556.admissibleDiscSetLargeOdd`: explicit ideal-admissible sets inside small
  norm discs for $\Delta \in \{3, 4, 7, 8, 19, 43, 67, 163\}$ together with definitional and
  membership characterizations.
* `Papers.arxiv_2610_34556.theorem_three`: unconditional refutation of
  `ExtendedSecondHardyLittlewood (heegnerField Δ)` for all
  $\Delta \in \{3, 4, 7, 8, 19, 43, 67, 163\}$.
* `Papers.arxiv_2610_34556.delta_seven_plus_sign_erratum` and
  `Papers.arxiv_2610_34556.delta_eleven_no_dense_admissible`: generator-sign verification for
  $\Delta = 7$ and exhaustive small-disc admissibility upper bounds for $\Delta = 11$.

## Source correspondence

* Section 1 (`admissible_gauss.tex`, lines 102--123): Equation `(3)` (`\label{eq:ghl2}`,
  `ExtendedSecondHardyLittlewood`), Hensley–Richards incompatibility
  (`not_extendedSecondHardyLittlewood_of_isIdealAdmissible_of_firstHL`), and Theorem 3
  (`theorem_three`).
* Section 4 (`admissible_gauss.tex`, lines 288--306): explicit admissible sets and prime-capturing
  shifts for $\Delta = 163, 67, 43, 19, 8, 7, 4, 3$, and small-disc analysis for $\Delta = 11$ at
  $A_0 \in \{3, 4, 5\}$ (`delta_eleven_no_dense_admissible`).

## Formalization notes

* Section 4 (`admissible_gauss.tex`, lines 291--297 vs. line 301): lines 291--297 write
  $\alpha_\Delta = (1 + \sqrt{-\Delta})/2$ for $\Delta \in \{163, 67, 43, 19, 11\}$, whereas
  line 301 uses $\alpha_7$ without redefining the sign. Under $\beta_7 = (1 + \sqrt{-7})/2$
  (`delta_seven_plus_sign_erratum`), $\mathcal{N}(5 + 4\beta_7) = 77$ is composite and
  $\mathcal{N}((3 + 2\beta_7) - (5 + 4\beta_7)) = 16 > 8$; under the $(-)$-generator
  $\alpha_7 = (-1 + \sqrt{-7})/2$ (`shiuOrder 7`, matching Theorem 1 line 88 and Appendix A
  lines 450--462), $\pi(5 + 4\alpha_7, 8) = 7 > 6 = \pi(0, 8)$.
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2610_34556

/-! ### 1. Extended Second Hardy–Littlewood Conjecture and Hensley–Richards Bridge -/

/-- The extended second Hardy–Littlewood conjecture for a field `K`: for every norm radius `A : ℕ`
such that the closed norm disc of radius `A` around `0` contains at least one prime element
(`0 < discPrimeCount K 0 A`), every closed norm disc of radius `A` centred at `ξ : 𝓞 K` contains at
most `discPrimeCount K 0 A` prime elements. -/
def ExtendedSecondHardyLittlewood (K : Type*) [Field K] : Prop :=
  ∀ A : ℕ, 0 < discPrimeCount K 0 A → ∀ ξ : 𝓞 K, discPrimeCount K ξ A ≤ discPrimeCount K 0 A

/-- Definitional equality for `ExtendedSecondHardyLittlewood`. -/
theorem extendedSecondHardyLittlewood_def (K : Type*) [Field K] :
    ExtendedSecondHardyLittlewood K =
      (∀ A : ℕ, 0 < discPrimeCount K 0 A →
        ∀ ξ : 𝓞 K, discPrimeCount K ξ A ≤ discPrimeCount K 0 A) := by
  rfl

/-- Unfolding characterization of `ExtendedSecondHardyLittlewood`. -/
@[grind =]
theorem extendedSecondHardyLittlewood_iff {K : Type*} [Field K] :
    ExtendedSecondHardyLittlewood K ↔
      ∀ A : ℕ, 0 < discPrimeCount K 0 A →
        ∀ ξ : 𝓞 K, discPrimeCount K ξ A ≤ discPrimeCount K 0 A := by
  rfl

/-- Explicit-witness refutation of `ExtendedSecondHardyLittlewood K`: if `0 < discPrimeCount K 0 A`
and `discPrimeCount K 0 A < discPrimeCount K ξ A` for some `ξ : 𝓞 K`, then
`¬ ExtendedSecondHardyLittlewood K`. -/
theorem not_extendedSecondHardyLittlewood_of_witness {K : Type*} [Field K] {A : ℕ} {ξ : 𝓞 K}
    (hpos : 0 < discPrimeCount K 0 A) (hlt : discPrimeCount K 0 A < discPrimeCount K ξ A) :
    ¬ ExtendedSecondHardyLittlewood K :=
  fun h => (h A hpos ξ).not_gt hlt

private theorem natAbs_norm_int_unit {K : Type*} [Field K] (u : (𝓞 K)ˣ) :
    (Algebra.norm ℤ (u : 𝓞 K)).natAbs = 1 := by
  have hmul : Algebra.norm ℤ (u : 𝓞 K) * Algebra.norm ℤ (↑u⁻¹ : 𝓞 K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have habs := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul] at habs
  exact Nat.eq_one_of_mul_eq_one_right habs

private theorem finite_units_of_discPrimeCount_zero_pos {K : Type*} [Field K] {A : ℕ}
    (hpos : 0 < discPrimeCount K 0 A) :
    Finite (𝓞 K)ˣ := by
  rw [discPrimeCount_def] at hpos
  let S0 := {η : 𝓞 K // (Algebra.norm ℤ (η - 0)).natAbs ≤ A ∧ Prime η}
  have _ : Finite S0 := Nat.finite_of_card_ne_zero hpos.ne'
  have hne : Nonempty S0 := by
    by_contra hemp
    have hisEmpty : IsEmpty S0 := not_nonempty_iff.mp hemp
    exact hpos.ne' (@Nat.card_of_isEmpty S0 hisEmpty)
  obtain ⟨⟨π₀, hnorm₀, hpr₀⟩⟩ := hne
  rw [sub_zero] at hnorm₀
  refine Finite.of_injective (fun u : (𝓞 K)ˣ => (⟨(u : 𝓞 K) * π₀, ?_⟩ : S0)) ?_
  · have hassoc : Associated π₀ ((u : 𝓞 K) * π₀) := ⟨u, mul_comm π₀ (u : 𝓞 K)⟩
    refine ⟨?_, hassoc.prime_iff.mp hpr₀⟩
    rw [sub_zero, map_mul, Int.natAbs_mul, natAbs_norm_int_unit u, one_mul]
    exact hnorm₀
  · intro u₁ u₂ heq
    simp only [Subtype.mk.injEq] at heq
    exact Units.ext (mul_right_cancel₀ hpr₀.ne_zero heq)

private theorem finite_normDiscSet_of_finite_units {K : Type*} [Field K] [NumberField K]
    [Finite (𝓞 K)ˣ] (ξ : 𝓞 K) (A : ℕ) :
    (normDiscSet K ξ A).Finite := by
  classical
  have hfin_ideals : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ A}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) A
  let P0 := {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ A ∧ ∃ g : 𝓞 K, Ideal.span ({g} : Set (𝓞 K)) = I}
  have hfin_P0 : P0.Finite := hfin_ideals.subset fun _ hI => hI.1
  choose g hg using fun I : P0 => I.2.2
  let _ : Fintype P0 := hfin_P0.fintype
  let _ : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
  let cover : Set (𝓞 K) :=
    insert ξ ((Set.univ : Set ((𝓞 K)ˣ × P0)).image fun p => (p.1 : 𝓞 K) * g p.2 + ξ)
  have hcover_fin : cover.Finite :=
    ((Set.finite_univ : (Set.univ : Set ((𝓞 K)ˣ × P0)).Finite).image _).insert ξ
  refine hcover_fin.subset fun η hη => ?_
  have hη_le : (Algebra.norm ℤ (η - ξ)).natAbs ≤ A := mem_normDiscSet_iff.mp hη
  rcases eq_or_ne (η - ξ) 0 with h0 | hne
  · exact Or.inl (sub_eq_zero.mp h0)
  · right
    let I₀ : P0 := ⟨Ideal.span ({η - ξ} : Set (𝓞 K)),
      ⟨by rw [Ideal.absNorm_span_singleton]; exact hη_le, ⟨η - ξ, rfl⟩⟩⟩
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hg I₀)
    exact ⟨(u, I₀), Set.mem_univ _, by dsimp only; rw [mul_comm, hu, sub_add_cancel]⟩

/-- **Hensley–Richards incompatibility for number fields**: if a number field `K` satisfies
`FirstHardyLittlewoodConjecture K` and admits an ideal-admissible finite subset `H ⊆ 𝓞 K` contained
in the closed norm disc `normDiscSet K 0 A` with `0 < discPrimeCount K 0 A < H.card`, then
`¬ ExtendedSecondHardyLittlewood K`. -/
theorem not_extendedSecondHardyLittlewood_of_isIdealAdmissible_of_firstHL
    {K : Type*} [Field K] [NumberField K]
    (hHL1 : NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture K)
    {H : Finset (𝓞 K)} {A : ℕ}
    (hAdm : NumberField.RingOfIntegers.IsIdealAdmissible H)
    (hsub : (↑H : Set (𝓞 K)) ⊆ normDiscSet K 0 A)
    (hpos : 0 < discPrimeCount K 0 A)
    (hlt : discPrimeCount K 0 A < H.card) :
    ¬ ExtendedSecondHardyLittlewood K := by
  have _ : Finite (𝓞 K)ˣ := finite_units_of_discPrimeCount_zero_pos hpos
  obtain ⟨ξ, hξ⟩ := (hHL1 H hAdm).nonempty
  have hfin_disc : (normDiscSet K ξ A).Finite := finite_normDiscSet_of_finite_units ξ A
  have hsub_disc : {η : 𝓞 K | (Algebra.norm ℤ (η - ξ)).natAbs ≤ A ∧ Prime η} ⊆
      normDiscSet K ξ A := fun _ hη => mem_normDiscSet_iff.mpr hη.1
  let Target := {η : 𝓞 K // (Algebra.norm ℤ (η - ξ)).natAbs ≤ A ∧ Prime η}
  have _ : Finite Target := (hfin_disc.subset hsub_disc).to_subtype
  have hcard_le : H.card ≤ discPrimeCount K ξ A := by
    rw [discPrimeCount_def, ← Nat.card_eq_finsetCard H]
    refine Nat.card_le_card_of_injective (fun h : H => (⟨ξ + h.1, ?_⟩ : Target)) ?_
    · have hh_disc := mem_normDiscSet_iff.mp (hsub h.2)
      rw [sub_zero] at hh_disc
      exact ⟨by simpa [add_sub_cancel_left] using hh_disc, hξ h.1 h.2⟩
    · intro h₁ h₂ heq
      simp only [Subtype.mk.injEq] at heq
      exact Subtype.ext (add_left_cancel heq)
  exact not_extendedSecondHardyLittlewood_of_witness hpos (hlt.trans_le hcard_le)

/-! ### 2. Shallow-Depth Integer Coordinate Engine for Primality and Admissibility -/

private def localSqrtLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if (k + 1) * (k + 1) ≤ n then localSqrtLoop n fuel (k + 1) else k

private def localSqrt (n : ℕ) : ℕ :=
  localSqrtLoop n n 0

private theorem localSqrtLoop_sq (p : ℕ) :
    ∀ fuel k : ℕ, k ≤ p → p ≤ k + fuel → localSqrtLoop (p * p) fuel k = p
  | 0, k, hkp, hpk => by dsimp [localSqrtLoop]; omega
  | fuel + 1, k, hkp, hpk => by
    unfold localSqrtLoop
    split_ifs with hle
    · rcases eq_or_lt_of_le hkp with rfl | hlt
      · exfalso; nlinarith
      · exact localSqrtLoop_sq p fuel (k + 1) hlt (by omega)
    · rcases eq_or_lt_of_le hkp with rfl | hlt
      · rfl
      · exfalso; exact hle (Nat.mul_le_mul hlt hlt)

private theorem localSqrt_sq (p : ℕ) : localSqrt (p * p) = p := by
  refine localSqrtLoop_sq p (p * p) 0 (Nat.zero_le p) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · nlinarith [Nat.pos_of_ne_zero hp]

private def noDivLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if d * d ≤ n then !decide (d ∣ n) && noDivLoop n fuel (d + 1) else true

private theorem noDivLoop_eq_true_iff (n : ℕ) :
    ∀ fuel d : ℕ, (∀ m : ℕ, m * m ≤ n → m < d + fuel) →
      (noDivLoop n fuel d = true ↔ ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ (m ∣ n))
  | 0, d, hbound => by
    dsimp [noDivLoop]
    refine ⟨fun _ m hdm hsq => ?_, fun _ => rfl⟩
    have hlt := hbound m hsq
    omega
  | fuel + 1, d, hbound => by
    unfold noDivLoop
    split_ifs with hdd
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [noDivLoop_eq_true_iff n fuel (d + 1) (fun m hm => by have := hbound m hm; omega)]
      exact ⟨fun ⟨hnd, hrest⟩ m hdm hsq => by
          rcases eq_or_lt_of_le hdm with rfl | hlt
          · exact hnd
          · exact hrest m hlt hsq,
        fun hall => ⟨hall d le_rfl hdd, fun m hm hsq => hall m (by omega) hsq⟩⟩
    · refine ⟨fun _ m hdm hsq => ?_, fun _ => rfl⟩
      exact False.elim (hdd (le_trans (Nat.mul_le_mul hdm hdm) hsq))

private def localNatPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivLoop n n 2

private theorem localNatPrime_eq_true_iff (n : ℕ) :
    localNatPrime n = true ↔ Nat.Prime n := by
  simp only [localNatPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [noDivLoop_eq_true_iff n n 2 (fun m hm => by
    rcases eq_or_ne m 0 with rfl | hm0
    · omega
    · have := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hm0); omega)]
  refine ⟨fun ⟨hn2, hnodiv⟩ => ?_, fun hp => ⟨hp.two_le, fun m hm2 hsq hdvd => ?_⟩⟩
  · by_contra hnp
    have hmf_pr : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hmf_sq : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    exact hnodiv (Nat.minFac n) hmf_pr.two_le hmf_sq (Nat.minFac_dvd n)
  · rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl
    · omega
    · have := hp.two_le; nlinarith

private def rangeInt (lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => lo :: rangeInt (lo + 1) n

private theorem mem_rangeInt {lo x : ℤ} {n : ℕ} :
    x ∈ rangeInt lo n ↔ lo ≤ x ∧ x < lo + (n : ℤ) := by
  induction n generalizing lo with
  | zero => simp [rangeInt]
  | succ n ih => simp only [rangeInt, List.mem_cons, ih]; omega

private theorem nodup_rangeInt (lo : ℤ) (n : ℕ) : (rangeInt lo n).Nodup := by
  induction n generalizing lo with
  | zero => simp [rangeInt]
  | succ n ih =>
    simp only [rangeInt, List.nodup_cons, mem_rangeInt]
    exact ⟨by omega, ih (lo + 1)⟩

private theorem nodup_productList {xs ys : List ℤ} (hxs : xs.Nodup) (hys : ys.Nodup) :
    (xs.flatMap fun a => ys.map fun b => (a, b)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs'⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hys.map fun _ _ h => (Prod.mk.inj h).2, ih hxs', fun p hp1 q hq heq => ?_⟩
    subst heq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨a', ha', hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨_, _, heq'⟩ := List.mem_map.mp hq'
    exact ha ((Prod.mk.inj heq').1 ▸ ha')

private def rectList (cRe cIm : ℤ) (R S : ℕ) : List (ℤ × ℤ) :=
  (rangeInt (cRe - (R : ℤ)) (2 * R + 1)).flatMap fun a =>
    (rangeInt (cIm - (S : ℤ)) (2 * S + 1)).map fun b => (a, b)

private theorem nodup_rectList (cRe cIm : ℤ) (R S : ℕ) :
    (rectList cRe cIm R S).Nodup :=
  nodup_productList (nodup_rangeInt _ _) (nodup_rangeInt _ _)

private theorem mem_rectList {cRe cIm : ℤ} {R S : ℕ} {p : ℤ × ℤ}
    (hRe : |p.1 - cRe| ≤ (R : ℤ)) (hIm : |p.2 - cIm| ≤ (S : ℤ)) :
    p ∈ rectList cRe cIm R S := by
  rw [abs_le] at hRe hIm
  simp only [rectList, List.mem_flatMap, List.mem_map, mem_rangeInt]
  exact ⟨p.1, ⟨by omega, by omega⟩, p.2, ⟨by omega, by omega⟩, Prod.ext rfl rfl⟩

private def boxAll2D (R S : ℕ) (f : ℤ → ℤ → Bool) : Bool :=
  (rangeInt (-(R : ℤ)) (2 * R + 1)).all fun a =>
    (rangeInt (-(S : ℤ)) (2 * S + 1)).all fun b => f a b

private theorem boxAll2D_eq_true_iff {R S : ℕ} {f : ℤ → ℤ → Bool} :
    boxAll2D R S f = true ↔
      ∀ a b : ℤ, |a| ≤ (R : ℤ) → |b| ≤ (S : ℤ) → f a b = true := by
  simp only [boxAll2D, List.all_eq_true, mem_rangeInt, abs_le]
  exact ⟨fun h a b ha hb => h a ⟨by omega, by omega⟩ b ⟨by omega, by omega⟩,
    fun h a ha b hb => h a b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩

private def quadForm (bCoeff aCoeff x y : ℤ) : ℤ :=
  x * x + bCoeff * x * y + aCoeff * y * y

private def isPrimeCoord (bCoeff aCoeff : ℤ) (rScale : ℕ) (x y : ℤ) : Bool :=
  let n := (quadForm bCoeff aCoeff x y).natAbs
  localNatPrime n ||
    (let p := localSqrt n
     decide (p * p = n) && localNatPrime p &&
       boxAll2D (rScale * p + 1) (p + 1) fun u v =>
         !decide ((quadForm bCoeff aCoeff u v).natAbs = p))

private def discCoordCount (bCoeff aCoeff : ℤ) (rScale : ℕ) (cRe cIm : ℤ) (A : ℕ) : ℕ :=
  ((rectList cRe cIm (rScale * A + 1) (A + 1)).filter fun p =>
    decide (quadForm bCoeff aCoeff (p.1 - cRe) (p.2 - cIm) ≤ (A : ℤ)) &&
      isPrimeCoord bCoeff aCoeff rScale p.1 p.2).length

private structure CoordModel (K : Type*) [Field K] [NumberField K]
    (bCoeff aCoeff : ℤ) (rScale : ℕ) where
  hK : Module.finrank ℚ K = 2
  hD : NumberField.discr K < 0
  hcls : NumberField.classNumber K = 1
  toCoord : 𝓞 K ≃ (ℤ × ℤ)
  hsub : ∀ η₁ η₂ : 𝓞 K,
    toCoord (η₁ - η₂) = ((toCoord η₁).1 - (toCoord η₂).1, (toCoord η₁).2 - (toCoord η₂).2)
  hmul : ∀ η₁ η₂ : 𝓞 K,
    toCoord (η₁ * η₂) =
      ((toCoord η₁).1 * (toCoord η₂).1 - aCoeff * (toCoord η₁).2 * (toCoord η₂).2,
       (toCoord η₁).1 * (toCoord η₂).2 + (toCoord η₁).2 * (toCoord η₂).1 +
         bCoeff * (toCoord η₁).2 * (toCoord η₂).2)
  hq_norm : ∀ p : ℤ × ℤ, Algebra.norm ℤ (toCoord.symm p) = quadForm bCoeff aCoeff p.1 p.2
  hq_nonneg : ∀ x y : ℤ, 0 ≤ quadForm bCoeff aCoeff x y
  hbox : ∀ {x y : ℤ} {B : ℕ}, quadForm bCoeff aCoeff x y ≤ (B : ℤ) →
    |x| ≤ ((rScale * B + 1 : ℕ) : ℤ) ∧ |y| ≤ ((B + 1 : ℕ) : ℤ)

private theorem CoordModel.isPrimeCoord_iff {K : Type*} [Field K] [NumberField K]
    {bCoeff aCoeff : ℤ} {rScale : ℕ} (M : CoordModel K bCoeff aCoeff rScale) (p : ℤ × ℤ) :
    isPrimeCoord bCoeff aCoeff rScale p.1 p.2 = true ↔ Prime (M.toCoord.symm p) := by
  rw [prime_iff_norm_prime_or_sq_of_classNumber_eq_one M.hK M.hD M.hcls, M.hq_norm]
  simp only [isPrimeCoord, Bool.or_eq_true, Bool.and_eq_true, localNatPrime_eq_true_iff,
    boxAll2D_eq_true_iff, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨hsq, hp⟩, hall⟩
    refine ⟨localSqrt (quadForm bCoeff aCoeff p.1 p.2).natAbs, hp, by rw [sq, hsq], fun y hy => ?_⟩
    let w := M.toCoord y
    have hw_eq : (quadForm bCoeff aCoeff w.1 w.2).natAbs =
        localSqrt (quadForm bCoeff aCoeff p.1 p.2).natAbs := by
      have := M.hq_norm w
      rwa [M.toCoord.symm_apply_apply] at this ▸ hy
    have habs := Int.natAbs_of_nonneg (M.hq_nonneg w.1 w.2)
    have hq_le : quadForm bCoeff aCoeff w.1 w.2 ≤
        (localSqrt (quadForm bCoeff aCoeff p.1 p.2).natAbs : ℤ) := by
      rw [← habs, hw_eq]
    obtain ⟨hRe, hIm⟩ := M.hbox hq_le
    exact hall w.1 w.2 hRe hIm hw_eq
  · rintro ⟨q, hq_pr, hn_sq, hno⟩
    have hsqrt : localSqrt (quadForm bCoeff aCoeff p.1 p.2).natAbs = q := by
      rw [hn_sq, sq, localSqrt_sq]
    rw [hsqrt]
    exact ⟨⟨by rw [hn_sq, sq], hq_pr⟩, fun u v _ _ huv => hno (M.toCoord.symm (u, v))
      (by rwa [M.hq_norm])⟩

private theorem CoordModel.discPrimeCount_eq {K : Type*} [Field K] [NumberField K]
    {bCoeff aCoeff : ℤ} {rScale : ℕ} (M : CoordModel K bCoeff aCoeff rScale) (ξ : 𝓞 K) (A : ℕ) :
    discPrimeCount K ξ A =
      discCoordCount bCoeff aCoeff rScale (M.toCoord ξ).1 (M.toCoord ξ).2 A := by
  let c := M.toCoord ξ
  let L := (rectList c.1 c.2 (rScale * A + 1) (A + 1)).filter fun p =>
    decide (quadForm bCoeff aCoeff (p.1 - c.1) (p.2 - c.2) ≤ (A : ℤ)) &&
      isPrimeCoord bCoeff aCoeff rScale p.1 p.2
  have hnodup : L.Nodup := (nodup_rectList _ _ _ _).filter _
  rw [discPrimeCount_def, discCoordCount, ← List.toFinset_card_of_nodup hnodup,
    ← Nat.card_eq_finsetCard L.toFinset]
  refine Nat.card_congr
    { toFun := fun η => ⟨M.toCoord η.1, ?_⟩
      invFun := fun p => ⟨M.toCoord.symm p.1, ?_⟩
      left_inv := fun η => Subtype.ext (M.toCoord.symm_apply_apply η.1)
      right_inv := fun p => Subtype.ext (M.toCoord.apply_symm_apply p.1) }
  · obtain ⟨hnorm, hpr⟩ := η.2
    have hn : Algebra.norm ℤ (η.1 - ξ) =
        quadForm bCoeff aCoeff ((M.toCoord η.1).1 - c.1) ((M.toCoord η.1).2 - c.2) := by
      have := M.hq_norm (M.toCoord (η.1 - ξ))
      rwa [M.toCoord.symm_apply_apply, M.hsub] at this
    have hnn := M.hq_nonneg ((M.toCoord η.1).1 - c.1) ((M.toCoord η.1).2 - c.2)
    have hle : quadForm bCoeff aCoeff ((M.toCoord η.1).1 - c.1) ((M.toCoord η.1).2 - c.2) ≤
        (A : ℤ) := by omega
    obtain ⟨hRe, hIm⟩ := M.hbox hle
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_rectList hRe hIm, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hle, (M.isPrimeCoord_iff (M.toCoord η.1)).mpr (by rwa [M.toCoord.symm_apply_apply])⟩
  · obtain ⟨_, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp p.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hn : Algebra.norm ℤ (M.toCoord.symm p.1 - ξ) =
        quadForm bCoeff aCoeff (p.1.1 - c.1) (p.1.2 - c.2) := by
      have := M.hq_norm (M.toCoord (M.toCoord.symm p.1 - ξ))
      rwa [M.toCoord.symm_apply_apply, M.hsub, M.toCoord.apply_symm_apply] at this
    have hnn := M.hq_nonneg (p.1.1 - c.1) (p.1.2 - c.2)
    exact ⟨by rw [hn]; omega, (M.isPrimeCoord_iff p.1).mp hcond.2⟩

private noncomputable def gaussianCoordModel : CoordModel (heegnerField 4) 0 1 1 where
  hK := finrank_heegnerField 4
  hD := discr_heegnerField_neg (by simp)
  hcls := classNumber_heegnerField (by simp)
  toCoord :=
    { toFun := fun η => ((ringOfIntegersFourEquivGaussianInt η).re,
        (ringOfIntegersFourEquivGaussianInt η).im)
      invFun := fun p => ringOfIntegersFourEquivGaussianInt.symm ⟨p.1, p.2⟩
      left_inv := fun η => by
        dsimp only
        have h : (⟨(ringOfIntegersFourEquivGaussianInt η).re,
            (ringOfIntegersFourEquivGaussianInt η).im⟩ : GaussianInt) =
          ringOfIntegersFourEquivGaussianInt η := by ext <;> rfl
        rw [h, RingEquiv.symm_apply_apply]
      right_inv := fun p => by
        dsimp only
        rw [RingEquiv.apply_symm_apply] }
  hsub η₁ η₂ := by
    dsimp only [Equiv.coe_fn_mk]
    rw [map_sub, Zsqrtd.re_sub, Zsqrtd.im_sub]
  hmul η₁ η₂ := by
    dsimp only [Equiv.coe_fn_mk]
    rw [map_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    exact Prod.ext (by ring) (by ring)
  hq_norm p := by
    dsimp only [Equiv.coe_fn_symm_mk, quadForm]
    rw [norm_ringOfIntegersFourEquivGaussianInt_symm]; ring
  hq_nonneg x y := by dsimp only [quadForm]; nlinarith [sq_nonneg x, sq_nonneg y]
  hbox {x y B} h := by
    have h' : (⟨x, y⟩ : GaussianInt).re ^ 2 + (⟨x, y⟩ : GaussianInt).im ^ 2 ≤ (B : ℤ) := by
      dsimp only [quadForm] at h; linarith
    obtain ⟨hx, hy⟩ := abs_re_and_abs_im_le_of_gaussianInt_norm_le h'
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private noncomputable def orderEightCoordModel : CoordModel (heegnerField 8) 0 2 1 where
  hK := finrank_heegnerField 8
  hD := discr_heegnerField_neg (by simp)
  hcls := classNumber_heegnerField (by simp)
  toCoord :=
    { toFun := fun η => ((ringOfIntegersEightEquiv η).re, (ringOfIntegersEightEquiv η).im)
      invFun := fun p => ringOfIntegersEightEquiv.symm ⟨p.1, p.2⟩
      left_inv := fun η => by
        dsimp only
        have h : (⟨(ringOfIntegersEightEquiv η).re,
            (ringOfIntegersEightEquiv η).im⟩ : orderEight) =
          ringOfIntegersEightEquiv η := by ext <;> rfl
        rw [h, AlgEquiv.symm_apply_apply]
      right_inv := fun p => by
        dsimp only
        rw [AlgEquiv.apply_symm_apply] }
  hsub η₁ η₂ := by
    dsimp only [Equiv.coe_fn_mk]
    rw [map_sub, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  hmul η₁ η₂ := by
    dsimp only [Equiv.coe_fn_mk]
    rw [map_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  hq_norm p := by
    dsimp only [Equiv.coe_fn_symm_mk, quadForm]
    rw [norm_ringOfIntegersEightEquiv_symm]; ring
  hq_nonneg x y := by dsimp only [quadForm]; nlinarith [sq_nonneg x, sq_nonneg y]
  hbox {x y B} h := by
    have h' : (⟨x, y⟩ : orderEight).re ^ 2 + 2 * (⟨x, y⟩ : orderEight).im ^ 2 ≤ (B : ℤ) := by
      dsimp only [quadForm] at h; linarith
    obtain ⟨hx, hy⟩ := abs_re_and_abs_im_le_of_orderEight_norm_le h'
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private noncomputable def shiuCoordModel {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) {d : ℤ}
    (hd : shiuParam Δ = d) : CoordModel (heegnerField Δ) (-1) d 2 :=
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hΔ
  have hmem : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h3 : 3 ≤ Δ := by rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  { hK := finrank_heegnerField Δ
    hD := discr_heegnerField_neg hmem
    hcls := classNumber_heegnerField hmem
    toCoord :=
      { toFun := fun η => ((ringOfIntegersShiuOrderEquiv h.1 h.2 η).re,
          (ringOfIntegersShiuOrderEquiv h.1 h.2 η).im)
        invFun := fun p => (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨p.1, p.2⟩
        left_inv := fun η => by
          dsimp only
          have hz : (⟨(ringOfIntegersShiuOrderEquiv h.1 h.2 η).re,
              (ringOfIntegersShiuOrderEquiv h.1 h.2 η).im⟩ : shiuOrder Δ) =
            ringOfIntegersShiuOrderEquiv h.1 h.2 η := by ext <;> rfl
          rw [hz, AlgEquiv.symm_apply_apply]
        right_inv := fun p => by
          dsimp only
          rw [AlgEquiv.apply_symm_apply] }
    hsub := fun η₁ η₂ => by
      dsimp only [Equiv.coe_fn_mk]
      rw [map_sub, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    hmul := fun η₁ η₂ => by
      dsimp only [Equiv.coe_fn_mk]
      rw [map_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      have him := congrArg (fun t : ℤ =>
        t * ((ringOfIntegersShiuOrderEquiv h.1 h.2 η₁).im *
          (ringOfIntegersShiuOrderEquiv h.1 h.2 η₂).im)) hd
      exact Prod.ext (by linarith) (by ring)
    hq_norm := fun p => by
      dsimp only [Equiv.coe_fn_symm_mk, quadForm]
      rw [norm_ringOfIntegersShiuOrderEquiv_symm h.1 h.2]
      have hdp := congrArg (· * p.2 ^ 2) hd
      linarith
    hq_nonneg := fun x y => by
      have h4w := four_mul_shiuOrder_norm_eq h.2 ⟨x, y⟩
      have hΔz : (0 : ℤ) ≤ Δ := Nat.cast_nonneg Δ
      have hdy := congrArg (· * y ^ 2) hd
      dsimp only [quadForm]
      nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]
    hbox := fun {x y B} hq => by
      have hdy := congrArg (· * y ^ 2) hd
      have hq' : (⟨x, y⟩ : shiuOrder Δ).re ^ 2 -
          (⟨x, y⟩ : shiuOrder Δ).re * (⟨x, y⟩ : shiuOrder Δ).im +
          shiuParam Δ * (⟨x, y⟩ : shiuOrder Δ).im ^ 2 ≤ (B : ℤ) := by
        dsimp only [quadForm] at hq
        linarith
      obtain ⟨hx, hy⟩ := abs_re_and_abs_im_le_of_shiuOrder_norm_le h3 h.2 hq'
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩ }

private theorem discPrimeCount_odd_eq_coord {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ = 3 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163)
    (ξ : 𝓞 (heegnerField Δ)) (A : ℕ) :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner hΔ
    let c := ringOfIntegersShiuOrderEquiv h.1 h.2 ξ
    discPrimeCount (heegnerField Δ) ξ A =
      discCoordCount (-1) (((1 + Δ) / 4 : ℕ) : ℤ) 2 c.re c.im A := by
  intro h c
  have hd : shiuParam Δ = (((1 + Δ) / 4 : ℕ) : ℤ) := by
    rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (shiuCoordModel hΔ hd).discPrimeCount_eq ξ A

/-! ### 3. Explicit Small-Disc Admissible Sets -/

private def coordNotDvd (bCoeff aCoeff : ℤ) (z w : ℤ × ℤ) : Bool :=
  let n := quadForm bCoeff aCoeff z.1 z.2
  !decide (n ∣ ((z.1 + bCoeff * z.2) * w.1 + aCoeff * z.2 * w.2) ∧
    n ∣ (z.1 * w.2 - z.2 * w.1))

private def checkCoordAdmissible (bCoeff aCoeff : ℤ) (rScale : ℕ) (pts : List (ℤ × ℤ)) : Bool :=
  let k := pts.length
  boxAll2D (rScale * k + 1) (k + 1) fun zRe zIm =>
    !decide (quadForm bCoeff aCoeff zRe zIm ≤ (k : ℤ)) ||
      !isPrimeCoord bCoeff aCoeff rScale zRe zIm ||
      (rectList 0 0 3 3).any fun r =>
        pts.all fun h => coordNotDvd bCoeff aCoeff (zRe, zIm) (h.1 - r.1, h.2 - r.2)

private theorem CoordModel.admissiblePtsSpec {K : Type*} [Field K] [NumberField K]
    {bCoeff aCoeff : ℤ} {rScale : ℕ} (M : CoordModel K bCoeff aCoeff rScale)
    (pts : List (ℤ × ℤ)) (k A₀ : ℕ) (hnodup : pts.Nodup) (hlen : pts.length = k)
    (hnorm : ∀ p ∈ pts, (quadForm bCoeff aCoeff p.1 p.2).natAbs ≤ A₀)
    (hcheck : checkCoordAdmissible bCoeff aCoeff rScale pts = true) :
    let _ : DecidableEq (𝓞 K) := Classical.decEq (𝓞 K)
    (pts.toFinset.image M.toCoord.symm).card = k ∧
      (↑(pts.toFinset.image M.toCoord.symm) : Set (𝓞 K)) ⊆ normDiscSet K 0 A₀ ∧
      NumberField.RingOfIntegers.IsIdealAdmissible (pts.toFinset.image M.toCoord.symm) := by
  classical
  let H := pts.toFinset.image M.toCoord.symm
  have hcard : H.card = pts.length := by
    rw [Finset.card_image_of_injective _ M.toCoord.symm.injective,
      List.toFinset_card_of_nodup hnodup]
  refine ⟨hcard.trans hlen, fun x hx => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [mem_normDiscSet_iff, sub_zero, M.hq_norm]
    exact hnorm p (List.mem_toFinset.mp hp)
  · have hpid : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp M.hcls
    rw [NumberField.RingOfIntegers.isIdealAdmissible_iff_absNorm_le_card]
    intro P hP hPrime hle
    have _ : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
    let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
    obtain ⟨π, hπ⟩ := hpid.principal P
    rw [Ideal.submodule_span_eq] at hπ
    have hπ0 : π ≠ 0 := by rintro rfl; exact hP (by simpa using hπ)
    have hpr_π : Prime π := (Ideal.span_singleton_prime hπ0).mp (hπ ▸ hPrime)
    have hnorm_π : (Algebra.norm ℤ π).natAbs ≤ pts.length := by
      rw [← Ideal.absNorm_span_singleton, ← hπ, ← hcard]; exact hle
    let z := M.toCoord π
    have hqz_eq : quadForm bCoeff aCoeff z.1 z.2 = Algebra.norm ℤ π := by
      simpa [z] using (M.hq_norm (M.toCoord π)).symm
    have hqz_nn := M.hq_nonneg z.1 z.2
    have hqz_le : quadForm bCoeff aCoeff z.1 z.2 ≤ (pts.length : ℤ) := by omega
    obtain ⟨hRe, hIm⟩ := M.hbox hqz_le
    have hz_pr : isPrimeCoord bCoeff aCoeff rScale z.1 z.2 = true :=
      (M.isPrimeCoord_iff z).mpr (by simpa [z] using hpr_π)
    simp only [checkCoordAdmissible, boxAll2D_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true] at hcheck
    rcases hcheck z.1 z.2 hRe hIm with (hnot_le | hnot_pr) | ⟨r, _, hr_all⟩
    · exact False.elim (hnot_le hqz_le)
    · exact False.elim (by rw [hz_pr] at hnot_pr; exact Bool.false_ne_true hnot_pr.symm)
    · rw [Ideal.absNorm_eq_natCard, ← Fintype.card_eq_nat_card]
      refine lt_of_le_of_ne (Finset.card_le_univ _) fun heq_card => ?_
      have huniv : H.image (Ideal.Quotient.mk P) = Finset.univ :=
        Finset.eq_univ_of_card _ heq_card
      have hmem : Ideal.Quotient.mk P (M.toCoord.symm r) ∈ H.image (Ideal.Quotient.mk P) := by
        rw [huniv]; exact Finset.mem_univ _
      obtain ⟨x, hxH, hmk⟩ := Finset.mem_image.mp hmem
      obtain ⟨h, hh_fin, rfl⟩ := Finset.mem_image.mp hxH
      have hndvd := hr_all h (List.mem_toFinset.mp hh_fin)
      simp only [coordNotDvd, Bool.not_eq_true', decide_eq_false_iff_not] at hndvd
      have hdiff_P : M.toCoord.symm h - M.toCoord.symm r ∈ P := Ideal.Quotient.eq.mp hmk
      rw [hπ, Ideal.mem_span_singleton] at hdiff_P
      obtain ⟨c, hc⟩ := hdiff_P
      have hw := congrArg M.toCoord hc
      rw [M.hsub, M.hmul, M.toCoord.apply_symm_apply, M.toCoord.apply_symm_apply] at hw
      have hw1 : h.1 - r.1 =
          (M.toCoord π).1 * (M.toCoord c).1 - aCoeff * (M.toCoord π).2 * (M.toCoord c).2 :=
        congrArg Prod.fst hw
      have hw2 : h.2 - r.2 =
          (M.toCoord π).1 * (M.toCoord c).2 + (M.toCoord π).2 * (M.toCoord c).1 +
            bCoeff * (M.toCoord π).2 * (M.toCoord c).2 :=
        congrArg Prod.snd hw
      dsimp only [z] at hndvd
      exact hndvd ⟨⟨(M.toCoord c).1, by
          calc ((M.toCoord π).1 + bCoeff * (M.toCoord π).2) * (h.1 - r.1) +
                aCoeff * (M.toCoord π).2 * (h.2 - r.2)
            _ = _ := by rw [hw1, hw2]
            _ = quadForm bCoeff aCoeff (M.toCoord π).1 (M.toCoord π).2 * (M.toCoord c).1 := by
                simp only [quadForm]; ring⟩,
        ⟨(M.toCoord c).2, by
          calc (M.toCoord π).1 * (h.2 - r.2) - (M.toCoord π).2 * (h.1 - r.1)
            _ = _ := by rw [hw1, hw2]
            _ = quadForm bCoeff aCoeff (M.toCoord π).1 (M.toCoord π).2 * (M.toCoord c).2 := by
                simp only [quadForm]; ring⟩⟩

private def ptsAdmissibleThree : List (ℤ × ℤ) :=
  [(-1, -2), (-2, -1), (-1, -1), (1, -1), (1, 0), (-1, 1), (0, 1), (2, 1), (1, 2)]

/-- Shiu's `9`-element ideal-admissible subset
`{-1 - 2ω, -2 - ω, -1 - ω, 1 - ω, 1, -1 + ω, ω, 2 + ω, 1 + 2ω}` in the closed norm disc of
radius `3` in `𝓞 (heegnerField 3)`. -/
noncomputable def admissibleDiscSetThree : Finset (𝓞 (heegnerField 3)) :=
  let _ : DecidableEq (𝓞 (heegnerField 3)) := Classical.decEq _
  let hd : shiuParam 3 = 1 := by decide
  ptsAdmissibleThree.toFinset.image (shiuCoordModel (.inl rfl) hd).toCoord.symm

/-- Definitional equality for `admissibleDiscSetThree` in `shiuOrder 3` coordinates. -/
theorem admissibleDiscSetThree_def :
    let _ : DecidableEq (𝓞 (heegnerField 3)) := Classical.decEq _
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)
    admissibleDiscSetThree =
      ([(-1, -2), (-2, -1), (-1, -1), (1, -1), (1, 0), (-1, 1), (0, 1), (2, 1),
        (1, 2)] : List (ℤ × ℤ)).toFinset.image
        fun p => (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨p.1, p.2⟩ := by
  rfl

/-- Membership characterization for `admissibleDiscSetThree`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetThree_iff (η : 𝓞 (heegnerField 3)) :
    η ∈ admissibleDiscSetThree ↔
      ∃ p ∈ ([(-1, -2), (-2, -1), (-1, -1), (1, -1), (1, 0), (-1, 1), (0, 1), (2, 1),
        (1, 2)] : List (ℤ × ℤ)),
        (ringOfIntegersShiuOrderEquiv
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)).1
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)).2).symm
          ⟨p.1, p.2⟩ = η := by
  classical
  rw [admissibleDiscSetThree_def, Finset.mem_image]
  simp only [List.mem_toFinset]

/-- `admissibleDiscSetThree` has cardinality `9`, lies in `normDiscSet (heegnerField 3) 0 3`, and
is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetThree :
    admissibleDiscSetThree.card = 9 ∧
      (↑admissibleDiscSetThree : Set (𝓞 (heegnerField 3))) ⊆ normDiscSet (heegnerField 3) 0 3 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible admissibleDiscSetThree := by
  have hd : shiuParam 3 = 1 := by decide
  exact (shiuCoordModel (.inl rfl) hd).admissiblePtsSpec ptsAdmissibleThree 9 3
    (by decide) (by decide) (by decide) (by decide)

private def ptsAdmissibleFour : List (ℤ × ℤ) :=
  [(0, -2), (-1, -1), (1, -1), (-2, 0), (2, 0), (-1, 1), (1, 1), (0, 2)]

/-- Shiu's `8`-element ideal-admissible subset `{-2i, -1 - i, 1 - i, -2, 2, -1 + i, 1 + i, 2i}`
in the closed norm disc of radius `4` in `𝓞 (heegnerField 4)`. -/
noncomputable def admissibleDiscSetFour : Finset (𝓞 (heegnerField 4)) :=
  let _ : DecidableEq (𝓞 (heegnerField 4)) := Classical.decEq _
  ptsAdmissibleFour.toFinset.image gaussianCoordModel.toCoord.symm

/-- Definitional equality for `admissibleDiscSetFour` in `GaussianInt` coordinates. -/
theorem admissibleDiscSetFour_def :
    let _ : DecidableEq (𝓞 (heegnerField 4)) := Classical.decEq _
    admissibleDiscSetFour =
      ([(0, -2), (-1, -1), (1, -1), (-2, 0), (2, 0), (-1, 1), (1, 1),
        (0, 2)] : List (ℤ × ℤ)).toFinset.image
        fun p => ringOfIntegersFourEquivGaussianInt.symm ⟨p.1, p.2⟩ := by
  rfl

/-- Membership characterization for `admissibleDiscSetFour`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetFour_iff (η : 𝓞 (heegnerField 4)) :
    η ∈ admissibleDiscSetFour ↔
      ∃ p ∈ ([(0, -2), (-1, -1), (1, -1), (-2, 0), (2, 0), (-1, 1), (1, 1),
        (0, 2)] : List (ℤ × ℤ)), ringOfIntegersFourEquivGaussianInt.symm ⟨p.1, p.2⟩ = η := by
  classical
  rw [admissibleDiscSetFour_def, Finset.mem_image]
  simp only [List.mem_toFinset]

/-- `admissibleDiscSetFour` has cardinality `8`, lies in `normDiscSet (heegnerField 4) 0 4`, and
is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetFour :
    admissibleDiscSetFour.card = 8 ∧
      (↑admissibleDiscSetFour : Set (𝓞 (heegnerField 4))) ⊆ normDiscSet (heegnerField 4) 0 4 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible admissibleDiscSetFour :=
  gaussianCoordModel.admissiblePtsSpec ptsAdmissibleFour 8 4
    (by decide) (by decide) (by decide) (by decide)

private def ptsAdmissibleSeven : List (ℤ × ℤ) :=
  [(-2, -2), (-2, 0), (0, -2), (0, 0), (0, 2), (2, 0), (2, 2)]

/-- Shiu's `7`-element ideal-admissible subset
`{-2 - 2α_7, -2, -2α_7, 0, 2α_7, 2, 2 + 2α_7}` in the closed norm disc of radius `8` in
`𝓞 (heegnerField 7)`. -/
noncomputable def admissibleDiscSetSeven : Finset (𝓞 (heegnerField 7)) :=
  let _ : DecidableEq (𝓞 (heegnerField 7)) := Classical.decEq _
  let hd : shiuParam 7 = 2 := by decide
  ptsAdmissibleSeven.toFinset.image (shiuCoordModel (.inr (.inl rfl)) hd).toCoord.symm

/-- Definitional equality for `admissibleDiscSetSeven` in `shiuOrder 7` coordinates. -/
theorem admissibleDiscSetSeven_def :
    let _ : DecidableEq (𝓞 (heegnerField 7)) := Classical.decEq _
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
    admissibleDiscSetSeven =
      ([(-2, -2), (-2, 0), (0, -2), (0, 0), (0, 2), (2, 0),
        (2, 2)] : List (ℤ × ℤ)).toFinset.image
        fun p => (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨p.1, p.2⟩ := by
  rfl

/-- Membership characterization for `admissibleDiscSetSeven`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetSeven_iff (η : 𝓞 (heegnerField 7)) :
    η ∈ admissibleDiscSetSeven ↔
      ∃ p ∈ ([(-2, -2), (-2, 0), (0, -2), (0, 0), (0, 2), (2, 0),
        (2, 2)] : List (ℤ × ℤ)),
        (ringOfIntegersShiuOrderEquiv
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))).1
          (squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))).2).symm
          ⟨p.1, p.2⟩ = η := by
  classical
  rw [admissibleDiscSetSeven_def, Finset.mem_image]
  simp only [List.mem_toFinset]

/-- `admissibleDiscSetSeven` has cardinality `7`, lies in `normDiscSet (heegnerField 7) 0 8`, and
is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetSeven :
    admissibleDiscSetSeven.card = 7 ∧
      (↑admissibleDiscSetSeven : Set (𝓞 (heegnerField 7))) ⊆ normDiscSet (heegnerField 7) 0 8 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible admissibleDiscSetSeven := by
  have hd : shiuParam 7 = 2 := by decide
  exact (shiuCoordModel (.inr (.inl rfl)) hd).admissiblePtsSpec ptsAdmissibleSeven 7 8
    (by decide) (by decide) (by decide) (by decide)

private def ptsAdmissibleEight : List (ℤ × ℤ) :=
  [(-1, 0), (1, -1), (1, 1), (1, -2), (-3, 0), (3, 0), (1, 2)]

/-- Shiu's `7`-element ideal-admissible subset
`{-1, 1 - √-2, 1 + √-2, 1 - 2√-2, -3, 3, 1 + 2√-2}` in the closed norm disc of radius `9` in
`𝓞 (heegnerField 8)`. -/
noncomputable def admissibleDiscSetEight : Finset (𝓞 (heegnerField 8)) :=
  let _ : DecidableEq (𝓞 (heegnerField 8)) := Classical.decEq _
  ptsAdmissibleEight.toFinset.image orderEightCoordModel.toCoord.symm

/-- Definitional equality for `admissibleDiscSetEight` in `orderEight` coordinates. -/
theorem admissibleDiscSetEight_def :
    let _ : DecidableEq (𝓞 (heegnerField 8)) := Classical.decEq _
    admissibleDiscSetEight =
      ([(-1, 0), (1, -1), (1, 1), (1, -2), (-3, 0), (3, 0),
        (1, 2)] : List (ℤ × ℤ)).toFinset.image
        fun p => ringOfIntegersEightEquiv.symm ⟨p.1, p.2⟩ := by
  rfl

/-- Membership characterization for `admissibleDiscSetEight`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetEight_iff (η : 𝓞 (heegnerField 8)) :
    η ∈ admissibleDiscSetEight ↔
      ∃ p ∈ ([(-1, 0), (1, -1), (1, 1), (1, -2), (-3, 0), (3, 0),
        (1, 2)] : List (ℤ × ℤ)), ringOfIntegersEightEquiv.symm ⟨p.1, p.2⟩ = η := by
  classical
  rw [admissibleDiscSetEight_def, Finset.mem_image]
  simp only [List.mem_toFinset]

/-- `admissibleDiscSetEight` has cardinality `7`, lies in `normDiscSet (heegnerField 8) 0 9`, and
is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetEight :
    admissibleDiscSetEight.card = 7 ∧
      (↑admissibleDiscSetEight : Set (𝓞 (heegnerField 8))) ⊆ normDiscSet (heegnerField 8) 0 9 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible admissibleDiscSetEight :=
  orderEightCoordModel.admissiblePtsSpec ptsAdmissibleEight 7 9
    (by decide) (by decide) (by decide) (by decide)

private theorem norm_intCast_heegnerField {Δ : ℕ} [NeZero Δ] (n : ℤ) :
    (Algebra.norm ℤ (n : 𝓞 (heegnerField Δ))).natAbs = n.natAbs ^ 2 := by
  have hcast : (n : 𝓞 (heegnerField Δ)) = algebraMap ℤ (𝓞 (heegnerField Δ)) n :=
    (eq_intCast (algebraMap ℤ (𝓞 (heegnerField Δ))) n).symm
  rw [hcast, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_heegnerField Δ, Int.natAbs_pow]

private theorem no_prime_ideal_norm_le_of_large_odd {Δ B : ℕ} [NeZero Δ]
    (hodd : Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) (hB : 4 * B < Δ)
    {p : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    ¬ ∃ P : Ideal (𝓞 (heegnerField Δ)), P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = p := by
  rintro ⟨P, _, _, hnorm⟩
  have hmem : Δ ∈ TauCeti.heegnerDiscriminants := by
    rw [TauCeti.mem_heegnerDiscriminants]
    rcases hodd with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨π, hπ⟩ := (isPrincipalIdealRing_ringOfIntegers_heegnerField hmem).principal P
  rw [Ideal.submodule_span_eq] at hπ
  rw [hπ, Ideal.absNorm_span_singleton] at hnorm
  obtain ⟨hsf, h4⟩ := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inr (.inr hodd)))
  let z := ringOfIntegersShiuOrderEquiv hsf h4 π
  have hπ_eq : π = (ringOfIntegersShiuOrderEquiv hsf h4).symm z := by simp [z]
  rw [hπ_eq, norm_ringOfIntegersShiuOrderEquiv_symm hsf h4] at hnorm
  have h4q := four_mul_shiuOrder_norm_eq h4 z
  have hnn : 0 ≤ z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 := by
    have hΔ0 : (0 : ℤ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have hqz : z.re ^ 2 - z.re * z.im + shiuParam Δ * z.im ^ 2 = (p : ℤ) := by omega
  rcases eq_or_ne z.im 0 with hz0 | hzne
  · rw [hz0] at hqz
    simp only [mul_zero, sub_zero, sq, zero_pow two_ne_zero, add_zero] at hqz
    have habs : z.re.natAbs * z.re.natAbs = p := by
      have := congrArg Int.natAbs hqz
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rcases hp.isUnit_or_isUnit habs.symm with hu | hu <;>
      · have h1 := Nat.isUnit_iff.mp hu
        rw [h1, one_mul] at habs
        exact hp.ne_one habs.symm
  · have hsq_ge : 1 ≤ z.im ^ 2 := by
      have habs : 1 ≤ |z.im| := Int.one_le_abs hzne
      nlinarith [sq_abs z.im]
    have h4p : 4 * (p : ℤ) ≥ (Δ : ℤ) := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have hpB_z : (p : ℤ) ≤ B := by exact_mod_cast hpB
    have hlt_z : 4 * (B : ℤ) < (Δ : ℤ) := by exact_mod_cast hB
    omega

private theorem intCast_admissible_spec {Δ : ℕ} [NeZero Δ]
    (hodd : Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) (S : Finset ℤ) (k A₀ : ℕ)
    (hcard_S : S.card = k) (hB : 4 * k < Δ) (hnorm : ∀ n ∈ S, n.natAbs ^ 2 ≤ A₀) :
    let _ : DecidableEq (𝓞 (heegnerField Δ)) := Classical.decEq _
    (S.image (Int.cast : ℤ → 𝓞 (heegnerField Δ))).card = k ∧
      (↑(S.image (Int.cast : ℤ → 𝓞 (heegnerField Δ))) : Set (𝓞 (heegnerField Δ))) ⊆
        normDiscSet (heegnerField Δ) 0 A₀ ∧
      NumberField.RingOfIntegers.IsIdealAdmissible
        (S.image (Int.cast : ℤ → 𝓞 (heegnerField Δ))) := by
  classical
  refine ⟨by rw [Finset.card_image_of_injective _ Int.cast_injective, hcard_S], fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [mem_normDiscSet_iff, sub_zero, norm_intCast_heegnerField]
    exact hnorm n hn
  · rw [NumberField.RingOfIntegers.isIdealAdmissible_intCast_iff_forall_prime_absNorm_eq]
    intro p hp hple hex
    rw [hcard_S] at hple
    exact False.elim (no_prime_ideal_norm_le_of_large_odd hodd hB hp hple hex)

/-- Shiu's `4`-element ideal-admissible subset `{-2, -1, 1, 2}` in the closed norm disc of
radius `4` in `𝓞 (heegnerField 19)`. -/
noncomputable def admissibleDiscSetNineteen : Finset (𝓞 (heegnerField 19)) :=
  let _ : DecidableEq (𝓞 (heegnerField 19)) := Classical.decEq _
  ({-2, -1, 1, 2} : Finset ℤ).image Int.cast

/-- Definitional equality for `admissibleDiscSetNineteen`. -/
theorem admissibleDiscSetNineteen_def :
    let _ : DecidableEq (𝓞 (heegnerField 19)) := Classical.decEq _
    admissibleDiscSetNineteen = ({-2, -1, 1, 2} : Finset ℤ).image Int.cast := by
  rfl

/-- Membership characterization for `admissibleDiscSetNineteen`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetNineteen_iff (η : 𝓞 (heegnerField 19)) :
    η ∈ admissibleDiscSetNineteen ↔
      η = -2 ∨ η = -1 ∨ η = 1 ∨ η = 2 := by
  classical
  simp only [admissibleDiscSetNineteen_def, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨-2, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩

/-- `admissibleDiscSetNineteen` has cardinality `4`, lies in `normDiscSet (heegnerField 19) 0 4`,
and is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetNineteen :
    admissibleDiscSetNineteen.card = 4 ∧
      (↑admissibleDiscSetNineteen : Set (𝓞 (heegnerField 19))) ⊆
        normDiscSet (heegnerField 19) 0 4 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible admissibleDiscSetNineteen :=
  intCast_admissible_spec (.inl rfl) {-2, -1, 1, 2} 4 4 (by decide) (by decide) (by decide)

/-- Shiu's `5`-element ideal-admissible subset `{-2, -1, 0, 1, 2}` in the closed norm disc of
radius `4` in `𝓞 (heegnerField Δ)` for `Δ ∈ {43, 67, 163}`. -/
noncomputable def admissibleDiscSetLargeOdd (Δ : ℕ) [NeZero Δ] : Finset (𝓞 (heegnerField Δ)) :=
  let _ : DecidableEq (𝓞 (heegnerField Δ)) := Classical.decEq _
  ({-2, -1, 0, 1, 2} : Finset ℤ).image Int.cast

/-- Definitional equality for `admissibleDiscSetLargeOdd`. -/
theorem admissibleDiscSetLargeOdd_def (Δ : ℕ) [NeZero Δ] :
    let _ : DecidableEq (𝓞 (heegnerField Δ)) := Classical.decEq _
    admissibleDiscSetLargeOdd Δ = ({-2, -1, 0, 1, 2} : Finset ℤ).image Int.cast := by
  rfl

/-- Membership characterization for `admissibleDiscSetLargeOdd`. -/
@[simp, grind =]
theorem mem_admissibleDiscSetLargeOdd_iff {Δ : ℕ} [NeZero Δ] (η : 𝓞 (heegnerField Δ)) :
    η ∈ admissibleDiscSetLargeOdd Δ ↔
      η = -2 ∨ η = -1 ∨ η = 0 ∨ η = 1 ∨ η = 2 := by
  classical
  simp only [admissibleDiscSetLargeOdd_def, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨-2, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by norm_num⟩

/-- For every `Δ ∈ {43, 67, 163}`, `admissibleDiscSetLargeOdd Δ` has cardinality `5`, lies in
`normDiscSet (heegnerField Δ) 0 4`, and is ideal-admissible. -/
theorem isIdealAdmissible_admissibleDiscSetLargeOdd {Δ : ℕ} [NeZero Δ]
    (hΔ : Δ ∈ ({43, 67, 163} : Finset ℕ)) :
    (admissibleDiscSetLargeOdd Δ).card = 5 ∧
      (↑(admissibleDiscSetLargeOdd Δ) : Set (𝓞 (heegnerField Δ))) ⊆
        normDiscSet (heegnerField Δ) 0 4 ∧
      NumberField.RingOfIntegers.IsIdealAdmissible (admissibleDiscSetLargeOdd Δ) := by
  have hodd : Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163 := by fin_cases hΔ <;> simp
  have hB : 4 * 5 < Δ := by fin_cases hΔ <;> decide
  exact intCast_admissible_spec hodd {-2, -1, 0, 1, 2} 5 4 (by decide) hB (by decide)

/-! ### 4. Unconditional Explicit Counterexamples Across All Eight Fields -/

/-- At `Δ = 3` and `ξ = 14 + 14 α_3`, the closed norm disc of radius `3` around `ξ` contains
`8` Eisenstein primes (`> 6 = discPrimeCount (heegnerField 3) 0 3`). -/
theorem discPrimeCount_three_witness :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)
    discPrimeCount (heegnerField 3) ((ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨14, 14⟩) 3 =
      8 := by
  intro h
  rw [discPrimeCount_odd_eq_coord (.inl rfl)]
  simp only [AlgEquiv.apply_symm_apply]
  decide

/-- Unconditional refutation of `ExtendedSecondHardyLittlewood (heegnerField 3)`. -/
theorem not_extendedSecondHardyLittlewood_three :
    ¬ ExtendedSecondHardyLittlewood (heegnerField 3) := by
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inl rfl)
  refine not_extendedSecondHardyLittlewood_of_witness (A := 3)
    (ξ := (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨14, 14⟩) ?_ ?_
  · rw [discPrimeCount_three_zero_three]; decide
  · rw [discPrimeCount_three_zero_three, discPrimeCount_three_witness]; decide

/-- At `Δ = 4`, the closed norm disc of radius `4` around `0` contains `4` Gaussian primes. -/
theorem discPrimeCount_four_zero_four :
    discPrimeCount (heegnerField 4) 0 4 = 4 := by
  rw [gaussianCoordModel.discPrimeCount_eq]
  dsimp only [gaussianCoordModel, Equiv.coe_fn_mk]
  rw [map_zero, Zsqrtd.re_zero, Zsqrtd.im_zero]
  decide

/-- At `Δ = 4` and `ξ = 55 + 80 i`, the closed norm disc of radius `4` around `ξ` contains `7`
Gaussian primes (`> 4 = discPrimeCount (heegnerField 4) 0 4`). -/
theorem discPrimeCount_four_witness :
    discPrimeCount (heegnerField 4) (ringOfIntegersFourEquivGaussianInt.symm ⟨55, 80⟩) 4 = 7 := by
  rw [gaussianCoordModel.discPrimeCount_eq]
  dsimp only [gaussianCoordModel, Equiv.coe_fn_mk]
  rw [RingEquiv.apply_symm_apply]
  decide

/-- Unconditional refutation of `ExtendedSecondHardyLittlewood (heegnerField 4)`. -/
theorem not_extendedSecondHardyLittlewood_four :
    ¬ ExtendedSecondHardyLittlewood (heegnerField 4) := by
  refine not_extendedSecondHardyLittlewood_of_witness (A := 4)
    (ξ := ringOfIntegersFourEquivGaussianInt.symm ⟨55, 80⟩) ?_ ?_
  · rw [discPrimeCount_four_zero_four]; decide
  · rw [discPrimeCount_four_zero_four, discPrimeCount_four_witness]; decide

/-- At `Δ = 7`, the closed norm disc of radius `8` around `0` contains `6` prime elements. -/
theorem discPrimeCount_seven_zero_eight :
    discPrimeCount (heegnerField 7) 0 8 = 6 := by
  rw [discPrimeCount_odd_eq_coord (.inr (.inl rfl)) 0 8]
  simp only [map_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  decide

/-- At `Δ = 7` and `ξ = 5 + 4 α_7` (`α_7 = (-1 + √-7)/2`), the closed norm disc of radius `8`
around `ξ` contains `7` prime elements (`> 6 = discPrimeCount (heegnerField 7) 0 8`). -/
theorem discPrimeCount_seven_witness :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
    discPrimeCount (heegnerField 7) ((ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨5, 4⟩) 8 =
      7 := by
  intro h
  rw [discPrimeCount_odd_eq_coord (.inr (.inl rfl))]
  simp only [AlgEquiv.apply_symm_apply]
  decide

/-- Unconditional refutation of `ExtendedSecondHardyLittlewood (heegnerField 7)`. -/
theorem not_extendedSecondHardyLittlewood_seven :
    ¬ ExtendedSecondHardyLittlewood (heegnerField 7) := by
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
  refine not_extendedSecondHardyLittlewood_of_witness (A := 8)
    (ξ := (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨5, 4⟩) ?_ ?_
  · rw [discPrimeCount_seven_zero_eight]; decide
  · rw [discPrimeCount_seven_zero_eight, discPrimeCount_seven_witness]; decide

/-- At `Δ = 8`, the closed norm disc of radius `9` around `0` contains `6` prime elements. -/
theorem discPrimeCount_eight_zero_nine :
    discPrimeCount (heegnerField 8) 0 9 = 6 := by
  rw [orderEightCoordModel.discPrimeCount_eq]
  dsimp only [orderEightCoordModel, Equiv.coe_fn_mk]
  rw [map_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  decide

/-- At `Δ = 8` and `ξ = 2 + 3 √-2`, the closed norm disc of radius `9` around `ξ` contains `8`
prime elements (`> 6 = discPrimeCount (heegnerField 8) 0 9`). -/
theorem discPrimeCount_eight_witness :
    discPrimeCount (heegnerField 8) (ringOfIntegersEightEquiv.symm ⟨2, 3⟩) 9 = 8 := by
  rw [orderEightCoordModel.discPrimeCount_eq]
  dsimp only [orderEightCoordModel, Equiv.coe_fn_mk]
  rw [AlgEquiv.apply_symm_apply]
  decide

/-- Unconditional refutation of `ExtendedSecondHardyLittlewood (heegnerField 8)`. -/
theorem not_extendedSecondHardyLittlewood_eight :
    ¬ ExtendedSecondHardyLittlewood (heegnerField 8) := by
  refine not_extendedSecondHardyLittlewood_of_witness (A := 9)
    (ξ := ringOfIntegersEightEquiv.symm ⟨2, 3⟩) ?_ ?_
  · rw [discPrimeCount_eight_zero_nine]; decide
  · rw [discPrimeCount_eight_zero_nine, discPrimeCount_eight_witness]; decide

/-- For every `Δ ∈ {19, 43, 67, 163}`, the closed norm disc of radius `4` around `0` contains `2`
prime elements (`±2`), whereas the closed norm disc of radius `4` around `α_Δ` contains `5` prime
elements. -/
theorem discPrimeCount_large_odd_zero_and_witness {Δ : ℕ} [NeZero Δ]
    (hodd : Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inr (.inr hodd)))
    discPrimeCount (heegnerField Δ) 0 4 = 2 ∧
      discPrimeCount (heegnerField Δ) ((ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨0, 1⟩) 4 =
        5 := by
  intro h
  rcases hodd with rfl | rfl | rfl | rfl <;>
    · constructor
      · rw [discPrimeCount_odd_eq_coord (by simp) 0 4]
        simp only [map_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
        decide
      · rw [discPrimeCount_odd_eq_coord (by simp)]
        simp only [AlgEquiv.apply_symm_apply]
        decide

private theorem not_extendedSecondHL_of_large_odd {Δ : ℕ} [NeZero Δ]
    (hodd : Δ = 19 ∨ Δ = 43 ∨ Δ = 67 ∨ Δ = 163) :
    ¬ ExtendedSecondHardyLittlewood (heegnerField Δ) := by
  let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inr (.inr hodd)))
  obtain ⟨hz, hw⟩ := discPrimeCount_large_odd_zero_and_witness hodd
  exact not_extendedSecondHardyLittlewood_of_witness (A := 4)
    (ξ := (ringOfIntegersShiuOrderEquiv h.1 h.2).symm ⟨0, 1⟩)
    (by rw [hz]; decide) (by rw [hz, hw]; decide)

/-- **Disproof of the extended second Hardy–Littlewood conjecture across imaginary quadratic fields
of class number one**: for every discriminant magnitude
`Δ ∈ {3, 4, 7, 8, 19, 43, 67, 163}`, the conjecture `ExtendedSecondHardyLittlewood (heegnerField Δ)`
is false. -/
theorem theorem_three (Δ : ℕ) [NeZero Δ]
    (hΔ : Δ ∈ ({3, 4, 7, 8, 19, 43, 67, 163} : Finset ℕ)) :
    ¬ ExtendedSecondHardyLittlewood (heegnerField Δ) := by
  fin_cases hΔ
  · exact not_extendedSecondHardyLittlewood_three
  · exact not_extendedSecondHardyLittlewood_four
  · exact not_extendedSecondHardyLittlewood_seven
  · exact not_extendedSecondHardyLittlewood_eight
  · exact not_extendedSecondHL_of_large_odd (.inl rfl)
  · exact not_extendedSecondHL_of_large_odd (.inr (.inl rfl))
  · exact not_extendedSecondHL_of_large_odd (.inr (.inr (.inl rfl)))
  · exact not_extendedSecondHL_of_large_odd (.inr (.inr (.inr rfl)))

/-! ### 5. Generator-Sign Verification at `Δ = 7` and Small-Disc Obstruction at `Δ = 11` -/

/-- Under the `(+)`-generator `β_7 = (1 + √-7)/2` parameterized by
`QuadraticAlgebra.ringOfIntegersEquivHalf`, the element `5 + 4 β_7` has composite norm `77` (so it
is not prime in `𝓞 (heegnerField 7)`), and the difference `(3 + 2 β_7) - (5 + 4 β_7)` has norm
`16 > 8` (so `3 + 2 β_7` lies outside the radius-`8` closed norm disc around `5 + 4 β_7`). -/
theorem delta_seven_plus_sign_erratum :
    let h := squarefree_neg_and_mod_four_eq_three_of_odd_heegner (.inr (.inl rfl))
    let eHalf := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -(7 : ℕ)) h.1 (by decide)
    let ξ : 𝓞 (heegnerField 7) := eHalf.symm ⟨5, 4⟩
    let η : 𝓞 (heegnerField 7) := eHalf.symm ⟨3, 2⟩
    (Algebra.norm ℤ ξ).natAbs = 77 ∧
      ¬ Prime ξ ∧
      (Algebra.norm ℤ (η - ξ)).natAbs = 16 ∧
      η ∉ normDiscSet (heegnerField 7) ξ 8 := by
  intro h eHalf ξ η
  have hs7 : shiuParam 7 = 2 := by decide
  have hnorm_ξ : (Algebra.norm ℤ ξ).natAbs = 77 := by
    dsimp only [ξ, eHalf]
    rw [norm_ringOfIntegersEquivHalf_heegnerField_symm h.1 h.2, hs7]
    decide
  have hnot_prime : ¬ Prime ξ := by
    have h7 : (7 : ℕ) ∈ TauCeti.heegnerDiscriminants := by simp
    rw [prime_iff_norm_prime_or_sq_of_classNumber_eq_one (finrank_heegnerField 7)
      (discr_heegnerField_neg h7) (classNumber_heegnerField h7), hnorm_ξ]
    rintro (hp77 | ⟨p, _, hsq, _⟩)
    · exact (by decide : ¬ Nat.Prime 77) hp77
    · have hp_le : p < 9 := by nlinarith
      interval_cases p <;> omega
  have hnorm_diff : (Algebra.norm ℤ (η - ξ)).natAbs = 16 := by
    have hsub : η - ξ = eHalf.symm (⟨3, 2⟩ - ⟨5, 4⟩) := (map_sub eHalf.symm ⟨3, 2⟩ ⟨5, 4⟩).symm
    rw [hsub]
    dsimp only [eHalf]
    rw [norm_ringOfIntegersEquivHalf_heegnerField_symm h.1 h.2, hs7,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    decide
  exact ⟨hnorm_ξ, hnot_prime, hnorm_diff, by rw [mem_normDiscSet_iff, hnorm_diff]; decide⟩

/-- Exact origin prime counts in `heegnerField 11` for `A₀ ∈ {3, 4, 5}`:
`π(0, 3) = 4`, `π(0, 4) = 6`, and `π(0, 5) = 10`. -/
theorem discPrimeCount_eleven_zero_three_four_five :
    discPrimeCount (heegnerField 11) 0 3 = 4 ∧
      discPrimeCount (heegnerField 11) 0 4 = 6 ∧
      discPrimeCount (heegnerField 11) 0 5 = 10 := by
  have h11 : (11 : ℕ) = 3 ∨ 11 = 7 ∨ 11 = 11 ∨ 11 = 19 ∨ 11 = 43 ∨ 11 = 67 ∨ 11 = 163 :=
    .inr (.inr (.inl rfl))
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [discPrimeCount_odd_eq_coord h11]
      simp only [map_zero, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
      decide

private theorem exists_omitted_of_prime_elem {K : Type*} [Field K]
    {H : Finset (𝓞 K)} (hAdm : NumberField.RingOfIntegers.IsIdealAdmissible H)
    {π : 𝓞 K} (hpr : Prime π) :
    ∃ x₀ : 𝓞 K, ∀ x ∈ H, ¬ (π ∣ x - x₀) := by
  classical
  let P : Ideal (𝓞 K) := Ideal.span ({π} : Set (𝓞 K))
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have hne_univ := NumberField.RingOfIntegers.isIdealAdmissible_iff.mp hAdm P hP
  have hex : ∃ q₀ : 𝓞 K ⧸ P, q₀ ∉ (↑(H.image (Ideal.Quotient.mk P)) : Set (𝓞 K ⧸ P)) := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨q₀, hq₀⟩ := hex
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
  refine ⟨x₀, fun x hx hdvd => hq₀ ?_⟩
  rw [Finset.coe_image, Set.mem_image]
  exact ⟨x, hx, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)⟩

private def checkElevenUpper (A₀ cap : ℕ) : Bool :=
  ([0, 1, 2] : List ℤ).all fun r₁ =>
    ([0, 1, 2] : List ℤ).all fun r₂ =>
      ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ℤ × ℤ)).all fun r₃ =>
        decide (((rectList 0 0 (2 * A₀ + 1) (A₀ + 1)).filter fun p =>
          decide (quadForm (-1) 3 p.1 p.2 ≤ (A₀ : ℤ) ∧
            p.1 % 3 ≠ r₁ ∧ (p.1 - p.2) % 3 ≠ r₂ ∧ (p.1 % 2, p.2 % 2) ≠ r₃)).length ≤ cap)

private theorem mod_three_mem_list (m : ℤ) : m % 3 ∈ ([0, 1, 2] : List ℤ) := by
  have h0 : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
  have h3 : m % 3 < 3 := Int.emod_lt_of_pos m (by decide)
  have hor : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hor with h | h | h <;> simp [h]

private theorem mod_two_pair_mem_list (a b : ℤ) :
    (a % 2, b % 2) ∈ ([(0, 0), (1, 0), (0, 1), (1, 1)] : List (ℤ × ℤ)) := by
  have h0a : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have h2a : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have h0b : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
  have h2b : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- Sharp small-disc upper bounds in `heegnerField 11`: any ideal-admissible subset `H` of
`normDiscSet (heegnerField 11) 0 A₀` has cardinality at most `3` at `A₀ = 3`, at most `4` at
`A₀ = 4`, and at most `6` at `A₀ = 5` (strictly below `π(0, 3) = 4`, `π(0, 4) = 6`, and
`π(0, 5) = 10`, respectively). -/
theorem delta_eleven_admissible_card_bounds {A₀ : ℕ}
    {H : Finset (𝓞 (heegnerField 11))}
    (hsub : (↑H : Set (𝓞 (heegnerField 11))) ⊆ normDiscSet (heegnerField 11) 0 A₀)
    (hAdm : NumberField.RingOfIntegers.IsIdealAdmissible H) :
    (A₀ = 3 → H.card ≤ 3) ∧ (A₀ = 4 → H.card ≤ 4) ∧ (A₀ = 5 → H.card ≤ 6) := by
  have hdec3 : checkElevenUpper 3 3 = true := by decide
  have hdec4 : checkElevenUpper 4 4 = true := by decide
  have hdec5 : checkElevenUpper 5 6 = true := by decide
  have hp1_b : isPrimeCoord (-1) 3 2 0 1 = true := by decide
  have hp2_b : isPrimeCoord (-1) 3 2 1 1 = true := by decide
  have hp3_b : isPrimeCoord (-1) 3 2 2 0 = true := by decide
  have hs11 : shiuParam 11 = 3 := by decide
  classical
  have h11 : (11 : ℕ) = 3 ∨ 11 = 7 ∨ 11 = 11 ∨ 11 = 19 ∨ 11 = 43 ∨ 11 = 67 ∨ 11 = 163 :=
    .inr (.inr (.inl rfl))
  let M11 := shiuCoordModel h11 hs11
  obtain ⟨x₁, hx₁⟩ := exists_omitted_of_prime_elem hAdm ((M11.isPrimeCoord_iff (0, 1)).mp hp1_b)
  obtain ⟨x₂, hx₂⟩ := exists_omitted_of_prime_elem hAdm ((M11.isPrimeCoord_iff (1, 1)).mp hp2_b)
  obtain ⟨x₃, hx₃⟩ := exists_omitted_of_prime_elem hAdm ((M11.isPrimeCoord_iff (2, 0)).mp hp3_b)
  let r₁ : ℤ := (M11.toCoord x₁).1 % 3
  let r₂ : ℤ := ((M11.toCoord x₂).1 - (M11.toCoord x₂).2) % 3
  let r₃ : ℤ × ℤ := ((M11.toCoord x₃).1 % 2, (M11.toCoord x₃).2 % 2)
  let L := (rectList 0 0 (2 * A₀ + 1) (A₀ + 1)).filter fun p =>
    decide (quadForm (-1) 3 p.1 p.2 ≤ (A₀ : ℤ) ∧
      p.1 % 3 ≠ r₁ ∧ (p.1 - p.2) % 3 ≠ r₂ ∧ (p.1 % 2, p.2 % 2) ≠ r₃)
  have hL_nodup : L.Nodup := (nodup_rectList _ _ _ _).filter _
  have hH_le_L : H.card ≤ L.length := by
    rw [← List.toFinset_card_of_nodup hL_nodup,
      ← Finset.card_image_of_injective H M11.toCoord.injective]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hp
    have hx_disc := mem_normDiscSet_iff.mp (hsub hxH)
    rw [sub_zero] at hx_disc
    have hn : Algebra.norm ℤ x = quadForm (-1) 3 (M11.toCoord x).1 (M11.toCoord x).2 := by
      have := M11.hq_norm (M11.toCoord x)
      rwa [M11.toCoord.symm_apply_apply] at this
    have hnn := M11.hq_nonneg (M11.toCoord x).1 (M11.toCoord x).2
    have hle : quadForm (-1) 3 (M11.toCoord x).1 (M11.toCoord x).2 ≤ (A₀ : ℤ) := by omega
    obtain ⟨hRe, hIm⟩ := M11.hbox hle
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_rectList (by simpa using hRe) (by simpa using hIm), ?_⟩
    rw [decide_eq_true_eq]
    refine ⟨hle, ?_, ?_, ?_⟩
    · intro heq1
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (Eq.symm heq1)
      refine hx₁ x hxH ⟨M11.toCoord.symm ((M11.toCoord x).2 - (M11.toCoord x₁).2 - k, -k),
        M11.toCoord.injective ?_⟩
      rw [M11.hsub, M11.hmul, M11.toCoord.apply_symm_apply, M11.toCoord.apply_symm_apply]
      exact Prod.ext (by omega) (by ring)
    · intro heq2
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (Eq.symm heq2)
      refine hx₂ x hxH ⟨M11.toCoord.symm ((M11.toCoord x).2 - (M11.toCoord x₂).2, -k),
        M11.toCoord.injective ?_⟩
      rw [M11.hsub, M11.hmul, M11.toCoord.apply_symm_apply, M11.toCoord.apply_symm_apply]
      exact Prod.ext (by omega) (by ring)
    · intro heq3
      obtain ⟨ka, hka⟩ := Int.ModEq.dvd (congrArg Prod.fst heq3).symm
      obtain ⟨kb, hkb⟩ := Int.ModEq.dvd (congrArg Prod.snd heq3).symm
      refine hx₃ x hxH ⟨M11.toCoord.symm (ka, kb), M11.toCoord.injective ?_⟩
      rw [M11.hsub, M11.hmul, M11.toCoord.apply_symm_apply, M11.toCoord.apply_symm_apply]
      exact Prod.ext (by omega) (by omega)
  have hr₁ := mod_three_mem_list (M11.toCoord x₁).1
  have hr₂ := mod_three_mem_list ((M11.toCoord x₂).1 - (M11.toCoord x₂).2)
  have hr₃ := mod_two_pair_mem_list (M11.toCoord x₃).1 (M11.toCoord x₃).2
  simp only [checkElevenUpper, List.all_eq_true, decide_eq_true_eq] at hdec3 hdec4 hdec5
  exact ⟨fun h3 => by subst h3; exact hH_le_L.trans (hdec3 r₁ hr₁ r₂ hr₂ r₃ hr₃),
    fun h4 => by subst h4; exact hH_le_L.trans (hdec4 r₁ hr₁ r₂ hr₂ r₃ hr₃),
    fun h5 => by subst h5; exact hH_le_L.trans (hdec5 r₁ hr₁ r₂ hr₂ r₃ hr₃)⟩

/-- **Small-disc impossibility for `Δ = 11` at `A₀ ∈ {3, 4, 5}`**: for every finite subset
`H ⊆ 𝓞 (heegnerField 11)` contained in `normDiscSet (heegnerField 11) 0 A₀` that is
ideal-admissible, `H.card ≤ discPrimeCount (heegnerField 11) 0 A₀` (in fact
`H.card < discPrimeCount (heegnerField 11) 0 A₀`). -/
theorem delta_eleven_no_dense_admissible {A₀ : ℕ} (hA₀ : A₀ ∈ ({3, 4, 5} : Finset ℕ))
    {H : Finset (𝓞 (heegnerField 11))}
    (hsub : (↑H : Set (𝓞 (heegnerField 11))) ⊆ normDiscSet (heegnerField 11) 0 A₀)
    (hAdm : NumberField.RingOfIntegers.IsIdealAdmissible H) :
    H.card ≤ discPrimeCount (heegnerField 11) 0 A₀ := by
  obtain ⟨hb3, hb4, hb5⟩ := delta_eleven_admissible_card_bounds hsub hAdm
  obtain ⟨hc3, hc4, hc5⟩ := discPrimeCount_eleven_zero_three_four_five
  fin_cases hA₀
  · have := hb3 rfl; omega
  · have := hb4 rfl; omega
  · have := hb5 rfl; omega

end Papers.arxiv_2610_34556

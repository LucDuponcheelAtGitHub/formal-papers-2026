module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Fukusumi, Shuma Nakashiba,
   "Difference between pair creation and anomaly matching: Nontrivial aspects of invertible
   symmetries and defects in $SU(N)$ models", arXiv:2610.21478 (v2),
   https://arxiv.org/abs/2610.21478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2610_21478.Defs
public import Papers.arxiv_2610_21478.PairingAndAnomaly
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

/-!
# Section 5 Classification of $SU(N)_2 \to SU(N)_1$ for Odd $N$ and Odd Primes

Formalizes the Section 5 anomaly matching and pairing classifications for reductions from
$SU(N)_2$ to $SU(N)_1$ and $\overline{SU(N)_1}$ for odd $N$, covering:

## Main declarations

- General odd `N`: `odd_isAnomalyMatched_two_one`.
- Exhaustive classification for odd `3 ≤ N ≤ 23` (Eqs. (58)--(69)):
  `suN_two_to_one_3_to_15`, `su17_two_to_one_coexistence`, `suN_two_to_one_19_to_23`.
- Coexistence witnesses and exact classifications (`N = 41, 73, 89, 97`):
  `su41_two_to_one_coexistence`, `su73_two_to_one_coexistence`,
  `su89_two_to_one_coexistence`, `su97_two_to_one_coexistence`.
- General odd-prime `p` quadratic-residue classification:
  `exists_isChiralPairing_prime_two_one_iff`, `exists_isAntiChiralPairing_prime_two_one_iff`,
  `hasPairing_prime_two_one_iff`, `coexistence_prime_two_one_iff`.

## Source correspondence

- `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`):
  - Sec. 5 (`\label{section_conclusion}`, L456--477, Eqs. (58)--(69), footnote at L466): odd-`N`
    anomaly matching for $SU(N)_2 \to SU(N)_1$, explicit pairing classification for odd
    `3 ≤ N ≤ 23`, coexistence series `N ∈ {17, 41, 73, 89, 97}`, and the general quadratic
    residue mechanism `2 ≡ ±R^2`.
-/

public section

namespace Papers.arxiv_2610_21478

private lemma isUnit_zmod_iff (N : ℕ) [NeZero N] (R : ZMod N) :
    IsUnit R ↔ Nat.Coprime R.val N := by
  conv_lhs => rw [← ZMod.natCast_zmod_val R]
  exact ZMod.isUnit_iff_coprime R.val N

/-! ### Odd `N` Anomaly Matching and `3 ≤ N ≤ 23` Table -/

section OddLevelTwoTable

/-- For every odd `N`, `SU(N)_2 → SU(N)_1` satisfies `IsAnomalyMatched N 2 1` (`gcd(2, N) = 1`).
-/
theorem odd_isAnomalyMatched_two_one {N : ℕ} (hN : Odd N) : IsAnomalyMatched N 2 1 := by
  refine ⟨Nat.ne_of_gt hN.pos, ?_⟩
  have hcop : Nat.Coprime 2 N :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hN.not_two_dvd_nat
  change Nat.gcd (2 : ℤ).natAbs N = Nat.gcd (1 : ℤ).natAbs N
  simp [hcop]

/-- Exact $SU(N)_2 \to SU(N)_1$ / $\overline{SU(N)_1}$ pairing table for odd `3 ≤ N ≤ 15`,
showing no pairing for `N = 5, 13, 15`. -/
theorem suN_two_to_one_3_to_15 :
    (∀ R : ZMod 3, ¬ IsChiralPairing 3 2 1 R ∧ (IsAntiChiralPairing 3 2 1 R ↔ R = 1 ∨ R = 2)) ∧
    ¬ HasPairing 5 2 1 ∧
    (∀ R : ZMod 7, (IsChiralPairing 7 2 1 R ↔ R = 3 ∨ R = 4) ∧ ¬ IsAntiChiralPairing 7 2 1 R) ∧
    (∀ R : ZMod 9, ¬ IsChiralPairing 9 2 1 R ∧ (IsAntiChiralPairing 9 2 1 R ↔ R = 4 ∨ R = 5)) ∧
    (∀ R : ZMod 11,
      ¬ IsChiralPairing 11 2 1 R ∧ (IsAntiChiralPairing 11 2 1 R ↔ R = 3 ∨ R = 8)) ∧
    ¬ HasPairing 13 2 1 ∧
    ¬ HasPairing 15 2 1 := by
  simp only [hasPairing_iff, isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isUnit_zmod_iff]
  decide

/-- Exceptional coexistence at `N = 17`: both chiral (`R = 6, 11`) and antichiral (`R = 7, 10`)
reductions exist. -/
theorem su17_two_to_one_coexistence :
    (∀ R : ZMod 17, IsChiralPairing 17 2 1 R ↔ R = 6 ∨ R = 11) ∧
    (∀ R : ZMod 17, IsAntiChiralPairing 17 2 1 R ↔ R = 7 ∨ R = 10) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Exact $SU(N)_2 \to SU(N)_1$ / $\overline{SU(N)_1}$ pairing table for `N = 19, 21, 23`,
showing no pairing for `N = 21`. -/
theorem suN_two_to_one_19_to_23 :
    (∀ R : ZMod 19,
      ¬ IsChiralPairing 19 2 1 R ∧ (IsAntiChiralPairing 19 2 1 R ↔ R = 6 ∨ R = 13)) ∧
    ¬ HasPairing 21 2 1 ∧
    (∀ R : ZMod 23,
      (IsChiralPairing 23 2 1 R ↔ R = 5 ∨ R = 18) ∧ ¬ IsAntiChiralPairing 23 2 1 R) := by
  simp only [hasPairing_iff, isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isUnit_zmod_iff]
  decide

/-- Exact coexistence classification for $SU(41)_2 \to SU(41)_1$: chiral `R = 17, 24` and
antichiral `R = 11, 30`. -/
theorem su41_two_to_one_coexistence :
    (∀ R : ZMod 41, IsChiralPairing 41 2 1 R ↔ R = 17 ∨ R = 24) ∧
    (∀ R : ZMod 41, IsAntiChiralPairing 41 2 1 R ↔ R = 11 ∨ R = 30) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Exact coexistence classification for $SU(73)_2 \to SU(73)_1$: chiral `R = 32, 41` and
antichiral `R = 12, 61`. -/
theorem su73_two_to_one_coexistence :
    (∀ R : ZMod 73, IsChiralPairing 73 2 1 R ↔ R = 32 ∨ R = 41) ∧
    (∀ R : ZMod 73, IsAntiChiralPairing 73 2 1 R ↔ R = 12 ∨ R = 61) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Exact coexistence classification for $SU(89)_2 \to SU(89)_1$: chiral `R = 25, 64` and
antichiral `R = 40, 49`. -/
theorem su89_two_to_one_coexistence :
    (∀ R : ZMod 89, IsChiralPairing 89 2 1 R ↔ R = 25 ∨ R = 64) ∧
    (∀ R : ZMod 89, IsAntiChiralPairing 89 2 1 R ↔ R = 40 ∨ R = 49) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Exact coexistence classification for $SU(97)_2 \to SU(97)_1$: chiral `R = 14, 83` and
antichiral `R = 17, 80`. -/
theorem su97_two_to_one_coexistence :
    (∀ R : ZMod 97, IsChiralPairing 97 2 1 R ↔ R = 14 ∨ R = 83) ∧
    (∀ R : ZMod 97, IsAntiChiralPairing 97 2 1 R ↔ R = 17 ∨ R = 80) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

end OddLevelTwoTable

/-! ### General Odd-Prime Classification via Quadratic Residues Mod 8 -/

section OddPrimeClassification

private lemma intCast_two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((2 : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
  have hdp : p ∣ 2 := Int.ofNat_dvd.mp hd
  rcases Nat.prime_two.eq_one_or_self_of_dvd p hdp with rfl | rfl
  · exact hp.ne_one rfl
  · exact hp2 rfl

private lemma intCast_neg_one_ne_zero_zmod {p : ℕ} (hp : p.Prime) :
    ((-1 : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have hd : (p : ℤ) ∣ -1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp h0
  have hdp : p ∣ 1 := Int.ofNat_dvd.mp (dvd_neg.mp hd)
  exact hp.ne_one (Nat.dvd_one.mp hdp)

private lemma intCast_neg_two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((-2 : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  have h20 : ((2 : ℤ) : ZMod p) = 0 := by linear_combination -h0
  exact intCast_two_ne_zero_zmod hp hp2 h20

/-- For any odd prime `p`, chiral-chiral pairing `SU(p)_2 → SU(p)_1` exists iff
`p % 8 = 1 ∨ p % 8 = 7`. -/
theorem exists_isChiralPairing_prime_two_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ R : ZMod p, IsChiralPairing p 2 1 R) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using intCast_two_ne_zero_zmod hp hp2
  have hiff : (∃ R : ZMod p, IsChiralPairing p 2 1 R) ↔ IsSquare (2 : ZMod p) := by
    constructor
    · rintro ⟨R, hR⟩
      have hz := (isChiralPairing_iff_zmod p 2 1 R).mp hR
      refine ⟨R, ?_⟩
      simpa [sq] using hz.2
    · rintro ⟨R, hR⟩
      have hsq : (2 : ZMod p) = R ^ 2 := by simpa [sq] using hR
      have hRne : R ≠ 0 := fun h0 ↦ h2ne (by rw [hsq, h0]; norm_num)
      refine ⟨R, (isChiralPairing_iff_zmod p 2 1 R).mpr ?_⟩
      exact ⟨isUnit_iff_ne_zero.mpr hRne, by simpa using hsq⟩
  rw [hiff, ZMod.exists_sq_eq_two_iff hp2]

/-- For any odd prime `p`, chiral-antichiral pairing `SU(p)_2 → \overline{SU(p)_1}` exists iff
`p % 8 = 1 ∨ p % 8 = 3`. -/
theorem exists_isAntiChiralPairing_prime_two_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ R : ZMod p, IsAntiChiralPairing p 2 1 R) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : ((-2 : ℤ) : ZMod p) ≠ 0 := intCast_neg_two_ne_zero_zmod hp hp2
  have hm1ne : ((-1 : ℤ) : ZMod p) ≠ 0 := intCast_neg_one_ne_zero_zmod hp
  have h2pne : ((2 : ℤ) : ZMod p) ≠ 0 := intCast_two_ne_zero_zmod hp hp2
  have hiff : (∃ R : ZMod p, IsAntiChiralPairing p 2 1 R) ↔ IsSquare ((-2 : ℤ) : ZMod p) := by
    constructor
    · rintro ⟨R, hR⟩
      have hz := (isAntiChiralPairing_iff_zmod p 2 1 R).mp hR
      refine ⟨R, ?_⟩
      have hsq : (2 : ZMod p) = -(R ^ 2) := by simpa using hz.2
      have hneg : ((-2 : ℤ) : ZMod p) = R ^ 2 := by push_cast; linear_combination -hsq
      simpa [sq] using hneg
    · rintro ⟨R, hR⟩
      have hsq : ((-2 : ℤ) : ZMod p) = R ^ 2 := by simpa [sq] using hR
      have hRne : R ≠ 0 := fun h0 ↦ h2ne (by rw [hsq, h0]; norm_num)
      refine ⟨R, (isAntiChiralPairing_iff_zmod p 2 1 R).mpr ?_⟩
      refine ⟨isUnit_iff_ne_zero.mpr hRne, ?_⟩
      push_cast at hsq ⊢
      linear_combination -hsq
  rw [hiff, ← legendreSym.eq_one_iff p h2ne]
  have hmul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    simpa using legendreSym.mul p (-1) 2
  rw [hmul]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hm1_one : legendreSym p (-1) = 1 ↔ p % 4 ≠ 3 := by
    rw [legendreSym.eq_one_iff p hm1ne]
    simpa using (ZMod.exists_sq_eq_neg_one_iff (p := p))
  have hm1_neg : legendreSym p (-1) = -1 ↔ p % 4 = 3 := by
    rw [legendreSym.eq_neg_one_iff p]
    simpa [not_not] using not_congr (ZMod.exists_sq_eq_neg_one_iff (p := p))
  have h2_one : legendreSym p 2 = 1 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
    rw [legendreSym.eq_one_iff p h2pne]
    simpa using ZMod.exists_sq_eq_two_iff hp2
  have h2_neg : legendreSym p 2 = -1 ↔ ¬ (p % 8 = 1 ∨ p % 8 = 7) := by
    rw [legendreSym.eq_neg_one_iff p]
    simpa using not_congr (ZMod.exists_sq_eq_two_iff hp2)
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h | h | h | h
  · have h4 : p % 4 ≠ 3 := by omega
    have h8 : p % 8 = 1 ∨ p % 8 = 7 := Or.inl h
    rw [hm1_one.mpr h4, h2_one.mpr h8]
    omega
  · have h4 : p % 4 = 3 := by omega
    have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    rw [hm1_neg.mpr h4, h2_neg.mpr h8]
    omega
  · have h4 : p % 4 ≠ 3 := by omega
    have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    rw [hm1_one.mpr h4, h2_neg.mpr h8]
    omega
  · have h4 : p % 4 = 3 := by omega
    have h8 : p % 8 = 1 ∨ p % 8 = 7 := Or.inr h
    rw [hm1_neg.mpr h4, h2_one.mpr h8]
    omega

/-- For any odd prime `p`, `HasPairing p 2 1` holds iff `p % 8 ≠ 5` (i.e., `p % 8 ∈ {1, 3, 7}`).
All primes `p ≡ 5 (mod 8)` (such as `5, 13, …`) satisfy anomaly matching yet admit no pairing.
-/
theorem hasPairing_prime_two_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    HasPairing p 2 1 ↔ p % 8 ≠ 5 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hsplit : HasPairing p 2 1 ↔
      (∃ R : ZMod p, IsChiralPairing p 2 1 R) ∨
      (∃ R : ZMod p, IsAntiChiralPairing p 2 1 R) := by
    rw [hasPairing_iff]
    exact ⟨fun ⟨R, h⟩ ↦ h.elim (fun hR ↦ Or.inl ⟨R, hR⟩) (fun hR ↦ Or.inr ⟨R, hR⟩),
      fun h ↦ h.elim (fun ⟨R, hR⟩ ↦ ⟨R, Or.inl hR⟩) (fun ⟨R, hR⟩ ↦ ⟨R, Or.inr hR⟩)⟩
  rw [hsplit, exists_isChiralPairing_prime_two_one_iff hp hp2,
    exists_isAntiChiralPairing_prime_two_one_iff hp hp2]
  omega

/-- Coexistence of both chiral and antichiral pairing for `SU(p)_2 → SU(p)_1` (odd prime `p`)
occurs iff `p % 8 = 1` (e.g. `p = 17, 41, 73, 89, 97`). -/
theorem coexistence_prime_two_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((∃ R₁ : ZMod p, IsChiralPairing p 2 1 R₁) ∧
      (∃ R₂ : ZMod p, IsAntiChiralPairing p 2 1 R₂)) ↔ p % 8 = 1 := by
  rw [exists_isChiralPairing_prime_two_one_iff hp hp2,
    exists_isAntiChiralPairing_prime_two_one_iff hp hp2]
  omega

end OddPrimeClassification

end Papers.arxiv_2610_21478

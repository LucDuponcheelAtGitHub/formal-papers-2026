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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Multiset.Count
public import Papers.arxiv_2610_21478.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Units

/-!
# $\mathbb{Z}_N$ Pairing and Anomaly Matching for $SU(N)_K$ Models

Proves the general arithmetic characterizations and equivalences connecting half-integer spin
simple-current pairing, algebraic generalized quantum dimension (AGQD) charge multisets,
symmetry- and defect-resolved charge matching, and level-gcd anomaly matching for $\mathbb{Z}_N$
simple currents in $SU(N)_K$ Wess--Zumino--Witten models.

## Main declarations

- Section 3 (conformal dimension parity and pairing): `suNConformalDim_forall_isHalfInteger_iff`,
  `suNConformalDim_two_isHalfInteger_iff`, `suNConformalDim_sub_isHalfInteger_iff`,
  `suNConformalDim_add_isHalfInteger_iff`, `isChiralPairing_iff_zmod`,
  `isAntiChiralPairing_iff_zmod`, `isChiralPairing_one_iff`, `isAntiChiralPairing_one_iff`.
- Section 4 (charges, AGQDs, unit lifting, and multiset anomaly matching):
  `suNCharge_modOneEq_mul`, `suNAGQD_eq_exp_mul`, `suNCharge_one_neg_one_modOneEq`,
  `gcd_mul_sub_one_eq_gcd`, `exists_unit_mul_zmod_eq_iff_gcd_eq`, `count_one_suNChargeMultiset`,
  `count_one_suNConjChargeMultiset`, `suNChargeMultiset_eq_suNChargeMultiset_iff`,
  `suNChargeMultiset_eq_suNConjChargeMultiset_iff`, `isMultisetMatchedChiral_iff_isAnomalyMatched`,
  `isMultisetMatchedAntiChiral_iff_isAnomalyMatched`.
- Section 4 (symmetry-defect matching and pairing versus anomaly matching):
  `isSymmetryDefectChiral_iff_zmod`, `isSymmetryDefectAntiChiral_iff_zmod`,
  `exists_symmetryDefect_iff_isAnomalyMatched`, `isSymmetryDefectChiral_diag_iff_isChiralPairing`,
  `isSymmetryDefectAntiChiral_diag_iff_isAntiChiralPairing`,
  `forall_suNCharge_modOneEq_iff_isChiralPairing`,
  `forall_suNCharge_modOneEq_neg_iff_isAntiChiralPairing`, `hasPairing_imp_isAnomalyMatched`.

## Source correspondence

- `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`):
  - Sec. 3 (`\label{section_pairing}`, `\label{eq:conformal_dim_ZNcurrent}`,
    `\label{general_pairing}`, `\label{general_structure_preservation}`, `\label{eq:halfint}`):
    modular characterizations of half-integer spin simple currents and pairing conditions.
  - Sec. 4 (`\label{section_anomaly}`, `\label{condition_anomaly}`,
    `\label{anomaly_matching_equation}`, `\label{defect_symmetry_mapping}`):
    charge formulas, AGQDs, multiset anomaly matching, symmetry-defect matching, and the proof
    that compatible symmetry-defect charge preservation characterizes pairing.

## Formalization notes

- In `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`), Eq. (42) (line 388) displays
  `Q_J(J^l) = \pm Q_{J'^q}(J'^{lR}) \pmod 1` with superscript `q` in place of `R`; the
  intended and valid identity `ModOneEq (suNCharge N K 1 l) (± suNCharge N K' R (l * R))` is
  formalized in `forall_suNCharge_modOneEq_iff_isChiralPairing` and
  `forall_suNCharge_modOneEq_neg_iff_isAntiChiralPairing`.
-/

public section

namespace Papers.arxiv_2610_21478

/-! ### Private Arithmetic Helpers -/

private lemma exists_int_eq_int_div_nat {N : ℕ} [NeZero N] (a : ℤ) :
    (∃ m : ℤ, (a : ℚ) / (N : ℚ) = (m : ℚ)) ↔ (a : ZMod N) = 0 := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    have hq : (a : ℚ) = ((N : ℤ) * m : ℤ) := by
      push_cast
      linarith [(div_eq_iff hN0).mp hm]
    exact ⟨m, by exact_mod_cast hq⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq : (a : ℚ) = (m : ℚ) * (N : ℚ) := by
      have h1 : (a : ℚ) = ((N : ℤ) * m : ℤ) := by exact_mod_cast hm
      push_cast at h1
      linarith
    exact (div_eq_iff hN0).mpr hq

private lemma modOneEq_int_div_nat_iff {N : ℕ} [NeZero N] (a b : ℤ) :
    ModOneEq ((a : ℚ) / (N : ℚ)) ((b : ℚ) / (N : ℚ)) ↔ (a : ZMod N) = (b : ZMod N) := by
  have h : (a : ℚ) / (N : ℚ) - (b : ℚ) / (N : ℚ) = ((a - b : ℤ) : ℚ) / (N : ℚ) := by
    push_cast
    ring
  rw [modOneEq_iff]
  simp_rw [h]
  rw [exists_int_eq_int_div_nat, Int.cast_sub, sub_eq_zero]

private lemma two_mul_suNConformalDim (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    2 * suNConformalDim N K l =
      (((l.val : ℤ) * K * ((N : ℤ) - (l.val : ℤ)) : ℤ) : ℚ) / (N : ℚ) := by
  rw [suNConformalDim_def]
  push_cast
  ring

private lemma intCast_suNConformalDim_num {N : ℕ} [NeZero N] (K : ℤ) (l : ZMod N) :
    (((l.val : ℤ) * K * ((N : ℤ) - (l.val : ℤ)) : ℤ) : ZMod N) =
      -(l ^ 2 * (K : ZMod N)) := by
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub]
  rw [ZMod.natCast_zmod_val]
  ring

private lemma nat_gcd_mul_left_of_coprime {a b n : ℕ} (ha : Nat.Coprime a n) :
    Nat.gcd (a * b) n = Nat.gcd b n := by
  apply Nat.dvd_antisymm
  · have hcop : Nat.Coprime (Nat.gcd (a * b) n) a :=
      ha.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) n)
    exact Nat.dvd_gcd (hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (a * b) n))
      (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b n) a) (Nat.gcd_dvd_right b n)

private lemma int_gcd_mul_left_of_coprime {a b : ℤ} {n : ℕ} (ha : Int.gcd a n = 1) :
    Int.gcd (a * b) n = Int.gcd b n := by
  change Nat.gcd (a * b).natAbs n = Nat.gcd b.natAbs n
  rw [Int.natAbs_mul]
  exact nat_gcd_mul_left_of_coprime ha

/-! ### Section 3: Conformal Dimension Parity and Pairing Theorem -/

section PairingConditions

/-- `suNConformalDim N K l` is a half-integer iff `l ^ 2 * K = 0` in `ZMod N`. -/
theorem suNConformalDim_isHalfInteger_iff_zmod (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    IsHalfInteger (suNConformalDim N K l) ↔ l ^ 2 * (K : ZMod N) = 0 := by
  rw [isHalfInteger_iff_two_mul]
  simp_rw [two_mul_suNConformalDim]
  rw [exists_int_eq_int_div_nat, intCast_suNConformalDim_num, neg_eq_zero]

/-- `suNConformalDim N K 1` is a half-integer iff `N ∣ K`. -/
theorem suNConformalDim_one_isHalfInteger_iff (N : ℕ) [NeZero N] (K : ℤ) :
    IsHalfInteger (suNConformalDim N K 1) ↔ (N : ℤ) ∣ K := by
  rw [suNConformalDim_isHalfInteger_iff_zmod, one_pow, one_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Every $\mathbb{Z}_N$ simple current in $SU(N)_K$ has half-integer conformal dimension iff
`N ∣ K`. -/
theorem suNConformalDim_forall_isHalfInteger_iff (N : ℕ) [NeZero N] (K : ℤ) :
    (∀ l : ZMod N, IsHalfInteger (suNConformalDim N K l)) ↔ (N : ℤ) ∣ K := by
  constructor
  · intro h
    exact (suNConformalDim_one_isHalfInteger_iff N K).mp (h 1)
  · intro hK l
    rw [suNConformalDim_isHalfInteger_iff_zmod, (ZMod.intCast_zmod_eq_zero_iff_dvd K N).mpr hK,
      mul_zero]

/-- For $SU(2)_K$, the generator `l = 1` has conformal dimension `K / 4`. -/
theorem suNConformalDim_two_one_eq (K : ℤ) : suNConformalDim 2 K 1 = (K : ℚ) / 4 := by
  rw [suNConformalDim_def]
  have h1 : ((1 : ZMod 2).val : ℚ) = 1 := by decide
  rw [h1]
  norm_num

/-- Haldane periodicity for $SU(2)_K$: `h_J = K / 4` is a half-integer iff `K` is even. -/
theorem suNConformalDim_two_isHalfInteger_iff (K : ℤ) :
    IsHalfInteger (suNConformalDim 2 K 1) ↔ Even K := by
  rw [suNConformalDim_one_isHalfInteger_iff, Int.even_iff]
  constructor <;> intro h <;> omega

/-- `h_J - h_{J'^R}` is a half-integer iff `K = R ^ 2 * K'` in `ZMod N`. -/
theorem suNConformalDim_sub_isHalfInteger_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsHalfInteger (suNConformalDim N K 1 - suNConformalDim N K' R) ↔
      (K : ZMod N) = R ^ 2 * (K' : ZMod N) := by
  rw [isHalfInteger_iff_two_mul]
  have htwo : 2 * (suNConformalDim N K 1 - suNConformalDim N K' R) =
      ((((1 : ZMod N).val : ℤ) * K * ((N : ℤ) - ((1 : ZMod N).val : ℤ)) -
        (R.val : ℤ) * K' * ((N : ℤ) - (R.val : ℤ)) : ℤ) : ℚ) / (N : ℚ) := by
    rw [mul_sub, two_mul_suNConformalDim, two_mul_suNConformalDim]
    push_cast
    ring
  simp_rw [htwo]
  rw [exists_int_eq_int_div_nat, Int.cast_sub, intCast_suNConformalDim_num,
    intCast_suNConformalDim_num, one_pow, one_mul, sub_eq_zero, neg_inj]

/-- `h_J - h_{J'^R}` is a half-integer iff `K ≡ R.val ^ 2 * K' [ZMOD N]`. -/
theorem suNConformalDim_sub_isHalfInteger_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsHalfInteger (suNConformalDim N K 1 - suNConformalDim N K' R) ↔
      K ≡ (R.val : ℤ) ^ 2 * K' [ZMOD N] := by
  rw [suNConformalDim_sub_isHalfInteger_iff_zmod, ← ZMod.intCast_eq_intCast_iff]
  simp

/-- `h_J + h_{J'^R}` is a half-integer iff `K = -(R ^ 2 * K')` in `ZMod N`. -/
theorem suNConformalDim_add_isHalfInteger_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsHalfInteger (suNConformalDim N K 1 + suNConformalDim N K' R) ↔
      (K : ZMod N) = -(R ^ 2 * (K' : ZMod N)) := by
  rw [isHalfInteger_iff_two_mul]
  have htwo : 2 * (suNConformalDim N K 1 + suNConformalDim N K' R) =
      ((((1 : ZMod N).val : ℤ) * K * ((N : ℤ) - ((1 : ZMod N).val : ℤ)) +
        (R.val : ℤ) * K' * ((N : ℤ) - (R.val : ℤ)) : ℤ) : ℚ) / (N : ℚ) := by
    rw [mul_add, two_mul_suNConformalDim, two_mul_suNConformalDim]
    push_cast
    ring
  simp_rw [htwo]
  rw [exists_int_eq_int_div_nat, Int.cast_add, intCast_suNConformalDim_num,
    intCast_suNConformalDim_num, one_pow, one_mul, ← neg_add, neg_eq_zero, add_eq_zero_iff_eq_neg]

/-- `h_J + h_{J'^R}` is a half-integer iff `K ≡ -(R.val ^ 2) * K' [ZMOD N]`. -/
theorem suNConformalDim_add_isHalfInteger_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsHalfInteger (suNConformalDim N K 1 + suNConformalDim N K' R) ↔
      K ≡ -(R.val : ℤ) ^ 2 * K' [ZMOD N] := by
  rw [suNConformalDim_add_isHalfInteger_iff_zmod, ← ZMod.intCast_eq_intCast_iff]
  simp [neg_mul]

/-- Modular characterization of chiral-chiral pairing: `IsChiralPairing N K K' R` holds iff
`R` is a unit in `ZMod N` and `(K : ZMod N) = R ^ 2 * (K' : ZMod N)`. -/
theorem isChiralPairing_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsChiralPairing N K K' R ↔ IsUnit R ∧ (K : ZMod N) = R ^ 2 * (K' : ZMod N) := by
  rw [isChiralPairing_iff, suNConformalDim_sub_isHalfInteger_iff_zmod]

/-- Modular characterization of chiral-antichiral pairing: `IsAntiChiralPairing N K K' R` holds iff
`R` is a unit in `ZMod N` and `(K : ZMod N) = -(R ^ 2 * (K' : ZMod N))`. -/
theorem isAntiChiralPairing_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsAntiChiralPairing N K K' R ↔ IsUnit R ∧ (K : ZMod N) = -(R ^ 2 * (K' : ZMod N)) := by
  rw [isAntiChiralPairing_iff, suNConformalDim_add_isHalfInteger_iff_zmod]

/-- Integer congruence characterization of `IsChiralPairing N K K' R`. -/
theorem isChiralPairing_iff_modEq (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsChiralPairing N K K' R ↔ IsUnit R ∧ K ≡ (R.val : ℤ) ^ 2 * K' [ZMOD N] := by
  rw [isChiralPairing_iff, suNConformalDim_sub_isHalfInteger_iff]

/-- Integer congruence characterization of `IsAntiChiralPairing N K K' R`. -/
theorem isAntiChiralPairing_iff_modEq (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsAntiChiralPairing N K K' R ↔ IsUnit R ∧ K ≡ -(R.val : ℤ) ^ 2 * K' [ZMOD N] := by
  rw [isAntiChiralPairing_iff, suNConformalDim_add_isHalfInteger_iff]

/-- At `R = 1` and `K' = 1`, chiral-chiral pairing reduces to `K ≡ 1 [ZMOD N]`. -/
theorem isChiralPairing_one_iff (N : ℕ) [NeZero N] (K : ℤ) :
    IsChiralPairing N K 1 1 ↔ K ≡ 1 [ZMOD N] := by
  rw [isChiralPairing_iff_zmod]
  simp [isUnit_one, ← ZMod.intCast_eq_intCast_iff]

/-- At `R = 1` and `K' = 1`, chiral-antichiral pairing reduces to `K ≡ -1 [ZMOD N]`. -/
theorem isAntiChiralPairing_one_iff (N : ℕ) [NeZero N] (K : ℤ) :
    IsAntiChiralPairing N K 1 1 ↔ K ≡ -1 [ZMOD N] := by
  rw [isAntiChiralPairing_iff_zmod]
  simp [isUnit_one, ← ZMod.intCast_eq_intCast_iff]

end PairingConditions

/-! ### Section 4: Simple-Current Charges, AGQDs, and Multiset Anomaly Matching -/

section ChargesAndMultisets

/-- Modulo `1`, the $\mathbb{Z}_N$ charge `Q_{J^j}(J^k)` equals `K * j.val * k.val / N`. -/
theorem suNCharge_modOneEq_mul (N : ℕ) [NeZero N] (K : ℤ) (j k : ZMod N) :
    ModOneEq (suNCharge N K j k) ((K : ℚ) * (j.val : ℚ) * (k.val : ℚ) / (N : ℚ)) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hj := ZMod.val_lt j
  have hk := ZMod.val_lt k
  rw [suNCharge_def, suNConformalDim_def, suNConformalDim_def, suNConformalDim_def, ZMod.val_add]
  by_cases hlt : j.val + k.val < N
  · refine ⟨0, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    push_cast
    field_simp
    ring
  · have hle : N ≤ j.val + k.val := Nat.le_of_not_lt hlt
    have hlt2 : j.val + k.val - N < N := by omega
    have hmod : (j.val + k.val) % N = j.val + k.val - N := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt2]
    refine ⟨K * ((N : ℤ) - (j.val : ℤ) - (k.val : ℤ)), ?_⟩
    rw [hmod, Nat.cast_sub hle]
    push_cast
    field_simp
    ring

/-- Explicit exponential formula for the simple-current AGQD `suNAGQD N K j k` (`N ≠ 0`). -/
theorem suNAGQD_eq_exp_mul (N : ℕ) [NeZero N] (K : ℤ) (j k : ZMod N) :
    suNAGQD N K j k =
      Complex.exp (2 * Real.pi * Complex.I * ((K : ℂ) * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
  have hexp := (exp_two_pi_mul_I_eq_iff_modOneEq (suNCharge N K j k)
    ((K : ℚ) * (j.val : ℚ) * (k.val : ℚ) / (N : ℚ))).mpr (suNCharge_modOneEq_mul N K j k)
  have hcast : (((K : ℚ) * (j.val : ℚ) * (k.val : ℚ) / (N : ℚ) : ℚ) : ℂ) =
      (K : ℂ) * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ) := by
    push_cast; ring
  rw [suNAGQD_def, hexp, hcast]

/-- Exact formula `Q_J(J^{N-1}) = K * (N - 1) / N` for `N ≠ 0`. -/
theorem suNCharge_one_neg_one_eq (N : ℕ) [NeZero N] (K : ℤ) :
    suNCharge N K 1 (-1) = (K : ℚ) * ((N : ℚ) - 1) / (N : ℚ) := by
  rw [suNCharge_neg_right, suNConformalDim_def]
  rcases eq_or_ne N 1 with rfl | hN1
  · have h0 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [h0]
    simp
  · rw [ZMod.val_one'' hN1]
    push_cast
    field_simp

/-- Congruence modulo `1` for `Q_J(J^{N-1})` against `K * (N - 1) / N` (`N ≠ 0`). -/
theorem suNCharge_one_neg_one_modOneEq (N : ℕ) [NeZero N] (K : ℤ) :
    ModOneEq (suNCharge N K 1 (-1)) ((K : ℚ) * ((N : ℚ) - 1) / (N : ℚ)) := by
  rw [suNCharge_one_neg_one_eq]
  exact modOneEq_refl _

/-- `gcd(K * (N - 1), N) = gcd(K, N)`. -/
theorem gcd_mul_sub_one_eq_gcd (N : ℕ) (K : ℤ) :
    Nat.gcd ((K * ((N : ℤ) - 1)).natAbs) N = Int.gcd K N := by
  have h1 : K * ((N : ℤ) - 1) = -K + (N : ℤ) * K := by ring
  change Int.gcd (K * ((N : ℤ) - 1)) (N : ℤ) = Int.gcd K (N : ℤ)
  rw [h1, Int.gcd_add_mul_left_left]
  simp [Int.gcd]

/-- Unit-lifting characterization in `ZMod N`: there exists a unit `U : ZMod N` with
`K = U * K'` in `ZMod N` iff `gcd(K, N) = gcd(K', N)`. -/
theorem exists_unit_mul_zmod_eq_iff_gcd_eq (N : ℕ) [NeZero N] (K K' : ℤ) :
    (∃ U : ZMod N, IsUnit U ∧ (K : ZMod N) = U * (K' : ZMod N)) ↔
      Int.gcd K N = Int.gcd K' N := by
  constructor
  · rintro ⟨U, hU, hEq⟩
    have hU' : IsUnit ((U.val : ℤ) : ZMod N) := by simpa using hU
    have hcop : Int.gcd (U.val : ℤ) N = 1 := Int.isUnit_intCast_iff_gcd_eq_one.mp hU'
    have hdvd : (N : ℤ) ∣ K - (U.val : ℤ) * K' := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hEq]
    rcases hdvd with ⟨q, hq⟩
    have hK : K = (U.val : ℤ) * K' + (N : ℤ) * q := by linarith
    have hgcd1 : Int.gcd K N = Int.gcd ((U.val : ℤ) * K') N := by
      rw [hK, Int.gcd_add_mul_left_left]
    rw [hgcd1]
    exact int_gcd_mul_left_of_coprime hcop
  · intro hgcd
    set d : ℕ := Int.gcd K N
    have hd_dvd_N : d ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right K N)
    have hd_pos : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      rw [hd0, zero_dvd_iff] at hd_dvd_N
      exact NeZero.ne N hd_dvd_N
    have hd_dvd_K : (d : ℤ) ∣ K := Int.gcd_dvd_left K N
    have hd_dvd_K' : (d : ℤ) ∣ K' := hgcd ▸ Int.gcd_dvd_left K' N
    rcases hd_dvd_K with ⟨a, ha⟩
    rcases hd_dvd_K' with ⟨b, hb⟩
    set M : ℕ := N / d
    have hMN : M ∣ N := Nat.div_dvd_of_dvd hd_dvd_N
    have hdM : d * M = N := Nat.mul_div_cancel' hd_dvd_N
    have hd_gcd_a : Int.gcd a M = 1 := by
      have hmul : d * Int.gcd a M = d * 1 := by
        calc d * Int.gcd a M
            = (d : ℤ).natAbs * Int.gcd a (M : ℤ) := by simp
          _ = Int.gcd ((d : ℤ) * a) ((d : ℤ) * (M : ℤ)) := (Int.gcd_mul_left (d : ℤ) a M).symm
          _ = Int.gcd K (N : ℤ) := by
              rw [← ha]
              congr 1
              exact_mod_cast hdM
          _ = d * 1 := by simp [d]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hd_gcd_b : Int.gcd b M = 1 := by
      have hmul : d * Int.gcd b M = d * 1 := by
        calc d * Int.gcd b M
            = (d : ℤ).natAbs * Int.gcd b (M : ℤ) := by simp
          _ = Int.gcd ((d : ℤ) * b) ((d : ℤ) * (M : ℤ)) := (Int.gcd_mul_left (d : ℤ) b M).symm
          _ = Int.gcd K' (N : ℤ) := by
              rw [← hb]
              congr 1
              exact_mod_cast hdM
          _ = d * 1 := by simp [d, hgcd]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have ha_unit : IsUnit (a : ZMod M) := Int.isUnit_intCast_iff_gcd_eq_one.mpr hd_gcd_a
    have hb_unit : IsUnit (b : ZMod M) := Int.isUnit_intCast_iff_gcd_eq_one.mpr hd_gcd_b
    let u₀ : (ZMod M)ˣ := ha_unit.unit * hb_unit.unit⁻¹
    rcases ZMod.unitsMap_surjective hMN u₀ with ⟨U, hU⟩
    let u : ZMod N := U
    refine ⟨u, U.isUnit, ?_⟩
    have hcast_eq : (u.val : ZMod M) * (b : ZMod M) = (a : ZMod M) := by
      have h1 : (ZMod.castHom hMN (ZMod M)) u = (u.val : ZMod M) := by
        rw [← ZMod.natCast_zmod_val u]
        simp
      have h2 : (ZMod.castHom hMN (ZMod M)) u = (u₀ : ZMod M) := by
        change ((ZMod.unitsMap hMN U : (ZMod M)ˣ) : ZMod M) = (u₀ : ZMod M)
        rw [hU]
      calc (u.val : ZMod M) * (b : ZMod M)
          = (u₀ : ZMod M) * (hb_unit.unit : ZMod M) := by rw [← h1, h2]; simp
        _ = (a : ZMod M) := by simp [u₀, mul_assoc]
    have hdvdM : (M : ℤ) ∣ a - (u.val : ℤ) * b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hcast_eq, sub_self]
    rcases hdvdM with ⟨q, hq⟩
    have hdvdN : (N : ℤ) ∣ K - (u.val : ℤ) * K' := by
      refine ⟨q, ?_⟩
      have hN_cast : (N : ℤ) = (d : ℤ) * (M : ℤ) := by exact_mod_cast hdM.symm
      calc K - (u.val : ℤ) * K'
          = (d : ℤ) * (a - (u.val : ℤ) * b) := by rw [ha, hb]; ring
        _ = (d : ℤ) * ((M : ℤ) * q) := by rw [hq]
        _ = (N : ℤ) * q := by rw [hN_cast]; ring
    rw [← sub_eq_zero]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (K - (u.val : ℤ) * K') N).mpr hdvdN
    simpa using hz

private noncomputable def zmodPhase (N : ℕ) (x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (N : ℂ)))

private lemma zmodPhase_def (N : ℕ) (x : ZMod N) :
    zmodPhase N x = Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (N : ℂ))) := rfl

private lemma suNAGQD_eq_zmodPhase (N : ℕ) [NeZero N] (K : ℤ) (r l : ZMod N) :
    suNAGQD N K r l = zmodPhase N ((K : ZMod N) * r * l) := by
  rw [suNAGQD_eq_exp_mul, zmodPhase_def]
  have h1 : ((K : ℂ) * (r.val : ℂ) * (l.val : ℂ) / (N : ℂ)) =
      ((((K * (r.val : ℤ) * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    push_cast; ring
  have h2 : ((((K : ZMod N) * r * l).val : ℂ) / (N : ℂ)) =
      (((((K : ZMod N) * r * l).val : ℤ) : ℚ) / (N : ℚ) : ℚ) := by
    push_cast; ring
  rw [h1, h2, exp_two_pi_mul_I_eq_iff_modOneEq, modOneEq_int_div_nat_iff]
  simp

private lemma star_zmodPhase (N : ℕ) [NeZero N] (x : ZMod N) :
    star (zmodPhase N x) = zmodPhase N (-x) := by
  rw [zmodPhase_def, zmodPhase_def, RCLike.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((x.val : ℂ) / (N : ℂ))) =
      2 * Real.pi * Complex.I * ((((-(x.val : ℤ) : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  have h2 : ((((-x).val : ℂ) / (N : ℂ))) = (((((-x).val : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    push_cast; ring
  rw [hconj, h2, exp_two_pi_mul_I_eq_iff_modOneEq, modOneEq_int_div_nat_iff]
  simp

private lemma zmodPhase_eq_one_iff (N : ℕ) [NeZero N] (x : ZMod N) :
    zmodPhase N x = 1 ↔ x = 0 := by
  rw [zmodPhase_def]
  have harg : ((x.val : ℂ) / (N : ℂ)) = ((((x.val : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    push_cast; ring
  rw [harg, exp_two_pi_mul_I_eq_one_iff, exists_int_eq_int_div_nat]
  simp

private lemma multiset_map_zmod_unit_mul {N : ℕ} [NeZero N] (U : ZMod N) (hU : IsUnit U)
    (f : ZMod N → ℂ) :
    ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ f (U * l)) =
      (Finset.univ : Finset (ZMod N)).val.map f := by
  let e : Equiv.Perm (ZMod N) := MulAction.toPerm hU.unit
  have he : ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ U * l) =
      (Finset.univ : Finset (ZMod N)).val := by
    have hmap := congrArg Finset.val (Finset.map_univ_equiv e)
    rw [Finset.map_val] at hmap
    exact hmap
  calc ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ f (U * l))
      = ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ U * l).map f := by
          rw [Multiset.map_map]; rfl
    _ = (Finset.univ : Finset (ZMod N)).val.map f := by rw [he]

private lemma suNChargeMultiset_eq_zmodPhase_gcd (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    suNChargeMultiset N K r = (Finset.univ : Finset (ZMod N)).val.map fun l ↦
      zmodPhase N ((Int.gcd (K * (r.val : ℤ)) N : ZMod N) * l) := by
  set d : ℕ := Int.gcd (K * (r.val : ℤ)) N
  have hd_dvd : d ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right (K * (r.val : ℤ)) N)
  have hgcd_d : Int.gcd (K * (r.val : ℤ)) N = Int.gcd (d : ℤ) N := by
    change d = Nat.gcd d N
    exact (Nat.gcd_eq_left hd_dvd).symm
  rcases (exists_unit_mul_zmod_eq_iff_gcd_eq N (K * (r.val : ℤ)) (d : ℤ)).mpr hgcd_d with
    ⟨U, hU, hEq⟩
  have hEq' : (K : ZMod N) * r = U * (d : ZMod N) := by simpa using hEq
  rw [suNChargeMultiset_def]
  have hlhs : ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ suNAGQD N K r l) =
      ((Finset.univ : Finset (ZMod N)).val.map fun l ↦
        zmodPhase N ((d : ZMod N) * (U * l))) := by
    congr 1
    ext l
    rw [suNAGQD_eq_zmodPhase, hEq']
    congr 1
    ring
  rw [hlhs]
  exact multiset_map_zmod_unit_mul U hU (fun l ↦ zmodPhase N ((d : ZMod N) * l))

/-- Every AGQD `q_{J^j, J^k}` in $SU(N)_K$ is an `(N / gcd(K, N))`-th root of unity. -/
theorem suNAGQD_pow_div_gcd_eq_one (N : ℕ) [NeZero N] (K : ℤ) (j k : ZMod N) :
    suNAGQD N K j k ^ (N / Int.gcd K N) = 1 := by
  rw [suNAGQD_eq_exp_mul, ← Complex.exp_nat_mul]
  set d : ℕ := Int.gcd K N
  have hd_dvd_N : d ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right K N)
  have hd_dvd_K : (d : ℤ) ∣ K := Int.gcd_dvd_left K N
  rcases hd_dvd_K with ⟨q, hq⟩
  have hm : (N / d) * d = N := Nat.div_mul_cancel hd_dvd_N
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN_eq : (N : ℂ) = (↑(N / d) : ℂ) * (d : ℂ) := by exact_mod_cast hm.symm
  have hd0 : (d : ℂ) ≠ 0 := fun h0 ↦ hN0 (by rw [hN_eq, h0, mul_zero])
  have hm0 : (↑(N / d) : ℂ) ≠ 0 := fun h0 ↦ hN0 (by rw [hN_eq, h0, zero_mul])
  have hK_eq : (K : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hq
  have harg : (↑(N / d) : ℂ) *
      (2 * Real.pi * Complex.I * ((K : ℂ) * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) =
      2 * Real.pi * Complex.I * (((q * (j.val : ℤ) * (k.val : ℤ) : ℤ) : ℚ) : ℂ) := by
    rw [hN_eq, hK_eq]
    push_cast
    field_simp
  rw [harg, exp_two_pi_mul_I_eq_one_iff]
  exact ⟨q * (j.val : ℤ) * (k.val : ℤ), by push_cast; ring⟩

/-- Canonical form of `suNChargeMultiset N K r` parametrized by `gcd(K * r.val, N)`. -/
theorem suNChargeMultiset_eq_map_gcd (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    suNChargeMultiset N K r = (Finset.univ : Finset (ZMod N)).val.map fun l ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ((Int.gcd (K * (r.val : ℤ)) N : ℂ) * (l.val : ℂ) / (N : ℂ))) := by
  rw [suNChargeMultiset_eq_zmodPhase_gcd]
  congr 1
  ext l
  set d : ℕ := Int.gcd (K * (r.val : ℤ)) N
  rw [zmodPhase_def]
  have h1 : ((((d : ZMod N) * l).val : ℂ) / (N : ℂ)) =
      ((((((d : ZMod N) * l).val : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    push_cast; ring
  have h2 : ((d : ℂ) * (l.val : ℂ) / (N : ℂ)) =
      (((((d : ℤ) * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ) : ℚ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, exp_two_pi_mul_I_eq_iff_modOneEq, modOneEq_int_div_nat_iff]
  simp

/-- The multiplicity of `1` in `suNChargeMultiset N K r` equals `gcd(K * r.val, N)`. -/
theorem count_one_suNChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    (suNChargeMultiset N K r).count 1 = Int.gcd (K * (r.val : ℤ)) N := by
  rw [suNChargeMultiset_eq_zmodPhase_gcd]
  set d : ℕ := Int.gcd (K * (r.val : ℤ)) N
  have hd_dvd_N : d ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right (K * (r.val : ℤ)) N)
  have hd_pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    rw [hd0, zero_dvd_iff] at hd_dvd_N
    exact NeZero.ne N hd_dvd_N
  set m : ℕ := N / d
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd_dvd_N) hd_pos
  have hdm : d * m = N := Nat.mul_div_cancel' hd_dvd_N
  have hmd : m * d = N := by rw [mul_comm, hdm]
  have hiff : ∀ l : ZMod N, zmodPhase N ((d : ZMod N) * l) = 1 ↔ m ∣ l.val := by
    intro l
    rw [zmodPhase_eq_one_iff]
    have hl_cast : ((d * l.val : ℕ) : ZMod N) = (d : ZMod N) * l := by simp
    rw [← hl_cast, ZMod.natCast_eq_zero_iff]
    conv_lhs => arg 1; rw [← hdm]
    exact Nat.mul_dvd_mul_iff_left hd_pos
  let e : Fin d ≃ {l : ZMod N // m ∣ l.val} :=
    { toFun := fun k ↦ ⟨((m * k.val : ℕ) : ZMod N), by
        have hklt : m * k.val < N := hmd ▸ Nat.mul_lt_mul_of_pos_left k.isLt hm_pos
        rw [ZMod.val_natCast_of_lt hklt]
        exact dvd_mul_right m k.val⟩
      invFun := fun ⟨l, hl⟩ ↦ ⟨l.val / m, by
        apply Nat.div_lt_of_lt_mul
        rw [hmd]
        exact ZMod.val_lt l⟩
      left_inv := fun k ↦ by
        ext
        have hklt : m * k.val < N := hmd ▸ Nat.mul_lt_mul_of_pos_left k.isLt hm_pos
        dsimp only
        rw [ZMod.val_natCast_of_lt hklt, Nat.mul_div_right _ hm_pos]
      right_inv := fun ⟨l, hl⟩ ↦ by
        ext1
        have hmuldiv : m * (l.val / m) = l.val := Nat.mul_div_cancel' hl
        simp [hmuldiv] }
  have hcount : ((Finset.univ : Finset (ZMod N)).val.map
      fun l ↦ zmodPhase N ((d : ZMod N) * l)).count 1 =
      (Finset.univ.filter (fun l : ZMod N ↦ m ∣ l.val)).card := by
    rw [Multiset.count_map, ← Finset.filter_val]
    have hfilt : (Finset.univ.filter fun a : ZMod N ↦ 1 = zmodPhase N ((d : ZMod N) * a)) =
        Finset.univ.filter (fun l : ZMod N ↦ m ∣ l.val) :=
      Finset.filter_congr fun l _ ↦ by rw [eq_comm, hiff l]
    rw [hfilt]
    rfl
  rw [hcount, (Fintype.card_subtype (fun l : ZMod N ↦ m ∣ l.val)).symm]
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- When `r` is a unit in `ZMod N`, `(suNChargeMultiset N K r).count 1 = Int.gcd K N`. -/
theorem count_one_suNChargeMultiset_of_isUnit {N : ℕ} [NeZero N] {K : ℤ} {r : ZMod N}
    (hr : IsUnit r) :
    (suNChargeMultiset N K r).count 1 = Int.gcd K N := by
  rw [count_one_suNChargeMultiset]
  have hr' : IsUnit ((r.val : ℤ) : ZMod N) := by simpa using hr
  have hcop : Int.gcd (r.val : ℤ) N = 1 := Int.isUnit_intCast_iff_gcd_eq_one.mp hr'
  rw [mul_comm]
  exact int_gcd_mul_left_of_coprime hcop

/-- Every simple-current charge multiset is invariant under complex conjugation. -/
theorem suNConjChargeMultiset_eq_suNChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    suNConjChargeMultiset N K r = suNChargeMultiset N K r := by
  rw [suNConjChargeMultiset_def, suNChargeMultiset_def, Multiset.map_map]
  have hlhs : ((Finset.univ : Finset (ZMod N)).val.map (star ∘ fun l ↦ suNAGQD N K r l)) =
      (Finset.univ : Finset (ZMod N)).val.map
        (fun l ↦ (fun x ↦ zmodPhase N ((K : ZMod N) * r * x)) ((-1 : ZMod N) * l)) := by
    congr 1
    ext l
    simp only [Function.comp_apply, suNAGQD_eq_zmodPhase, star_zmodPhase]
    congr 1
    ring
  rw [hlhs, multiset_map_zmod_unit_mul (-1) isUnit_one.neg
    (fun x ↦ zmodPhase N ((K : ZMod N) * r * x))]
  congr 1
  ext l
  exact (suNAGQD_eq_zmodPhase N K r l).symm

/-- The multiplicity of `1` in `suNConjChargeMultiset N K r` equals that in
`suNChargeMultiset N K r`. -/
theorem count_one_suNConjChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    (suNConjChargeMultiset N K r).count 1 = (suNChargeMultiset N K r).count 1 := by
  rw [suNConjChargeMultiset_eq_suNChargeMultiset]

/-- Chiral-chiral multiset matching `ℚ_J = ℚ_{J'^R}` for a unit `R : ZMod N` holds iff
`IsAnomalyMatched N K K'`. -/
theorem suNChargeMultiset_eq_suNChargeMultiset_iff {N : ℕ} [NeZero N] {K K' : ℤ} {R : ZMod N}
    (hR : IsUnit R) :
    suNChargeMultiset N K 1 = suNChargeMultiset N K' R ↔ IsAnomalyMatched N K K' := by
  rw [isAnomalyMatched_iff]
  constructor
  · intro heq
    have hcount := congrArg (fun m : Multiset ℂ ↦ m.count 1) heq
    rw [count_one_suNChargeMultiset_of_isUnit isUnit_one,
      count_one_suNChargeMultiset_of_isUnit hR] at hcount
    exact hcount
  · intro hgcd
    rcases (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mpr hgcd with ⟨U, hU, hEq⟩
    let rInv : ZMod N := (hR.unit⁻¹ : (ZMod N)ˣ)
    have hrInv_mul : rInv * R = 1 := by
      have h1 : (hR.unit⁻¹ : (ZMod N)ˣ) * hR.unit = 1 := inv_mul_cancel _
      have h2 := congrArg Units.val h1
      simp only [Units.val_mul, IsUnit.unit_spec, Units.val_one] at h2
      exact h2
    have hU' : IsUnit (U * rInv) := hU.mul (Units.isUnit _)
    have hEq' : (K : ZMod N) * 1 = (U * rInv) * ((K' : ZMod N) * R) := by
      calc (K : ZMod N) * 1
          = U * (K' : ZMod N) := by rw [mul_one, hEq]
        _ = U * (rInv * R) * (K' : ZMod N) := by rw [hrInv_mul, mul_one]
        _ = (U * rInv) * ((K' : ZMod N) * R) := by ring
    rw [suNChargeMultiset_def, suNChargeMultiset_def]
    have hlhs : ((Finset.univ : Finset (ZMod N)).val.map fun l ↦ suNAGQD N K 1 l) =
        ((Finset.univ : Finset (ZMod N)).val.map fun l ↦
          (fun x ↦ zmodPhase N ((K' : ZMod N) * R * x)) ((U * rInv) * l)) := by
      congr 1
      ext l
      rw [suNAGQD_eq_zmodPhase, hEq']
      congr 1
      ring
    rw [hlhs, multiset_map_zmod_unit_mul (U * rInv) hU'
      (fun x ↦ zmodPhase N ((K' : ZMod N) * R * x))]
    congr 1
    ext l
    exact (suNAGQD_eq_zmodPhase N K' R l).symm

/-- Chiral-antichiral multiset matching `ℚ_J = \overline{ℚ_{J'^R}}` for a unit `R : ZMod N`
holds iff `IsAnomalyMatched N K K'`. -/
theorem suNChargeMultiset_eq_suNConjChargeMultiset_iff {N : ℕ} [NeZero N] {K K' : ℤ}
    {R : ZMod N} (hR : IsUnit R) :
    suNChargeMultiset N K 1 = suNConjChargeMultiset N K' R ↔ IsAnomalyMatched N K K' := by
  rw [suNConjChargeMultiset_eq_suNChargeMultiset]
  exact suNChargeMultiset_eq_suNChargeMultiset_iff hR

/-- `IsMultisetMatchedChiral N K K' R` (for a unit `R`) is equivalent to `IsAnomalyMatched`. -/
theorem isMultisetMatchedChiral_iff_isAnomalyMatched {N : ℕ} [NeZero N] {K K' : ℤ} {R : ZMod N}
    (hR : IsUnit R) :
    IsMultisetMatchedChiral N K K' R ↔ IsAnomalyMatched N K K' := by
  rw [isMultisetMatchedChiral_iff]
  exact ⟨fun h ↦ (suNChargeMultiset_eq_suNChargeMultiset_iff hR).mp h.2,
    fun h ↦ ⟨hR, (suNChargeMultiset_eq_suNChargeMultiset_iff hR).mpr h⟩⟩

/-- `IsMultisetMatchedAntiChiral N K K' R` (for a unit `R`) is equivalent to
`IsAnomalyMatched`. -/
theorem isMultisetMatchedAntiChiral_iff_isAnomalyMatched {N : ℕ} [NeZero N] {K K' : ℤ}
    {R : ZMod N} (hR : IsUnit R) :
    IsMultisetMatchedAntiChiral N K K' R ↔ IsAnomalyMatched N K K' := by
  rw [isMultisetMatchedAntiChiral_iff]
  exact ⟨fun h ↦ (suNChargeMultiset_eq_suNConjChargeMultiset_iff hR).mp h.2,
    fun h ↦ ⟨hR, (suNChargeMultiset_eq_suNConjChargeMultiset_iff hR).mpr h⟩⟩

/-- Existence of chiral-chiral multiset anomaly matching is equivalent to `IsAnomalyMatched`. -/
theorem exists_isMultisetMatchedChiral_iff_isAnomalyMatched (N : ℕ) [NeZero N] (K K' : ℤ) :
    (∃ R : ZMod N, IsMultisetMatchedChiral N K K' R) ↔ IsAnomalyMatched N K K' :=
  ⟨fun ⟨_, hR, heq⟩ ↦ (suNChargeMultiset_eq_suNChargeMultiset_iff hR).mp heq,
    fun h ↦ ⟨1, (isMultisetMatchedChiral_iff_isAnomalyMatched isUnit_one).mpr h⟩⟩

/-- Existence of chiral-antichiral multiset anomaly matching is equivalent to
`IsAnomalyMatched`. -/
theorem exists_isMultisetMatchedAntiChiral_iff_isAnomalyMatched (N : ℕ) [NeZero N] (K K' : ℤ) :
    (∃ R : ZMod N, IsMultisetMatchedAntiChiral N K K' R) ↔ IsAnomalyMatched N K K' :=
  ⟨fun ⟨_, hR, heq⟩ ↦ (suNChargeMultiset_eq_suNConjChargeMultiset_iff hR).mp heq,
    fun h ↦ ⟨1, (isMultisetMatchedAntiChiral_iff_isAnomalyMatched isUnit_one).mpr h⟩⟩

end ChargesAndMultisets

/-! ### Section 4: Symmetry-Defect Matching and Pairing vs. Anomaly Matching -/

section SymmetryDefectMatching

private lemma suNCharge_one_neg_one_modOneEq_neg (N : ℕ) [NeZero N] (K : ℤ) :
    ModOneEq (suNCharge N K 1 (-1)) (((-K : ℤ) : ℚ) / (N : ℚ)) := by
  refine ⟨K, ?_⟩
  rw [suNCharge_one_neg_one_eq]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast
  field_simp
  ring

private lemma suNCharge_neg_right_modOneEq (N : ℕ) [NeZero N] (K' : ℤ) (R U : ZMod N) :
    ModOneEq (suNCharge N K' R (-U))
      (((-(K' * (R.val : ℤ) * (U.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) := by
  apply modOneEq_trans (suNCharge_modOneEq_mul N K' R (-U))
  have h1 : (K' : ℚ) * (R.val : ℚ) * ((-U).val : ℚ) / (N : ℚ) =
      ((K' * (R.val : ℤ) * ((-U).val : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
    push_cast; ring
  rw [h1, modOneEq_int_div_nat_iff]
  simp

private lemma suNCharge_one_l_modOneEq (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    ModOneEq (suNCharge N K 1 l) (((K * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) := by
  apply modOneEq_trans (suNCharge_modOneEq_mul N K 1 l)
  have hq : (K : ℚ) * ((1 : ZMod N).val : ℚ) * (l.val : ℚ) / (N : ℚ) =
      ((K * ((1 : ZMod N).val : ℤ) * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
    push_cast; ring
  rw [hq, modOneEq_int_div_nat_iff]
  simp

private lemma suNCharge_R_lR_modOneEq (N : ℕ) [NeZero N] (K' : ℤ) (R l : ZMod N) :
    ModOneEq (suNCharge N K' R (l * R))
      (((K' * (R.val : ℤ) ^ 2 * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) := by
  apply modOneEq_trans (suNCharge_modOneEq_mul N K' R (l * R))
  have hq : (K' : ℚ) * (R.val : ℚ) * ((l * R).val : ℚ) / (N : ℚ) =
      ((K' * (R.val : ℤ) * ((l * R).val : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
    push_cast; ring
  rw [hq, modOneEq_int_div_nat_iff]
  simp
  ring

/-- Modular characterization of symmetry- and defect-resolved chiral-chiral charge matching:
`IsSymmetryDefectChiral N K K' R U` holds iff `R` and `U` are units in `ZMod N` and
`(K : ZMod N) = R * U * (K' : ZMod N)`. -/
theorem isSymmetryDefectChiral_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ (K : ZMod N) = R * U * (K' : ZMod N) := by
  rw [isSymmetryDefectChiral_iff]
  have hequiv : ModOneEq (suNCharge N K 1 (-1)) (suNCharge N K' R (-U)) ↔
      (K : ZMod N) = R * U * (K' : ZMod N) := by
    have htrans : ModOneEq (suNCharge N K 1 (-1)) (suNCharge N K' R (-U)) ↔
        ModOneEq (((-K : ℤ) : ℚ) / (N : ℚ))
          (((-(K' * (R.val : ℤ) * (U.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) :=
      ⟨fun h ↦ modOneEq_trans (modOneEq_symm (suNCharge_one_neg_one_modOneEq_neg N K))
          (modOneEq_trans h (suNCharge_neg_right_modOneEq N K' R U)),
        fun h ↦ modOneEq_trans (suNCharge_one_neg_one_modOneEq_neg N K)
          (modOneEq_trans h (modOneEq_symm (suNCharge_neg_right_modOneEq N K' R U)))⟩
    rw [htrans, modOneEq_int_div_nat_iff]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, neg_inj]
    constructor <;> intro h <;> linear_combination h
  rw [hequiv]

/-- Modular characterization of symmetry- and defect-resolved chiral-antichiral charge
matching: `IsSymmetryDefectAntiChiral N K K' R U` holds iff `R` and `U` are units in
`ZMod N` and `(K : ZMod N) = -(R * U * (K' : ZMod N))`. -/
theorem isSymmetryDefectAntiChiral_iff_zmod (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectAntiChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ (K : ZMod N) = -(R * U * (K' : ZMod N)) := by
  rw [isSymmetryDefectAntiChiral_iff]
  have hneg : ModOneEq (-(suNCharge N K' R (-U)))
      (((K' * (R.val : ℤ) * (U.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) := by
    rw [← modOneEq_neg_iff]
    have hq : -(((K' * (R.val : ℤ) * (U.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) =
        (((-(K' * (R.val : ℤ) * (U.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) := by
      push_cast; ring
    rw [neg_neg, hq]
    exact suNCharge_neg_right_modOneEq N K' R U
  have hequiv : ModOneEq (suNCharge N K 1 (-1)) (-(suNCharge N K' R (-U))) ↔
      (K : ZMod N) = -(R * U * (K' : ZMod N)) := by
    have htrans : ModOneEq (suNCharge N K 1 (-1)) (-(suNCharge N K' R (-U))) ↔
        ModOneEq (((-K : ℤ) : ℚ) / (N : ℚ))
          (((K' * (R.val : ℤ) * (U.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) :=
      ⟨fun h ↦ modOneEq_trans (modOneEq_symm (suNCharge_one_neg_one_modOneEq_neg N K))
          (modOneEq_trans h hneg),
        fun h ↦ modOneEq_trans (suNCharge_one_neg_one_modOneEq_neg N K)
          (modOneEq_trans h (modOneEq_symm hneg))⟩
    rw [htrans, modOneEq_int_div_nat_iff]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  rw [hequiv]

/-- Integer congruence characterization of `IsSymmetryDefectChiral N K K' R U`. -/
theorem isSymmetryDefectChiral_iff_modEq (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ K ≡ (R.val : ℤ) * (U.val : ℤ) * K' [ZMOD N] := by
  rw [isSymmetryDefectChiral_iff_zmod]
  constructor
  · rintro ⟨hR, hU, hEq⟩
    refine ⟨hR, hU, (ZMod.intCast_eq_intCast_iff K ((R.val : ℤ) * (U.val : ℤ) * K') N).mp ?_⟩
    simpa using hEq
  · rintro ⟨hR, hU, hmod⟩
    refine ⟨hR, hU, ?_⟩
    have hEq := (ZMod.intCast_eq_intCast_iff K ((R.val : ℤ) * (U.val : ℤ) * K') N).mpr hmod
    simpa using hEq

/-- Integer congruence characterization of `IsSymmetryDefectAntiChiral N K K' R U`. -/
theorem isSymmetryDefectAntiChiral_iff_modEq (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectAntiChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ K ≡ -(R.val : ℤ) * (U.val : ℤ) * K' [ZMOD N] := by
  rw [isSymmetryDefectAntiChiral_iff_zmod]
  constructor
  · rintro ⟨hR, hU, hEq⟩
    refine ⟨hR, hU, (ZMod.intCast_eq_intCast_iff K (-(R.val : ℤ) * (U.val : ℤ) * K') N).mp ?_⟩
    simpa [neg_mul] using hEq
  · rintro ⟨hR, hU, hmod⟩
    refine ⟨hR, hU, ?_⟩
    have hEq := (ZMod.intCast_eq_intCast_iff K (-(R.val : ℤ) * (U.val : ℤ) * K') N).mpr hmod
    simpa [neg_mul] using hEq

/-- Existence of a chiral-chiral symmetry-defect match is equivalent to `IsAnomalyMatched`. -/
theorem exists_isSymmetryDefectChiral_iff_isAnomalyMatched (N : ℕ) (K K' : ℤ) :
    (∃ R U : ZMod N, IsSymmetryDefectChiral N K K' R U) ↔ IsAnomalyMatched N K K' := by
  constructor
  · rintro ⟨R, U, hN, hR, hU, hmod⟩
    have : NeZero N := ⟨hN⟩
    have hz := (isSymmetryDefectChiral_iff_zmod N K K' R U).mp ⟨hN, hR, hU, hmod⟩
    rw [isAnomalyMatched_iff]
    exact (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mp ⟨R * U, hR.mul hU, hz.2.2⟩
  · rintro ⟨hN, hgcd⟩
    have : NeZero N := ⟨hN⟩
    rcases (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mpr hgcd with ⟨U, hU, hEq⟩
    refine ⟨1, U, ?_⟩
    rw [isSymmetryDefectChiral_iff_zmod]
    exact ⟨isUnit_one, hU, by simpa using hEq⟩

/-- Existence of a chiral-antichiral symmetry-defect match is equivalent to
`IsAnomalyMatched`. -/
theorem exists_isSymmetryDefectAntiChiral_iff_isAnomalyMatched (N : ℕ) (K K' : ℤ) :
    (∃ R U : ZMod N, IsSymmetryDefectAntiChiral N K K' R U) ↔ IsAnomalyMatched N K K' := by
  constructor
  · rintro ⟨R, U, hN, hR, hU, hmod⟩
    have : NeZero N := ⟨hN⟩
    have hz := (isSymmetryDefectAntiChiral_iff_zmod N K K' R U).mp ⟨hN, hR, hU, hmod⟩
    rw [isAnomalyMatched_iff]
    refine (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mp ⟨-(R * U), (hR.mul hU).neg, ?_⟩
    linear_combination hz.2.2
  · rintro ⟨hN, hgcd⟩
    have : NeZero N := ⟨hN⟩
    rcases (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mpr hgcd with ⟨U, hU, hEq⟩
    refine ⟨1, -U, ?_⟩
    rw [isSymmetryDefectAntiChiral_iff_zmod]
    exact ⟨isUnit_one, hU.neg, by simpa using hEq⟩

/-- Existence of either chiral or antichiral symmetry-defect charge matching is equivalent to
level-gcd anomaly matching `IsAnomalyMatched N K K'`. -/
theorem exists_symmetryDefect_iff_isAnomalyMatched (N : ℕ) (K K' : ℤ) :
    (∃ R U : ZMod N,
      IsSymmetryDefectChiral N K K' R U ∨ IsSymmetryDefectAntiChiral N K K' R U) ↔
      IsAnomalyMatched N K K' := by
  constructor
  · rintro ⟨R, U, h | h⟩
    · exact (exists_isSymmetryDefectChiral_iff_isAnomalyMatched N K K').mp ⟨R, U, h⟩
    · exact (exists_isSymmetryDefectAntiChiral_iff_isAnomalyMatched N K K').mp ⟨R, U, h⟩
  · intro h
    rcases (exists_isSymmetryDefectChiral_iff_isAnomalyMatched N K K').mpr h with ⟨R, U, hRU⟩
    exact ⟨R, U, Or.inl hRU⟩

/-- Setting `U = R` in `IsSymmetryDefectChiral` recovers `IsChiralPairing`. -/
theorem isSymmetryDefectChiral_diag_iff_isChiralPairing (N : ℕ) (K K' : ℤ) (R : ZMod N) :
    IsSymmetryDefectChiral N K K' R R ↔ IsChiralPairing N K K' R := by
  by_cases hN : N = 0
  · subst hN; simp
  · have : NeZero N := ⟨hN⟩
    rw [isSymmetryDefectChiral_iff_zmod, isChiralPairing_iff_zmod]
    simp [sq]

/-- Setting `U = R` in `IsSymmetryDefectAntiChiral` recovers `IsAntiChiralPairing`. -/
theorem isSymmetryDefectAntiChiral_diag_iff_isAntiChiralPairing (N : ℕ) (K K' : ℤ) (R : ZMod N) :
    IsSymmetryDefectAntiChiral N K K' R R ↔ IsAntiChiralPairing N K K' R := by
  by_cases hN : N = 0
  · subst hN; simp
  · have : NeZero N := ⟨hN⟩
    rw [isSymmetryDefectAntiChiral_iff_zmod, isAntiChiralPairing_iff_zmod]
    simp [sq]

/-- Compatible symmetry and defect charge preservation `Q_J(J^l) ≡ Q_{J'^R}(J'^{lR}) (mod 1)`
for all `l` (with `R` invertible) is equivalent to chiral-chiral pairing `IsChiralPairing`. -/
theorem forall_suNCharge_modOneEq_iff_isChiralPairing {N : ℕ} [NeZero N] {K K' : ℤ} {R : ZMod N}
    (hR : IsUnit R) :
    (∀ l : ZMod N, ModOneEq (suNCharge N K 1 l) (suNCharge N K' R (l * R))) ↔
      IsChiralPairing N K K' R := by
  have hcharge : ∀ l : ZMod N, ModOneEq (suNCharge N K 1 l) (suNCharge N K' R (l * R)) ↔
      ((K : ZMod N) - R ^ 2 * (K' : ZMod N)) * l = 0 := by
    intro l
    have htrans : ModOneEq (suNCharge N K 1 l) (suNCharge N K' R (l * R)) ↔
        ModOneEq (((K * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ))
          (((K' * (R.val : ℤ) ^ 2 * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ)) :=
      ⟨fun h ↦ modOneEq_trans (modOneEq_symm (suNCharge_one_l_modOneEq N K l))
          (modOneEq_trans h (suNCharge_R_lR_modOneEq N K' R l)),
        fun h ↦ modOneEq_trans (suNCharge_one_l_modOneEq N K l)
          (modOneEq_trans h (modOneEq_symm (suNCharge_R_lR_modOneEq N K' R l)))⟩
    rw [htrans, modOneEq_int_div_nat_iff]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hcharge]
  rw [isChiralPairing_iff_zmod]
  constructor
  · intro h
    refine ⟨hR, ?_⟩
    have hm1 := h (-1)
    linear_combination -hm1
  · rintro ⟨_, hEq⟩ l
    rw [hEq, sub_self, zero_mul]

/-- Compatible symmetry and defect charge preservation `Q_J(J^l) ≡ -Q_{J'^R}(J'^{lR}) (mod 1)`
for all `l` (with `R` invertible) is equivalent to chiral-antichiral pairing
`IsAntiChiralPairing`. -/
theorem forall_suNCharge_modOneEq_neg_iff_isAntiChiralPairing {N : ℕ} [NeZero N] {K K' : ℤ}
    {R : ZMod N} (hR : IsUnit R) :
    (∀ l : ZMod N, ModOneEq (suNCharge N K 1 l) (-(suNCharge N K' R (l * R)))) ↔
      IsAntiChiralPairing N K K' R := by
  have hcharge : ∀ l : ZMod N, ModOneEq (suNCharge N K 1 l) (-(suNCharge N K' R (l * R))) ↔
      ((K : ZMod N) + R ^ 2 * (K' : ZMod N)) * l = 0 := by
    intro l
    have h2 : ModOneEq (-(suNCharge N K' R (l * R)))
        (((-(K' * (R.val : ℤ) ^ 2 * (l.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) := by
      rw [← modOneEq_neg_iff]
      have hq' : -(((-(K' * (R.val : ℤ) ^ 2 * (l.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) =
          ((K' * (R.val : ℤ) ^ 2 * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ) := by
        push_cast; ring
      rw [neg_neg, hq']
      exact suNCharge_R_lR_modOneEq N K' R l
    have htrans : ModOneEq (suNCharge N K 1 l) (-(suNCharge N K' R (l * R))) ↔
        ModOneEq (((K * (l.val : ℤ) : ℤ) : ℚ) / (N : ℚ))
          (((-(K' * (R.val : ℤ) ^ 2 * (l.val : ℤ)) : ℤ) : ℚ) / (N : ℚ)) :=
      ⟨fun h ↦ modOneEq_trans (modOneEq_symm (suNCharge_one_l_modOneEq N K l))
          (modOneEq_trans h h2),
        fun h ↦ modOneEq_trans (suNCharge_one_l_modOneEq N K l)
          (modOneEq_trans h (modOneEq_symm h2))⟩
    rw [htrans, modOneEq_int_div_nat_iff]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hcharge]
  rw [isAntiChiralPairing_iff_zmod]
  constructor
  · intro h
    refine ⟨hR, ?_⟩
    have hm1 := h (-1)
    linear_combination -hm1
  · rintro ⟨_, hEq⟩ l
    rw [hEq]
    ring

/-- Every $\mathbb{Z}_N$ pairing implies the anomaly matching condition `gcd(K, N) = gcd(K', N)`.
-/
theorem hasPairing_imp_isAnomalyMatched {N : ℕ} {K K' : ℤ} (h : HasPairing N K K') :
    IsAnomalyMatched N K K' := by
  rcases h with ⟨R, hR | hR⟩
  · exact (exists_isSymmetryDefectChiral_iff_isAnomalyMatched N K K').mp
      ⟨R, R, (isSymmetryDefectChiral_diag_iff_isChiralPairing N K K' R).mpr hR⟩
  · exact (exists_isSymmetryDefectAntiChiral_iff_isAnomalyMatched N K K').mp
      ⟨R, R, (isSymmetryDefectAntiChiral_diag_iff_isAntiChiralPairing N K K' R).mpr hR⟩

end SymmetryDefectMatching

end Papers.arxiv_2610_21478

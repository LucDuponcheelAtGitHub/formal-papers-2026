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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $\mathbb{Z}_N$ Simple Currents in $SU(N)_K$ Models

Defines the conformal dimensions, Casimir twists, $\mathbb{Z}_N$ charges, algebraic generalized
quantum dimensions (AGQDs), charge multisets, pairing conditions, and anomaly matching conditions
for the $\mathbb{Z}_N$ simple currents of level-$K$ $SU(N)$ Wess--Zumino--Witten models.

## Main declarations

- Arithmetic predicates: `IsHalfInteger`, `ModOneEq`, `exp_two_pi_mul_I_eq_iff_modOneEq`.
- $SU(N)_K$ $\mathbb{Z}_N$ simple-current observables: `suNConformalDim`, `suNTwist`, `suNCharge`,
  `suNAGQD`, `suNChargeMultiset`, `suNConjChargeMultiset`.
- Reduction matching predicates: `IsChiralPairing`, `IsAntiChiralPairing`, `HasPairing`,
  `IsMultisetMatchedChiral`, `IsMultisetMatchedAntiChiral`, `IsSymmetryDefectChiral`,
  `IsSymmetryDefectAntiChiral`, `IsAnomalyMatched`.

## Source correspondence

- `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`):
  - `\label{definition_charge}`: `suNCharge`, `suNAGQD`.
  - `\label{eq:conformal_dim_ZNcurrent}`: `suNConformalDim`, `suNConformalDim_nat`.
  - `\label{general_pairing}`, `\label{general_structure_preservation}`: `IsChiralPairing`,
    `IsAntiChiralPairing`, `HasPairing`.
  - `\label{condition_anomaly}`, `\label{anomaly_matching_equation}`: `IsAnomalyMatched`,
    `suNChargeMultiset`, `IsMultisetMatchedChiral`, `IsMultisetMatchedAntiChiral`.
  - `\label{defect_symmetry_mapping}`: `IsSymmetryDefectChiral`, `IsSymmetryDefectAntiChiral`.
-/

public section

namespace Papers.arxiv_2610_21478

/-! ### Half-Integers and Congruence Modulo 1 -/

/-- A rational number `q : ℚ` lies in `(1 / 2) * ℤ`. -/
@[expose] def IsHalfInteger (q : ℚ) : Prop :=
  ∃ m : ℤ, q = (m : ℚ) / 2

/-- Definitional equality for `IsHalfInteger`. -/
lemma isHalfInteger_def (q : ℚ) : IsHalfInteger q = ∃ m : ℤ, q = (m : ℚ) / 2 := rfl

/-- Characterization of `IsHalfInteger q` by `∃ m : ℤ, q = m / 2`. -/
lemma isHalfInteger_iff (q : ℚ) : IsHalfInteger q ↔ ∃ m : ℤ, q = (m : ℚ) / 2 :=
  Iff.rfl

/-- `q : ℚ` is a half-integer iff `2 * q` is an integer. -/
theorem isHalfInteger_iff_two_mul (q : ℚ) : IsHalfInteger q ↔ ∃ m : ℤ, 2 * q = (m : ℚ) := by
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, by ring⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩

/-- Zero is a half-integer. -/
@[simp] theorem isHalfInteger_zero : IsHalfInteger 0 := ⟨0, by norm_num⟩

/-- Every integer cast to `ℚ` is a half-integer. -/
@[simp] theorem isHalfInteger_intCast (m : ℤ) : IsHalfInteger (m : ℚ) :=
  ⟨2 * m, by push_cast; ring⟩

/-- Negation preserves `IsHalfInteger`. -/
@[simp] theorem isHalfInteger_neg_iff (q : ℚ) : IsHalfInteger (-q) ↔ IsHalfInteger q := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩

/-- Addition of half-integers is a half-integer. -/
theorem isHalfInteger_add {p q : ℚ} (hp : IsHalfInteger p) (hq : IsHalfInteger q) :
    IsHalfInteger (p + q) := by
  rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; exact ⟨a + b, by push_cast; ring⟩

/-- Difference of half-integers is a half-integer. -/
theorem isHalfInteger_sub {p q : ℚ} (hp : IsHalfInteger p) (hq : IsHalfInteger q) :
    IsHalfInteger (p - q) := by
  rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; exact ⟨a - b, by push_cast; ring⟩

/-- Two rational numbers `x` and `y` are congruent modulo `1`, i.e., `x - y ∈ ℤ`. -/
@[expose] def ModOneEq (x y : ℚ) : Prop :=
  ∃ m : ℤ, x - y = (m : ℚ)

/-- Definitional equality for `ModOneEq`. -/
lemma modOneEq_def (x y : ℚ) : ModOneEq x y = ∃ m : ℤ, x - y = (m : ℚ) := rfl

/-- Characterization of `ModOneEq x y` by `∃ m : ℤ, x - y = m`. -/
lemma modOneEq_iff (x y : ℚ) : ModOneEq x y ↔ ∃ m : ℤ, x - y = (m : ℚ) := Iff.rfl

/-- Reflexivity of `ModOneEq`. -/
@[simp] theorem modOneEq_refl (x : ℚ) : ModOneEq x x := ⟨0, by simp⟩

/-- Symmetry of `ModOneEq`. -/
theorem modOneEq_symm {x y : ℚ} (h : ModOneEq x y) : ModOneEq y x := by
  rcases h with ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩

/-- Transitivity of `ModOneEq`. -/
theorem modOneEq_trans {x y z : ℚ} (hxy : ModOneEq x y) (hyz : ModOneEq y z) :
    ModOneEq x z := by
  rcases hxy with ⟨m, hm⟩; rcases hyz with ⟨n, hn⟩; exact ⟨m + n, by push_cast; linarith⟩

/-- Congruence modulo `1` is preserved under negation. -/
@[simp] theorem modOneEq_neg_iff (x y : ℚ) : ModOneEq (-x) (-y) ↔ ModOneEq x y := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩

/-- `ModOneEq x y` holds iff `exp(2πi x) = exp(2πi y)`. -/
theorem exp_two_pi_mul_I_eq_iff_modOneEq (x y : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) ↔ ModOneEq x y := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hsub : (2 * Real.pi * Complex.I) * ((x : ℂ) - (y : ℂ)) =
        (2 * Real.pi * Complex.I) * (n : ℂ) := by
      calc (2 * Real.pi * Complex.I) * ((x : ℂ) - (y : ℂ))
          = 2 * Real.pi * Complex.I * (x : ℂ) - 2 * Real.pi * Complex.I * (y : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [hn]; ring
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have hC : (x : ℂ) - (y : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hsub
    exact_mod_cast hC
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hC : (x : ℂ) - (y : ℂ) = (n : ℂ) := by exact_mod_cast hn
    calc 2 * Real.pi * Complex.I * (x : ℂ)
        = 2 * Real.pi * Complex.I * ((y : ℂ) + (n : ℂ)) := by rw [← hC]; ring
      _ = 2 * Real.pi * Complex.I * (y : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by ring

/-- `exp(2πi x) = 1` iff `x` is an integer. -/
theorem exp_two_pi_mul_I_eq_one_iff (x : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 ↔ ∃ m : ℤ, x = (m : ℚ) := by
  have h := exp_two_pi_mul_I_eq_iff_modOneEq x 0
  simpa [modOneEq_iff, sub_zero] using h

/-! ### Conformal Dimensions, Twists, Charges, and AGQDs of $SU(N)_K$ Simple Currents -/

section SUModel

/-- Conformal dimension `h_{J^l} = l * K * (N - l) / (2 * N)` of the `l`-th $\mathbb{Z}_N$
simple current in the $SU(N)_K$ WZW model, with `l : ZMod N` represented by `l.val < N`
(guarded to `0` at `N = 0`). -/
@[expose] def suNConformalDim (N : ℕ) (K : ℤ) (l : ZMod N) : ℚ :=
  if 0 < N then (l.val : ℚ) * (K : ℚ) * ((N : ℚ) - (l.val : ℚ)) / (2 * (N : ℚ)) else 0

/-- Definitional unfolding of `suNConformalDim` for `[NeZero N]`. -/
lemma suNConformalDim_def (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    suNConformalDim N K l =
      (l.val : ℚ) * (K : ℚ) * ((N : ℚ) - (l.val : ℚ)) / (2 * (N : ℚ)) := by
  simp [suNConformalDim, NeZero.pos N]

/-- At `N = 0`, `suNConformalDim` is guarded to `0`. -/
@[simp] theorem suNConformalDim_zero_left (K : ℤ) (l : ZMod 0) :
    suNConformalDim 0 K l = 0 := by
  simp [suNConformalDim]

/-- On `l < N`, `suNConformalDim N K (l : ZMod N)` equals `l * K * (N - l) / (2 * N)`. -/
theorem suNConformalDim_nat (N : ℕ) (K : ℤ) {l : ℕ} (hl : l < N) :
    suNConformalDim N K (l : ZMod N) =
      (l : ℚ) * (K : ℚ) * ((N : ℚ) - (l : ℚ)) / (2 * (N : ℚ)) := by
  have hpos : 0 < N := Nat.zero_lt_of_lt hl
  simp [suNConformalDim, hpos, ZMod.val_natCast_of_lt hl]

/-- The vacuum `l = 0` has conformal dimension `0`. -/
@[simp] theorem suNConformalDim_zero (N : ℕ) (K : ℤ) : suNConformalDim N K 0 = 0 := by
  rw [suNConformalDim]; split_ifs <;> simp

/-- Charge conjugation invariance of the conformal dimension: `h_{J^{N - l}} = h_{J^l}`. -/
@[simp] theorem suNConformalDim_neg (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    suNConformalDim N K (-l) = suNConformalDim N K l := by
  by_cases hl : l = 0
  · subst hl; simp
  · have hlt : l.val < N := ZMod.val_lt l
    have : NeZero l := ⟨hl⟩
    have hval : (-l).val = N - l.val := ZMod.val_neg_of_ne_zero l
    rw [suNConformalDim_def, suNConformalDim_def, hval, Nat.cast_sub hlt.le]
    ring

/-- At level `K = 0`, every simple current has conformal dimension `0`. -/
@[simp] theorem suNConformalDim_level_zero (N : ℕ) (l : ZMod N) :
    suNConformalDim N 0 l = 0 := by
  rw [suNConformalDim]; split_ifs <;> simp

/-- Ribbon twist `θ_{J^l} = exp(2πi h_{J^l})` of the `l`-th $\mathbb{Z}_N$ simple current
in $SU(N)_K$. -/
@[expose] noncomputable def suNTwist (N : ℕ) (K : ℤ) (l : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (suNConformalDim N K l : ℂ))

/-- Definitional unfolding of `suNTwist`. -/
lemma suNTwist_def (N : ℕ) (K : ℤ) (l : ZMod N) :
    suNTwist N K l = Complex.exp (2 * Real.pi * Complex.I * (suNConformalDim N K l : ℂ)) := rfl

/-- The vacuum simple current has ribbon twist `1`. -/
@[simp] theorem suNTwist_zero (N : ℕ) (K : ℤ) : suNTwist N K 0 = 1 := by
  simp [suNTwist_def]

/-- Dual simple currents have equal ribbon twist: `θ_{J^{-l}} = θ_{J^l}`. -/
@[simp] theorem suNTwist_neg (N : ℕ) [NeZero N] (K : ℤ) (l : ZMod N) :
    suNTwist N K (-l) = suNTwist N K l := by
  simp [suNTwist_def]

/-- Every simple-current ribbon twist lies on the unit circle. -/
@[simp] theorem norm_suNTwist (N : ℕ) (K : ℤ) (l : ZMod N) :
    ‖suNTwist N K l‖ = 1 := by
  rw [suNTwist_def]
  have harg : 2 * Real.pi * Complex.I * (suNConformalDim N K l : ℂ) =
      (((2 * Real.pi * (suNConformalDim N K l : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _

/-- The $\mathbb{Z}_N$ charge `Q_{J^j}(J^k) = h_{J^j} + h_{J^k} - h_{J^{j+k}}` in $SU(N)_K$. -/
@[expose] def suNCharge (N : ℕ) (K : ℤ) (j k : ZMod N) : ℚ :=
  suNConformalDim N K j + suNConformalDim N K k - suNConformalDim N K (j + k)

/-- Definitional unfolding of `suNCharge`. -/
lemma suNCharge_def (N : ℕ) (K : ℤ) (j k : ZMod N) :
    suNCharge N K j k =
      suNConformalDim N K j + suNConformalDim N K k - suNConformalDim N K (j + k) := rfl

/-- Symmetry of the simple-current charge `Q_{J^j}(J^k) = Q_{J^k}(J^j)`. -/
theorem suNCharge_comm (N : ℕ) (K : ℤ) (j k : ZMod N) :
    suNCharge N K j k = suNCharge N K k j := by
  simp only [suNCharge_def, add_comm]

/-- The vacuum carries zero charge. -/
@[simp] theorem suNCharge_zero_left (N : ℕ) (K : ℤ) (k : ZMod N) :
    suNCharge N K 0 k = 0 := by
  simp [suNCharge_def]

/-- Inserting the trivial defect adds zero charge. -/
@[simp] theorem suNCharge_zero_right (N : ℕ) (K : ℤ) (j : ZMod N) :
    suNCharge N K j 0 = 0 := by
  simp [suNCharge_def]

/-- At `k = -j` (in particular `j = 1, k = N - 1`), `Q_{J^j}(J^{-j}) = 2 h_{J^j}`. -/
@[simp] theorem suNCharge_neg_right (N : ℕ) [NeZero N] (K : ℤ) (j : ZMod N) :
    suNCharge N K j (-j) = 2 * suNConformalDim N K j := by
  simp only [suNCharge_def, add_neg_cancel, suNConformalDim_zero, suNConformalDim_neg, sub_zero]
  ring

/-- The algebraic generalized quantum dimension (AGQD) phase
`q_{J^j, (J^k)} = exp(2πi Q_{J^j}(J^k))` in $SU(N)_K$. -/
@[expose] noncomputable def suNAGQD (N : ℕ) (K : ℤ) (j k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (suNCharge N K j k : ℂ))

/-- Definitional unfolding of `suNAGQD`. -/
lemma suNAGQD_def (N : ℕ) (K : ℤ) (j k : ZMod N) :
    suNAGQD N K j k = Complex.exp (2 * Real.pi * Complex.I * (suNCharge N K j k : ℂ)) := rfl

/-- Symmetry of simple-current AGQDs: `q_{J^j, (J^k)} = q_{J^k, (J^j)}`. -/
theorem suNAGQD_comm (N : ℕ) (K : ℤ) (j k : ZMod N) :
    suNAGQD N K j k = suNAGQD N K k j := by
  simp only [suNAGQD_def, suNCharge_comm]

/-- Trivial symmetry operator gives AGQD `1`. -/
@[simp] theorem suNAGQD_zero_left (N : ℕ) (K : ℤ) (k : ZMod N) :
    suNAGQD N K 0 k = 1 := by
  simp [suNAGQD_def]

/-- Trivial defect gives AGQD `1`. -/
@[simp] theorem suNAGQD_zero_right (N : ℕ) (K : ℤ) (j : ZMod N) :
    suNAGQD N K j 0 = 1 := by
  simp [suNAGQD_def]

/-- Every simple-current AGQD equals the twist ratio `θ_{J^j} θ_{J^k} θ_{J^{j+k}}⁻¹`. -/
theorem suNAGQD_eq_twist_ratio (N : ℕ) (K : ℤ) (j k : ZMod N) :
    suNAGQD N K j k = suNTwist N K j * suNTwist N K k * (suNTwist N K (j + k))⁻¹ := by
  simp only [suNAGQD_def, suNTwist_def, suNCharge_def, Rat.cast_sub, Rat.cast_add,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- The multiset of $\mathbb{Z}_N$ charge phases `ℚ_{J^r} = {q_{J^r, (J^l)}}_{l=0}^{N-1}`
in $SU(N)_K$. -/
@[expose] noncomputable def suNChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    Multiset ℂ :=
  (Finset.univ : Finset (ZMod N)).val.map fun l ↦ suNAGQD N K r l

/-- Definitional unfolding of `suNChargeMultiset`. -/
lemma suNChargeMultiset_def (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    suNChargeMultiset N K r = (Finset.univ : Finset (ZMod N)).val.map fun l ↦ suNAGQD N K r l :=
  rfl

/-- Cardinality of `suNChargeMultiset N K r` equals `N`. -/
@[simp] theorem card_suNChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    (suNChargeMultiset N K r).card = N := by
  simp [suNChargeMultiset_def, ZMod.card]

/-- Complex-conjugate multiset `\overline{ℚ_{J^r}}` for antichiral reductions. -/
@[expose] noncomputable def suNConjChargeMultiset (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    Multiset ℂ :=
  (suNChargeMultiset N K r).map star

/-- Definitional unfolding of `suNConjChargeMultiset`. -/
lemma suNConjChargeMultiset_def (N : ℕ) [NeZero N] (K : ℤ) (r : ZMod N) :
    suNConjChargeMultiset N K r = (suNChargeMultiset N K r).map star := rfl

end SUModel

/-! ### Pairing and Anomaly Matching Conditions -/

section ReductionPredicates

/-- Chiral-chiral pairing condition `h_J - h_{J'^R} ∈ ℤ / 2` with `R` invertible in `ZMod N`
for a reduction `SU(N)_K → SU(N)_{K'}` (`N ≠ 0`). -/
@[expose] def IsChiralPairing (N : ℕ) (K K' : ℤ) (R : ZMod N) : Prop :=
  N ≠ 0 ∧ IsUnit R ∧ IsHalfInteger (suNConformalDim N K 1 - suNConformalDim N K' R)

/-- Characterization of `IsChiralPairing` for `[NeZero N]`. -/
lemma isChiralPairing_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsChiralPairing N K K' R ↔
      IsUnit R ∧ IsHalfInteger (suNConformalDim N K 1 - suNConformalDim N K' R) := by
  simp [IsChiralPairing, NeZero.ne N]

/-- No chiral-chiral pairing holds when `N = 0`. -/
@[simp] theorem not_isChiralPairing_zero (K K' : ℤ) (R : ZMod 0) :
    ¬ IsChiralPairing 0 K K' R := by
  simp [IsChiralPairing]

/-- Chiral-antichiral pairing condition `h_J + h_{J'^R} ∈ ℤ / 2` with `R` invertible in `ZMod N`
for a reduction `SU(N)_K → \overline{SU(N)_{K'}}` (`N ≠ 0`). -/
@[expose] def IsAntiChiralPairing (N : ℕ) (K K' : ℤ) (R : ZMod N) : Prop :=
  N ≠ 0 ∧ IsUnit R ∧ IsHalfInteger (suNConformalDim N K 1 + suNConformalDim N K' R)

/-- Characterization of `IsAntiChiralPairing` for `[NeZero N]`. -/
lemma isAntiChiralPairing_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsAntiChiralPairing N K K' R ↔
      IsUnit R ∧ IsHalfInteger (suNConformalDim N K 1 + suNConformalDim N K' R) := by
  simp [IsAntiChiralPairing, NeZero.ne N]

/-- No chiral-antichiral pairing holds when `N = 0`. -/
@[simp] theorem not_isAntiChiralPairing_zero (K K' : ℤ) (R : ZMod 0) :
    ¬ IsAntiChiralPairing 0 K K' R := by
  simp [IsAntiChiralPairing]

/-- Existence of either a chiral-chiral or chiral-antichiral $\mathbb{Z}_N$ pairing from
`SU(N)_K` to `SU(N)_{K'}`. -/
@[expose] def HasPairing (N : ℕ) (K K' : ℤ) : Prop :=
  ∃ R : ZMod N, IsChiralPairing N K K' R ∨ IsAntiChiralPairing N K K' R

/-- Characterization of `HasPairing`. -/
lemma hasPairing_iff (N : ℕ) (K K' : ℤ) :
    HasPairing N K K' ↔ ∃ R : ZMod N, IsChiralPairing N K K' R ∨ IsAntiChiralPairing N K K' R :=
  Iff.rfl

/-- Chiral-chiral multiset anomaly matching `ℚ_J = ℚ_{J'^R}` for `IsUnit R`. -/
@[expose] def IsMultisetMatchedChiral (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) : Prop :=
  IsUnit R ∧ suNChargeMultiset N K 1 = suNChargeMultiset N K' R

/-- Characterization of `IsMultisetMatchedChiral`. -/
lemma isMultisetMatchedChiral_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsMultisetMatchedChiral N K K' R ↔
      IsUnit R ∧ suNChargeMultiset N K 1 = suNChargeMultiset N K' R := Iff.rfl

/-- Chiral-antichiral multiset anomaly matching `ℚ_J = \overline{ℚ_{J'^R}}` for `IsUnit R`. -/
@[expose] def IsMultisetMatchedAntiChiral (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) : Prop :=
  IsUnit R ∧ suNChargeMultiset N K 1 = suNConjChargeMultiset N K' R

/-- Characterization of `IsMultisetMatchedAntiChiral`. -/
lemma isMultisetMatchedAntiChiral_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R : ZMod N) :
    IsMultisetMatchedAntiChiral N K K' R ↔
      IsUnit R ∧ suNChargeMultiset N K 1 = suNConjChargeMultiset N K' R := Iff.rfl

/-- Symmetry- and defect-resolved chiral-chiral charge matching
`Q_J(J^{N-1}) ≡ Q_{J'^R}(J'^{U(N-1)}) (mod 1)` for invertible `R, U : ZMod N` (`N ≠ 0`). -/
@[expose] def IsSymmetryDefectChiral (N : ℕ) (K K' : ℤ) (R U : ZMod N) : Prop :=
  N ≠ 0 ∧ IsUnit R ∧ IsUnit U ∧ ModOneEq (suNCharge N K 1 (-1)) (suNCharge N K' R (-U))

/-- Characterization of `IsSymmetryDefectChiral` for `[NeZero N]`. -/
lemma isSymmetryDefectChiral_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ ModOneEq (suNCharge N K 1 (-1)) (suNCharge N K' R (-U)) := by
  simp [IsSymmetryDefectChiral, NeZero.ne N]

/-- No chiral-chiral symmetry-defect match holds when `N = 0`. -/
@[simp] theorem not_isSymmetryDefectChiral_zero (K K' : ℤ) (R U : ZMod 0) :
    ¬ IsSymmetryDefectChiral 0 K K' R U := by
  simp [IsSymmetryDefectChiral]

/-- Symmetry- and defect-resolved chiral-antichiral charge matching
`Q_J(J^{N-1}) ≡ -Q_{J'^R}(J'^{U(N-1)}) (mod 1)` for invertible `R, U : ZMod N` (`N ≠ 0`). -/
@[expose] def IsSymmetryDefectAntiChiral (N : ℕ) (K K' : ℤ) (R U : ZMod N) : Prop :=
  N ≠ 0 ∧ IsUnit R ∧ IsUnit U ∧ ModOneEq (suNCharge N K 1 (-1)) (-(suNCharge N K' R (-U)))

/-- Characterization of `IsSymmetryDefectAntiChiral` for `[NeZero N]`. -/
lemma isSymmetryDefectAntiChiral_iff (N : ℕ) [NeZero N] (K K' : ℤ) (R U : ZMod N) :
    IsSymmetryDefectAntiChiral N K K' R U ↔
      IsUnit R ∧ IsUnit U ∧ ModOneEq (suNCharge N K 1 (-1)) (-(suNCharge N K' R (-U))) := by
  simp [IsSymmetryDefectAntiChiral, NeZero.ne N]

/-- No chiral-antichiral symmetry-defect match holds when `N = 0`. -/
@[simp] theorem not_isSymmetryDefectAntiChiral_zero (K K' : ℤ) (R U : ZMod 0) :
    ¬ IsSymmetryDefectAntiChiral 0 K K' R U := by
  simp [IsSymmetryDefectAntiChiral]

/-- Level-gcd $\mathbb{Z}_N$ anomaly matching condition `gcd(K, N) = gcd(K', N)` (`N ≠ 0`). -/
@[expose] def IsAnomalyMatched (N : ℕ) (K K' : ℤ) : Prop :=
  N ≠ 0 ∧ Int.gcd K N = Int.gcd K' N

/-- Characterization of `IsAnomalyMatched` for `[NeZero N]`. -/
lemma isAnomalyMatched_iff (N : ℕ) [NeZero N] (K K' : ℤ) :
    IsAnomalyMatched N K K' ↔ Int.gcd K N = Int.gcd K' N := by
  simp [IsAnomalyMatched, NeZero.ne N]

/-- No anomaly matching holds when `N = 0`. -/
@[simp] theorem not_isAnomalyMatched_zero (K K' : ℤ) : ¬ IsAnomalyMatched 0 K K' := by
  simp [IsAnomalyMatched]

end ReductionPredicates

end Papers.arxiv_2610_21478

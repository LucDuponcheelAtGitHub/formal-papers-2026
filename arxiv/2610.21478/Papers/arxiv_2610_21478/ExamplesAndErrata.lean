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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2610_21478.Defs
public import Papers.arxiv_2610_21478.PairingAndAnomaly
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $SU(7)$, $SU(5)$, Lower-$N$ Classifications, and Formalization Notes

Formalizes all explicit $SU(N)_K$ reduction tables, the Section 4 charge quotient structure,
the $SU(5)_2 \to SU(5)_1$ anomaly-versus-pairing separation, Appendix A lower-$N$ cases
($SU(N)_N$ and $N = 2, 3, 4$), and counterexamples/sharp formulations for minor source
discrepancies in Fukusumi--Nakashiba (`arXiv:2610.21478v2`).

## Main declarations

- Section 3.1 ($SU(7)$, Eqs. (30)--(36)): `su7_to_su7_one_pairing`,
  `hasPairing_seven_iff_isAnomalyMatched`, `isAntiChiralPairing_seven_three_two`,
  `erratum2_seven_three_two_literal_false`.
- Section 4 (charge quotient and Eq. (42) note): `anomaly_matching_equation_charge_eq`,
  `gcd_anomaly_matching_equation_iff`, `suNCharge_mem_quotient_of_isAnomalyMatched`,
  `erratum3_chargeConservation_q_ne_R_counterexample`,
  `not_forall_chargeConservation_with_independent_q`.
- Section 4.1 ($SU(5)_2$ and $SU(5)_1$, Eqs. (46)--(57)): `su5_two_conformalDims`,
  `su5_one_conformalDims`, `su5_two_one_anomaly_matched_not_hasPairing`,
  `isSymmetryDefectChiral_five_two_one_iff`, `isSymmetryDefectAntiChiral_five_two_one_iff`,
  `ne_of_isSymmetryDefect_five_two_one`, `su5_pairing_to_one`, `su5_pairing_to_two`,
  `su5_defect_three_one_iff`, `su5_pairing_to_three`.
- Appendix A ($SU(N)_N$ and $N = 2, 3, 4$, Eqs. (75)--(95)): `hasPairing_self_level_iff`,
  `isSymmetryDefect_self_level`, `erratum4_self_level_R_ne_U`, `pairing_and_anomaly_two_iff`,
  `su2_conformalDim_modOneEq_iff`, `hasPairing_three_iff_isAnomalyMatched`,
  `su3_pairing_and_defect_to_one`, `su3_pairing_and_defect_to_two`,
  `hasPairing_four_iff_isAnomalyMatched`, `su4_pairing_and_defect_to_one`,
  `su4_pairing_and_defect_to_three`, `su4_two_two_pairing_and_defect`.

## Source correspondence

- `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`):
  - Sec. 3.1 (lines 318--350, Eqs. (30)--(36)): `su7_to_su7_one_pairing`,
    `hasPairing_seven_iff_isAnomalyMatched`, `isAntiChiralPairing_seven_three_two`.
  - Sec. 4 (`\label{anomaly_matching_equation}`, lines 361--394, Eqs. (38), (41), (42)):
    `gcd_anomaly_matching_equation_iff`, `suNCharge_mem_quotient_of_isAnomalyMatched`,
    `not_forall_chargeConservation_with_independent_q`.
  - Sec. 4.1 (lines 412--448, Eqs. (46)--(57)): `su5_two_one_anomaly_matched_not_hasPairing`,
    `isSymmetryDefectChiral_five_two_one_iff`, `isSymmetryDefectAntiChiral_five_two_one_iff`,
    `su5_pairing_to_one`, `su5_pairing_to_two`.
  - Appendix A (lines 520--579, Eqs. (75)--(95)): `hasPairing_self_level_iff`,
    `pairing_and_anomaly_two_iff`, `su2_conformalDim_modOneEq_iff`,
    `su3_pairing_and_defect_to_one`, `su4_pairing_and_defect_to_one`,
    `su4_two_two_pairing_and_defect`.

## Formalization notes

- Sec. 3.1, Eq. (36) and line 349 (`anomaly_pairing_v5.tex:347--349`): line 349 writes
  `J \to \overline{J'^2}` or `J \to \overline{J'^5}` for $SU(7)_3 \to \overline{SU(7)_2}$,
  whereas Eq. (36) (line 347) and the pairing law give $R = 3, 4$. We exhibit a counterexample
  for $R = 2, 5$ in `erratum2_seven_three_two_literal_false` and prove the sharp classification
  in `isAntiChiralPairing_seven_three_two`.
- Sec. 4, Eq. (42) (`anomaly_pairing_v5.tex:386--393`): Eq. (42) (line 388) prints `q` instead
  of `R` on the right-hand side; `erratum3_chargeConservation_q_ne_R_counterexample` exhibits a
  counterexample for independent `q`.
- Appendix A, line 529 and Eqs. (77)--(78) (`anomaly_pairing_v5.tex:529--533`): while pairing
  and anomaly matching existence coincide for $SU(N)_N$ (`hasPairing_self_level_iff`), `R = U`
  is not forced for `N ≥ 3` (`erratum4_self_level_R_ne_U`).
-/

public section

namespace Papers.arxiv_2610_21478

private lemma isUnit_zmod_iff (N : ℕ) [NeZero N] (R : ZMod N) :
    IsUnit R ↔ Nat.Coprime R.val N := by
  conv_lhs => rw [← ZMod.natCast_zmod_val R]
  exact ZMod.isUnit_iff_coprime R.val N

/-! ### Section 3.1: $SU(7)$ Models and Eq. (36) Note -/

section SU7Models

/-- Exact pairing classifications for `SU(7)_K → SU(7)_1` (`K = 1, …, 6`). -/
theorem su7_to_su7_one_pairing :
    (∀ R : ZMod 7, (IsChiralPairing 7 1 1 R ↔ R = 1 ∨ R = 6) ∧ ¬ IsAntiChiralPairing 7 1 1 R) ∧
    (∀ R : ZMod 7, (IsChiralPairing 7 2 1 R ↔ R = 3 ∨ R = 4) ∧ ¬ IsAntiChiralPairing 7 2 1 R) ∧
    (∀ R : ZMod 7, ¬ IsChiralPairing 7 3 1 R ∧ (IsAntiChiralPairing 7 3 1 R ↔ R = 2 ∨ R = 5)) ∧
    (∀ R : ZMod 7, (IsChiralPairing 7 4 1 R ↔ R = 2 ∨ R = 5) ∧ ¬ IsAntiChiralPairing 7 4 1 R) ∧
    (∀ R : ZMod 7, ¬ IsChiralPairing 7 5 1 R ∧ (IsAntiChiralPairing 7 5 1 R ↔ R = 3 ∨ R = 4)) ∧
    (∀ R : ZMod 7,
      ¬ IsChiralPairing 7 6 1 R ∧ (IsAntiChiralPairing 7 6 1 R ↔ R = 1 ∨ R = 6)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Absence of pairing obstruction for $SU(7)$: `HasPairing 7 K K'` holds iff
`IsAnomalyMatched 7 K K'`. -/
theorem hasPairing_seven_iff_isAnomalyMatched (K K' : ℤ) :
    HasPairing 7 K K' ↔ IsAnomalyMatched 7 K K' := by
  constructor
  · exact hasPairing_imp_isAnomalyMatched
  · intro h
    rw [isAnomalyMatched_iff] at h
    have hdvd_iff (M : ℤ) : (((7 : ℕ) : ℤ) ∣ M) ↔ Int.gcd M ((7 : ℕ) : ℤ) = 7 := by
      change ((7 : ℕ) : ℤ) ∣ M ↔ Nat.gcd M.natAbs 7 = 7
      rw [Int.ofNat_dvd_left]
      exact ⟨Nat.gcd_eq_right, fun h7 ↦ h7 ▸ Nat.gcd_dvd_left M.natAbs 7⟩
    have hmod : (((K : ZMod 7) = 0) ↔ ((K' : ZMod 7) = 0)) := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
        hdvd_iff K, hdvd_iff K', h]
    have hz : ∀ a b : ZMod 7, ((a = 0) ↔ (b = 0)) →
        ∃ R : ZMod 7, Nat.Coprime R.val 7 ∧ (a = R ^ 2 * b ∨ a = -(R ^ 2 * b)) := by
      decide
    rcases hz (K : ZMod 7) (K' : ZMod 7) hmod with ⟨R, hR, hEq⟩
    refine ⟨R, ?_⟩
    rw [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
    rcases hEq with hEq | hEq
    · exact Or.inl ⟨hR, hEq⟩
    · exact Or.inr ⟨hR, hEq⟩

/-- For arbitrary levels `K, K'` coprime to `7`, `HasPairing 7 K K'` holds. -/
theorem hasPairing_seven_of_not_dvd {K K' : ℤ} (hK : ¬ (7 : ℤ) ∣ K) (hK' : ¬ (7 : ℤ) ∣ K') :
    HasPairing 7 K K' := by
  rw [hasPairing_seven_iff_isAnomalyMatched, isAnomalyMatched_iff]
  have hp7 : Nat.Prime 7 := by decide
  have h1 : Nat.Coprime K.natAbs 7 :=
    (hp7.coprime_iff_not_dvd.mpr fun h ↦ hK (Int.natCast_dvd.mpr h)).symm
  have h2 : Nat.Coprime K'.natAbs 7 :=
    (hp7.coprime_iff_not_dvd.mpr fun h ↦ hK' (Int.natCast_dvd.mpr h)).symm
  change Nat.gcd K.natAbs 7 = Nat.gcd K'.natAbs 7
  rw [h1.gcd_eq_one, h2.gcd_eq_one]

/-- Sharp pairing classification for `SU(7)_3 → \overline{SU(7)_2}`: `R = 3, 4` are the exact
antichiral solutions, and no chiral solution exists. -/
theorem isAntiChiralPairing_seven_three_two :
    (∀ R : ZMod 7, ¬ IsChiralPairing 7 3 2 R) ∧
    (∀ R : ZMod 7, IsAntiChiralPairing 7 3 2 R ↔ R = 3 ∨ R = 4) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Counterexample ruling out `R = 2, 5` as antichiral pairings for
`SU(7)_3 → \overline{SU(7)_2}`. -/
theorem erratum2_seven_three_two_literal_false :
    ¬ IsAntiChiralPairing 7 3 2 2 ∧ ¬ IsAntiChiralPairing 7 3 2 5 := by
  simp only [isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

end SU7Models

/-! ### Section 4: Charge Quotients and Eq. (42) Note -/

section AnomalyQuotientAndErratum3

/-- Charge identity `Q_J(J^{N-1}) = K * (N - 1) / N = 2 h_J` for `N ≠ 0`. -/
theorem anomaly_matching_equation_charge_eq (N : ℕ) [NeZero N] (K : ℤ) :
    suNCharge N K 1 (-1) = (((K * ((N : ℤ) - 1) : ℤ) : ℚ) / (N : ℚ)) ∧
      suNCharge N K 1 (-1) = 2 * suNConformalDim N K 1 := by
  refine ⟨?_, suNCharge_neg_right N K 1⟩
  rw [suNCharge_one_neg_one_eq]
  push_cast
  ring

/-- Level-gcd equivalence `gcd(K * (N - 1), N) = gcd(K', N) ↔ IsAnomalyMatched N K K'`. -/
theorem gcd_anomaly_matching_equation_iff (N : ℕ) [NeZero N] (K K' : ℤ) :
    Int.gcd (K * ((N : ℤ) - 1)) N = Int.gcd K' N ↔ IsAnomalyMatched N K K' := by
  rw [isAnomalyMatched_iff]
  have hgcd : Int.gcd (K * ((N : ℤ) - 1)) N = Int.gcd K N :=
    gcd_mul_sub_one_eq_gcd N K
  rw [hgcd]

/-- Charge quotient quantization: under `IsAnomalyMatched N K K'`, with `n' = N / gcd(K', N)` and
`ω' = exp(2πi / n')`, every `Q_J(J^l)` is congruent mod `1` to `m / n'` for some `m < n'`, and
every AGQD `q_{J, (J^l)}` equals `(ω') ^ m`. -/
theorem suNCharge_mem_quotient_of_isAnomalyMatched {N : ℕ} [NeZero N] {K K' : ℤ}
    (h : IsAnomalyMatched N K K') (l : ZMod N) :
    let n' := N / Int.gcd K' N
    let ω' := Complex.exp (2 * Real.pi * Complex.I / (n' : ℂ))
    ∃ m : ℕ, m < n' ∧ ModOneEq (suNCharge N K 1 l) ((m : ℚ) / (n' : ℚ)) ∧
      suNAGQD N K 1 l = ω' ^ m := by
  intro n' ω'
  have hgcd : Int.gcd K N = Int.gcd K' N := (isAnomalyMatched_iff N K K').mp h
  set d : ℕ := Int.gcd K' N
  have hd_dvd_N : d ∣ N := Int.ofNat_dvd.mp (Int.gcd_dvd_right K' N)
  have hd_dvd_K : (d : ℤ) ∣ K := hgcd ▸ Int.gcd_dvd_left K N
  rcases hd_dvd_K with ⟨q, hq⟩
  have hdn' : d * n' = N := Nat.mul_div_cancel' hd_dvd_N
  have hn'_pos : 0 < n' := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hdn'
    exact NeZero.ne N hdn'.symm
  have hn'Z_pos : (0 : ℤ) < (n' : ℤ) := Int.natCast_pos.mpr hn'_pos
  set rZ : ℤ := (q * (l.val : ℤ)) % (n' : ℤ)
  have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg _ (ne_of_gt hn'Z_pos)
  have hrZ_lt : rZ < (n' : ℤ) := Int.emod_lt_of_pos _ hn'Z_pos
  have hm_eq : (rZ.toNat : ℚ) / (n' : ℚ) = (rZ : ℚ) / (n' : ℚ) := by
    congr 1; exact_mod_cast Int.toNat_of_nonneg hrZ_nonneg
  have hq_mod : ModOneEq (suNCharge N K 1 l) ((rZ.toNat : ℚ) / (n' : ℚ)) := by
    rw [hm_eq]
    have hmul : ModOneEq (suNCharge N K 1 l)
        ((K : ℚ) * ((1 : ZMod N).val : ℚ) * (l.val : ℚ) / (N : ℚ)) :=
      suNCharge_modOneEq_mul N K 1 l
    have hd0 : (d : ℚ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      intro hd0
      rw [hd0, zero_mul] at hdn'
      exact NeZero.ne N hdn'.symm
    have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn'_pos)
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    refine modOneEq_trans hmul ?_
    rcases eq_or_ne N 1 with rfl | hN1
    · have hl0 : l.val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt l)
      have hd1 : d = 1 := Nat.dvd_one.mp hd_dvd_N
      have hn'1 : n' = 1 := by rw [← hdn', hd1, one_mul]
      have hr0 : rZ = 0 := by simp [rZ, hn'1]
      simp [hl0, hr0]
    · have hv1 : ((1 : ZMod N).val : ℚ) = 1 := by simp [ZMod.val_one'' hN1]
      have hdiv_eq : (K : ℚ) * ((1 : ZMod N).val : ℚ) * (l.val : ℚ) / (N : ℚ) =
          ((q * (l.val : ℤ) : ℤ) : ℚ) / (n' : ℚ) := by
        have hN_cast : (N : ℚ) = (d : ℚ) * (n' : ℚ) := by exact_mod_cast hdn'.symm
        have hK_cast : (K : ℚ) = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [hv1, hN_cast, hK_cast]
        push_cast
        field_simp
      rw [hdiv_eq]
      refine ⟨(q * (l.val : ℤ)) / (n' : ℤ), ?_⟩
      have hediv : (n' : ℤ) * ((q * (l.val : ℤ)) / (n' : ℤ)) + rZ = q * (l.val : ℤ) :=
        Int.mul_ediv_add_emod (q * (l.val : ℤ)) (n' : ℤ)
      have hedivQ : (n' : ℚ) * (((q * (l.val : ℤ)) / (n' : ℤ) : ℤ) : ℚ) + (rZ : ℚ) =
          ((q * (l.val : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hediv
      field_simp
      linarith
  refine ⟨rZ.toNat, ?_, hq_mod, ?_⟩
  · exact_mod_cast (show (rZ.toNat : ℤ) < (n' : ℤ) by
      rw [Int.toNat_of_nonneg hrZ_nonneg]; exact hrZ_lt)
  · have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (suNCharge N K 1 l : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((rZ.toNat : ℚ) / (n' : ℚ) : ℚ)) :=
      (exp_two_pi_mul_I_eq_iff_modOneEq _ _).mpr hq_mod
    rw [suNAGQD_def, hexp_eq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Counterexample showing that `ModOneEq (suNCharge N K 1 l) (suNCharge N K' q (l * R))` fails
for independent units `q ≠ R` at `(N, K, K', R, q, l) = (5, 1, 1, 4, 1, 1)`, whereas `q = R` holds
by `forall_suNCharge_modOneEq_iff_isChiralPairing`. -/
theorem erratum3_chargeConservation_q_ne_R_counterexample :
    IsChiralPairing 5 1 1 4 ∧ IsUnit (1 : ZMod 5) ∧
      ¬ ModOneEq (suNCharge 5 1 1 1) (suNCharge 5 1 1 ((1 : ZMod 5) * 4)) := by
  refine ⟨?_, isUnit_one, ?_⟩
  · rw [isChiralPairing_iff_zmod, isUnit_zmod_iff]
    decide
  · intro hmod
    have h1 := suNCharge_modOneEq_mul 5 1 1 1
    have h4 := suNCharge_modOneEq_mul 5 1 1 ((1 : ZMod 5) * 4)
    have hvals : (1 : ZMod 5).val = 1 ∧ ((1 : ZMod 5) * 4).val = 4 := by decide
    rw [hvals.1] at h1
    rw [hvals.1, hvals.2] at h4
    have hdiff := modOneEq_trans (modOneEq_symm h1) (modOneEq_trans hmod h4)
    rcases (modOneEq_iff _ _).mp hdiff with ⟨m, hm⟩
    norm_num at hm
    have hmZ : (-3 : ℚ) = ((5 * m : ℤ) : ℚ) := by push_cast; linarith
    have hm_int : (-3 : ℤ) = 5 * m := by exact_mod_cast hmZ
    omega

/-- Universal disproof of charge conservation
`ModOneEq (suNCharge N K 1 l) (suNCharge N K' q (l * R))` with an independent unit `q`. -/
theorem not_forall_chargeConservation_with_independent_q :
    ¬ ∀ (N : ℕ) [NeZero N] (K K' : ℤ) (R q : ZMod N),
        IsChiralPairing N K K' R → IsUnit q →
        ∀ l : ZMod N, ModOneEq (suNCharge N K 1 l) (suNCharge N K' q (l * R)) := by
  intro h
  have hc := h 5 1 1 4 1 erratum3_chargeConservation_q_ne_R_counterexample.1
    erratum3_chargeConservation_q_ne_R_counterexample.2.1 1
  exact erratum3_chargeConservation_q_ne_R_counterexample.2.2 hc

end AnomalyQuotientAndErratum3

/-! ### Section 4.1: $SU(5)_2$ and $SU(5)_1$ -/

section SU5Models

/-- Exact $\mathbb{Z}_5$ simple-current conformal dimensions in $SU(5)_2$
(`4/5, 6/5, 6/5, 4/5`). -/
theorem su5_two_conformalDims :
    suNConformalDim 5 2 1 = 4 / 5 ∧ suNConformalDim 5 2 2 = 6 / 5 ∧
      suNConformalDim 5 2 3 = 6 / 5 ∧ suNConformalDim 5 2 4 = 4 / 5 := by
  have hv : (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := by decide
  rw [suNConformalDim_def, suNConformalDim_def, suNConformalDim_def, suNConformalDim_def,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  norm_num

/-- Exact $\mathbb{Z}_5$ simple-current conformal dimensions in $SU(5)_1$
(`2/5, 3/5, 3/5, 2/5`). -/
theorem su5_one_conformalDims :
    suNConformalDim 5 1 1 = 2 / 5 ∧ suNConformalDim 5 1 2 = 3 / 5 ∧
      suNConformalDim 5 1 3 = 3 / 5 ∧ suNConformalDim 5 1 4 = 2 / 5 := by
  have hv : (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := by decide
  rw [suNConformalDim_def, suNConformalDim_def, suNConformalDim_def, suNConformalDim_def,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  norm_num

/-- Strict separation of anomaly matching and pairing: $SU(5)_2 \to SU(5)_1$ satisfies
`IsAnomalyMatched 5 2 1` (`gcd(2, 5) = gcd(1, 5) = 1`) yet admits no pairing. -/
theorem su5_two_one_anomaly_matched_not_hasPairing :
    IsAnomalyMatched 5 2 1 ∧ ¬ HasPairing 5 2 1 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rw [hasPairing_iff]
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isUnit_zmod_iff]
  decide

/-- Exact chiral-chiral symmetry-defect pairs `(R, U)` for $SU(5)_2 \to SU(5)_1$. -/
theorem isSymmetryDefectChiral_five_two_one_iff (R U : ZMod 5) :
    IsSymmetryDefectChiral 5 2 1 R U ↔
      (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1) ∨ (R = 3 ∧ U = 4) ∨ (R = 4 ∧ U = 3) := by
  rw [isSymmetryDefectChiral_iff_zmod]
  simp only [isUnit_zmod_iff]
  revert R U
  decide

/-- Exact chiral-antichiral symmetry-defect pairs `(R, U)` for
$SU(5)_2 \to \overline{SU(5)_1}$. -/
theorem isSymmetryDefectAntiChiral_five_two_one_iff (R U : ZMod 5) :
    IsSymmetryDefectAntiChiral 5 2 1 R U ↔
      (R = 1 ∧ U = 3) ∨ (R = 2 ∧ U = 4) ∨ (R = 3 ∧ U = 1) ∨ (R = 4 ∧ U = 2) := by
  rw [isSymmetryDefectAntiChiral_iff_zmod]
  simp only [isUnit_zmod_iff]
  revert R U
  decide

/-- In $SU(5)_2 \to SU(5)_1$ and $SU(5)_2 \to \overline{SU(5)_1}$, every symmetry-defect
matching pair `(R, U)` satisfies `R ≠ U`. -/
theorem ne_of_isSymmetryDefect_five_two_one {R U : ZMod 5}
    (h : IsSymmetryDefectChiral 5 2 1 R U ∨ IsSymmetryDefectAntiChiral 5 2 1 R U) : R ≠ U := by
  rcases h with h | h
  · rw [isSymmetryDefectChiral_five_two_one_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [isSymmetryDefectAntiChiral_five_two_one_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Exact pairing classifications for reductions to $SU(5)_1$. -/
theorem su5_pairing_to_one :
    (∀ R : ZMod 5, (IsChiralPairing 5 1 1 R ↔ R = 1 ∨ R = 4) ∧
      (IsAntiChiralPairing 5 1 1 R ↔ R = 2 ∨ R = 3)) ∧
    (∀ R : ZMod 5, (IsChiralPairing 5 4 1 R ↔ R = 2 ∨ R = 3) ∧
      (IsAntiChiralPairing 5 4 1 R ↔ R = 1 ∨ R = 4)) ∧
    (¬ HasPairing 5 2 1 ∧ ¬ HasPairing 5 3 1) := by
  simp only [hasPairing_iff, isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isUnit_zmod_iff]
  decide

/-- Exact pairing classifications for reductions to $SU(5)_2$. -/
theorem su5_pairing_to_two :
    (∀ R : ZMod 5, (IsChiralPairing 5 2 2 R ↔ R = 1 ∨ R = 4) ∧
      (IsAntiChiralPairing 5 2 2 R ↔ R = 2 ∨ R = 3)) ∧
    (∀ R : ZMod 5, (IsChiralPairing 5 3 2 R ↔ R = 2 ∨ R = 3) ∧
      (IsAntiChiralPairing 5 3 2 R ↔ R = 1 ∨ R = 4)) ∧
    (¬ HasPairing 5 1 2 ∧ ¬ HasPairing 5 4 2) := by
  simp only [hasPairing_iff, isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isUnit_zmod_iff]
  decide

/-- Symmetry-defect pairs `(R, U)` for $SU(5)_3 \to SU(5)_1$ and
$SU(5)_3 \to \overline{SU(5)_1}$. -/
theorem su5_defect_three_one_iff (R U : ZMod 5) :
    (IsSymmetryDefectChiral 5 3 1 R U ↔
      (R = 1 ∧ U = 3) ∨ (R = 2 ∧ U = 4) ∨ (R = 3 ∧ U = 1) ∨ (R = 4 ∧ U = 2)) ∧
    (IsSymmetryDefectAntiChiral 5 3 1 R U ↔
      (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1) ∨ (R = 3 ∧ U = 4) ∨ (R = 4 ∧ U = 3)) := by
  rw [isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod]
  simp only [isUnit_zmod_iff]
  revert R U
  decide

/-- Exact pairing classifications for reductions to $SU(5)_3$. -/
theorem su5_pairing_to_three :
    (∀ R : ZMod 5, (IsChiralPairing 5 3 3 R ↔ R = 1 ∨ R = 4) ∧
      (IsAntiChiralPairing 5 3 3 R ↔ R = 2 ∨ R = 3)) ∧
    (∀ R : ZMod 5, (IsChiralPairing 5 2 3 R ↔ R = 2 ∨ R = 3) ∧
      (IsAntiChiralPairing 5 2 3 R ↔ R = 1 ∨ R = 4)) ∧
    (¬ HasPairing 5 1 3 ∧ ¬ HasPairing 5 4 3) := by
  simp only [hasPairing_iff, isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isUnit_zmod_iff]
  decide

end SU5Models

/-! ### Appendix A: Lower $N$ ($SU(N)_N$ and $N = 2, 3, 4$) and Self-Level Note -/

section AppendixALowerN

/-- For reductions to $SU(N)_N$, `HasPairing N K N`, `IsAnomalyMatched N K N`, and `(N : ℤ) ∣ K`
all coincide. -/
theorem hasPairing_self_level_iff (N : ℕ) [NeZero N] (K : ℤ) :
    (HasPairing N K N ↔ IsAnomalyMatched N K N) ∧
      (HasPairing N K N ↔ (N : ℤ) ∣ K) := by
  have hdvd : IsAnomalyMatched N K N ↔ (N : ℤ) ∣ K := by
    rw [isAnomalyMatched_iff]
    have hN : Int.gcd (N : ℤ) N = N := by
      change Nat.gcd N N = N; exact Nat.gcd_self N
    rw [hN, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hgcd
      have hd : N ∣ K.natAbs := by
        have h' : Nat.gcd K.natAbs N = N := hgcd
        exact h' ▸ Nat.gcd_dvd_left K.natAbs N
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd K N).mpr (Int.natCast_dvd.mpr hd)
    · intro hz
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      change Nat.gcd K.natAbs N = N
      exact Nat.gcd_eq_right (Int.natCast_dvd.mp hz)
  have hp : HasPairing N K N ↔ IsAnomalyMatched N K N := by
    refine ⟨hasPairing_imp_isAnomalyMatched, fun h ↦ ?_⟩
    have hK : (N : ℤ) ∣ K := hdvd.mp h
    have hKz : (K : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd K N).mpr hK
    refine ⟨1, Or.inl ?_⟩
    rw [isChiralPairing_iff_zmod]
    exact ⟨isUnit_one, by simp [hKz]⟩
  exact ⟨hp, hp.trans hdvd⟩

/-- At `K = K' = N`, every unit `R` pairs and every pair of units `(R, U)` matches charges
in both chiralities. -/
theorem isSymmetryDefect_self_level (N : ℕ) [NeZero N] (R U : ZMod N) :
    (IsChiralPairing N N N R ↔ IsUnit R) ∧
      (IsAntiChiralPairing N N N R ↔ IsUnit R) ∧
      (IsSymmetryDefectChiral N N N R U ↔ IsUnit R ∧ IsUnit U) ∧
      (IsSymmetryDefectAntiChiral N N N R U ↔ IsUnit R ∧ IsUnit U) := by
  rw [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod, isSymmetryDefectChiral_iff_zmod,
    isSymmetryDefectAntiChiral_iff_zmod]
  simp

/-- Counterexample showing non-uniqueness `R ≠ U` for $SU(N)_N$: for every `N ≥ 3`,
`(R, U) = (1, -1)` satisfies both symmetry-defect conditions with `R ≠ U`. -/
theorem erratum4_self_level_R_ne_U {N : ℕ} (hN : 3 ≤ N) :
    ∃ R U : ZMod N, IsSymmetryDefectChiral N N N R U ∧
      IsSymmetryDefectAntiChiral N N N R U ∧ R ≠ U := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨1, -1, ?_, ?_, ?_⟩
  · exact (isSymmetryDefect_self_level N 1 (-1)).2.2.1.mpr ⟨isUnit_one, isUnit_one.neg⟩
  · exact (isSymmetryDefect_self_level N 1 (-1)).2.2.2.mpr ⟨isUnit_one, isUnit_one.neg⟩
  · intro h
    have h2 : (2 : ZMod N) = 0 := by
      calc (2 : ZMod N) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [← h]
        _ = 0 := sub_self 1
    have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
    have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega

/-- In $SU(2)$, chiral pairing, antichiral pairing, both symmetry-defect conditions, and
anomaly matching all coincide with `R = U = 1` and `K ≡ K' [ZMOD 2]`. -/
theorem pairing_and_anomaly_two_iff (K K' : ℤ) (R U : ZMod 2) :
    (IsChiralPairing 2 K K' R ↔ R = 1 ∧ K ≡ K' [ZMOD 2]) ∧
      (IsAntiChiralPairing 2 K K' R ↔ R = 1 ∧ K ≡ K' [ZMOD 2]) ∧
      (IsSymmetryDefectChiral 2 K K' R U ↔ R = 1 ∧ U = 1 ∧ K ≡ K' [ZMOD 2]) ∧
      (IsSymmetryDefectAntiChiral 2 K K' R U ↔ R = 1 ∧ U = 1 ∧ K ≡ K' [ZMOD 2]) ∧
      (IsAnomalyMatched 2 K K' ↔ K ≡ K' [ZMOD 2]) := by
  have hunit2 : ∀ x : ZMod 2, IsUnit x ↔ x = 1 := by decide
  have hneg2 : ∀ x : ZMod 2, -x = x := by decide
  have hmod : (K : ZMod 2) = (K' : ZMod 2) ↔ K ≡ K' [ZMOD 2] :=
    ZMod.intCast_eq_intCast_iff K K' 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isChiralPairing_iff_zmod, hunit2]
    constructor
    · rintro ⟨rfl, hEq⟩; exact ⟨rfl, hmod.mp (by simpa using hEq)⟩
    · rintro ⟨rfl, hm⟩; exact ⟨rfl, by simpa using hmod.mpr hm⟩
  · rw [isAntiChiralPairing_iff_zmod, hunit2]
    constructor
    · rintro ⟨rfl, hEq⟩; rw [hneg2] at hEq; exact ⟨rfl, hmod.mp (by simpa using hEq)⟩
    · rintro ⟨rfl, hm⟩; exact ⟨rfl, by rw [hneg2]; simpa using hmod.mpr hm⟩
  · rw [isSymmetryDefectChiral_iff_zmod, hunit2, hunit2]
    constructor
    · rintro ⟨rfl, rfl, hEq⟩; exact ⟨rfl, rfl, hmod.mp (by simpa using hEq)⟩
    · rintro ⟨rfl, rfl, hm⟩; exact ⟨rfl, rfl, by simpa using hmod.mpr hm⟩
  · rw [isSymmetryDefectAntiChiral_iff_zmod, hunit2, hunit2]
    constructor
    · rintro ⟨rfl, rfl, hEq⟩; rw [hneg2] at hEq; exact ⟨rfl, rfl, hmod.mp (by simpa using hEq)⟩
    · rintro ⟨rfl, rfl, hm⟩; exact ⟨rfl, rfl, by rw [hneg2]; simpa using hmod.mpr hm⟩
  · rw [isAnomalyMatched_iff, ← hmod]
    constructor
    · intro hgcd
      rcases (exists_unit_mul_zmod_eq_iff_gcd_eq 2 K K').mpr hgcd with ⟨V, hV, hEq⟩
      rw [(hunit2 V).mp hV, one_mul] at hEq
      exact hEq
    · intro hEq
      exact (exists_unit_mul_zmod_eq_iff_gcd_eq 2 K K').mp ⟨1, isUnit_one, by simpa using hEq⟩

/-- Haldane mod-`4` conformal dimension periodicity for $SU(2)$:
`h_J(K) ≡ h_J(K') (mod 1)` iff `K ≡ K' [ZMOD 4]`. -/
theorem su2_conformalDim_modOneEq_iff (K K' : ℤ) :
    ModOneEq (suNConformalDim 2 K 1) (suNConformalDim 2 K' 1) ↔ K ≡ K' [ZMOD 4] := by
  rw [suNConformalDim_two_one_eq, suNConformalDim_two_one_eq, modOneEq_iff, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hq : (K' : ℚ) - (K : ℚ) = ((4 * (-m) : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast hq
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hq : (K' : ℚ) - (K : ℚ) = 4 * (m : ℚ) := by exact_mod_cast hm
    push_cast
    linarith

private lemma hasPairing_iff_isAnomalyMatched_of_units (N : ℕ) [NeZero N]
    (hcase : ∀ V : ZMod N, IsUnit V → V = 1 ∨ V = -1) (K K' : ℤ) :
    HasPairing N K K' ↔ IsAnomalyMatched N K K' := by
  constructor
  · exact hasPairing_imp_isAnomalyMatched
  · intro h
    rw [isAnomalyMatched_iff] at h
    rcases (exists_unit_mul_zmod_eq_iff_gcd_eq N K K').mpr h with ⟨U, hU, hEq⟩
    refine ⟨1, ?_⟩
    rcases hcase U hU with rfl | rfl
    · exact Or.inl ((isChiralPairing_iff_zmod N K K' 1).mpr ⟨isUnit_one, by simpa using hEq⟩)
    · exact Or.inr ((isAntiChiralPairing_iff_zmod N K K' 1).mpr ⟨isUnit_one, by simpa using hEq⟩)

/-- In $SU(3)$, `HasPairing 3 K K'` holds iff `IsAnomalyMatched 3 K K'`. -/
theorem hasPairing_three_iff_isAnomalyMatched (K K' : ℤ) :
    HasPairing 3 K K' ↔ IsAnomalyMatched 3 K K' :=
  hasPairing_iff_isAnomalyMatched_of_units 3 (by decide) K K'

/-- Exact pairing and symmetry-defect pairs for $SU(3)_K \to SU(3)_1$. -/
theorem su3_pairing_and_defect_to_one (R U : ZMod 3) :
    (IsChiralPairing 3 1 1 R ↔ R = 1 ∨ R = 2) ∧ (¬ IsAntiChiralPairing 3 1 1 R) ∧
    (¬ IsChiralPairing 3 2 1 R) ∧ (IsAntiChiralPairing 3 2 1 R ↔ R = 1 ∨ R = 2) ∧
    (IsSymmetryDefectChiral 3 1 1 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 2 ∧ U = 2)) ∧
    (IsSymmetryDefectAntiChiral 3 1 1 R U ↔ (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1)) ∧
    (IsSymmetryDefectAntiChiral 3 2 1 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 2 ∧ U = 2)) ∧
    (IsSymmetryDefectChiral 3 2 1 R U ↔ (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod, isUnit_zmod_iff]
  revert R U; decide

/-- Exact pairing and symmetry-defect pairs for $SU(3)_K \to SU(3)_2$. -/
theorem su3_pairing_and_defect_to_two (R U : ZMod 3) :
    (IsChiralPairing 3 2 2 R ↔ R = 1 ∨ R = 2) ∧ (¬ IsAntiChiralPairing 3 2 2 R) ∧
    (¬ IsChiralPairing 3 1 2 R) ∧ (IsAntiChiralPairing 3 1 2 R ↔ R = 1 ∨ R = 2) ∧
    (IsSymmetryDefectChiral 3 2 2 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 2 ∧ U = 2)) ∧
    (IsSymmetryDefectAntiChiral 3 2 2 R U ↔ (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1)) ∧
    (IsSymmetryDefectAntiChiral 3 1 2 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 2 ∧ U = 2)) ∧
    (IsSymmetryDefectChiral 3 1 2 R U ↔ (R = 1 ∧ U = 2) ∨ (R = 2 ∧ U = 1)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod, isUnit_zmod_iff]
  revert R U; decide

/-- In $SU(4)$, `HasPairing 4 K K'` holds iff `IsAnomalyMatched 4 K K'`. -/
theorem hasPairing_four_iff_isAnomalyMatched (K K' : ℤ) :
    HasPairing 4 K K' ↔ IsAnomalyMatched 4 K K' :=
  hasPairing_iff_isAnomalyMatched_of_units 4 (by decide) K K'

/-- Exact pairing and symmetry-defect pairs for $SU(4)_K \to SU(4)_1$. -/
theorem su4_pairing_and_defect_to_one (R U : ZMod 4) :
    (IsChiralPairing 4 1 1 R ↔ R = 1 ∨ R = 3) ∧ (¬ IsAntiChiralPairing 4 1 1 R) ∧
    (¬ IsChiralPairing 4 3 1 R) ∧ (IsAntiChiralPairing 4 3 1 R ↔ R = 1 ∨ R = 3) ∧
    (IsSymmetryDefectChiral 4 1 1 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 3 ∧ U = 3)) ∧
    (IsSymmetryDefectAntiChiral 4 1 1 R U ↔ (R = 1 ∧ U = 3) ∨ (R = 3 ∧ U = 1)) ∧
    (IsSymmetryDefectAntiChiral 4 3 1 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 3 ∧ U = 3)) ∧
    (IsSymmetryDefectChiral 4 3 1 R U ↔ (R = 1 ∧ U = 3) ∨ (R = 3 ∧ U = 1)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod, isUnit_zmod_iff]
  revert R U; decide

/-- Exact pairing and symmetry-defect pairs for $SU(4)_K \to SU(4)_3$. -/
theorem su4_pairing_and_defect_to_three (R U : ZMod 4) :
    (IsChiralPairing 4 3 3 R ↔ R = 1 ∨ R = 3) ∧ (¬ IsAntiChiralPairing 4 3 3 R) ∧
    (¬ IsChiralPairing 4 1 3 R) ∧ (IsAntiChiralPairing 4 1 3 R ↔ R = 1 ∨ R = 3) ∧
    (IsSymmetryDefectChiral 4 3 3 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 3 ∧ U = 3)) ∧
    (IsSymmetryDefectAntiChiral 4 3 3 R U ↔ (R = 1 ∧ U = 3) ∨ (R = 3 ∧ U = 1)) ∧
    (IsSymmetryDefectAntiChiral 4 1 3 R U ↔ (R = 1 ∧ U = 1) ∨ (R = 3 ∧ U = 3)) ∧
    (IsSymmetryDefectChiral 4 1 3 R U ↔ (R = 1 ∧ U = 3) ∨ (R = 3 ∧ U = 1)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod, isUnit_zmod_iff]
  revert R U; decide

/-- Exact pairing and symmetry-defect pairs for $SU(4)_2 \to SU(4)_2$ and
$\overline{SU(4)_2}$. -/
theorem su4_two_two_pairing_and_defect (R U : ZMod 4) :
    (IsChiralPairing 4 2 2 R ↔ R = 1 ∨ R = 3) ∧
    (IsAntiChiralPairing 4 2 2 R ↔ R = 1 ∨ R = 3) ∧
    (IsSymmetryDefectChiral 4 2 2 R U ↔ (R = 1 ∨ R = 3) ∧ (U = 1 ∨ U = 3)) ∧
    (IsSymmetryDefectAntiChiral 4 2 2 R U ↔ (R = 1 ∨ R = 3) ∧ (U = 1 ∨ U = 3)) := by
  simp only [isChiralPairing_iff_zmod, isAntiChiralPairing_iff_zmod,
    isSymmetryDefectChiral_iff_zmod, isSymmetryDefectAntiChiral_iff_zmod, isUnit_zmod_iff]
  revert R U; decide

end AppendixALowerN

end Papers.arxiv_2610_21478

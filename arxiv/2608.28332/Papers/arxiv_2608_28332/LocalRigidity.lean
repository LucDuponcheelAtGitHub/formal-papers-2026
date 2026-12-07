module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2608_28332.Asymptotics
public import Papers.arxiv_2608_28332.PadicCompanion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Local Rigidity, Norm Bounds, and Algebraic Family Obstructions for `κ_d`

Formalizes prime-ideal local rigidity at prime-power coincidences, norm and conjugate bounds on
witnessing primes, modulo-`p` minimal-polynomial factorization and Kummer–Dedekind total
ramification, and obstructions for algebraic-integer units, quadratic Pisot numbers, and Salem
numbers (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Algebraic integer setup and degree lower bound**:
  `isIntegral_hardCoreConst_of_mem_exceptionalSet`,
  `isAlgebraic_hardCoreConst_of_mem_exceptionalSet`, `isIntegral_adjoinGen_iff`,
  `minpoly_int_adjoinGen`, `numberField_adjoin_hardCoreConst_of_mem_exceptionalSet`,
  `hardCoreConstInt`, `two_le_natDegree_minpoly_of_isIntegral`.
- **Prime-ideal local rigidity**: `natCast_mem_asIdeal_iff_under_eq_span`,
  `valuation_adjoinGen_le_one`, `adjoinGen_mem_integer_adicCompletion`,
  `hardCoreConstInt_sub_one_mem_asIdeal`, `quotient_mk_hardCoreConstInt_eq_one`,
  `residue_adicCompletion_adjoinGen_eq_padicHardCoreConst`,
  `local_rigidity_of_prime_pow_mem_exceptionalSet`.
- **Norm divisibility and conjugate bounds**: `dvd_norm_int_hardCoreConstInt_sub_one`,
  `norm_rat_adjoinGen_sub_one_ne_zero`, `le_natAbs_norm_int_hardCoreConstInt_sub_one`,
  `le_abs_norm_adjoinGen_sub_one`, `prime_le_kahn_zhao_sub_one_mul_pow_of_norm_conjugate_lt`.
- **Modulo-`p` polynomial rigidity and total ramification**: `map_zmod_minpoly_hardCoreConst`,
  `dvd_discr_minpoly_hardCoreConst`, `adjoin_hardCoreConstInt_index_ne_zero`,
  `exponent_hardCoreConstInt_dvd_index`,
  `existsUnique_prime_above_and_ramification_of_not_dvd_exponent`,
  `existsUnique_prime_above_and_ramification_of_not_dvd_index`.
- **Algebraic-integer units and golden-ratio rigidity**:
  `isUnit_hardCoreConstInt_iff_natAbs_coeff_zero_eq_one`, `exceptionalSet_eq_empty_of_isUnit`,
  `hardCoreConst_lt_goldenRatio_of_two_le`, `eq_one_of_isUnit_of_natDegree_eq_two`,
  `not_isUnit_hardCoreConstInt_of_two_le_of_natDegree_eq_two`, `isIntegral_hardCoreConst_one`,
  `isUnit_hardCoreConstInt_one`, `exceptionalSet_one_eq_empty`.
- **Quadratic Pisot and Salem obstructions**:
  `prime_pow_notMem_exceptionalSet_of_isPisot_quadratic`, `even_natDegree_minpoly_of_isSalem`,
  `prime_lt_of_isSalem_of_prime_pow_mem_exceptionalSet`,
  `prime_pow_notMem_exceptionalSet_of_isSalem_quartic`.

## Source correspondence

Corresponds to `v6.tex` (lines 1387–1525):
- `\label{thm:localrigidity}` (`v6.tex:1387–1398`): `valuation_adjoinGen_le_one` through
  `local_rigidity_of_prime_pow_mem_exceptionalSet`.
- `\label{cor:normbound}` (`v6.tex:1404–1410`): `dvd_norm_int_hardCoreConstInt_sub_one` through
  `le_abs_norm_adjoinGen_sub_one`.
- `\label{thm:normbound}` (`v6.tex:1413–1419`):
  `prime_le_kahn_zhao_sub_one_mul_pow_of_norm_conjugate_lt`.
- `\label{cor:modprigid}` (`v6.tex:1435–1446`): `map_zmod_minpoly_hardCoreConst` through
  `existsUnique_prime_above_and_ramification_of_not_dvd_index`.
- `\label{cor:quadunit}` and golden-ratio remark (`v6.tex:1456–1473`):
  `isUnit_hardCoreConstInt_iff_natAbs_coeff_zero_eq_one` through `exceptionalSet_one_eq_empty`.
- Quadratic Pisot proposition (`v6.tex:1487–1492`):
  `prime_pow_notMem_exceptionalSet_of_isPisot_quadratic`.
- `\label{prop:salem}` (`v6.tex:1498–1523`): `even_natDegree_minpoly_of_isSalem` through
  `prime_pow_notMem_exceptionalSet_of_isSalem_quartic`.
-/

public section

namespace Papers.arxiv_2608_28332

open IntermediateField IsDedekindDomain IsLocalRing NumberField Polynomial ValuativeRel

/-! ### 1. Algebraic Integer Generator, Irrationality, and Degree Lower Bound -/

private theorem hardCoreConst_lt_two {d : ℕ} (hd : 1 ≤ d) : hardCoreConst d < 2 :=
  (hardCoreConst_le_sqrt_three hd).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))

private theorem intCast_ne_hardCoreConst {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    (m : ℝ) ≠ hardCoreConst d := by
  have h1 := one_lt_hardCoreConst hd
  have h2 := hardCoreConst_lt_two hd
  intro heq
  rcases le_or_gt m 1 with hm | hm
  · linarith [show (m : ℝ) ≤ 1 by exact_mod_cast hm]
  · linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

private theorem one_notMem_exceptionalSet_priv {d : ℕ} (hd : 1 ≤ d) :
    1 ∉ exceptionalSet d := by
  rw [mem_exceptionalSet_iff]
  rintro ⟨_, heq⟩
  rw [indepCountTorus_one_right, one_pow, pow_one] at heq
  exact (hardCoreConst_lt_two hd).ne heq.symm

/-- Membership `n ∈ exceptionalSet d` forces `hardCoreConst d` to be an algebraic integer. -/
theorem isIntegral_hardCoreConst_of_mem_exceptionalSet {d n : ℕ}
    (hn : n ∈ exceptionalSet d) : IsIntegral ℤ (hardCoreConst d) := by
  rcases mem_exceptionalSet_iff.mp hn with ⟨hn1, heq⟩
  refine ⟨X ^ (n ^ d) - C (indepCountTorus d n : ℤ),
    monic_X_pow_sub_C _ (pow_pos hn1 d).ne', ?_⟩
  simp [heq.symm]

/-- Membership `n ∈ exceptionalSet d` forces `hardCoreConst d` to be algebraic over `ℚ`. -/
theorem isAlgebraic_hardCoreConst_of_mem_exceptionalSet {d n : ℕ}
    (hn : n ∈ exceptionalSet d) : IsAlgebraic ℚ (hardCoreConst d) :=
  (isIntegral_hardCoreConst_of_mem_exceptionalSet hn).tower_top.isAlgebraic

/-- Integrality of `hardCoreConst d` over `ℤ` is equivalent to integrality of the canonical
generator `AdjoinSimple.gen ℚ (hardCoreConst d)` of `ℚ⟮hardCoreConst d⟯`. -/
theorem isIntegral_adjoinGen_iff {d : ℕ} :
    IsIntegral ℤ (AdjoinSimple.gen ℚ (hardCoreConst d)) ↔
      IsIntegral ℤ (hardCoreConst d) := by
  let ι : ℚ⟮hardCoreConst d⟯ →+* ℝ := ℚ⟮hardCoreConst d⟯.val.toRingHom
  have hcomp : ι.comp (algebraMap ℤ ℚ⟮hardCoreConst d⟯) = algebraMap ℤ ℝ := RingHom.ext_int _ _
  refine ⟨fun ⟨P, hPm, hP⟩ ↦ ⟨P, hPm, ?_⟩, fun ⟨P, hPm, hP⟩ ↦ ⟨P, hPm, ?_⟩⟩
  · rw [← hcomp]
    change eval₂ _ (ι (AdjoinSimple.gen ℚ (hardCoreConst d))) P = 0
    rw [← Polynomial.hom_eval₂, hP, map_zero]
  · apply ℚ⟮hardCoreConst d⟯.val.injective
    change ι _ = 0
    rw [Polynomial.hom_eval₂, hcomp]
    exact hP

/-- Integrality of `hardCoreConst d` over `ℤ` transfers to the canonical generator of
`ℚ⟮hardCoreConst d⟯`. -/
theorem isIntegral_adjoinGen_of_isIntegral {d : ℕ}
    (hint : IsIntegral ℤ (hardCoreConst d)) :
    IsIntegral ℤ (AdjoinSimple.gen ℚ (hardCoreConst d)) :=
  isIntegral_adjoinGen_iff.mpr hint

/-- The `ℤ`-minimal polynomial of `AdjoinSimple.gen ℚ (hardCoreConst d)` coincides with
`minpoly ℤ (hardCoreConst d)`. -/
theorem minpoly_int_adjoinGen (d : ℕ) :
    minpoly ℤ (AdjoinSimple.gen ℚ (hardCoreConst d)) = minpoly ℤ (hardCoreConst d) := by
  let ι : ℚ⟮hardCoreConst d⟯ →ₐ[ℤ] ℝ := (ℚ⟮hardCoreConst d⟯.val).restrictScalars ℤ
  exact (minpoly.algHom_eq ι ι.injective (AdjoinSimple.gen ℚ (hardCoreConst d))).symm

private theorem numberField_adjoin_hardCoreConst_iff {d : ℕ} :
    NumberField ℚ⟮hardCoreConst d⟯ ↔ IsAlgebraic ℚ (hardCoreConst d) := by
  let ι : ℚ⟮hardCoreConst d⟯ →ₐ[ℚ] ℝ := ℚ⟮hardCoreConst d⟯.val
  have hcomp : ι.toRingHom.comp (algebraMap ℚ ℚ⟮hardCoreConst d⟯) = algebraMap ℚ ℝ :=
    ι.comp_algebraMap
  refine ⟨fun hNF ↦ ?_, fun halg ↦ ?_⟩
  · have := hNF
    rcases (Algebra.IsAlgebraic.isAlgebraic (AdjoinSimple.gen ℚ (hardCoreConst d)) :
      IsAlgebraic ℚ _) with ⟨P, hP0, hP⟩
    refine ⟨P, hP0, ?_⟩
    rw [aeval_def, ← hcomp]
    change eval₂ _ (ι.toRingHom (AdjoinSimple.gen ℚ (hardCoreConst d))) P = 0
    rw [← Polynomial.hom_eval₂, ← aeval_def, hP, map_zero]
  · have : FiniteDimensional ℚ ℚ⟮hardCoreConst d⟯ :=
      IntermediateField.finiteDimensional_adjoin (by simpa using halg.isIntegral)
    exact ⟨⟩

/-- Any `n ∈ exceptionalSet d` equips `ℚ⟮hardCoreConst d⟯` with a `NumberField` structure. -/
theorem numberField_adjoin_hardCoreConst_of_mem_exceptionalSet {d n : ℕ}
    (hn : n ∈ exceptionalSet d) : NumberField ℚ⟮hardCoreConst d⟯ :=
  numberField_adjoin_hardCoreConst_iff.mpr (isAlgebraic_hardCoreConst_of_mem_exceptionalSet hn)

/-- The canonical generator `κ_d` of `ℚ⟮hardCoreConst d⟯` as an element of the ring of integers
`𝓞 ℚ⟮hardCoreConst d⟯` when `IsIntegral ℤ (hardCoreConst d)`. -/
noncomputable def hardCoreConstInt {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    𝓞 ℚ⟮hardCoreConst d⟯ :=
  ⟨AdjoinSimple.gen ℚ (hardCoreConst d), isIntegral_adjoinGen_of_isIntegral hint⟩

/-- Definitional formula for `hardCoreConstInt`. -/
theorem hardCoreConstInt_def {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    hardCoreConstInt hint =
      ⟨AdjoinSimple.gen ℚ (hardCoreConst d), isIntegral_adjoinGen_of_isIntegral hint⟩ := by
  rfl

@[simp, grind =]
theorem coe_hardCoreConstInt {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    (hardCoreConstInt hint : ℚ⟮hardCoreConst d⟯) = AdjoinSimple.gen ℚ (hardCoreConst d) := by
  rfl

@[simp, grind =]
theorem minpoly_int_hardCoreConstInt {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    minpoly ℤ (hardCoreConstInt hint) = minpoly ℤ (hardCoreConst d) := by
  rw [← RingOfIntegers.minpoly_coe, coe_hardCoreConstInt, minpoly_int_adjoinGen]

/-- When `1 ≤ d` and `hardCoreConst d` is an algebraic integer, its `ℚ`-minimal polynomial has
degree at least `2` (since `1 < hardCoreConst d < 2` precludes rationality). -/
theorem two_le_natDegree_minpoly_of_isIntegral {d : ℕ} (hd : 1 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d)) :
    2 ≤ (minpoly ℚ (hardCoreConst d)).natDegree := by
  have hpos : 0 < (minpoly ℚ (hardCoreConst d)).natDegree :=
    minpoly.natDegree_pos hint.tower_top
  by_contra hlt
  have hdeg1 : (minpoly ℤ (hardCoreConst d)).natDegree = 1 := by
    rw [← hint.natDegree_minpoly_rat_eq]; omega
  have hmonic : (minpoly ℤ (hardCoreConst d)).Monic := minpoly.monic hint
  have heq_X : minpoly ℤ (hardCoreConst d) =
      X + C ((minpoly ℤ (hardCoreConst d)).coeff 0) := by
    have hexp := eq_X_add_C_of_natDegree_le_one hdeg1.le
    have h1 : (minpoly ℤ (hardCoreConst d)).coeff 1 = 1 := hdeg1 ▸ hmonic.leadingCoeff
    simpa [h1] using hexp
  have heval := minpoly.aeval ℤ (hardCoreConst d)
  rw [heq_X, map_add, aeval_X, aeval_C, eq_intCast] at heval
  exact intCast_ne_hardCoreConst hd (-(minpoly ℤ (hardCoreConst d)).coeff 0)
    (by push_cast; linarith)

/-! ### 2. Prime-Ideal Local Rigidity (`\label{thm:localrigidity}`) -/

private theorem finite_quotient_asIdeal {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ 𝔭.asIdeal) :=
  (Ideal.absNorm_ne_zero_iff 𝔭.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)

/-- A height-one prime `𝔭` of `𝓞 K` contains `(p : 𝓞 K)` (for rational prime `p`) if and only if
`𝔭` lies over `(p) = Ideal.span {(p : ℤ)}`. -/
theorem natCast_mem_asIdeal_iff_under_eq_span {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (p : 𝓞 K) ∈ 𝔭.asIdeal ↔ 𝔭.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  constructor
  · intro hmem
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa)).irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ 𝔭.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
      simpa using hmem
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  · intro hunder
    have hmem : (p : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
      rw [hunder]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at hmem
    simpa using hmem

private theorem charP_residueField_adicCompletion_iff {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    CharP 𝓀[𝔭.adicCompletion K] p ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := finite_quotient_asIdeal 𝔭
  constructor
  · intro hchar
    rw [← 𝔭.ringChar_residueField_adicCompletion_dvd_iff (K := K),
      ringChar.eq 𝓀[𝔭.adicCompletion K] p]
  · intro hmem
    apply ringChar.of_eq
    have hdvd : ringChar 𝓀[𝔭.adicCompletion K] ∣ p :=
      (𝔭.ringChar_residueField_adicCompletion_dvd_iff (K := K)).mpr hmem
    have hpr : (ringChar 𝓀[𝔭.adicCompletion K]).Prime := by
      rw [← TauCeti.residueChar_def]
      exact TauCeti.prime_residueChar (𝔭.adicCompletion K)
    exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp hdvd

/-- Part 1 of Theorem `\label{thm:localrigidity}`: if `p ^ k ∈ exceptionalSet d`, then `κ_d` is
`𝔭`-integral (`𝔭.valuation ℚ⟮κ_d⟯ κ_d ≤ 1`) at every height-one prime `𝔭` of `𝓞 ℚ⟮κ_d⟯`. -/
theorem valuation_adjoinGen_le_one {d p k : ℕ} (hk : p ^ k ∈ exceptionalSet d)
    [NumberField ℚ⟮hardCoreConst d⟯] (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯)) :
    𝔭.valuation ℚ⟮hardCoreConst d⟯ (AdjoinSimple.gen ℚ (hardCoreConst d)) ≤ 1 := by
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  rw [← coe_hardCoreConstInt hint, RingOfIntegers.coe_eq_algebraMap, 𝔭.valuation_of_algebraMap]
  exact 𝔭.intValuation_le_one _

/-- If `p ^ k ∈ exceptionalSet d`, the image of `κ_d` in `𝔭.adicCompletion ℚ⟮κ_d⟯` belongs to the
local valuation ring `𝒪[𝔭.adicCompletion ℚ⟮κ_d⟯]`. -/
theorem adjoinGen_mem_integer_adicCompletion {d p k : ℕ} (hk : p ^ k ∈ exceptionalSet d)
    [NumberField ℚ⟮hardCoreConst d⟯] (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯)) :
    algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (AdjoinSimple.gen ℚ (hardCoreConst d)) ∈ 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] := by
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  have heq : algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (AdjoinSimple.gen ℚ (hardCoreConst d)) =
      @algebraMap (𝓞 ℚ⟮hardCoreConst d⟯) (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion _ _ 𝔭) (hardCoreConstInt hint) := rfl
  rw [heq]
  exact 𝔭.algebraMap_mem_integer_adicCompletion (K := ℚ⟮hardCoreConst d⟯) (hardCoreConstInt hint)

private theorem eq_one_of_pow_prime_pow_eq_one_charP {F : Type*} [CommRing F] [IsDomain F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∀ (m : ℕ) {x : F}, x ^ (p ^ m) = 1 → x = 1
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
    have hx' : (x ^ (p ^ m)) ^ p = 1 ^ p := by rw [← pow_mul, ← pow_succ, hx, one_pow]
    exact eq_one_of_pow_prime_pow_eq_one_charP p m (frobenius_inj F p hx')

/-- Part 2 of Theorem `\label{thm:localrigidity}` (ideal congruence form): if `1 ≤ d`, `p` is
prime, `1 ≤ k`, and `p ^ k ∈ exceptionalSet d`, then `κ_d - 1 ∈ 𝔭.asIdeal` for every prime `𝔭`
of `𝓞 ℚ⟮κ_d⟯` above `p`. -/
theorem hardCoreConstInt_sub_one_mem_asIdeal {d p k : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) :
    hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk) - 1 ∈ 𝔭.asIdeal := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have : Fact p.Prime := ⟨hp⟩
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  set κ_int := hardCoreConstInt hint
  have hpow_real : (hardCoreConst d) ^ (p ^ (k * d)) = indepCountTorus d (p ^ k) := by
    rw [pow_mul]; exact (mem_exceptionalSet_iff.mp hk).2.symm
  have hpow_int : κ_int ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : 𝓞 ℚ⟮hardCoreConst d⟯) := by
    apply RingOfIntegers.ext
    apply (algebraMap ℚ⟮hardCoreConst d⟯ ℝ).injective
    simpa [κ_int] using hpow_real
  have hmod := indepCountTorus_prime_pow_modEq_one hd hp hk_pos
  have h1le : 1 ≤ indepCountTorus d (p ^ k) :=
    (by omega : 1 ≤ 2).trans (two_le_indepCountTorus (Nat.one_le_pow k p hp.pos))
  rcases (Nat.modEq_iff_dvd' h1le).mp hmod.symm with ⟨c, hc⟩
  have hsub_mem : (indepCountTorus d (p ^ k) : 𝓞 ℚ⟮hardCoreConst d⟯) - 1 ∈ 𝔭.asIdeal := by
    have hcast : ((indepCountTorus d (p ^ k) : 𝓞 ℚ⟮hardCoreConst d⟯) - 1) =
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) * (c : 𝓞 ℚ⟮hardCoreConst d⟯) := by
      rw [show indepCountTorus d (p ^ k) = p * c + 1 by omega]; push_cast; ring
    rw [hcast]; exact 𝔭.asIdeal.mul_mem_right _ h𝔭
  let q := Ideal.Quotient.mk 𝔭.asIdeal
  have : Ideal.IsMaximal 𝔭.asIdeal := 𝔭.isMaximal
  let _ : Field (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  have hchar : CharP (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal) p := by
    apply ringChar.of_eq
    have hdvd : ringChar (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal) ∣ p := by
      rw [← ringChar.spec, ← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]; exact h𝔭
    rcases CharP.char_is_prime_or_zero (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal) _ with hpr | h0
    · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp hdvd
    · rw [ringChar.eq (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal) _] at h0
      rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd hp.ne_zero
  have hq_pow : (q κ_int) ^ (p ^ (k * d)) = 1 := by
    rw [← map_pow, hpow_int, ← sub_eq_zero, ← map_one q, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hsub_mem
  have hq_one : q κ_int = 1 := eq_one_of_pow_prime_pow_eq_one_charP p (k * d) hq_pow
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]

/-- Quotient-residue formulation of Theorem `\label{thm:localrigidity}`(2): `κ_d` reduces to `1` in
`𝓞 ℚ⟮κ_d⟯ ⧸ 𝔭.asIdeal` for every prime `𝔭` above `p`. -/
theorem quotient_mk_hardCoreConstInt_eq_one {d p k : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) :
    Ideal.Quotient.mk 𝔭.asIdeal
      (hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk)) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔭.asIdeal), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hardCoreConstInt_sub_one_mem_asIdeal hd hp hk_pos hk 𝔭 h𝔭

/-- Completion residue-field formulation of Theorem `\label{thm:localrigidity}`(2): in
`𝓀[𝔭.adicCompletion ℚ⟮κ_d⟯]`, the reduction of `κ_d` equals `1` and agrees with the reduction of
`κ_d^{(p)} ∈ 1 + p ℤ_p`. -/
theorem residue_adicCompletion_adjoinGen_eq_padicHardCoreConst {d p k : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    [NumberField ℚ⟮hardCoreConst d⟯] (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [Finite (𝓞 ℚ⟮hardCoreConst d⟯ ⧸ 𝔭.asIdeal)]
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    IsLocalRing.residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
        ⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
          (AdjoinSimple.gen ℚ (hardCoreConst d)),
          adjoinGen_mem_integer_adicCompletion hk 𝔭⟩ = 1 ∧
      IsLocalRing.residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
        ⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
          (AdjoinSimple.gen ℚ (hardCoreConst d)),
          adjoinGen_mem_integer_adicCompletion hk 𝔭⟩ =
      IsLocalRing.residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
        (TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
          (padicHardCoreConst d p)) := by
  have hp : p.Prime := Fact.out
  have h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal :=
    (charP_residueField_adicCompletion_iff hp 𝔭).mp inferInstance
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  let xR : 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] :=
    ⟨@algebraMap (𝓞 ℚ⟮hardCoreConst d⟯) (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) _ _
      (HeightOneSpectrum.instAlgebraAdicCompletion _ _ 𝔭) (hardCoreConstInt hint),
      𝔭.algebraMap_mem_integer_adicCompletion (K := ℚ⟮hardCoreConst d⟯)
        (hardCoreConstInt hint)⟩
  have heq_sub : (⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (AdjoinSimple.gen ℚ (hardCoreConst d)),
      adjoinGen_mem_integer_adicCompletion hk 𝔭⟩ :
        𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]) = xR := Subtype.ext rfl
  have hres_κ : IsLocalRing.residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
      ⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (AdjoinSimple.gen ℚ (hardCoreConst d)),
        adjoinGen_mem_integer_adicCompletion hk 𝔭⟩ = 1 := by
    rw [heq_sub]
    dsimp only [xR]
    rw [← 𝔭.residueFieldEquivAdicCompletion_apply_mk (K := ℚ⟮hardCoreConst d⟯),
      quotient_mk_hardCoreConstInt_eq_one hd hp hk_pos hk 𝔭 h𝔭, map_one]
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ padicHardCoreConst d p - 1 := by
    rw [pow_one]; exact dvd_padicHardCoreConst_sub_one hd
  have hmem_max : TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
      (padicHardCoreConst d p - 1) ∈ 𝓂[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] := by
    simpa only [pow_one] using TauCeti.padicIntToIntegerRing_mem_maximalIdeal_pow
      (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p hdvd
  have hres_padic : IsLocalRing.residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
      (TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
        (padicHardCoreConst d p)) = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue _), ← map_sub,
      ← map_one (TauCeti.padicIntToIntegerRing _ p), ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hmem_max
  exact ⟨hres_κ, hres_κ.trans hres_padic.symm⟩

/-- Combined statement of Theorem `\label{thm:localrigidity}` (`𝔭`-integrality and `𝔭`-adic residue
congruence `κ_d ≡ 1 (mod 𝔭)` at every prime `𝔭` of `ℚ⟮κ_d⟯` above `p`). -/
theorem local_rigidity_of_prime_pow_mem_exceptionalSet {d p k : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    [NumberField ℚ⟮hardCoreConst d⟯] (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) :
    𝔭.valuation ℚ⟮hardCoreConst d⟯ (AdjoinSimple.gen ℚ (hardCoreConst d)) ≤ 1 ∧
      hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk) - 1 ∈ 𝔭.asIdeal :=
  ⟨valuation_adjoinGen_le_one hk 𝔭,
    hardCoreConstInt_sub_one_mem_asIdeal hd hp hk_pos hk 𝔭 h𝔭⟩

/-! ### 3. Prime Divisibility of `N_{K/ℚ}(κ_d - 1)` and Conjugate Norm Bounds -/

/-- Corollary `\label{cor:normbound}` (integer norm divisibility): if `1 ≤ d`, `p` is prime,
`1 ≤ k`, and `p ^ k ∈ exceptionalSet d`, then `p` divides `N_{K/ℚ}(κ_d - 1)` in `ℤ`. -/
theorem dvd_norm_int_hardCoreConstInt_sub_one {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d) :
    (p : ℤ) ∣ Algebra.norm ℤ
      (hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk) - 1) := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  have hfin : 2 ≤ Module.finrank ℤ (𝓞 ℚ⟮hardCoreConst d⟯) := by
    rw [RingOfIntegers.rank, IntermediateField.adjoin.finrank hint.tower_top]
    exact two_le_natDegree_minpoly_of_isIntegral hd hint
  have hdvd_span : p ∣ (Ideal.span {(p : 𝓞 ℚ⟮hardCoreConst d⟯)}).absNorm := by
    rw [Ideal.absNorm_span_natCast]; exact dvd_pow_self p (by omega)
  obtain ⟨P, hP_max, hP_under, _⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp
      (Ideal.span {(p : 𝓞 ℚ⟮hardCoreConst d⟯)}) hdvd_span
  let 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯) := ⟨P, hP_max.isPrime, NeZero.ne P⟩
  have h𝔭 := (natCast_mem_asIdeal_iff_under_eq_span hp 𝔭).mpr hP_under
  have hmem := hardCoreConstInt_sub_one_mem_asIdeal hd hp hk_pos hk 𝔭 h𝔭
  have hp_dvd_abs : (p : ℤ) ∣ (P.absNorm : ℤ) := by
    rw [← Ideal.mem_span_singleton, ← hP_under, Ideal.mem_under]
    simpa using Ideal.absNorm_mem P
  exact hp_dvd_abs.trans (Ideal.absNorm_dvd_norm_of_mem hmem)

/-- For `1 ≤ d` and `IsAlgebraic ℚ (hardCoreConst d)`, `N_{K/ℚ}(κ_d - 1) ≠ 0`. -/
theorem norm_rat_adjoinGen_sub_one_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1) ≠ 0 := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ := numberField_adjoin_hardCoreConst_iff.mpr halg
  rw [Algebra.norm_ne_zero_iff]
  intro h0
  have hreal : hardCoreConst d = 1 := by
    simpa using congr_arg (algebraMap ℚ⟮hardCoreConst d⟯ ℝ) (sub_eq_zero.mp h0)
  exact (one_lt_hardCoreConst hd).ne' hreal

/-- Corollary `\label{cor:normbound}` (natural-number norm bound): if `1 ≤ d`, `p` is prime,
`1 ≤ k`, and `p ^ k ∈ exceptionalSet d`, then `p ≤ |N_{K/ℚ}(κ_d - 1)|` in `ℕ`. -/
theorem le_natAbs_norm_int_hardCoreConstInt_sub_one {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d) :
    p ≤ (Algebra.norm ℤ
      (hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk) - 1)).natAbs := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  have hdvd : p ∣ (Algebra.norm ℤ (hardCoreConstInt hint - 1)).natAbs :=
    Int.ofNat_dvd_left.mp (dvd_norm_int_hardCoreConstInt_sub_one hd hp hk_pos hk)
  have hne : Algebra.norm ℤ (hardCoreConstInt hint - 1) ≠ 0 := by
    intro h0
    apply norm_rat_adjoinGen_sub_one_ne_zero hd
      (isAlgebraic_hardCoreConst_of_mem_exceptionalSet hk)
    have hcoe := Algebra.coe_norm_int (hardCoreConstInt hint - 1)
    push_cast at hcoe; simpa [h0] using hcoe.symm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd

/-- Corollary `\label{cor:normbound}` (`ℚ`-norm bound): if `1 ≤ d`, `p` is prime, `1 ≤ k`, and
`p ^ k ∈ exceptionalSet d`, then `(p : ℚ) ≤ |Algebra.norm ℚ (κ_d - 1)|`. -/
theorem le_abs_norm_adjoinGen_sub_one {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k)
    (hk : p ^ k ∈ exceptionalSet d) :
    (p : ℚ) ≤ |Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1)| := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  have hle := le_natAbs_norm_int_hardCoreConstInt_sub_one hd hp hk_pos hk
  have hcoe : (Algebra.norm ℤ (hardCoreConstInt hint - 1) : ℚ) =
      Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1) := by
    have h := Algebra.coe_norm_int (hardCoreConstInt hint - 1)
    push_cast at h; exact h
  have hcast : ((Algebra.norm ℤ (hardCoreConstInt hint - 1)).natAbs : ℚ) =
      |(Algebra.norm ℤ (hardCoreConstInt hint - 1) : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← hcoe, ← hcast]
  exact_mod_cast hle

private theorem abs_norm_adjoinGen_sub_one_eq_prod_roots {d : ℕ}
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    |(Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1) : ℝ)| =
      ∏ α ∈ ((minpoly ℚ (hardCoreConst d)).rootSet ℂ).toFinset, ‖α - 1‖ := by
  classical
  let K := ℚ⟮hardCoreConst d⟯
  let _ : NumberField K := numberField_adjoin_hardCoreConst_iff.mpr halg
  set κ : K := AdjoinSimple.gen ℚ (hardCoreConst d)
  have hprodC : ((Algebra.norm ℚ (κ - 1) : ℚ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, (σ κ - 1) := by
    simpa [RingHom.algebraMap_toAlgebra] using Algebra.norm_eq_prod_embeddings ℚ ℂ (κ - 1)
  have hnorm_eq : |(Algebra.norm ℚ (κ - 1) : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ κ - 1‖ := by
    simpa [Complex.norm_ratCast, norm_prod] using congr_arg norm hprodC
  rw [hnorm_eq]
  have hmin : minpoly ℚ κ = minpoly ℚ (hardCoreConst d) :=
    IntermediateField.minpoly_gen (F := ℚ) (hardCoreConst d)
  let pb := IntermediateField.adjoin.powerBasis halg.isIntegral
  have hpb : pb.gen = κ := IntermediateField.adjoin.powerBasis_gen halg.isIntegral
  refine Finset.prod_bij (fun (σ : K →ₐ[ℚ] ℂ) _ ↦ σ κ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro σ _
    rw [Set.mem_toFinset, mem_rootSet_of_ne (minpoly.ne_zero halg.isIntegral), ← hmin,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  · intro σ₁ _ σ₂ _ hEq
    exact pb.algHom_ext (by simpa [hpb] using hEq)
  · intro α hα
    rw [Set.mem_toFinset, ← hmin] at hα
    have hα' : aeval α (minpoly ℚ pb.gen) = 0 := hpb.symm ▸ (mem_rootSet.mp hα).2
    exact ⟨pb.lift α hα', Finset.mem_univ _, by simpa [hpb] using pb.lift_gen α hα'⟩

/-- Corollary `\label{thm:normbound}`: if `1 ≤ d`, `p` is prime, `1 ≤ k`,
`p ^ k ∈ exceptionalSet d`, and every conjugate `α ≠ κ_d` of `κ_d` in `ℂ` satisfies `‖α‖ < R`,
then `p ≤ ((2^{2d + 1} - 1)^{1 / (4d)} - 1) * (R + 1)^{D - 1}` where `D = deg_ℚ(κ_d)`. -/
theorem prime_le_kahn_zhao_sub_one_mul_pow_of_norm_conjugate_lt {d p k : ℕ} {R : ℝ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    (hconj : ∀ α ∈ (minpoly ℚ (hardCoreConst d)).rootSet ℂ,
      α ≠ (hardCoreConst d : ℂ) → ‖α‖ < R) :
    (p : ℝ) ≤ (((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ))) - 1) *
      (R + 1) ^ ((minpoly ℚ (hardCoreConst d)).natDegree - 1) := by
  classical
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  have halg := isAlgebraic_hardCoreConst_of_mem_exceptionalSet hk
  have hdeg2 := two_le_natDegree_minpoly_of_isIntegral hd hint
  let S : Finset ℂ := ((minpoly ℚ (hardCoreConst d)).rootSet ℂ).toFinset
  have hcard_S : S.card = (minpoly ℚ (hardCoreConst d)).natDegree := by
    dsimp [S]
    rw [Set.toFinset_card,
      Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible halg.isIntegral).separable
        (IsAlgClosed.splits _)]
  have hκ_mem : (hardCoreConst d : ℂ) ∈ S :=
    Set.mem_toFinset.mpr (ofReal_mem_rootSet_minpoly halg)
  have hcard_erase : (S.erase (hardCoreConst d : ℂ)).card =
      (minpoly ℚ (hardCoreConst d)).natDegree - 1 := by
    rw [Finset.card_erase_of_mem hκ_mem, hcard_S]
  rcases Finset.card_pos.mp (by rw [hcard_erase]; omega) with ⟨α₀, hα₀⟩
  have hR_pos : 0 < R := (norm_nonneg α₀).trans_lt
    (hconj α₀ (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hα₀)) (Finset.ne_of_mem_erase hα₀))
  have hp_le_norm :
      (p : ℝ) ≤ |(Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1) : ℝ)| := by
    exact_mod_cast le_abs_norm_adjoinGen_sub_one hd hp hk_pos hk
  rw [abs_norm_adjoinGen_sub_one_eq_prod_roots halg] at hp_le_norm
  change (p : ℝ) ≤ ∏ α ∈ S, ‖α - 1‖ at hp_le_norm
  rw [← Finset.mul_prod_erase S _ hκ_mem] at hp_le_norm
  have hself : ‖(hardCoreConst d : ℂ) - 1‖ = hardCoreConst d - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (one_lt_hardCoreConst hd))]
  have hkz : hardCoreConst d - 1 ≤
      ((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ))) - 1 := by
    have h := hardCoreConst_le_kahn_zhao hd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    linarith
  have hprod_le : ∏ α ∈ S.erase (hardCoreConst d : ℂ), ‖α - 1‖ ≤
      (R + 1) ^ ((minpoly ℚ (hardCoreConst d)).natDegree - 1) := by
    calc ∏ α ∈ S.erase (hardCoreConst d : ℂ), ‖α - 1‖
        ≤ ∏ _ ∈ S.erase (hardCoreConst d : ℂ), (R + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun α hα ↦ by
            have hlt := hconj α (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hα))
              (Finset.ne_of_mem_erase hα)
            calc ‖α - 1‖ ≤ ‖α‖ + ‖(1 : ℂ)‖ := norm_sub_le α 1
              _ ≤ R + 1 := by rw [norm_one]; linarith
      _ = (R + 1) ^ ((minpoly ℚ (hardCoreConst d)).natDegree - 1) := by
          rw [Finset.prod_const, hcard_erase]
  refine hp_le_norm.trans ?_
  rw [hself]
  exact mul_le_mul hkz hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (sub_nonneg.mpr ((one_lt_hardCoreConst hd).le.trans (by linarith)))

/-! ### 4. Modulo-`p` Minimal Polynomial, Discriminant, and Total Ramification -/

private theorem eq_X_sub_one_of_monic_dvd_X_sub_one {K : Type*} [Field K] {g : K[X]}
    (hg_irr : Irreducible g) (hg_monic : g.Monic) (hdvd : g ∣ X - 1) : g = X - 1 := by
  have hX1_eq : (X - 1 : K[X]) = X - C 1 := by simp
  have hX1_monic : (X - 1 : K[X]).Monic := hX1_eq ▸ monic_X_sub_C (1 : K)
  have hX1_deg : (X - 1 : K[X]).natDegree = 1 := by rw [hX1_eq, natDegree_X_sub_C]
  have hX1_ne : (X - 1 : K[X]) ≠ 0 := hX1_eq ▸ X_sub_C_ne_zero (1 : K)
  have hdeg_le : g.natDegree ≤ 1 := hX1_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hX1_ne
  have hdeg_pos : 0 < g.natDegree := hg_irr.natDegree_pos
  rcases hdvd with ⟨u, hu⟩
  have hu_monic : u.Monic := hg_monic.of_mul_monic_left (hu ▸ hX1_monic)
  have hu_deg : u.natDegree = 0 := by
    have hmul := hg_monic.natDegree_mul hu_monic
    rw [← hu, hX1_deg] at hmul; omega
  rw [Polynomial.eq_one_of_monic_natDegree_zero hu_monic hu_deg, mul_one] at hu
  exact hu.symm

private theorem eq_X_sub_one_pow_of_forall_irreducible_dvd {K : Type*} [Field K] :
    ∀ (n : ℕ) {P : K[X]}, P.Monic → P.natDegree = n →
      (∀ g : K[X], Irreducible g → g.Monic → g ∣ P → g = X - 1) → P = (X - 1) ^ n
  | 0, P, hP, hdeg, _ => by
    rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hP hdeg
  | n + 1, P, hP, hdeg, hall => by
    have hnu : ¬ IsUnit P := not_isUnit_of_natDegree_pos P (by omega)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hP.ne_zero
    have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_irr.ne_zero
    let u_lc : K[X]ˣ := Units.map C.toMonoidHom (Units.mk0 q.leadingCoeff hq_lc)⁻¹
    let g : K[X] := q * (u_lc : K[X])
    have hg_unit : Associated q g := ⟨u_lc, rfl⟩
    have hg_irr : Irreducible g := (Associated.irreducible_iff hg_unit).mp hq_irr
    have hg_monic : g.Monic := by
      change (q * C q.leadingCoeff⁻¹).leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ hq_lc]
    have hg_dvd : g ∣ P := hg_unit.symm.dvd.trans hq_dvd
    have hg_eq : g = X - 1 := hall g hg_irr hg_monic hg_dvd
    rw [hg_eq] at hg_dvd
    rcases hg_dvd with ⟨Q, rfl⟩
    have hX1 : (X - 1 : K[X]).Monic := by simpa using monic_X_sub_C (1 : K)
    have hX1_deg : (X - 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : K)
    have hQ_monic : Q.Monic := hX1.of_mul_monic_left hP
    have hQ_deg : Q.natDegree = n := by
      have hmul := hX1.natDegree_mul hQ_monic
      rw [hX1_deg, hdeg] at hmul; omega
    have hQ_eq : Q = (X - 1) ^ n :=
      eq_X_sub_one_pow_of_forall_irreducible_dvd n hQ_monic hQ_deg fun h hh_irr hh_m hh_dvd ↦
        hall h hh_irr hh_m (hh_dvd.trans (dvd_mul_left Q (X - 1)))
    rw [hQ_eq, pow_succ']

/-- Corollary `\label{cor:modprigid}`(1): if `1 ≤ d`, `p` is prime, `1 ≤ k`, and
`p ^ k ∈ exceptionalSet d`, then `minpoly ℤ (hardCoreConst d)` reduces modulo `p` to
`(X - 1)^D` where `D = (minpoly ℚ (hardCoreConst d)).natDegree`. -/
theorem map_zmod_minpoly_hardCoreConst {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k)
    (hk : p ^ k ∈ exceptionalSet d) :
    (minpoly ℤ (hardCoreConst d)).map (Int.castRingHom (ZMod p)) =
      (X - 1) ^ (minpoly ℚ (hardCoreConst d)).natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let K := ℚ⟮hardCoreConst d⟯
  let _ : NumberField K := numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  set κ_int : 𝓞 K := hardCoreConstInt hint
  set f : ℤ[X] := minpoly ℤ (hardCoreConst d)
  have hf_min : f = minpoly ℤ κ_int := (minpoly_int_hardCoreConstInt hint).symm
  have hf_monic : f.Monic := minpoly.monic hint
  let φ := Int.castRingHom (ZMod p)
  have hf_bar_monic : (f.map φ).Monic := hf_monic.map φ
  have hf_bar_deg : (f.map φ).natDegree = (minpoly ℚ (hardCoreConst d)).natDegree := by
    rw [hf_monic.natDegree_map, hint.natDegree_minpoly_rat_eq]
  refine eq_X_sub_one_pow_of_forall_irreducible_dvd _ hf_bar_monic hf_bar_deg ?_
  intro g hg_irr hg_monic hg_dvd
  let R := ℤ[X] ⧸ Ideal.span {f}
  let toOK : R →+* 𝓞 K :=
    Ideal.Quotient.lift (Ideal.span {f}) (aeval κ_int).toRingHom fun P hP ↦ by
      rcases Ideal.mem_span_singleton.mp hP with ⟨q, rfl⟩
      change aeval κ_int (f * q) = 0
      rw [map_mul, hf_min, minpoly.aeval, zero_mul]
  let _ : Algebra R (𝓞 K) := toOK.toAlgebra
  have : IsScalarTower ℤ R (𝓞 K) :=
    IsScalarTower.of_algebraMap_eq (R := ℤ) (S := R) (A := 𝓞 K) fun n ↦
      ((aeval κ_int).commutes n).symm
  have : Algebra.IsIntegral R (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  have htoOK_ker : RingHom.ker (algebraMap R (𝓞 K)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.mem_ker] at hr
    have heval0 : aeval κ_int P = 0 := hr
    have hrem : P %ₘ f = 0 := by
      by_contra hne0
      have hdeg_lt : (P %ₘ f).degree < f.degree := degree_modByMonic_lt P hf_monic
      have h1 : aeval κ_int (P %ₘ f) = 0 := by
        have hf_eval : aeval κ_int f = 0 := by rw [hf_min, minpoly.aeval]
        have hdiv := congr_arg (aeval κ_int) (modByMonic_add_div P f)
        rw [map_add, map_mul, hf_eval, zero_mul, add_zero, heval0] at hdiv
        exact hdiv
      have heval_rem : aeval (AdjoinSimple.gen ℚ (hardCoreConst d))
          ((P %ₘ f).map (algebraMap ℤ ℚ)) = 0 := by
        let ι : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
        have hι : AdjoinSimple.gen ℚ (hardCoreConst d) = ι κ_int := by
          simp [ι, κ_int, ← RingOfIntegers.coe_eq_algebraMap]; rfl
        rw [aeval_map_algebraMap, hι, aeval_algHom_apply, h1, map_zero]
      have hminQ : minpoly ℚ (AdjoinSimple.gen ℚ (hardCoreConst d)) = f.map (algebraMap ℤ ℚ) := by
        rw [IntermediateField.minpoly_gen (F := ℚ),
          minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
      have hdvdQ : f.map (algebraMap ℤ ℚ) ∣ (P %ₘ f).map (algebraMap ℤ ℚ) :=
        hminQ ▸ minpoly.dvd ℚ _ heval_rem
      have hneQ : (P %ₘ f).map (algebraMap ℤ ℚ) ≠ 0 := by
        simpa using (Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).ne hne0
      have hle_deg := Polynomial.degree_le_of_dvd hdvdQ hneQ
      rw [degree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
        degree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at hle_deg
      exact not_lt_of_ge hle_deg hdeg_lt
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨P /ₘ f, by
      have hdiv := modByMonic_add_div P f
      rw [hrem, zero_add] at hdiv
      exact hdiv.symm⟩
  have : (Ideal.span {g}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hg_irr
  let Fq := (ZMod p)[X] ⧸ Ideal.span {g}
  let _ : Field Fq := Ideal.Quotient.field (Ideal.span {g})
  let π₁ : ℤ[X] →+* Fq := (Ideal.Quotient.mk (Ideal.span {g})).comp (mapRingHom φ)
  have hπ₁_surj : Function.Surjective π₁ :=
    Ideal.Quotient.mk_surjective.comp (Polynomial.map_surjective φ ZMod.intCast_surjective)
  let ψ : R →+* Fq := Ideal.Quotient.lift (Ideal.span {f}) π₁ fun P hP ↦ by
    rcases Ideal.mem_span_singleton.mp hP with ⟨q, rfl⟩
    change Ideal.Quotient.mk (Ideal.span {g}) ((f * q).map φ) = 0
    rw [Polynomial.map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hg_dvd.trans (dvd_mul_right _ _)
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨P, rfl⟩ := hπ₁_surj z
    exact ⟨Ideal.Quotient.mk (Ideal.span {f}) P, rfl⟩
  have : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  obtain ⟨Q, hQ_max, hQ_under⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) (RingHom.ker ψ)
      (by rw [htoOK_ker]; exact bot_le)
  let 𝔭 : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ_max.isPrime, NeZero.ne Q⟩
  have hp_mem : (p : 𝓞 K) ∈ 𝔭.asIdeal := by
    have hpR : (p : R) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, ← map_natCast (Ideal.Quotient.mk (Ideal.span {f})) p]
      change Ideal.Quotient.mk (Ideal.span {g}) ((p : ℤ[X]).map φ) = 0
      simp [φ]
    rw [← hQ_under, Ideal.mem_under] at hpR
    simpa using hpR
  have hκ1_mem : κ_int - 1 ∈ Q := hardCoreConstInt_sub_one_mem_asIdeal hd hp hk_pos hk 𝔭 hp_mem
  have hX1_ker : Ideal.Quotient.mk (Ideal.span {f}) (X - 1) ∈ RingHom.ker ψ := by
    rw [← hQ_under, Ideal.mem_under]
    simpa [RingHom.algebraMap_toAlgebra, toOK] using hκ1_mem
  rw [RingHom.mem_ker] at hX1_ker
  change Ideal.Quotient.mk (Ideal.span {g}) ((X - 1 : ℤ[X]).map φ) = 0 at hX1_ker
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hX1_ker
  exact eq_X_sub_one_of_monic_dvd_X_sub_one hg_irr hg_monic hX1_ker

/-- Corollary `\label{cor:modprigid}`(2): if `1 ≤ d`, `p` is prime, `1 ≤ k`, and
`p ^ k ∈ exceptionalSet d`, then `p` divides the polynomial discriminant of
`minpoly ℤ (hardCoreConst d)`. -/
theorem dvd_discr_minpoly_hardCoreConst {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d) :
    (p : ℤ) ∣ (minpoly ℤ (hardCoreConst d)).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  set f := minpoly ℤ (hardCoreConst d)
  have hf_monic : f.Monic := minpoly.monic hint
  set D := f.natDegree
  have hD_eq : D = (minpoly ℚ (hardCoreConst d)).natDegree := hint.natDegree_minpoly_rat_eq.symm
  have hD2 : 2 ≤ D := hD_eq ▸ two_le_natDegree_minpoly_of_isIntegral hd hint
  have hres := Polynomial.resultant_deriv (f := f)
    (natDegree_pos_iff_degree_pos.mp (by omega : 0 < D))
  rw [hf_monic.leadingCoeff, mul_one] at hres
  let φ := Int.castRingHom (ZMod p)
  have hmap := congr_arg φ hres
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    map_zmod_minpoly_hardCoreConst hd hp hk_pos hk, ← hD_eq] at hmap
  have hX1 : ((X - 1 : (ZMod p)[X]) ^ D) = (X - C (1 : ZMod p)) ^ D := by simp
  have hdeg_deriv : (((X - C (1 : ZMod p)) ^ D).derivative).natDegree ≤ D - 1 := by
    calc (((X - C (1 : ZMod p)) ^ D).derivative).natDegree
        ≤ ((X - C (1 : ZMod p)) ^ D).natDegree - 1 := natDegree_derivative_le _
      _ = D - 1 := by rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [hX1, Polynomial.resultant_X_sub_C_pow_left (1 : ZMod p) _ D (D - 1) hdeg_deriv] at hmap
  have heval0 : eval (1 : ZMod p) (((X - C (1 : ZMod p)) ^ D).derivative) = 0 := by
    rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by omega : D - 1 ≠ 0), mul_zero]
  rw [heval0, zero_pow (by omega : D ≠ 0), map_mul, map_pow, map_neg, map_one] at hmap
  have h0 : φ f.discr = 0 := by
    rcases mul_eq_zero.mp hmap.symm with hsign | hd0
    · exact False.elim
        (pow_ne_zero (D * (D - 1) / 2) (neg_ne_zero.mpr (one_ne_zero (α := ZMod p))) hsign)
    · exact hd0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd f.discr p).mp h0

/-- The additive index `[𝓞 ℚ⟮κ_d⟯ : ℤ[κ_d]]` is strictly positive (nonzero) whenever
`IsIntegral ℤ (hardCoreConst d)`. -/
theorem adjoin_hardCoreConstInt_index_ne_zero {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    (Algebra.adjoin ℤ {hardCoreConstInt hint}).toSubring.toAddSubgroup.index ≠ 0 := by
  classical
  let K := ℚ⟮hardCoreConst d⟯
  let _ : NumberField K := numberField_adjoin_hardCoreConst_iff.mpr hint.tower_top.isAlgebraic
  set κ_int : 𝓞 K := hardCoreConstInt hint
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hint.tower_top
  have hpb_gen : pb.gen = (κ_int : K) := IntermediateField.adjoin.powerBasis_gen hint.tower_top
  have hexists_mul : ∀ x : 𝓞 K, ∃ m : ℕ, 0 < m ∧ (m : 𝓞 K) * x ∈ Algebra.adjoin ℤ {κ_int} := by
    intro x
    let c : Fin pb.dim → ℚ := pb.basis.repr (x : K)
    let m : ℕ := ∏ j : Fin pb.dim, (c j).den
    have hm_pos : 0 < m := Finset.prod_pos fun j _ ↦ (c j).den_pos
    have hsum_K : (x : K) = ∑ j : Fin pb.dim, (c j : K) * (κ_int : K) ^ (j : ℕ) := by
      simpa [pb.basis_eq_pow, hpb_gen, Algebra.smul_def] using (pb.basis.sum_repr (x : K)).symm
    have hm_int : ∀ j : Fin pb.dim, ∃ a : ℤ, (m : ℚ) * c j = a := fun j ↦ by
      rcases Finset.dvd_prod_of_mem (fun j : Fin pb.dim ↦ (c j).den) (Finset.mem_univ j) with
        ⟨q, hq⟩
      refine ⟨(c j).num * q, ?_⟩
      dsimp only [m] at hq ⊢
      rw [hq, Nat.cast_mul, mul_comm ((c j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      push_cast; ring
    choose a ha using hm_int
    refine ⟨m, hm_pos, ?_⟩
    have heq_O : (m : 𝓞 K) * x = ∑ j : Fin pb.dim, (a j : 𝓞 K) * κ_int ^ (j : ℕ) := by
      apply RingOfIntegers.ext
      simp only [map_mul, map_sum, map_pow, map_natCast, map_intCast]
      change (m : K) * (x : K) = ∑ j : Fin pb.dim, (a j : K) * (κ_int : K) ^ (j : ℕ)
      rw [hsum_K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha_K : ((m : ℚ) * c j : K) = (a j : K) := by exact_mod_cast ha j
      push_cast at ha_K
      linear_combination (κ_int : K) ^ (j : ℕ) * ha_K
    rw [heq_O]
    exact Subalgebra.sum_mem _ fun j _ ↦
      Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ κ_int) _)
  let b := RingOfIntegers.basis K
  choose m hm_pos hm_mem using fun i ↦ hexists_mul (b i)
  let M : ℕ := ∏ i, m i
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hm_pos i
  let A := Algebra.adjoin ℤ {κ_int}
  have hM_all : ∀ y : 𝓞 K, (M : 𝓞 K) * y ∈ A := fun y ↦ by
    rw [← b.sum_repr y, Finset.mul_sum]
    refine Subalgebra.sum_mem A fun i _ ↦ ?_
    rcases Finset.dvd_prod_of_mem m (Finset.mem_univ i) with ⟨q, hq⟩
    have heq : (M : 𝓞 K) * (b.repr y i • b i) =
        ((b.repr y i * q : ℤ) : 𝓞 K) * ((m i : 𝓞 K) * b i) := by
      dsimp only [M]; rw [hq, zsmul_eq_mul]; push_cast; ring
    rw [heq]
    exact A.mul_mem (A.intCast_mem _) (hm_mem i)
  let I : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  have hI_ne : I ≠ ⊥ := fun hbot ↦ by
    have hmem : (M : 𝓞 K) ∈ I := Ideal.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr hM_pos.ne') hmem
  have hle_add : I.toAddSubgroup ≤ A.toSubring.toAddSubgroup := fun z hz ↦ by
    rcases Ideal.mem_span_singleton.mp hz with ⟨y, rfl⟩
    exact hM_all y
  have hmul := AddSubgroup.relIndex_mul_index hle_add
  rw [← Ideal.absNorm_eq_index] at hmul
  exact right_ne_zero_of_mul (hmul.symm ▸ Ideal.absNorm_eq_zero_iff.not.mpr hI_ne)

/-- The conductor exponent `NumberField.RingOfIntegers.exponent κ_d` divides the lattice index
`[𝓞 ℚ⟮κ_d⟯ : ℤ[κ_d]]`. -/
theorem exponent_hardCoreConstInt_dvd_index {d : ℕ} (hint : IsIntegral ℤ (hardCoreConst d)) :
    NumberField.RingOfIntegers.exponent (hardCoreConstInt hint) ∣
      (Algebra.adjoin ℤ {hardCoreConstInt hint}).toSubring.toAddSubgroup.index := by
  let K := ℚ⟮hardCoreConst d⟯
  let _ : NumberField K := numberField_adjoin_hardCoreConst_iff.mpr hint.tower_top.isAlgebraic
  set κ_int : 𝓞 K := hardCoreConstInt hint
  let H := (Algebra.adjoin ℤ {κ_int}).toSubring.toAddSubgroup
  have hmem_cond : (H.index : 𝓞 K) ∈ conductor ℤ κ_int := by
    rw [mem_conductor_iff]; intro y
    have hnsmul : H.index • y ∈ H := AddSubgroup.nsmul_index_mem H y
    rwa [nsmul_eq_mul] at hnsmul
  have hmem_under : (H.index : ℤ) ∈ (conductor ℤ κ_int).under ℤ := by
    rw [Ideal.mem_under]; simpa using hmem_cond
  rw [← Int.ideal_span_absNorm_eq_self ((conductor ℤ κ_int).under ℤ),
    Ideal.mem_span_singleton] at hmem_under
  exact Int.ofNat_dvd.mp hmem_under

/-- Corollary `\label{cor:modprigid}`(3) (conductor-exponent hypothesis): if `1 ≤ d`, `p` is prime,
`1 ≤ k`, `p ^ k ∈ exceptionalSet d`, and `¬ (p ∣ NumberField.RingOfIntegers.exponent κ_d)`, then
`p` is totally
ramified in `ℚ⟮κ_d⟯`: there is a unique prime `𝔭` above `p`, with ramification index `D` and
inertia degree `1`. -/
theorem existsUnique_prime_above_and_ramification_of_not_dvd_exponent {d p k : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    (hp_exp : ¬ p ∣ NumberField.RingOfIntegers.exponent
      (hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk))) :
    (∃! 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯),
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯),
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal →
          Ideal.ramificationIdx 𝔭.asIdeal ℤ = (minpoly ℚ (hardCoreConst d)).natDegree ∧
            Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  have : Fact p.Prime := ⟨hp⟩
  let K := ℚ⟮hardCoreConst d⟯
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  set κ_int : 𝓞 K := hardCoreConstInt hint
  set D := (minpoly ℚ (hardCoreConst d)).natDegree
  have hD_pos : 0 < D := by
    have := two_le_natDegree_minpoly_of_isIntegral hd hint; omega
  have hmap_min : (minpoly ℤ κ_int).map (Int.castRingHom (ZMod p)) = (X - 1) ^ D := by
    rw [minpoly_int_hardCoreConstInt]; exact map_zmod_minpoly_hardCoreConst hd hp hk_pos hk
  have hX1_eq : (X - 1 : (ZMod p)[X]) = X - C 1 := by simp
  have hfactors : NumberField.RingOfIntegers.monicFactorsMod κ_int p = {X - 1} := by
    ext Q
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, Finset.mem_singleton, hmap_min]
    refine ⟨fun ⟨hQ_irr, hQ_monic, hQ_dvd⟩ ↦
      eq_X_sub_one_of_monic_dvd_X_sub_one hQ_irr hQ_monic (hQ_irr.prime.dvd_of_dvd_pow hQ_dvd),
      fun hEq ↦ ?_⟩
    subst hEq
    exact ⟨hX1_eq ▸ irreducible_X_sub_C 1, hX1_eq ▸ monic_X_sub_C 1, dvd_pow_self _ hD_pos.ne'⟩
  let eqv := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp
  have hX1_mem : (X - 1 : (ZMod p)[X]) ∈ NumberField.RingOfIntegers.monicFactorsMod κ_int p :=
    hfactors ▸ Finset.mem_singleton_self _
  let P₀_sub : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := eqv.symm ⟨X - 1, hX1_mem⟩
  have hP₀_ne_bot : (P₀_sub : Ideal (𝓞 K)) ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver (by simp [hp.ne_zero]) P₀_sub.2
  let 𝔭₀ : HeightOneSpectrum (𝓞 K) := ⟨P₀_sub.1, P₀_sub.2.1, hP₀_ne_bot⟩
  have h𝔭₀_mem : (p : 𝓞 K) ∈ 𝔭₀.asIdeal :=
    (natCast_mem_asIdeal_iff_under_eq_span hp 𝔭₀).mpr P₀_sub.2.2.over.symm
  have heqv_eq : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (eqv P : (ZMod p)[X]) = X - 1 := fun P ↦ by
    set qP : (ZMod p)[X] := (eqv P).1
    have hmem : qP ∈ NumberField.RingOfIntegers.monicFactorsMod κ_int p := (eqv P).2
    rwa [hfactors, Finset.mem_singleton] at hmem
  have huniq_sub : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P = P₀_sub := fun P ↦
    eqv.injective (Subtype.ext ((heqv_eq P).trans (by simp [P₀_sub])))
  refine ⟨⟨𝔭₀, h𝔭₀_mem, fun 𝔭 h𝔭 ↦ ?_⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  · have hunder := (natCast_mem_asIdeal_iff_under_eq_span hp 𝔭).mp h𝔭
    let P_sub : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨𝔭.asIdeal, 𝔭.isPrime, ⟨hunder.symm⟩⟩
    exact HeightOneSpectrum.ext (congr_arg Subtype.val (huniq_sub P_sub))
  · have hunder := (natCast_mem_asIdeal_iff_under_eq_span hp 𝔭).mp h𝔭
    let P_sub : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨𝔭.asIdeal, 𝔭.isPrime, ⟨hunder.symm⟩⟩
    have hram := NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_apply
      hp_exp P_sub
    have hinert := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply
      hp_exp P_sub
    have hq_eq : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp P_sub :
        (ZMod p)[X]) = X - 1 := heqv_eq P_sub
    rw [hq_eq, hmap_min, hX1_eq] at hram
    have hmult : multiplicity (X - C (1 : ZMod p)) ((X - C (1 : ZMod p)) ^ D) = D :=
      multiplicity_pow_self_of_prime (irreducible_X_sub_C (1 : ZMod p)).prime D
    rw [hmult] at hram
    rw [hq_eq, hX1_eq, natDegree_X_sub_C] at hinert
    exact ⟨hram, hinert⟩

/-- Corollary `\label{cor:modprigid}`(3) (`p ∤ [𝒪_K : ℤ[κ_d]]` formulation): if `1 ≤ d`, `p` is
prime, `1 ≤ k`, `p ^ k ∈ exceptionalSet d`, and `p` does not divide `[𝒪_K : ℤ[κ_d]]`, then `p` is
totally ramified in `ℚ⟮κ_d⟯` (unique prime `𝔭 ∣ p`, with `e(𝔭 / p) = D` and `f(𝔭 / p) = 1`). -/
theorem existsUnique_prime_above_and_ramification_of_not_dvd_index {d p k : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hk_pos : 1 ≤ k) (hk : p ^ k ∈ exceptionalSet d)
    (hp_idx : ¬ p ∣ (Algebra.adjoin ℤ
      {hardCoreConstInt (isIntegral_hardCoreConst_of_mem_exceptionalSet hk)}
        ).toSubring.toAddSubgroup.index) :
    (∃! 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯),
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯),
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal →
          Ideal.ramificationIdx 𝔭.asIdeal ℤ = (minpoly ℚ (hardCoreConst d)).natDegree ∧
            Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  exact existsUnique_prime_above_and_ramification_of_not_dvd_exponent hd hp hk_pos hk
    fun hdvd_exp ↦ hp_idx (hdvd_exp.trans (exponent_hardCoreConstInt_dvd_index hint))

/-! ### 5. Algebraic-Integer Units and Quadratic Unit Rigidity (`\label{cor:quadunit}`) -/

/-- `hardCoreConstInt hint` is a unit in `𝓞 ℚ⟮κ_d⟯` if and only if the constant term of
`minpoly ℤ (hardCoreConst d)` has absolute value `1`. -/
theorem isUnit_hardCoreConstInt_iff_natAbs_coeff_zero_eq_one {d : ℕ}
    (hint : IsIntegral ℤ (hardCoreConst d)) :
    IsUnit (hardCoreConstInt hint) ↔ ((minpoly ℤ (hardCoreConst d)).coeff 0).natAbs = 1 := by
  let K := ℚ⟮hardCoreConst d⟯
  have hintQ : IsIntegral ℚ (hardCoreConst d) := hint.tower_top
  let _ : NumberField K := numberField_adjoin_hardCoreConst_iff.mpr hintQ.isAlgebraic
  set κ_int : 𝓞 K := hardCoreConstInt hint
  let pb := IntermediateField.adjoin.powerBasis hintQ
  have hpb_gen : pb.gen = (κ_int : K) := IntermediateField.adjoin.powerBasis_gen hintQ
  have hnorm_Q : Algebra.norm ℚ (κ_int : K) =
      (-1) ^ pb.dim * ((minpoly ℤ (hardCoreConst d)).coeff 0 : ℚ) := by
    rw [← hpb_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hpb_gen,
      coe_hardCoreConstInt,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_adjoinGen_of_isIntegral hint),
      minpoly_int_adjoinGen, coeff_map, eq_intCast]
  have hnorm_Z : Algebra.norm ℤ κ_int =
      (-1) ^ pb.dim * (minpoly ℤ (hardCoreConst d)).coeff 0 := by
    apply (algebraMap ℤ ℚ).injective_int
    simpa [Algebra.coe_norm_int] using hnorm_Q
  have heq_Z : Rat.ringOfIntegersEquiv (NumberField.RingOfIntegers.norm ℚ κ_int) =
      Algebra.norm ℤ κ_int := by
    apply (algebraMap ℤ ℚ).injective_int
    rw [eq_intCast, eq_intCast, Rat.ringOfIntegersEquiv_apply_coe,
      ← RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_norm,
      Algebra.coe_norm_int]
  have hisUnit_iff : IsUnit κ_int ↔ IsUnit (Algebra.norm ℤ κ_int) := by
    rw [← NumberField.RingOfIntegers.isUnit_norm ℚ (x := κ_int), ← heq_Z]
    refine ⟨fun hu ↦ hu.map Rat.ringOfIntegersEquiv.toMonoidHom, fun hu ↦ ?_⟩
    have hu' := hu.map Rat.ringOfIntegersEquiv.symm.toMonoidHom
    change IsUnit (Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv _)) at hu'
    rwa [Rat.ringOfIntegersEquiv.symm_apply_apply] at hu'
  rw [hisUnit_iff, Int.isUnit_iff_natAbs_eq, hnorm_Z, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]

/-- Proposition `\label{cor:quadunit}`(1): if `1 ≤ d`, `hardCoreConst d` is an algebraic integer,
and `hardCoreConstInt hint` is a unit in `𝓞 ℚ⟮κ_d⟯`, then `exceptionalSet d = ∅`. -/
theorem exceptionalSet_eq_empty_of_isUnit {d : ℕ} (hd : 1 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d)) (hunit : IsUnit (hardCoreConstInt hint)) :
    exceptionalSet d = ∅ := by
  let K := ℚ⟮hardCoreConst d⟯
  let _ : NumberField K := numberField_adjoin_hardCoreConst_iff.mpr hint.tower_top.isAlgebraic
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  rcases mem_exceptionalSet_iff.mp hn with ⟨hn1, heq⟩
  set A := indepCountTorus d n
  have hA2 : 2 ≤ A := two_le_indepCountTorus hn1
  have hpow_int : (hardCoreConstInt hint) ^ (n ^ d) = (A : 𝓞 K) := by
    apply RingOfIntegers.ext
    apply (algebraMap K ℝ).injective
    simpa using heq.symm
  have hunit_norm : IsUnit (Algebra.norm ℤ (A : 𝓞 K)) :=
    (hpow_int ▸ hunit.pow (n ^ d)).map (Algebra.norm ℤ)
  have hnorm_A : Algebra.norm ℤ (A : 𝓞 K) = (A : ℤ) ^ Module.finrank ℚ K := by
    apply (algebraMap ℤ ℚ).injective_int
    rw [eq_intCast, eq_intCast, Algebra.coe_norm_int]
    push_cast
    exact Algebra.norm_natCast ℚ A
  have hfin2 : 2 ≤ Module.finrank ℚ K := by
    rw [IntermediateField.adjoin.finrank hint.tower_top]
    exact two_le_natDegree_minpoly_of_isIntegral hd hint
  rw [hnorm_A, Int.isUnit_iff_natAbs_eq, Int.natAbs_pow, Int.natAbs_natCast] at hunit_norm
  have hge4 : 4 ≤ A ^ Module.finrank ℚ K :=
    (Nat.pow_le_pow_left hA2 2).trans (Nat.pow_le_pow_right (by omega) hfin2)
  omega

/-- Strict Kahn–Zhao decay below the golden ratio: for every `d ≥ 2`,
`hardCoreConst d < Real.goldenRatio`. -/
theorem hardCoreConst_lt_goldenRatio_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    hardCoreConst d < Real.goldenRatio := by
  have hanti : hardCoreConst d ≤ hardCoreConst 2 :=
    hardCoreConst_anti (by norm_num : (1 : ℕ) ≤ 2) (by omega : (1 : ℕ) ≤ d) hd
  have hkz2 : hardCoreConst 2 ≤ (31 : ℝ) ^ ((1 : ℝ) / 8) := by
    convert hardCoreConst_le_kahn_zhao (d := 2) (by omega) using 2; norm_num
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ8 : φ ^ 8 = 21 * φ + 13 := by
    calc φ ^ 8 = ((φ ^ 2) ^ 2) ^ 2 := by ring
      _ = ((φ + 1) ^ 2) ^ 2 := by rw [hφ_sq]
      _ = (φ ^ 2 + 2 * φ + 1) ^ 2 := by ring
      _ = (3 * φ + 2) ^ 2 := by rw [hφ_sq]; ring
      _ = 9 * φ ^ 2 + 12 * φ + 4 := by ring
      _ = 21 * φ + 13 := by rw [hφ_sq]; ring
  have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h31_lt : (31 : ℝ) < φ ^ 8 := by
    rw [hφ8, show φ = (1 + Real.sqrt 5) / 2 from rfl]; linarith
  have hrpow_lt : (31 : ℝ) ^ ((1 : ℝ) / 8) < φ := by
    calc (31 : ℝ) ^ ((1 : ℝ) / 8)
        < (φ ^ 8) ^ ((1 : ℝ) / 8) := Real.rpow_lt_rpow (by norm_num) h31_lt (by norm_num)
      _ = φ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le]; norm_num
  exact (hanti.trans hkz2).trans_lt hrpow_lt

/-- Proposition `\label{cor:quadunit}`(2): if `1 ≤ d`, `hardCoreConst d` is a quadratic algebraic
integer unit, then `d = 1`. -/
theorem eq_one_of_isUnit_of_natDegree_eq_two {d : ℕ} (hd : 1 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d)) (hunit : IsUnit (hardCoreConstInt hint))
    (hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = 2) : d = 1 := by
  set f := minpoly ℤ (hardCoreConst d)
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_deg : f.natDegree = 2 := by rw [← hint.natDegree_minpoly_rat_eq, hdeg]
  have hc_abs : (f.coeff 0).natAbs = 1 :=
    (isUnit_hardCoreConstInt_iff_natAbs_coeff_zero_eq_one hint).mp hunit
  have hf_eq : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    ext i
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · have h2 : f.coeff 2 = 1 := hf_deg ▸ hf_monic.leadingCoeff
      simp [h2]
    · have h0 : f.coeff (i + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  set x := hardCoreConst d
  have hx_eval : x ^ 2 + (f.coeff 1 : ℝ) * x + (f.coeff 0 : ℝ) = 0 := by
    have h := minpoly.aeval ℤ x
    rw [show minpoly ℤ x = f from rfl, hf_eq] at h
    simpa [eq_intCast] using h
  have hx_gt1 := one_lt_hardCoreConst hd
  have hx_sq_ge2 : 2 ≤ x ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (sqrt_two_le_hardCoreConst hd) 2
  have hx_sq_le3 : x ^ 2 ≤ 3 := by
    calc x ^ 2 ≤ (Real.sqrt 3) ^ 2 :=
          pow_le_pow_left₀ (hardCoreConst_pos hd).le (hardCoreConst_le_sqrt_three hd) 2
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hx_gt14 : (1.4 : ℝ) < x := hsqrt2_gt.trans_le (sqrt_two_le_hardCoreConst hd)
  set b : ℤ := -f.coeff 1
  have hb_cast : (f.coeff 1 : ℝ) = -(b : ℝ) := by simp [b]
  rcases Int.natAbs_eq_iff.mp hc_abs with hc1 | hcn1
  · exfalso
    have hbx : (b : ℝ) * x = x ^ 2 + 1 := by
      rw [hc1, hb_cast] at hx_eval; push_cast at hx_eval; linarith
    rcases le_or_gt b 2 with hb2 | hb3
    · have hb_le : (b : ℝ) ≤ 2 := by exact_mod_cast hb2
      nlinarith [sq_pos_of_pos (sub_pos.mpr hx_gt1)]
    · have hb_ge : (3 : ℝ) ≤ b := by exact_mod_cast hb3
      nlinarith
  · have hbx : (b : ℝ) * x = x ^ 2 - 1 := by
      rw [hcn1, hb_cast] at hx_eval; push_cast at hx_eval; linarith
    have hb_eq1 : b = 1 := by
      have hlow : 0 < b := by
        by_contra hle0; push Not at hle0
        nlinarith [show (b : ℝ) ≤ 0 by exact_mod_cast hle0]
      have hhigh : b < 2 := by
        by_contra hge2; push Not at hge2
        nlinarith [show (2 : ℝ) ≤ b by exact_mod_cast hge2]
      omega
    have hx_quad : x ^ 2 - x - 1 = 0 := by rw [hb_eq1, Int.cast_one, one_mul] at hbx; linarith
    have hx_eq_φ : x = Real.goldenRatio := by
      have hsq5 : (2 * x - 1) ^ 2 = 5 := by linear_combination 4 * hx_quad
      have hpos : 0 < 2 * x - 1 := by linarith
      have h2x : 2 * x - 1 = Real.sqrt 5 :=
        ((Real.sqrt_eq_iff_eq_sq (by norm_num) hpos.le).mpr hsq5.symm).symm
      rw [Real.goldenRatio]; linarith
    by_contra hd_ne1
    exact (hardCoreConst_lt_goldenRatio_of_two_le (by omega : 2 ≤ d)).ne hx_eq_φ

/-- Summary obstruction (`v6.tex:242`): for every `d ≥ 2`, `κ_d` cannot be a quadratic unit in
`𝓞 ℚ⟮κ_d⟯`. -/
theorem not_isUnit_hardCoreConstInt_of_two_le_of_natDegree_eq_two {d : ℕ} (hd : 2 ≤ d)
    (hint : IsIntegral ℤ (hardCoreConst d))
    (hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = 2) :
    ¬ IsUnit (hardCoreConstInt hint) := fun hunit ↦ by
  have hd1 := eq_one_of_isUnit_of_natDegree_eq_two (by omega) hint hunit hdeg
  omega

/-- For `d = 1`, `hardCoreConst 1 = Real.goldenRatio` is integral over `ℤ`. -/
theorem isIntegral_hardCoreConst_one : IsIntegral ℤ (hardCoreConst 1) := by
  rw [hardCoreConst_one_eq_goldenRatio]
  refine ⟨X ^ 2 + (C (-1 : ℤ) * X - 1), monic_X_pow_add (by compute_degree!), ?_⟩
  simp [Real.goldenRatio_sq]

/-- For `d = 1`, `hardCoreConst 1 = Real.goldenRatio` is a unit in `𝓞 ℚ⟮hardCoreConst 1⟯`. -/
theorem isUnit_hardCoreConstInt_one : IsUnit (hardCoreConstInt isIntegral_hardCoreConst_one) := by
  set κ₁ := hardCoreConstInt isIntegral_hardCoreConst_one
  refine isUnit_iff_exists_inv.mpr ⟨κ₁ - 1, ?_⟩
  apply RingOfIntegers.ext
  apply (algebraMap ℚ⟮hardCoreConst 1⟯ ℝ).injective
  change (hardCoreConst 1) * (hardCoreConst 1 - 1) = 1
  rw [hardCoreConst_one_eq_goldenRatio]
  linear_combination Real.goldenRatio_sq

/-- Golden-ratio remark (`v6.tex:1471–1473`): at `d = 1`, `exceptionalSet 1 = ∅`. -/
theorem exceptionalSet_one_eq_empty : exceptionalSet 1 = ∅ :=
  exceptionalSet_eq_empty_of_isUnit (le_refl 1) isIntegral_hardCoreConst_one
    isUnit_hardCoreConstInt_one

/-! ### 6. Quadratic Pisot Obstruction (`v6.tex:1487–1492`) -/

/-- If `κ_d` (`d ≥ 1`) is a quadratic Pisot number (`TauCeti.IsPisot`), then `exceptionalSet d`
contains no prime power `p ^ k` (`k ≥ 1`). -/
theorem prime_pow_notMem_exceptionalSet_of_isPisot_quadratic {d p k : ℕ} (hd : 1 ≤ d)
    (hpisot : TauCeti.IsPisot (hardCoreConst d))
    (hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = 2) (hp : p.Prime) (hk_pos : 1 ≤ k) :
    p ^ k ∉ exceptionalSet d := by
  intro hk
  have hconj := (TauCeti.isPisot_iff_rootSet_minpoly_rat.mp hpisot).2.2
  have hbound := prime_le_kahn_zhao_sub_one_mul_pow_of_norm_conjugate_lt hd hp hk_pos hk hconj
  rw [hdeg, show 2 - 1 = 1 by rfl, pow_one, show (1 : ℝ) + 1 = 2 by norm_num] at hbound
  have hbase_lt : (2 : ℝ) ^ (2 * d + 1) - 1 < (2 : ℝ) ^ (4 * d) := by
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * d + 1 ≤ 4 * d)]
  have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
  have hrpow_lt : ((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ))) < 2 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (2 * d + 1) - 1 := by
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * d + 1)]
    calc ((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ)))
        < ((2 : ℝ) ^ (4 * d)) ^ ((1 : ℝ) / (4 * (d : ℝ))) :=
          Real.rpow_lt_rpow hnn hbase_lt (by positivity)
      _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        push_cast; rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]

/-! ### 7. Salem Degree Parity and Prime-Power Witness Bounds (`\label{prop:salem}`) -/

private theorem even_card_of_fixed_point_free_involution {α : Type*} (f : α → α) :
    ∀ (U : Finset α),
      (∀ x ∈ U, f x ∈ U ∧ f (f x) = x ∧ f x ≠ x) → Even U.card := by
  classical
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hf
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hfx_mem, hffx, hfx_ne⟩ := hf x hx
      let pair : Finset α := {x, f x}
      have hpair_sub : pair ⊆ U := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · rw [Finset.mem_singleton.mp hz']; exact hfx_mem
      have hpair_card : pair.card = 2 := Finset.card_pair hfx_ne.symm
      let U' := U \ pair
      have hU'_ssub : U' ⊂ U := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨x, hx, by simp [pair]⟩
      have hf' : ∀ y ∈ U', f y ∈ U' ∧ f (f y) = y ∧ f y ≠ y := fun y hy ↦ by
        rcases Finset.mem_sdiff.mp hy with ⟨hyU, hy_not⟩
        obtain ⟨hfyU, hffy, hfy_ne⟩ := hf y hyU
        refine ⟨Finset.mem_sdiff.mpr ⟨hfyU, fun hfy_pair ↦ hy_not ?_⟩, hffy, hfy_ne⟩
        rcases Finset.mem_insert.mp hfy_pair with h1 | h2
        · have : y = f x := by rw [← hffy, h1]
          subst this; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton] at h2
          have : y = x := by rw [← hffy, h2, hffx]
          subst this; exact Finset.mem_insert_self _ _
      have heven' := ih U' hU'_ssub hf'
      have hadd := Finset.card_sdiff_add_card_eq_card hpair_sub
      rw [hpair_card] at hadd
      rw [← hadd]
      exact heven'.add (by decide)

/-- Every Salem number `β` (`Real.IsSalem`) has even `ℚ`-degree `D ≥ 4`. -/
theorem even_natDegree_minpoly_of_isSalem {β : ℝ} (hβ : β.IsSalem) :
    Even (minpoly ℚ β).natDegree := by
  classical
  have halg : IsAlgebraic ℚ β := hβ.isIntegral.tower_top.isAlgebraic
  let S : Finset ℂ := ((minpoly ℚ β).rootSet ℂ).toFinset
  have hcard_S : S.card = (minpoly ℚ β).natDegree := by
    dsimp [S]
    rw [Set.toFinset_card,
      Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible halg.isIntegral).separable
        (IsAlgClosed.splits _)]
  have hβ_mem : (β : ℂ) ∈ S := Set.mem_toFinset.mpr (ofReal_mem_rootSet_minpoly halg)
  have hinv_mem : (β : ℂ)⁻¹ ∈ S :=
    Set.mem_toFinset.mpr (hβ.inv_mem_rootSet_minpoly (ofReal_mem_rootSet_minpoly halg))
  have hne_inv : (β : ℂ)⁻¹ ≠ (β : ℂ) := fun heq ↦ by
    have hnorm := congr_arg norm heq
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos] at hnorm
    have hmul : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ.pos.ne'
    rw [hnorm] at hmul
    nlinarith [hβ.one_lt]
  have hinv_mem_erase : (β : ℂ)⁻¹ ∈ S.erase (β : ℂ) :=
    Finset.mem_erase.mpr ⟨hne_inv, hinv_mem⟩
  let U := (S.erase (β : ℂ)).erase (β : ℂ)⁻¹
  have hcard_U : S.card = U.card + 2 := by
    have h1 : U.card = (S.erase (β : ℂ)).card - 1 := Finset.card_erase_of_mem hinv_mem_erase
    have h2 : (S.erase (β : ℂ)).card = S.card - 1 := Finset.card_erase_of_mem hβ_mem
    have h4 : 4 ≤ S.card := hcard_S ▸ hβ.four_le_natDegree_minpoly
    omega
  have heven_U : Even U.card := by
    refine even_card_of_fixed_point_free_involution (starRingEnd ℂ) U fun z hz ↦ ?_
    have hz_er1 : z ∈ S.erase (β : ℂ) := Finset.mem_of_mem_erase hz
    have hz_ne_inv : z ≠ (β : ℂ)⁻¹ := Finset.ne_of_mem_erase hz
    have hz_ne_β : z ≠ (β : ℂ) := Finset.ne_of_mem_erase hz_er1
    have hz_root : z ∈ (minpoly ℚ β).rootSet ℂ :=
      Set.mem_toFinset.mp (Finset.mem_of_mem_erase hz_er1)
    have hconj_root : starRingEnd ℂ z ∈ (minpoly ℚ β).rootSet ℂ :=
      starRingEnd_mem_rootSet_minpoly hz_root
    have hconj_ne_β : starRingEnd ℂ z ≠ (β : ℂ) := fun h ↦
      hz_ne_β (by simpa using congr_arg (starRingEnd ℂ) h)
    have hconj_ne_inv : starRingEnd ℂ z ≠ (β : ℂ)⁻¹ := fun h ↦
      hz_ne_inv (by simpa [map_inv₀] using congr_arg (starRingEnd ℂ) h)
    have hnorm1 : ‖z‖ = 1 := le_antisymm (hβ.norm_le_one hz_root hz_ne_β)
      (hβ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hz_root hz_ne_inv)
    have hconj_ne_self : starRingEnd ℂ z ≠ z := fun hfix ↦ by
      have him0 : z.im = 0 := Complex.conj_eq_iff_im.mp hfix
      have hsq : z.re ^ 2 = 1 := by
        have h := (Complex.normSq_eq_norm_sq z).symm
        rw [hnorm1, one_pow, Complex.normSq_apply, him0] at h; nlinarith
      rcases sq_eq_one_iff.mp hsq with hre | hre
      · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hz_root (q := 1) (by norm_num)
          (Complex.ext (by simp [hre]) (by simp [him0]))
      · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hz_root (q := -1) (by norm_num)
          (Complex.ext (by simp [hre]) (by simp [him0]))
    exact ⟨Finset.mem_erase.mpr ⟨hconj_ne_inv, Finset.mem_erase.mpr
      ⟨hconj_ne_β, Set.mem_toFinset.mpr hconj_root⟩⟩, Complex.conj_conj z, hconj_ne_self⟩
  rw [← hcard_S, hcard_U]
  exact heven_U.add (by decide)

/-- Proposition `\label{prop:salem}` (strict prime bound): if `1 ≤ d`, `hardCoreConst d` is a Salem
number of degree `D = (minpoly ℚ (hardCoreConst d)).natDegree`, `p` is prime, `1 ≤ k`, and
`p ^ k ∈ exceptionalSet d`, then
`p < ((2^{2d + 1} - 1)^{1 / (4d)} + 1 / (2^{2d + 1} - 1)^{1 / (4d)} - 2) * 2^{D - 2}`. -/
theorem prime_lt_of_isSalem_of_prime_pow_mem_exceptionalSet {d p k : ℕ} (hd : 1 ≤ d)
    (hsalem : (hardCoreConst d).IsSalem) (hp : p.Prime) (hk_pos : 1 ≤ k)
    (hk : p ^ k ∈ exceptionalSet d) :
    (p : ℝ) < ((((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ))) +
      1 / (((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ)))) - 2) *
        (2 : ℝ) ^ ((minpoly ℚ (hardCoreConst d)).natDegree - 2)) := by
  classical
  set β := hardCoreConst d
  have halg : IsAlgebraic ℚ β := hsalem.isIntegral.tower_top.isAlgebraic
  set D := (minpoly ℚ β).natDegree
  have hD4 : 4 ≤ D := hsalem.four_le_natDegree_minpoly
  let S : Finset ℂ := ((minpoly ℚ β).rootSet ℂ).toFinset
  have hcard_S : S.card = D := by
    dsimp [S, D]
    rw [Set.toFinset_card,
      Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible halg.isIntegral).separable
        (IsAlgClosed.splits _)]
  have hβ_mem : (β : ℂ) ∈ S := Set.mem_toFinset.mpr (ofReal_mem_rootSet_minpoly halg)
  have hinv_mem : (β : ℂ)⁻¹ ∈ S :=
    Set.mem_toFinset.mpr (hsalem.inv_mem_rootSet_minpoly (ofReal_mem_rootSet_minpoly halg))
  have hne_inv : (β : ℂ)⁻¹ ≠ (β : ℂ) := fun heq ↦ by
    have hnorm := congr_arg norm heq
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsalem.pos] at hnorm
    have hmul : β * β⁻¹ = 1 := mul_inv_cancel₀ hsalem.pos.ne'
    rw [hnorm] at hmul; nlinarith [hsalem.one_lt]
  have hinv_mem_erase : (β : ℂ)⁻¹ ∈ S.erase (β : ℂ) :=
    Finset.mem_erase.mpr ⟨hne_inv, hinv_mem⟩
  let U := (S.erase (β : ℂ)).erase (β : ℂ)⁻¹
  have hcard_U : U.card = D - 2 := by
    have h1 : U.card = (S.erase (β : ℂ)).card - 1 := Finset.card_erase_of_mem hinv_mem_erase
    have h2 : (S.erase (β : ℂ)).card = S.card - 1 := Finset.card_erase_of_mem hβ_mem
    omega
  have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by rw [hcard_U]; omega)
  have hp_le_norm : (p : ℝ) ≤ |(Algebra.norm ℚ (AdjoinSimple.gen ℚ β - 1) : ℝ)| := by
    exact_mod_cast le_abs_norm_adjoinGen_sub_one hd hp hk_pos hk
  rw [abs_norm_adjoinGen_sub_one_eq_prod_roots halg] at hp_le_norm
  change (p : ℝ) ≤ ∏ α ∈ S, ‖α - 1‖ at hp_le_norm
  rw [← Finset.mul_prod_erase S _ hβ_mem,
    ← Finset.mul_prod_erase (S.erase (β : ℂ)) _ hinv_mem_erase, ← mul_assoc] at hp_le_norm
  have hreal_pair : ‖(β : ℂ) - 1‖ * ‖(β : ℂ)⁻¹ - 1‖ = β + 1 / β - 2 := by
    have h1 : ‖(β : ℂ) - 1‖ = β - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hsalem.one_lt)]
    have h2 : ‖(β : ℂ)⁻¹ - 1‖ = 1 - β⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith [inv_lt_one_of_one_lt₀ hsalem.one_lt])]
      ring
    rw [h1, h2]; field_simp [hsalem.pos.ne']; ring
  have hpair_pos : 0 < β + 1 / β - 2 := by
    have hid : β + 1 / β - 2 = (β - 1) ^ 2 / β := by field_simp [hsalem.pos.ne']; ring
    rw [hid]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hsalem.one_lt)) hsalem.pos
  have hU_lt : ∏ γ ∈ U, ‖γ - 1‖ < (2 : ℝ) ^ (D - 2) := by
    calc ∏ γ ∈ U, ‖γ - 1‖
        < ∏ _ ∈ U, (2 : ℝ) :=
          Finset.prod_lt_prod₀
            (fun γ hγ ↦ norm_sub_pos_iff.mpr <| by
              have hγ_er := Finset.mem_of_mem_erase hγ
              have hγ_root := Set.mem_toFinset.mp (Finset.mem_of_mem_erase hγ_er)
              simpa using hsalem.ne_of_mem_rootSet_minpoly_of_le_one hγ_root (q := 1)
                (by norm_num))
            (fun γ hγ ↦ by
              have hγ_er1 := Finset.mem_of_mem_erase hγ
              have hγ_root := Set.mem_toFinset.mp (Finset.mem_of_mem_erase hγ_er1)
              calc ‖γ - 1‖ ≤ ‖γ‖ + ‖(1 : ℂ)‖ := norm_sub_le γ 1
                _ ≤ 2 := by
                  rw [norm_one]
                  linarith [hsalem.norm_le_one hγ_root (Finset.ne_of_mem_erase hγ_er1)])
            (by
              rcases hU_nonempty with ⟨γ₀, hγ₀⟩
              refine ⟨γ₀, hγ₀, ?_⟩
              have hγ_er1 := Finset.mem_of_mem_erase hγ₀
              have hγ_root := Set.mem_toFinset.mp (Finset.mem_of_mem_erase hγ_er1)
              have hnorm1 : ‖γ₀‖ = 1 := le_antisymm
                (hsalem.norm_le_one hγ_root (Finset.ne_of_mem_erase hγ_er1))
                (hsalem.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hγ_root
                  (Finset.ne_of_mem_erase hγ₀))
              have hne_neg1 : γ₀ ≠ -1 := by
                simpa using hsalem.ne_of_mem_rootSet_minpoly_of_le_one hγ_root (q := -1)
                  (by norm_num)
              have hsq_unit : γ₀.re ^ 2 + γ₀.im ^ 2 = 1 := by
                have h := (Complex.normSq_eq_norm_sq γ₀).symm
                rw [hnorm1, one_pow, Complex.normSq_apply] at h; nlinarith
              have hsq_sub : ‖γ₀ - 1‖ ^ 2 = 2 - 2 * γ₀.re := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
                linarith
              have hlt4 : ‖γ₀ - 1‖ ^ 2 < 2 ^ 2 := by
                by_contra hge4
                have him0 : γ₀.im = 0 := by nlinarith
                have hre_eq : γ₀.re = -1 := by nlinarith
                exact hne_neg1 (Complex.ext (by simp [hre_eq]) (by simp [him0]))
              nlinarith [norm_nonneg (γ₀ - 1)])
      _ = (2 : ℝ) ^ (D - 2) := by rw [Finset.prod_const, hcard_U]
  set B := ((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ)))
  have hβ_le_B : β ≤ B := by
    have h := hardCoreConst_le_kahn_zhao hd
    rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  have hB_pos : 0 < B := hsalem.pos.trans_le hβ_le_B
  have hmono : β + 1 / β - 2 ≤ B + 1 / B - 2 := by
    have hdiff : (B + 1 / B - 2) - (β + 1 / β - 2) = (B - β) * (β * B - 1) / (β * B) := by
      field_simp [hsalem.pos.ne', hB_pos.ne']; ring
    have hprod_gt1 : 1 < β * B := by nlinarith [hsalem.one_lt]
    have hnn : 0 ≤ (B - β) * (β * B - 1) / (β * B) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hβ_le_B) (by linarith)) (by positivity)
    linarith
  calc (p : ℝ) ≤ (β + 1 / β - 2) * ∏ γ ∈ U, ‖γ - 1‖ := by rwa [hreal_pair] at hp_le_norm
    _ < (β + 1 / β - 2) * (2 : ℝ) ^ (D - 2) := mul_lt_mul_of_pos_left hU_lt hpair_pos
    _ ≤ (B + 1 / B - 2) * (2 : ℝ) ^ (D - 2) := mul_le_mul_of_nonneg_right hmono (by positivity)

/-- Proposition `\label{prop:salem}` (quartic Salem obstruction): if `1 ≤ d` and `hardCoreConst d`
is a Salem number of degree `4`, then `p ^ k ∉ exceptionalSet d` for every prime `p` and every
`k : ℕ`. -/
theorem prime_pow_notMem_exceptionalSet_of_isSalem_quartic {d p : ℕ} (hd : 1 ≤ d)
    (hsalem : (hardCoreConst d).IsSalem)
    (hdeg : (minpoly ℚ (hardCoreConst d)).natDegree = 4) (hp : p.Prime) (k : ℕ) :
    p ^ k ∉ exceptionalSet d := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero]; exact one_notMem_exceptionalSet_priv hd
  · intro hk
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlt := prime_lt_of_isSalem_of_prime_pow_mem_exceptionalSet hd hsalem hp hk_pos hk
    rw [hdeg, show 4 - 2 = 2 by rfl] at hlt
    set B := ((2 : ℝ) ^ (2 * d + 1) - 1) ^ ((1 : ℝ) / (4 * (d : ℝ)))
    have hB_gt1 : 1 < B := by
      have h := hardCoreConst_le_kahn_zhao hd
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
      exact (one_lt_hardCoreConst hd).trans_le h
    have hB_le : B ≤ (7 : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow7 : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ (2 * m + 1) - 1 ≤ (7 : ℝ) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ j _ ih =>
          have hstep : (2 : ℝ) ^ (2 * (j + 1) + 1) - 1 =
              4 * ((2 : ℝ) ^ (2 * j + 1) - 1) + 3 := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
          have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          calc (2 : ℝ) ^ (2 * (j + 1) + 1) - 1
              = 4 * ((2 : ℝ) ^ (2 * j + 1) - 1) + 3 := hstep
            _ ≤ 4 * (7 : ℝ) ^ j + 3 := by linarith
            _ ≤ 7 * (7 : ℝ) ^ j := by linarith
            _ = (7 : ℝ) ^ (j + 1) := by rw [pow_succ']
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hnn : 0 ≤ (2 : ℝ) ^ (2 * d + 1) - 1 := by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * d + 1)]
      calc B ≤ ((7 : ℝ) ^ d) ^ ((1 : ℝ) / (4 * (d : ℝ))) :=
            Real.rpow_le_rpow hnn (hpow7 d hd) (by positivity)
        _ = (7 : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; field_simp [hd_pos.ne']
    have h7_lt : (7 : ℝ) ^ ((1 : ℝ) / 4) < 1.65 := by
      calc (7 : ℝ) ^ ((1 : ℝ) / 4)
          < ((1.65 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
            Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 1.65 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hB_lt : B < 1.65 := hB_le.trans_lt h7_lt
    have hmono : B + 1 / B - 2 ≤ 1.65 + 1 / 1.65 - 2 := by
      have hdiff : (1.65 + 1 / 1.65 - 2) - (B + 1 / B - 2) =
          (1.65 - B) * (B * 1.65 - 1) / (B * 1.65) := by
        field_simp [(zero_lt_one.trans hB_gt1).ne']; ring
      have hnn : 0 ≤ (1.65 - B) * (B * 1.65 - 1) / (B * 1.65) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le,
      show (1.65 + 1 / (1.65 : ℝ) - 2) * (2 : ℝ) ^ 2 < 2 by norm_num]

end Papers.arxiv_2608_28332

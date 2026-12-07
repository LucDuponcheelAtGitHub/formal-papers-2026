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
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Papers.arxiv_2608_28332.Asymptotics
public import Papers.arxiv_2608_28332.PadicCompanion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Local Valuation Dichotomy and $p$-adic Comparison for $\kappa_d$

Local-field valuation growth of $p$-power iterates, Teichmüller convergence at degree-one primes,
the three-way $\mathfrak{p}$-adic valuation trichotomy for algebraic hard-core entropy constants
$\kappa_d$, $\mathfrak{p}$-adic valuation pinning of the $p$-adic companion $\kappa_d^{(p)}$ at
tame primes, and the local comparison theorem separating $\kappa_d^{(p)}$ from
$\{\kappa_d^{p^{kd}}\}_{k \ge 1}$ (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Local-field $p$-power valuation growth**: `pow_ne_one_of_not_isOfFinOrder`,
  `sub_one_ne_zero_of_not_isOfFinOrder`, `pow_sub_one_ne_zero_of_not_isOfFinOrder`,
  `exists_toAdd_normalizedValuation_pow_prime_pow_sub_one`,
  `tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one`,
  `tendsto_pow_prime_pow_one_of_not_isOfFinOrder`.
- **Number-field $\mathfrak{p}$-adic completion invariants above $p$**:
  `under_int_eq_span_iff_mem`, `liesOver_span_int_iff_mem`, `residueChar_adicCompletion_eq`,
  `charP_residueField_adicCompletion`, `charP_residueField_adicCompletion_iff`,
  `absoluteInertiaDegree_adicCompletion_eq_inertiaDeg`,
  `absoluteRamificationIndex_adicCompletion_eq_ramificationIdx`,
  `numberField_adjoin_hardCoreConst`, `numberField_adjoin_hardCoreConst_iff`.
- **Teichmüller convergence at residue-degree-one primes**:
  `exists_teichmuller_mul_principal_unit`, `tendsto_pow_prime_pow_mul_teichmullerLift_local`,
  `tendsto_pow_prime_pow_mul_teichmullerLift`, `adjoinGen_hardCoreConst_ne_zero`,
  `tendsto_hardCoreConst_pow_prime_pow_mul_teichmullerLift`,
  `tendsto_hardCoreConst_pow_prime_pow_dim_teichmullerLift`.
- **Three-way $\mathfrak{p}$-adic valuation trichotomy for $\kappa_d$**:
  `map_ne_zero_of_one_lt`, `map_pow_sub_one_ne_zero_of_one_lt`, `map_sub_one_ne_zero_of_one_lt`,
  `local_valuation_trichotomy_of_ringHom`, `local_valuation_trichotomy_hardCoreConst`.
- **$\mathfrak{p}$-adic valuation pinning of $\kappa_d^{(p)}$ at tame primes**:
  `padicHardCoreConst_local_ne_one_of_isTamePrime`,
  `toAdd_normalizedValuation_padicHardCoreConst_sub_one_local`,
  `toAdd_normalizedValuation_padicHardCoreConst_sub_one`,
  `toAdd_normalizedValuation_padicHardCoreConst_sub_one_adjoin`.
- **Local comparison theorem and non-accumulation**:
  `eventually_toAdd_normalizedValuation_padicHardCoreConst_sub_pow_of_pos`,
  `toAdd_normalizedValuation_padicHardCoreConst_sub_pow_of_nonpos`,
  `eventually_padicHardCoreConst_ne_pow_prime_pow`,
  `not_mapClusterPt_padicHardCoreConst_pow_prime_pow`,
  `not_mapClusterPt_padicHardCoreConst_pow_prime_pow_succ`,
  `local_comparison_of_ringHom`, `local_comparison_hardCoreConst`,
  `local_comparison_hardCoreConst_of_isAlgebraic`.

## Source correspondence

Corresponds to `v6.tex` (lines 1188–1238):
- `\label{lem:local}` (`v6.tex:1190–1195`):
  `exists_toAdd_normalizedValuation_pow_prime_pow_sub_one` and
  `tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one`.
- `\label{prop:teich}` (`v6.tex:1201–1206`): `exists_teichmuller_mul_principal_unit` through
  `tendsto_hardCoreConst_pow_prime_pow_dim_teichmullerLift`.
- `\label{lem:dichotomy}` (`v6.tex:1208–1218`): `local_valuation_trichotomy_of_ringHom` and
  `local_valuation_trichotomy_hardCoreConst`.
- `\label{prop:ANppinned}` (`v6.tex:1220–1225`):
  `padicHardCoreConst_local_ne_one_of_isTamePrime` through
  `toAdd_normalizedValuation_padicHardCoreConst_sub_one_adjoin`.
- `\label{thm:comparison}` (`v6.tex:1227–1237`): `local_comparison_of_ringHom` through
  `local_comparison_hardCoreConst_of_isAlgebraic`.
-/

public section

namespace Papers.arxiv_2608_28332

open Filter IntermediateField IsDedekindDomain IsLocalRing NumberField Topology ValuativeRel
open scoped WithZero

/-! ### 1. Local-Field Valuation Growth of $p$-Power Iterates -/

/-- A non-torsion element of a monoid has no trivial positive power. -/
theorem pow_ne_one_of_not_isOfFinOrder {M : Type*} [Monoid M] {u : M} (hu : ¬ IsOfFinOrder u)
    {n : ℕ} (hn : n ≠ 0) : u ^ n ≠ 1 :=
  fun hpow ↦ hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hpow⟩)

/-- If `u : Lˣ` is not of finite order, then `(u : L) - 1 ≠ 0`. -/
theorem sub_one_ne_zero_of_not_isOfFinOrder {L : Type*} [DivisionRing L] {u : Lˣ}
    (hu : ¬ IsOfFinOrder u) : (u : L) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hu (Units.ext (h.trans Units.val_one.symm) ▸
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)

/-- If `u : Lˣ` is not of finite order and `n ≠ 0`, then `((u ^ n : Lˣ) : L) - 1 ≠ 0`. -/
theorem pow_sub_one_ne_zero_of_not_isOfFinOrder {L : Type*} [DivisionRing L] {u : Lˣ}
    (hu : ¬ IsOfFinOrder u) {n : ℕ} (hn : n ≠ 0) : ((u ^ n : Lˣ) : L) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦
    pow_ne_one_of_not_isOfFinOrder hu hn (Units.ext (h.trans Units.val_one.symm))

private theorem one_add_pow_sub_one_decomp_ge_one {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q)
    (x : R) :
    (1 + x) ^ q - 1 = (q : R) * x + ∑ j ∈ Finset.Ico 2 (q + 1), (q.choose j : R) * x ^ j := by
  have hsum : (1 + x) ^ q = ∑ j ∈ Finset.range (q + 1), (q.choose j : R) * x ^ j := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  have hr0 : Finset.range (q + 1) = insert 0 (Finset.Ico 1 (q + 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hr1 : Finset.Ico 1 (q + 1) = insert 1 (Finset.Ico 2 (q + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsum, hr0, Finset.sum_insert (by simp), hr1, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_one_right, pow_one]
  ring

private theorem one_add_pow_prime_sub_one_decomp {R : Type*} [CommRing R] {p : ℕ} (hp : 2 ≤ p)
    (x : R) :
    (1 + x) ^ p - 1 =
      (p : R) * x + (∑ j ∈ Finset.Ico 2 p, (p.choose j : R) * x ^ j) + x ^ p := by
  have hrp : Finset.Ico 2 (p + 1) = insert p (Finset.Ico 2 p) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [one_add_pow_sub_one_decomp_ge_one (by omega) x, hrp, Finset.sum_insert (by simp),
    Nat.choose_self, Nat.cast_one, one_mul]
  ring

private theorem valuation_sum_le_of_forall {L : Type*} [Field L] [ValuativeRel L] {ι : Type*}
    (s : Finset ι) (f : ι → L) {c : ValueGroupWithZero L}
    (hf : ∀ i ∈ s, valuation L (f i) ≤ c) :
    valuation L (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    exact zero_le
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((valuation L).map_add (f a) (∑ i ∈ s, f i)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem zpow_antitone_of_irreducible {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {π : 𝒪[L]} (hπ : Irreducible π) :
    StrictAnti (fun n : ℤ ↦ valuation L (π : L) ^ n) := by
  have hπ0 : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hpos : 0 < valuation L (π : L) := zero_lt_iff.mpr ((valuation L).ne_zero_iff.mpr hπ0)
  have hlt1 : valuation L (π : L) < 1 := by
    have hϖ := TauCeti.normalizedValuation_irreducible hπ
    have hiso := TauCeti.valueGroupWithZeroIsoInt_valuation (Units.mk0 (π : L) hπ0)
    rw [hϖ, toAdd_ofAdd] at hiso
    simp only [Units.val_mk0] at hiso
    have hlt_exp :
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L (valuation L (π : L)) <
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L 1 := by
      rw [hiso, map_one, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    exact not_le.mp fun hle ↦ not_le_of_gt hlt_exp
      ((OrderIsoClass.map_le_map_iff _).mpr hle)
  exact fun _ _ hab ↦ zpow_lt_zpow_right_of_lt_one₀ hpos hlt1 hab

private theorem valuation_pow_prime_sub_one_step {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {p : ℕ} [Fact p.Prime]
    [TauCeti.FinitePadicExtension L p] {π : 𝒪[L]} (hπ : Irreducible π) {w : L} {t : ℤ}
    (ht : 1 ≤ t) (hw : valuation L (w - 1) = valuation L (π : L) ^ t) :
    valuation L (w ^ p - 1) ≤ valuation L (π : L) ^ (t + 1) ∧
      ((TauCeti.absoluteRamificationIndex L p : ℤ) < ((p - 1 : ℕ) : ℤ) * t →
        valuation L (w ^ p - 1) =
          valuation L (π : L) ^ (t + (TauCeti.absoluteRamificationIndex L p : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hanti := zpow_antitone_of_irreducible hπ
  set q := valuation L (π : L)
  set e := TauCeti.absoluteRamificationIndex L p
  have he_pos : 1 ≤ (e : ℤ) := by exact_mod_cast TauCeti.absoluteRamificationIndex_pos L p
  set x : L := w - 1
  have hwx : w = 1 + x := by ring
  have hdecomp : w ^ p - 1 =
      (p : L) * x + ((∑ j ∈ Finset.Ico 2 p, (p.choose j : L) * x ^ j) + x ^ p) := by
    rw [hwx, one_add_pow_prime_sub_one_decomp hp.two_le x, add_assoc]
  have hq0 : q ≠ 0 := (valuation L).ne_zero_iff.mpr fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hval_p : valuation L (p : L) = q ^ (e : ℤ) := by
    have hpL : (p : L) ≠ 0 := by
      have _ := TauCeti.FinitePadicExtension.charZero L p
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hpv := TauCeti.valuation_natCast_eq_pow (K := L) hπ p hpL
    rw [← TauCeti.absoluteRamificationIndex_eq_natCastValuation L p] at hpv
    exact hpv.trans (zpow_natCast q e).symm
  have hval_px : valuation L ((p : L) * x) = q ^ ((e : ℤ) + t) := by
    rw [map_mul, hval_p, hw, ← zpow_add₀ hq0]
  have hmid : valuation L (∑ j ∈ Finset.Ico 2 p, (p.choose j : L) * x ^ j) ≤
      q ^ ((e : ℤ) + 2 * t) := by
    refine valuation_sum_le_of_forall _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hchoose_pos : 0 < p.choose j := Nat.choose_pos (by omega)
    have hdvd : p ∣ p.choose j := Nat.Prime.dvd_choose_self hp (by omega) (by omega)
    have hpv_ge : 1 ≤ padicValNat p (p.choose j) := by
      rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hchoose_pos.ne', pow_one]
      exact hdvd
    have hvc := TauCeti.valuation_natCast_eq_pow_mul_padicValNat (K := L) (p := p) hπ
      hchoose_pos.ne'
    rw [map_mul, map_pow, hw, hvc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq0]
    refine hanti.antitone ?_
    have hj_ge : (2 : ℤ) ≤ (j : ℤ) := by omega
    have he_mul : (e : ℤ) ≤ ((e * padicValNat p (p.choose j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right e hpv_ge
    nlinarith
  have hval_xp : valuation L (x ^ p) = q ^ ((p : ℤ) * t) := by
    rw [map_pow, hw, ← zpow_natCast, ← zpow_mul, mul_comm]
  constructor
  · rw [hdecomp]
    have h1 : q ^ ((e : ℤ) + t) ≤ q ^ (t + 1) := hanti.antitone (by omega)
    have h2 : q ^ ((e : ℤ) + 2 * t) ≤ q ^ (t + 1) := hanti.antitone (by omega)
    have h3 : q ^ ((p : ℤ) * t) ≤ q ^ (t + 1) := by
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      exact hanti.antitone (by nlinarith)
    exact ((valuation L).map_add _ _).trans (max_le (hval_px.trans_le h1)
      (((valuation L).map_add _ _).trans (max_le (hmid.trans h2) (hval_xp.trans_le h3))))
  · intro hlarge
    have hmid_lt : valuation L (∑ j ∈ Finset.Ico 2 p, (p.choose j : L) * x ^ j) <
        valuation L ((p : L) * x) :=
      hval_px ▸ hmid.trans_lt (hanti (by omega))
    have hxp_lt : valuation L (x ^ p) < valuation L ((p : L) * x) := by
      rw [hval_xp, hval_px]
      have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.pos; omega
      rw [hp_sub] at hlarge
      exact hanti (by nlinarith)
    have htail_lt :
        valuation L ((∑ j ∈ Finset.Ico 2 p, (p.choose j : L) * x ^ j) + x ^ p) <
          valuation L ((p : L) * x) :=
      ((valuation L).map_add _ _).trans_lt (max_lt hmid_lt hxp_lt)
    rw [hdecomp, Valuation.map_add_eq_of_lt_left _ htail_lt, hval_px, add_comm]

/-- In any finite extension `L` of `ℚ_[p]` with additive normalized valuation `v` and absolute
ramification index `e = v(p)`, if `u ∈ Lˣ` is not a root of unity and satisfies `v(u - 1) > 0`,
then there exist `C ∈ ℤ` and `m₀ ∈ ℕ` such that `v(u^{p^m} - 1) = C + m * e` for every `m ≥ m₀`. -/
theorem exists_toAdd_normalizedValuation_pow_prime_pow_sub_one
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p] {u : Lˣ} (hu : ¬ IsOfFinOrder u)
    (hv : 0 < (TauCeti.normalizedValuation L
      (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu))).toAdd) :
    ∃ (C : ℤ) (m₀ : ℕ), ∀ m : ℕ, m₀ ≤ m →
      (TauCeti.normalizedValuation L (Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1)
        (pow_sub_one_ne_zero_of_not_isOfFinOrder hu
          (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))).toAdd =
        C + (m : ℤ) * (TauCeti.absoluteRamificationIndex L p : ℤ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hπ0 : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hϖ : TauCeti.normalizedValuation L (Units.mk0 (π : L) hπ0) = Multiplicative.ofAdd 1 :=
    TauCeti.normalizedValuation_irreducible hπ
  set e := TauCeti.absoluteRamificationIndex L p
  let valSeq (m : ℕ) : ℤ :=
    (TauCeti.normalizedValuation L (Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1)
      (pow_sub_one_ne_zero_of_not_isOfFinOrder hu (pow_ne_zero m hp.ne_zero)))).toAdd
  have hval_eq (m : ℕ) :
      valuation L (((u ^ (p ^ m) : Lˣ) : L) - 1) = valuation L (π : L) ^ valSeq m :=
    (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ (valSeq m) _).mp rfl
  have hpow_succ (m : ℕ) : ((u ^ (p ^ (m + 1)) : Lˣ) : L) = (((u ^ (p ^ m) : Lˣ) : L)) ^ p := by
    rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val]
  have hpos_all : ∀ m : ℕ, (m : ℤ) + 1 ≤ valSeq m := by
    intro m
    induction m with
    | zero =>
      have hv0 : valSeq 0 = (TauCeti.normalizedValuation L
          (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu))).toAdd := by
        dsimp only [valSeq]; congr 2; exact Units.ext (by simp)
      omega
    | succ m ih =>
      have h1 : 1 ≤ valSeq m := by omega
      have hstep := (valuation_pow_prime_sub_one_step (p := p) hπ h1 (hval_eq m)).1
      rw [← hpow_succ m] at hstep
      have hle := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ
        (valSeq m + 1) (Units.mk0 (((u ^ (p ^ (m + 1)) : Lˣ) : L) - 1)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu (pow_ne_zero (m + 1) hp.ne_zero)))).mpr hstep
      change valSeq m + 1 ≤ valSeq (m + 1) at hle
      omega
  set m₀ : ℕ := e + 1
  have hm₀_eq : (m₀ : ℤ) = (e : ℤ) + 1 := by omega
  have hm₀_large : (e : ℤ) < ((p - 1 : ℕ) : ℤ) * valSeq m₀ := by
    have hp1 : 1 ≤ ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
    have hge : (e : ℤ) + 2 ≤ valSeq m₀ := by have := hpos_all m₀; omega
    have he0 : 0 ≤ (e : ℤ) := by positivity
    nlinarith
  have hiter : ∀ j : ℕ, valSeq (m₀ + j) = valSeq m₀ + (j : ℤ) * (e : ℤ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_pos : 1 ≤ valSeq (m₀ + j) := by have := hpos_all (m₀ + j); omega
      have hj_large : (e : ℤ) < ((p - 1 : ℕ) : ℤ) * valSeq (m₀ + j) := by
        have hp1 : 1 ≤ ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
        have hj_ge : valSeq m₀ ≤ valSeq (m₀ + j) := by
          rw [ih]; have : 0 ≤ (j : ℤ) * (e : ℤ) := by positivity
          omega
        nlinarith
      have hstep := (valuation_pow_prime_sub_one_step (p := p) hπ hj_pos
        (hval_eq (m₀ + j))).2 hj_large
      rw [← hpow_succ (m₀ + j)] at hstep
      have heq := (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ
        (valSeq (m₀ + j) + (e : ℤ))
        (Units.mk0 (((u ^ (p ^ (m₀ + j + 1)) : Lˣ) : L) - 1)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu
            (pow_ne_zero (m₀ + j + 1) hp.ne_zero)))).mpr hstep
      change valSeq (m₀ + (j + 1)) = valSeq (m₀ + j) + (e : ℤ) at heq
      rw [heq, ih]; push_cast; ring
  refine ⟨valSeq m₀ - (m₀ : ℤ) * (e : ℤ), m₀, fun m hm ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  change valSeq (m₀ + j) = valSeq m₀ - (m₀ : ℤ) * (e : ℤ) + ((m₀ + j : ℕ) : ℤ) * (e : ℤ)
  rw [hiter j]; push_cast; ring

/-- Under the hypotheses of `exists_toAdd_normalizedValuation_pow_prime_pow_sub_one`, the additive
normalized valuation `v(u^{p^m} - 1)` tends to `+∞` as `m → ∞`. -/
theorem tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p] {u : Lˣ} (hu : ¬ IsOfFinOrder u)
    (hv : 0 < (TauCeti.normalizedValuation L
      (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu))).toAdd) :
    Tendsto (fun m : ℕ ↦
      (TauCeti.normalizedValuation L (Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1)
        (pow_sub_one_ne_zero_of_not_isOfFinOrder hu
          (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))).toAdd) atTop atTop := by
  obtain ⟨C, m₀, hC⟩ := exists_toAdd_normalizedValuation_pow_prime_pow_sub_one (p := p) hu hv
  have he_pos : 1 ≤ (TauCeti.absoluteRamificationIndex L p : ℤ) := by
    exact_mod_cast TauCeti.absoluteRamificationIndex_pos L p
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨m₀ + (B - C).toNat + 1, fun m hm ↦ ?_⟩
  rw [hC m (by omega)]
  have hm_ge : B - C ≤ (m : ℤ) := by omega
  nlinarith

private theorem tendsto_zero_of_tendsto_toAdd_normalizedValuation {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] {f : ℕ → L}
    (hf0 : ∀ k, f k ≠ 0)
    (htend : Tendsto (fun k ↦ (TauCeti.normalizedValuation L (Units.mk0 (f k) (hf0 k))).toAdd)
      atTop atTop) :
    Tendsto f atTop (𝓝 (0 : L)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖ := TauCeti.normalizedValuation_irreducible hπ
  refine (IsValuativeTopology.hasBasis_nhds_zero (R := L)).tendsto_right_iff.mpr fun γ _ ↦ ?_
  obtain ⟨n, hn⟩ := hπ.exists_valuation_pow_lt γ
  filter_upwards [htend.eventually_ge_atTop (n : ℤ)] with k hk
  have hle := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ (n : ℤ)
    (Units.mk0 (f k) (hf0 k))).mp hk
  rw [zpow_natCast] at hle
  exact hle.trans_lt hn

/-- In a finite extension `L / ℚ_[p]`, any non-torsion principal unit `u` satisfies
`u^{p^m} → 1` as `m → ∞`. -/
theorem tendsto_pow_prime_pow_one_of_not_isOfFinOrder
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p] {u : Lˣ} (hu : ¬ IsOfFinOrder u)
    (hv : 0 < (TauCeti.normalizedValuation L
      (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu))).toAdd) :
    Tendsto (fun m : ℕ ↦ ((u ^ (p ^ m) : Lˣ) : L)) atTop (𝓝 (1 : L)) := by
  have h0 := tendsto_zero_of_tendsto_toAdd_normalizedValuation
    (fun m ↦ pow_sub_one_ne_zero_of_not_isOfFinOrder hu
      (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
    (tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one (p := p) hu hv)
  simpa using h0.add_const (1 : L)

/-! ### 2. Number-Field $\mathfrak{p}$-adic Completions Above a Rational Prime $p$ -/

/-- Scoped finiteness of residue quotients `(𝓞 K) ⧸ 𝔭.asIdeal` at height-one primes of a number
field, activating `IsNonarchimedeanLocalField (𝔭.adicCompletion K)` inside this namespace. -/
scoped instance instFiniteQuotientHeightOneSpectrum {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Finite ((𝓞 K) ⧸ 𝔭.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot

/-- Scoped characteristic-zero instance on `𝔭.adicCompletion K` for any number field `K`. -/
scoped instance instCharZeroAdicCompletion {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : CharZero (𝔭.adicCompletion K) :=
  ⟨fun _ _ hab ↦ Nat.cast_injective (R := K)
    ((algebraMap K (𝔭.adicCompletion K)).injective (by simpa only [map_natCast] using hab))⟩

/-- For a height-one prime `𝔭` of `𝓞 K` and a rational prime `p`, the contraction `𝔭 ∩ ℤ` equals
`(p)` if and only if `(p : 𝓞 K) ∈ 𝔭`. -/
@[simp, grind =]
theorem under_int_eq_span_iff_mem {K : Type*} [Field K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime] :
    𝔭.asIdeal.under ℤ = Ideal.span {(p : ℤ)} ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  constructor
  · intro h
    have hp_mem : (p : ℤ) ∈ 𝔭.asIdeal.under ℤ := h ▸ Ideal.subset_span rfl
    simpa [Ideal.mem_under] using hp_mem
  · intro hp_mem
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ 𝔭.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem (𝔭.asIdeal.under ℤ)).mpr
        (by simpa [Ideal.mem_under] using hp_mem)
    exact (hmax.eq_of_le (Ideal.IsPrime.under ℤ 𝔭.asIdeal).ne_top hle).symm

/-- `𝔭.asIdeal` lies over `Ideal.span {(p : ℤ)}` if and only if `(p : 𝓞 K) ∈ 𝔭.asIdeal`. -/
@[simp, grind =]
theorem liesOver_span_int_iff_mem {K : Type*} [Field K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime] :
    𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  rw [← under_int_eq_span_iff_mem]
  exact ⟨fun h ↦ h.over.symm, fun h ↦ ⟨h.symm⟩⟩

/-- If `(p : 𝓞 K) ∈ 𝔭.asIdeal`, the residue characteristic of `𝔭.adicCompletion K` equals `p`. -/
theorem residueChar_adicCompletion_eq {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime] (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    TauCeti.residueChar (𝔭.adicCompletion K) = p := by
  have hdvd : ringChar 𝓀[𝔭.adicCompletion K] ∣ p :=
    (HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff (K := K) (v := 𝔭)).mpr h𝔭
  rw [TauCeti.ringChar_residueField_eq_residueChar] at hdvd
  exact (((Fact.out : p.Prime).dvd_iff_eq
    (TauCeti.prime_residueChar (𝔭.adicCompletion K)).ne_one).mp hdvd).symm

/-- If `(p : 𝓞 K) ∈ 𝔭.asIdeal`, the completion residue field `𝓀[𝔭.adicCompletion K]` has
characteristic `p`. -/
theorem charP_residueField_adicCompletion {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime] (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    CharP 𝓀[𝔭.adicCompletion K] p := by
  rw [← residueChar_adicCompletion_eq h𝔭]
  exact TauCeti.charP_residueField_residueChar (𝔭.adicCompletion K)

/-- For a height-one prime `𝔭` of `𝓞 K` and rational prime `p`, the completion residue field
`𝓀[𝔭.adicCompletion K]` has characteristic `p` if and only if `(p : 𝓞 K) ∈ 𝔭.asIdeal`. -/
@[simp]
theorem charP_residueField_adicCompletion_iff {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime] :
    CharP 𝓀[𝔭.adicCompletion K] p ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  refine ⟨fun hchar ↦ ?_, charP_residueField_adicCompletion⟩
  have hrc : ringChar 𝓀[𝔭.adicCompletion K] = p := ringChar.eq 𝓀[𝔭.adicCompletion K] p
  exact (HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff (K := K) (v := 𝔭)).mp
    (hrc ▸ dvd_rfl)

/-- For a prime `𝔭` of `𝓞 K` above `p`, the local-field absolute inertia degree of
`𝔭.adicCompletion K` agrees with the ideal inertia degree `𝔭.asIdeal.inertiaDeg ℤ`. -/
theorem absoluteInertiaDegree_adicCompletion_eq_inertiaDeg {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime] (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    TauCeti.absoluteInertiaDegree (𝔭.adicCompletion K) = 𝔭.asIdeal.inertiaDeg ℤ := by
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := (liesOver_span_int_iff_mem 𝔭 p).mpr h𝔭
  have h1 := TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree (𝔭.adicCompletion K)
  rw [residueChar_adicCompletion_eq h𝔭,
    HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
    ← Ideal.pow_inertiaDeg p 𝔭.asIdeal] at h1
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h1.symm

/-- For a prime `𝔭` of `𝓞 K` above `p`, the local-field absolute ramification index of
`𝔭.adicCompletion K` over `ℚ_[p]` agrees with `𝔭.asIdeal.ramificationIdx ℤ`. -/
theorem absoluteRamificationIndex_adicCompletion_eq_ramificationIdx {K : Type*} [Field K]
    [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime]
    (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    let _ : CharP 𝓀[𝔭.adicCompletion K] p := charP_residueField_adicCompletion h𝔭
    let _ : TauCeti.FinitePadicExtension (𝔭.adicCompletion K) p :=
      TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
    TauCeti.absoluteRamificationIndex (𝔭.adicCompletion K) p = 𝔭.asIdeal.ramificationIdx ℤ := by
  dsimp only
  let _ : CharP 𝓀[𝔭.adicCompletion K] p := charP_residueField_adicCompletion h𝔭
  let _ : TauCeti.FinitePadicExtension (𝔭.adicCompletion K) p :=
    TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
  have hp : p.Prime := Fact.out
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := (liesOver_span_int_iff_mem 𝔭 p).mpr h𝔭
  set L := 𝔭.adicCompletion K
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpO : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval1 : (TauCeti.normalizedValuation L (Units.mk0 (p : L) hpL) : ℤᵐ⁰) =
      WithZero.exp (TauCeti.absoluteRamificationIndex L p : ℤ) := by
    rw [TauCeti.absoluteRamificationIndex_eq_natCastValuation L p,
      TauCeti.normalizedValuation_natCast L p hpL]
    rfl
  have hu_eq : Units.mk0 (p : L) hpL =
      Units.map (algebraMap K L : K →* L) (Units.mk0 (p : K) hpK) :=
    Units.ext (by simp)
  have hval2 : (TauCeti.normalizedValuation L (Units.mk0 (p : L) hpL) : ℤᵐ⁰) =
      (𝔭.valuation K (p : K))⁻¹ := by
    rw [hu_eq, HeightOneSpectrum.coe_normalizedValuation_unitsMap_algebraMap]
    simp
  have hp_alg : (p : K) = algebraMap (𝓞 K) K (p : 𝓞 K) := by simp
  have hval3 : 𝔭.valuation K (p : K) =
      WithZero.exp (-(Associates.mk 𝔭.asIdeal).count
        (Associates.mk (Ideal.span {(p : 𝓞 K)})).factors : ℤ) := by
    rw [hp_alg, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg _ hpO]
  have hmap_span : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmap_ne_bot : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap_span, ne_eq, Ideal.span_singleton_eq_bot]
    exact hpO
  have hram : 𝔭.asIdeal.ramificationIdx ℤ =
      (Associates.mk 𝔭.asIdeal).count (Associates.mk (Ideal.span {(p : 𝓞 K)})).factors := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) 𝔭.asIdeal hmap_ne_bot, hmap_span]
    symm
    exact Ideal.count_associates_factors_eq (Ideal.span_singleton_eq_bot.not.mpr hpO)
      𝔭.isPrime 𝔭.ne_bot
  rw [hval2, hval3, ← WithZero.exp_neg, neg_neg, ← hram] at hval1
  exact Int.ofNat.inj (WithZero.exp_injective hval1.symm)

/-- If `hardCoreConst d` is algebraic over `ℚ`, the simple extension `ℚ⟮hardCoreConst d⟯` is a
number field. -/
theorem numberField_adjoin_hardCoreConst {d : ℕ} (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    NumberField ℚ⟮hardCoreConst d⟯ := by
  have _ : FiniteDimensional ℚ ℚ⟮hardCoreConst d⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  exact NumberField.of_module_finite ℚ ℚ⟮hardCoreConst d⟯

/-- `ℚ⟮hardCoreConst d⟯` is a number field if and only if `hardCoreConst d` is algebraic over `ℚ`.
-/
@[simp]
theorem numberField_adjoin_hardCoreConst_iff {d : ℕ} :
    NumberField ℚ⟮hardCoreConst d⟯ ↔ IsAlgebraic ℚ (hardCoreConst d) := by
  refine ⟨fun hnf ↦ ?_, numberField_adjoin_hardCoreConst⟩
  have _ := hnf
  have halg_gen : IsAlgebraic ℚ (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  simpa using halg_gen.algHom (ℚ⟮hardCoreConst d⟯).val

/-! ### 3. Teichmüller Decomposition and Convergence at Residue-Degree-One Primes -/

private theorem unit_principal_part_prime_pow_order
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p] {w : Lˣ}
    (hw1 : w ∈ TauCeti.unitFiltration L 1) (hfin : IsOfFinOrder w) :
    ∃ s : ℕ, w ^ (p ^ s) = 1 := by
  have hp : p.Prime := Fact.out
  let _ : CharP 𝓀[L] p := TauCeti.charP_residueField L p
  obtain ⟨n, hn_pos, hwn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨s, q, hnot_dvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' p hp.ne_one
  refine ⟨s, ?_⟩
  by_contra hne1
  set z : Lˣ := w ^ (p ^ s)
  have hz_mem : z ∈ TauCeti.unitFiltration L 1 := Subgroup.pow_mem _ hw1 (p ^ s)
  have hzq : z ^ q = 1 := by rwa [← pow_mul]
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun hq0 ↦ by simp [hq0] at hn_pos
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hπ0 : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hanti := zpow_antitone_of_irreducible hπ
  set y : L := (z : L) - 1
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr fun h ↦ hne1 (Units.ext (h.trans Units.val_one.symm))
  have hy_le : valuation L y ≤ valuation L (π : L) ^ (1 : ℕ) :=
    (TauCeti.mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero hπ).mp hz_mem
  have hϖ := TauCeti.normalizedValuation_irreducible hπ
  set t : ℤ := (TauCeti.normalizedValuation L (Units.mk0 y hy_ne)).toAdd
  have hy_val : valuation L y = valuation L (π : L) ^ t :=
    (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ t _).mp rfl
  have ht_pos : 1 ≤ t := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ 1
    (Units.mk0 y hy_ne)).mpr (by simpa using hy_le)
  have hq_res_ne : (q : 𝓀[L]) ≠ 0 := fun hq0 ↦ hnot_dvd ((CharP.cast_eq_zero_iff 𝓀[L] p q).mp hq0)
  have hq_val : valuation L (q : L) = 1 := by
    let _ : Algebra L L := Algebra.id L
    have _ : ValuativeExtension L L := inferInstance
    exact TauCeti.valuation_natCast_eq_one_of_residueField_natCast_ne_zero (K := L) (L := L)
      hq_res_ne
  have hzy : (z : L) = 1 + y := by ring
  have hpow0 : (1 + y) ^ q - 1 = 0 := by
    rw [← hzy, ← Units.val_pow_eq_pow_val, hzq, Units.val_one, sub_self]
  rw [one_add_pow_sub_one_decomp_ge_one hq_pos y] at hpow0
  have hfirst : valuation L ((q : L) * y) = valuation L (π : L) ^ t := by
    rw [map_mul, hq_val, one_mul, hy_val]
  have hrest : valuation L (∑ j ∈ Finset.Ico 2 (q + 1), (q.choose j : L) * y ^ j) ≤
      valuation L (π : L) ^ (2 * t) := by
    refine valuation_sum_le_of_forall _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hnat_le : valuation L ((q.choose j : ℕ) : L) ≤ 1 := natCast_mem 𝒪[L] (q.choose j)
    have hyj : valuation L (y ^ j) ≤ valuation L (π : L) ^ (2 * t) := by
      rw [map_pow, hy_val, ← zpow_natCast, ← zpow_mul]
      have hj2 : (2 : ℤ) ≤ (j : ℤ) := by omega
      exact hanti.antitone (by nlinarith)
    calc valuation L ((q.choose j : L) * y ^ j)
        = valuation L ((q.choose j : ℕ) : L) * valuation L (y ^ j) := map_mul _ _ _
      _ ≤ 1 * valuation L (π : L) ^ (2 * t) := mul_le_mul' hnat_le hyj
      _ = valuation L (π : L) ^ (2 * t) := one_mul _
  have hlt : valuation L (∑ j ∈ Finset.Ico 2 (q + 1), (q.choose j : L) * y ^ j) <
      valuation L ((q : L) * y) :=
    hfirst ▸ hrest.trans_lt (hanti (by omega))
  have hval_sum := Valuation.map_add_eq_of_lt_left (valuation L) hlt
  rw [hpow0, map_zero, hfirst] at hval_sum
  exact zpow_ne_zero t ((valuation L).ne_zero_iff.mpr hπ0) hval_sum.symm

/-- Multiplicative Teichmüller decomposition in a nonarchimedean local field `L`: every valuation
zero unit `u ∈ Lˣ` factors into the Teichmüller lift `ω(u)` of its residue class and a principal
unit `⟨u⟩ ∈ 1 + 𝓂[L]`. -/
theorem exists_teichmuller_mul_principal_unit
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {u : Lˣ} (hv : (TauCeti.normalizedValuation L u).toAdd = 0) :
    ∃ (hu_int : (u : L) ∈ 𝒪[L]) (c : Lˣ),
      c ∈ TauCeti.unitFiltration L 1 ∧
        (u : L) = (TauCeti.teichmullerLift L (residue 𝒪[L] ⟨(u : L), hu_int⟩) : L) * (c : L) := by
  have hu_int : (u : L) ∈ 𝒪[L] :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr (le_of_eq hv.symm)
  have hval1 : valuation L (u : L) = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff u).mp (Multiplicative.toAdd.injective hv)
  have hu0 : u ∈ TauCeti.unitFiltration L 0 := (TauCeti.mem_unitFiltration_zero u).mpr hval1
  let u_O : 𝒪[L]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨u, hu0⟩
  have hu_O_val : ((u_O : 𝒪[L]) : L) = (u : L) :=
    TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨u, hu0⟩
  have hu_O_eq : (u_O : 𝒪[L]) = ⟨(u : L), hu_int⟩ := Subtype.ext hu_O_val
  let a_res : 𝓀[L]ˣ := Units.map (residue 𝒪[L] : 𝒪[L] →* 𝓀[L]) u_O
  let ω_O : 𝒪[L]ˣ := TauCeti.teichmuller 𝒪[L] a_res
  have hω_O_eq : (ω_O : 𝒪[L]) = TauCeti.teichmullerLift L (a_res : 𝓀[L]) :=
    TauCeti.coe_teichmuller_apply (K := L) a_res
  have ha_res_val : (a_res : 𝓀[L]) = residue 𝒪[L] ⟨(u : L), hu_int⟩ := by
    change residue 𝒪[L] (u_O : 𝒪[L]) = residue 𝒪[L] ⟨(u : L), hu_int⟩
    rw [hu_O_eq]
  have hω_coe : ((ω_O : 𝒪[L]) : L) =
      (TauCeti.teichmullerLift L (residue 𝒪[L] ⟨(u : L), hu_int⟩) : L) := by
    rw [hω_O_eq, ha_res_val]
  let c_O : 𝒪[L]ˣ := ω_O⁻¹ * u_O
  let c : Lˣ := Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) c_O
  have hc1 : c ∈ TauCeti.unitFiltration L 1 := by
    rw [TauCeti.mem_unitFiltration_one_iff_residue_eq_one]
    have hres_ω : residue 𝒪[L] (ω_O : 𝒪[L]) = residue 𝒪[L] (u_O : 𝒪[L]) := by
      rw [hω_O_eq, TauCeti.residue_teichmullerLift]
      rfl
    have hinv : residue 𝒪[L] ((ω_O⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) * residue 𝒪[L] (ω_O : 𝒪[L]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [Units.val_mul, map_mul, ← hres_ω, hinv]
  refine ⟨hu_int, c, hc1, ?_⟩
  have hc_unit : ω_O * c_O = u_O := mul_inv_cancel_left ω_O u_O
  have hmul : (u_O : 𝒪[L]) = (ω_O : 𝒪[L]) * (c_O : 𝒪[L]) := by
    rw [← hc_unit, Units.val_mul]
  have hmulL : ((u_O : 𝒪[L]) : L) = ((ω_O : 𝒪[L]) : L) * ((c_O : 𝒪[L]) : L) := by
    exact_mod_cast hmul
  exact hu_O_val.symm.trans (hmulL.trans (congr_arg₂ (· * ·) hω_coe rfl))

/-- Local-field Teichmüller limit at residue degree `1`: in any finite extension `L / ℚ_[p]` with
`absoluteInertiaDegree L = 1`, if `u ∈ Lˣ` has `v(u) = 0`, then `u^{p^{k m}} → ω(u)` as `k → ∞`
for every fixed `m ≥ 1`. -/
theorem tendsto_pow_prime_pow_mul_teichmullerLift_local
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p]
    (hf : TauCeti.absoluteInertiaDegree L = 1) {u : Lˣ}
    (hv : (TauCeti.normalizedValuation L u).toAdd = 0) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ ((u ^ (p ^ (k * m)) : Lˣ) : L)) atTop
      (𝓝 (TauCeti.teichmullerLift L (residue 𝒪[L]
        ⟨(u : L), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
          (le_of_eq hv.symm)⟩) : L)) := by
  let _ : CharP 𝓀[L] p := TauCeti.charP_residueField L p
  obtain ⟨hu_int, c, hc1, hdecomp⟩ := exists_teichmuller_mul_principal_unit hv
  set ω : 𝒪[L] := TauCeti.teichmullerLift L (residue 𝒪[L] ⟨(u : L), hu_int⟩)
  have hcard : Nat.card 𝓀[L] = p := by
    rw [TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree L, hf, pow_one,
      ← TauCeti.eq_residueChar_of_charP_residueField L p]
  have hω_p : ω ^ p = ω :=
    hcard ▸ TauCeti.teichmullerLift_pow_natCard L (residue 𝒪[L] ⟨(u : L), hu_int⟩)
  have hω_pow : ∀ n : ℕ, (ω : L) ^ (p ^ n) = (ω : L) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih]; exact_mod_cast hω_p
  have hpow_eq : ∀ k : ℕ, ((u ^ (p ^ (k * m)) : Lˣ) : L) =
      (ω : L) * ((c ^ (p ^ (k * m)) : Lˣ) : L) := fun k ↦ by
    rw [Units.val_pow_eq_pow_val, hdecomp, mul_pow, hω_pow (k * m), Units.val_pow_eq_pow_val]
  have hc_tend : Tendsto (fun k : ℕ ↦ ((c ^ (p ^ (k * m)) : Lˣ) : L)) atTop (𝓝 (1 : L)) := by
    by_cases hfin : IsOfFinOrder c
    · obtain ⟨s, hs⟩ := unit_principal_part_prime_pow_order (p := p) hc1 hfin
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop s] with k hk
      obtain ⟨d₀, hd₀⟩ := pow_dvd_pow p (le_trans hk (Nat.le_mul_of_pos_right k hm))
      rw [hd₀, pow_mul, hs, one_pow, Units.val_one]
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
      have hϖ := TauCeti.normalizedValuation_irreducible hπ
      have hle := (TauCeti.mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero hπ).mp hc1
      have hv_pos : 0 < (TauCeti.normalizedValuation L
          (Units.mk0 ((c : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hfin))).toAdd := by
        have h1 := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ 1
          (Units.mk0 ((c : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hfin))).mpr
          (by simpa using hle)
        omega
      have hkm : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hm) tendsto_id
      exact (tendsto_pow_prime_pow_one_of_not_isOfFinOrder (p := p) hfin hv_pos).comp hkm
  have hmul_tend := hc_tend.const_mul (ω : L)
  rw [mul_one] at hmul_tend
  exact hmul_tend.congr fun k ↦ (hpow_eq k).symm

/-- Number-field Teichmüller convergence at residue-degree-one primes: for a prime `𝔭` of `𝓞 K`
above `p` with `𝔭.asIdeal.inertiaDeg ℤ = 1` and `x ∈ Kˣ` of `𝔭`-adic valuation `0`, the sequence
`x^{p^{k m}}` converges in `𝔭.adicCompletion K` to the Teichmüller lift `ω(x)` for every `m ≥ 1`.
-/
theorem tendsto_pow_prime_pow_mul_teichmullerLift {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime] (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (hf : 𝔭.asIdeal.inertiaDeg ℤ = 1) {x : K} (hx0 : x ≠ 0)
    (hv : (TauCeti.normalizedValuation (𝔭.adicCompletion K)
      (Units.mk0 (algebraMap K (𝔭.adicCompletion K) x)
        ((map_ne_zero (algebraMap K (𝔭.adicCompletion K))).mpr hx0))).toAdd = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ (algebraMap K (𝔭.adicCompletion K) x) ^ (p ^ (k * m))) atTop
      (𝓝 (TauCeti.teichmullerLift (𝔭.adicCompletion K)
        (residue 𝒪[𝔭.adicCompletion K]
          ⟨algebraMap K (𝔭.adicCompletion K) x,
            (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
              (Units.mk0 (algebraMap K (𝔭.adicCompletion K) x)
                ((map_ne_zero (algebraMap K (𝔭.adicCompletion K))).mpr hx0))).mpr
              (le_of_eq hv.symm)⟩) : 𝔭.adicCompletion K)) := by
  let _ : CharP 𝓀[𝔭.adicCompletion K] p := charP_residueField_adicCompletion h𝔭
  let _ : TauCeti.FinitePadicExtension (𝔭.adicCompletion K) p :=
    TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
  have hf_loc : TauCeti.absoluteInertiaDegree (𝔭.adicCompletion K) = 1 :=
    (absoluteInertiaDegree_adicCompletion_eq_inertiaDeg h𝔭).trans hf
  simpa using tendsto_pow_prime_pow_mul_teichmullerLift_local (p := p) hf_loc hv hm

/-- If `1 ≤ d`, the canonical generator of `ℚ⟮hardCoreConst d⟯` is nonzero. -/
theorem adjoinGen_hardCoreConst_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d) : ℚ⟮hardCoreConst d⟯) ≠ 0 := by
  intro h0
  have hcast := congr_arg (algebraMap ℚ⟮hardCoreConst d⟯ ℝ) h0
  simp only [IntermediateField.AdjoinSimple.algebraMap_gen, map_zero] at hcast
  exact (hardCoreConst_pos hd).ne' hcast

/-- Teichmüller convergence of `κ_d^{p^{k m}}` in `𝔭.adicCompletion ℚ⟮hardCoreConst d⟯` when
`v_𝔭(κ_d) = 0` and `𝔭` has residue degree `1`, for every fixed `m ≥ 1`. -/
theorem tendsto_hardCoreConst_pow_prime_pow_mul_teichmullerLift {d p m : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) [NumberField ℚ⟮hardCoreConst d⟯]
    {𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯)}
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) (hf : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hv : (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)))
        ((map_ne_zero (algebraMap ℚ⟮hardCoreConst d⟯
          (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯))).mpr
          (adjoinGen_hardCoreConst_ne_zero hd)))).toAdd = 0)
    (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * m))) atTop
      (𝓝 (TauCeti.teichmullerLift (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
          ⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
            (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)),
            (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
              (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
                (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)))
                ((map_ne_zero (algebraMap ℚ⟮hardCoreConst d⟯
                  (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯))).mpr
                  (adjoinGen_hardCoreConst_ne_zero hd)))).mpr
              (le_of_eq hv.symm)⟩) : 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)) :=
  tendsto_pow_prime_pow_mul_teichmullerLift h𝔭 hf (adjoinGen_hardCoreConst_ne_zero hd) hv hm

/-- Dimension-specialized Teichmüller convergence (`m = d`): if `v_𝔭(κ_d) = 0` and `𝔭` has residue
degree `1`, then `κ_d^{p^{k d}} → ω(κ_d)` in `𝔭.adicCompletion ℚ⟮hardCoreConst d⟯` as `k → ∞`. -/
theorem tendsto_hardCoreConst_pow_prime_pow_dim_teichmullerLift {d p : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) [NumberField ℚ⟮hardCoreConst d⟯]
    {𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯)}
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) (hf : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hv : (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)))
        ((map_ne_zero (algebraMap ℚ⟮hardCoreConst d⟯
          (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯))).mpr
          (adjoinGen_hardCoreConst_ne_zero hd)))).toAdd = 0) :
    Tendsto (fun k : ℕ ↦
      (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * d))) atTop
      (𝓝 (TauCeti.teichmullerLift (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (residue 𝒪[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯]
          ⟨algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
            (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)),
            (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
              (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
                (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)))
                ((map_ne_zero (algebraMap ℚ⟮hardCoreConst d⟯
                  (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯))).mpr
                  (adjoinGen_hardCoreConst_ne_zero hd)))).mpr
              (le_of_eq hv.symm)⟩) : 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)) :=
  tendsto_hardCoreConst_pow_prime_pow_mul_teichmullerLift hd h𝔭 hf hv hd

/-! ### 4. Three-Way Local Valuation Trichotomy for $\kappa_d$ -/

/-- Any element `κ` of a field `K` with `1 < ι κ` under `ι : K →+* ℝ` has nonzero image under
every field embedding `φ : K →+* L`. -/
theorem map_ne_zero_of_one_lt {K L : Type*} [Field K] [Field L] (ι : K →+* ℝ) (φ : K →+* L)
    {κ : K} (hκ1 : 1 < ι κ) : φ κ ≠ 0 :=
  (map_ne_zero φ).mpr fun h0 ↦ by rw [h0, map_zero] at hκ1; linarith

private theorem not_isOfFinOrder_mk0_of_one_lt {K L : Type*} [Field K] [Field L] (ι : K →+* ℝ)
    (φ : K →+* L) {κ : K} (hκ1 : 1 < ι κ) :
    ¬ IsOfFinOrder (Units.mk0 (φ κ) (map_ne_zero_of_one_lt ι φ hκ1)) := by
  intro hfin
  obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpow_val : (φ κ) ^ n = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hpow
  have hpowK : κ ^ n = 1 := φ.injective (by rw [map_pow, map_one, hpow_val])
  have hpowR : (ι κ) ^ n = 1 := by rw [← map_pow, hpowK, map_one]
  linarith [one_lt_pow₀ hκ1 hn_pos.ne']

/-- For any element `κ` of a field `K` satisfying `1 < ι κ` under `ι : K →+* ℝ`, every image `φ κ`
under `φ : K →+* L` satisfies `(φ κ)^n - 1 ≠ 0` for all `n ≥ 1`. -/
theorem map_pow_sub_one_ne_zero_of_one_lt {K L : Type*} [Field K] [Field L] (ι : K →+* ℝ)
    (φ : K →+* L) {κ : K} (hκ1 : 1 < ι κ) {n : ℕ} (hn : 1 ≤ n) :
    (φ κ) ^ n - 1 ≠ 0 := by
  simpa [Units.val_pow_eq_pow_val] using
    pow_sub_one_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_mk0_of_one_lt ι φ hκ1)
      (by omega : n ≠ 0)

/-- Special case `n = 1` of `map_pow_sub_one_ne_zero_of_one_lt`: `φ κ - 1 ≠ 0`. -/
theorem map_sub_one_ne_zero_of_one_lt {K L : Type*} [Field K] [Field L] (ι : K →+* ℝ)
    (φ : K →+* L) {κ : K} (hκ1 : 1 < ι κ) :
    φ κ - 1 ≠ 0 := by
  simpa using map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1 (le_refl 1)

private theorem toAdd_normalizedValuation_pow_sub_one_of_neg
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {u : Lˣ} (hv : (TauCeti.normalizedValuation L u).toAdd < 0) {n : ℕ} (hn : 1 ≤ n)
    (hne : ((u ^ n : Lˣ) : L) - 1 ≠ 0) :
    (TauCeti.normalizedValuation L (Units.mk0 (((u ^ n : Lˣ) : L) - 1) hne)).toAdd =
      (n : ℤ) * (TauCeti.normalizedValuation L u).toAdd := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hϖ := TauCeti.normalizedValuation_irreducible hπ
  have hanti := zpow_antitone_of_irreducible hπ
  have hval_pow : (TauCeti.normalizedValuation L (u ^ n)).toAdd =
      (n : ℤ) * (TauCeti.normalizedValuation L u).toAdd := by
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
  have hv_pow_eq : valuation L ((u ^ n : Lˣ) : L) =
      valuation L (π : L) ^ ((n : ℤ) * (TauCeti.normalizedValuation L u).toAdd) :=
    (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ _ (u ^ n)).mp hval_pow
  have hneg : (n : ℤ) * (TauCeti.normalizedValuation L u).toAdd < 0 := by
    have : (1 : ℤ) ≤ (n : ℤ) := by omega
    nlinarith
  have hgt1 : valuation L (-1 : L) < valuation L ((u ^ n : Lˣ) : L) := by
    rw [(valuation L).map_neg, map_one, hv_pow_eq, ← zpow_zero (valuation L (π : L))]
    exact hanti hneg
  have hval_sub : valuation L (((u ^ n : Lˣ) : L) - 1) =
      valuation L (π : L) ^ ((n : ℤ) * (TauCeti.normalizedValuation L u).toAdd) := by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hgt1, hv_pow_eq]
  exact (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ _ _).mpr hval_sub

private theorem toAdd_normalizedValuation_pow_prime_pow_sub_one_eq_zero_of_nonneg_of_nonpos
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[L] p] {u : Lˣ}
    (hv0 : 0 ≤ (TauCeti.normalizedValuation L u).toAdd) {hne1 : (u : L) - 1 ≠ 0}
    (hv1 : (TauCeti.normalizedValuation L (Units.mk0 ((u : L) - 1) hne1)).toAdd ≤ 0)
    (m : ℕ) (hpm : ((u ^ (p ^ m) : Lˣ) : L) - 1 ≠ 0) :
    (TauCeti.normalizedValuation L (Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1) hpm)).toAdd = 0 := by
  have hu_int : (u : L) ∈ 𝒪[L] :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr hv0
  set x : 𝒪[L] := ⟨(u : L), hu_int⟩
  have hx_sub_int : (u : L) - 1 ∈ 𝒪[L] := Subring.sub_mem 𝒪[L] hu_int (Subring.one_mem 𝒪[L])
  have hv1_nonneg : 0 ≤ (TauCeti.normalizedValuation L (Units.mk0 ((u : L) - 1) hne1)).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hx_sub_int
  have hv1_zero : (TauCeti.normalizedValuation L (Units.mk0 ((u : L) - 1) hne1)).toAdd = 0 := by
    omega
  have hx_sub_unit : IsUnit (x - 1) := by
    rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
    have hcoe : ((x - 1 : 𝒪[L]) : L) = ((Units.mk0 ((u : L) - 1) hne1 : Lˣ) : L) := rfl
    rw [hcoe, TauCeti.normalizedValuationWithZero_coe, Multiplicative.toAdd.injective hv1_zero]
    rfl
  have hres_ne : residue 𝒪[L] x - 1 ≠ 0 := by
    rw [← map_one (residue 𝒪[L]), ← map_sub]
    exact (residue_ne_zero_iff_isUnit (x - 1)).mpr hx_sub_unit
  have hres_pow_ne : residue 𝒪[L] (x ^ (p ^ m) - 1) ≠ 0 := by
    rw [map_sub, map_pow, map_one, ← one_pow (p ^ m), ← sub_pow_char_pow]
    exact pow_ne_zero (p ^ m) hres_ne
  have hpow_unit : IsUnit (x ^ (p ^ m) - 1) := (residue_ne_zero_iff_isUnit _).mp hres_pow_ne
  have hnorm1 : TauCeti.normalizedValuationWithZero L (((x ^ (p ^ m) - 1 : 𝒪[L]) : L)) = 1 :=
    TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp hpow_unit
  have hcoe_pm : ((x ^ (p ^ m) - 1 : 𝒪[L]) : L) =
      ((Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1) hpm : Lˣ) : L) := by
    simp [x, Units.val_pow_eq_pow_val]
  rw [hcoe_pm, TauCeti.normalizedValuationWithZero_coe] at hnorm1
  exact congr_arg Multiplicative.toAdd (WithZero.coe_injective hnorm1)

/-- Three-way local valuation trichotomy for any number-field element `κ ∈ K` mapped to
`hardCoreConst d` (`d ≥ 1`) under `ι : K →+* ℝ`, at any prime `𝔭` of `𝓞 K` above `p`:
exactly one of (1) `v_𝔭(κ - 1) > 0` (with linear valuation growth `C + m e_𝔭` and divergence to
`+∞`), (2) `v_𝔭(κ) < 0` (with `v_𝔭(κ^{p^{k d}} - 1) = p^{k d} v_𝔭(κ) → -∞`), or
(3) `v_𝔭(κ) ≥ 0` and `κ ≢ 1 (mod 𝔭)` (with `v_𝔭(κ^{p^{k d}} - 1) = 0` for all `k ≥ 0`) holds. -/
theorem local_valuation_trichotomy_of_ringHom {K : Type*} [Field K] [NumberField K]
    {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) (ι : K →+* ℝ) {κ : K} (hκ : ι κ = hardCoreConst d) :
    let L := 𝔭.adicCompletion K
    let φ := algebraMap K L
    let hκ1 : 1 < ι κ := hκ.symm ▸ one_lt_hardCoreConst hd
    let u : Lˣ := Units.mk0 (φ κ) (map_ne_zero_of_one_lt ι φ hκ1)
    let vSub (m : ℕ) : ℤ :=
      (TauCeti.normalizedValuation L (Units.mk0 ((φ κ) ^ (p ^ m) - 1)
        (map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1
          (Nat.one_le_pow m p (Fact.out : p.Prime).pos)))).toAdd
    let P₁ : Prop :=
      0 < vSub 0 ∧
        (∃ (C : ℤ) (m₀ : ℕ), ∀ m : ℕ, m₀ ≤ m →
          vSub m = C + (m : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ)) ∧
        Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atTop
    let P₂ : Prop :=
      (TauCeti.normalizedValuation L u).toAdd < 0 ∧
        (∀ k : ℕ, vSub (k * d) = (p ^ (k * d) : ℤ) * (TauCeti.normalizedValuation L u).toAdd) ∧
        Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atBot
    let P₃ : Prop :=
      (∃ hu_int : (u : L) ∈ 𝒪[L], residue 𝒪[L] ⟨(u : L), hu_int⟩ ≠ 1) ∧
        ∀ k : ℕ, vSub (k * d) = 0
    (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃) := by
  dsimp only
  let _ : CharP 𝓀[𝔭.adicCompletion K] p := charP_residueField_adicCompletion h𝔭
  let _ : TauCeti.FinitePadicExtension (𝔭.adicCompletion K) p :=
    TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
  have hp : p.Prime := Fact.out
  set L := 𝔭.adicCompletion K
  set φ := algebraMap K L
  set hκ1 : 1 < ι κ := hκ.symm ▸ one_lt_hardCoreConst hd
  set u : Lˣ := Units.mk0 (φ κ) (map_ne_zero_of_one_lt ι φ hκ1)
  have hu_not_fin : ¬ IsOfFinOrder u := not_isOfFinOrder_mk0_of_one_lt ι φ hκ1
  set vSub : ℕ → ℤ := fun m ↦
    (TauCeti.normalizedValuation L (Units.mk0 ((φ κ) ^ (p ^ m) - 1)
      (map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1 (Nat.one_le_pow m p hp.pos)))).toAdd
  have hvSub_unit (m : ℕ) : vSub m =
      (TauCeti.normalizedValuation L (Units.mk0 (((u ^ (p ^ m) : Lˣ) : L) - 1)
        (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin
          (pow_ne_zero m hp.ne_zero)))).toAdd := by
    dsimp only [vSub]
    exact congr_arg Multiplicative.toAdd (congr_arg (TauCeti.normalizedValuation L)
      (Units.ext (by simp [u, Units.val_pow_eq_pow_val])))
  have hvSub0 : vSub 0 = (TauCeti.normalizedValuation L
      (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin))).toAdd := by
    rw [hvSub_unit 0]
    exact congr_arg Multiplicative.toAdd (congr_arg (TauCeti.normalizedValuation L)
      (Units.ext (by simp)))
  have hram := absoluteRamificationIndex_adicCompletion_eq_ramificationIdx h𝔭
  have hkd_tend : Tendsto (fun k : ℕ ↦ k * d) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hd) tendsto_id
  rcases lt_or_ge (TauCeti.normalizedValuation L u).toAdd 0 with hv_neg | hv_nonneg
  · have hpow_formula : ∀ k : ℕ,
        vSub (k * d) = (p ^ (k * d) : ℤ) * (TauCeti.normalizedValuation L u).toAdd := fun k ↦ by
      rw [hvSub_unit]
      simpa [Nat.cast_pow] using toAdd_normalizedValuation_pow_sub_one_of_neg hv_neg
        (Nat.one_le_pow (k * d) p hp.pos)
        (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin (pow_ne_zero (k * d) hp.ne_zero))
    have hv0_neg : vSub 0 < 0 := by
      have h0 := hpow_formula 0; simp only [zero_mul, pow_zero, one_mul] at h0; omega
    have htend_bot : Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atBot := by
      refine tendsto_atTop_atBot.mpr fun B ↦ ⟨(-B).toNat + 1, fun k hk ↦ ?_⟩
      rw [hpow_formula k]
      have hp_pow : (k : ℤ) < (p : ℤ) ^ (k * d) := by
        have h1 : k < 2 ^ k := k.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ p ^ (k * d) :=
          Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_right k hd)
        exact_mod_cast h1.trans_le (h2.trans h3)
      have hv_le : (TauCeti.normalizedValuation L u).toAdd ≤ -1 := by omega
      have hkB : -B < (k : ℤ) := by omega
      have hmul : (p ^ (k * d) : ℤ) * (TauCeti.normalizedValuation L u).toAdd ≤
          (p ^ (k * d) : ℤ) * (-1) := mul_le_mul_of_nonneg_left hv_le (by positivity)
      linarith
    have hnot_int : (u : L) ∉ 𝒪[L] := fun hint ↦ by
      have := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp hint; omega
    exact Or.inr (Or.inl ⟨fun h1 ↦ by linarith [h1.1], ⟨hv_neg, hpow_formula, htend_bot⟩,
      fun h3 ↦ hnot_int h3.1.choose⟩)
  · have hu_int : (u : L) ∈ 𝒪[L] :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr hv_nonneg
    rcases lt_or_ge 0 (vSub 0) with hv0_pos | hv0_nonpos
    · have hv_pos' : 0 < (TauCeti.normalizedValuation L
          (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin))).toAdd :=
        hvSub0 ▸ hv0_pos
      obtain ⟨C, m₀, hC⟩ :=
        exists_toAdd_normalizedValuation_pow_prime_pow_sub_one (p := p) hu_not_fin hv_pos'
      have hC' : ∀ m : ℕ, m₀ ≤ m →
          vSub m = C + (m : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := fun m hm ↦ by
        rw [hvSub_unit, ← hram]; exact hC m hm
      have htend_top : Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atTop := by
        have ht := (tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one (p := p)
          hu_not_fin hv_pos').comp hkd_tend
        exact ht.congr fun k ↦ (hvSub_unit (k * d)).symm
      have hres_eq1 : residue 𝒪[L] ⟨(u : L), hu_int⟩ = 1 := by
        have hnot_unit : ¬ IsUnit (⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) := fun hunit ↦ by
          rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one] at hunit
          have hcoe : ((⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) : L) =
              ((Units.mk0 ((u : L) - 1)
                (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin) : Lˣ) : L) := rfl
          rw [hcoe, TauCeti.normalizedValuationWithZero_coe] at hunit
          have ht0 := congr_arg Multiplicative.toAdd (WithZero.coe_injective hunit)
          change _ = 0 at ht0; omega
        have hres0 : residue 𝒪[L] (⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) = 0 := by
          by_contra hne0
          exact hnot_unit ((residue_ne_zero_iff_isUnit _).mp hne0)
        rwa [map_sub, map_one, sub_eq_zero] at hres0
      exact Or.inl ⟨⟨hv0_pos, ⟨C, m₀, hC'⟩, htend_top⟩,
        fun h2 ↦ not_lt_of_ge hv_nonneg h2.1,
        fun h3 ↦ h3.1.choose_spec hres_eq1⟩
    · have hv0_nonpos' : (TauCeti.normalizedValuation L
          (Units.mk0 ((u : L) - 1)
            (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin))).toAdd ≤ 0 := hvSub0 ▸ hv0_nonpos
      have hzero_all : ∀ k : ℕ, vSub (k * d) = 0 := fun k ↦ by
        rw [hvSub_unit]
        exact toAdd_normalizedValuation_pow_prime_pow_sub_one_eq_zero_of_nonneg_of_nonpos (p := p)
          hv_nonneg hv0_nonpos' (k * d) _
      have hres_ne1 : residue 𝒪[L] ⟨(u : L), hu_int⟩ ≠ 1 := fun hres1 ↦ by
        have hres0 : residue 𝒪[L] (⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) = 0 := by
          rw [map_sub, map_one, hres1, sub_self]
        have hnot_u : ¬ IsUnit (⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) := fun hu1 ↦
          ((residue_ne_zero_iff_isUnit _).mpr hu1) hres0
        have hv0_zero : vSub 0 = 0 := by simpa using hzero_all 0
        have hm1 : TauCeti.normalizedValuation L
            (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin)) = 1 :=
          Multiplicative.toAdd.injective (hvSub0.symm.trans hv0_zero)
        have his_u : IsUnit (⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) := by
          rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
          have hcoe : ((⟨(u : L), hu_int⟩ - 1 : 𝒪[L]) : L) =
              ((Units.mk0 ((u : L) - 1)
                (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin) : Lˣ) : L) := rfl
          rw [hcoe, TauCeti.normalizedValuationWithZero_coe, hm1]; rfl
        exact hnot_u his_u
      exact Or.inr (Or.inr ⟨fun h1 ↦ not_lt_of_ge hv0_nonpos h1.1,
        fun h2 ↦ not_lt_of_ge hv_nonneg h2.1,
        ⟨⟨hu_int, hres_ne1⟩, hzero_all⟩⟩)

/-- Canonical `ℚ⟮hardCoreConst d⟯` specialization of the three-way `𝔭`-adic valuation trichotomy
for `κ_d` (`d ≥ 1`, `[NumberField ℚ⟮hardCoreConst d⟯]`, `𝔭 ∣ p`). -/
theorem local_valuation_trichotomy_hardCoreConst {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    [NumberField ℚ⟮hardCoreConst d⟯] {𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯)}
    (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal) :
    let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
    let φ := algebraMap ℚ⟮hardCoreConst d⟯ L
    let κ := IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)
    let hκ1 : 1 < (ℚ⟮hardCoreConst d⟯).val κ := one_lt_hardCoreConst hd
    let u : Lˣ := Units.mk0 (φ κ) (map_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val φ hκ1)
    let vSub (m : ℕ) : ℤ :=
      (TauCeti.normalizedValuation L (Units.mk0 ((φ κ) ^ (p ^ m) - 1)
        (map_pow_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val φ hκ1
          (Nat.one_le_pow m p (Fact.out : p.Prime).pos)))).toAdd
    let P₁ : Prop :=
      0 < vSub 0 ∧
        (∃ (C : ℤ) (m₀ : ℕ), ∀ m : ℕ, m₀ ≤ m →
          vSub m = C + (m : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ)) ∧
        Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atTop
    let P₂ : Prop :=
      (TauCeti.normalizedValuation L u).toAdd < 0 ∧
        (∀ k : ℕ, vSub (k * d) = (p ^ (k * d) : ℤ) * (TauCeti.normalizedValuation L u).toAdd) ∧
        Tendsto (fun k : ℕ ↦ vSub (k * d)) atTop atBot
    let P₃ : Prop :=
      (∃ hu_int : (u : L) ∈ 𝒪[L], residue 𝒪[L] ⟨(u : L), hu_int⟩ ≠ 1) ∧
        ∀ k : ℕ, vSub (k * d) = 0
    (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃) :=
  local_valuation_trichotomy_of_ringHom hd h𝔭 (ℚ⟮hardCoreConst d⟯).val
    (IntermediateField.AdjoinSimple.algebraMap_gen ℚ (hardCoreConst d))

/-! ### 5. $\mathfrak{p}$-adic Valuation Pinning of $\kappa_d^{(p)}$ at Tame Primes -/

/-- For any tame prime `p ∈ Tame_d` and any finite extension `L / ℚ_[p]`, the embedded image of
`padicHardCoreConst d p` in `L` is distinct from `1`. -/
theorem padicHardCoreConst_local_ne_one_of_isTamePrime
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {d p : ℕ} [Fact p.Prime] [CharP 𝓀[L] p] [CharZero L] (htame : IsTamePrime d p) :
    (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) ≠ 1 := by
  intro h1
  have h1_int : TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) = 1 := Subtype.ext h1
  rw [← map_one (TauCeti.padicIntToIntegerRing L p)] at h1_int
  exact padicHardCoreConst_ne_one_of_isTamePrime htame
    (TauCeti.injective_padicIntToIntegerRing L p h1_int)

/-- Local-field valuation pinning of `κ_d^{(p)} - 1`: in any finite extension `L / ℚ_[p]` with
ramification index `e = absoluteRamificationIndex L p`, if `p ∈ Tame_d`, then
`v_L(κ_d^{(p)} - 1) = e * ν_p(a_d(p) - 1)`. -/
theorem toAdd_normalizedValuation_padicHardCoreConst_sub_one_local
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {d p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension L p] (htame : IsTamePrime d p) :
    let _ : CharP 𝓀[L] p := TauCeti.charP_residueField L p
    let _ : CharZero L := TauCeti.FinitePadicExtension.charZero L p
    (TauCeti.normalizedValuation L
      (Units.mk0 ((TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) - 1)
        (sub_ne_zero.mpr (padicHardCoreConst_local_ne_one_of_isTamePrime htame)))).toAdd =
      (TauCeti.absoluteRamificationIndex L p : ℤ) *
        (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) := by
  dsimp only
  let _ : CharP 𝓀[L] p := TauCeti.charP_residueField L p
  let _ : CharZero L := TauCeti.FinitePadicExtension.charZero L p
  have hneQ : ((padicHardCoreConst d p : ℚ_[p]) - 1) ≠ 0 := by
    refine sub_ne_zero.mpr fun h1 ↦ padicHardCoreConst_ne_one_of_isTamePrime htame ?_
    rw [← PadicInt.coe_one, PadicInt.coe_inj] at h1
    exact h1
  have halg_eq : ((TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) - 1) =
      algebraMap ℚ_[p] L ((padicHardCoreConst d p : ℚ_[p]) - 1) := by
    rw [map_sub, map_one, TauCeti.algebraMap_eq_padicToLocalField L p,
      TauCeti.padicToLocalField_coe]
  have hu_eq : Units.mk0 ((TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) - 1)
        (sub_ne_zero.mpr (padicHardCoreConst_local_ne_one_of_isTamePrime htame)) =
      Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L)
        (Units.mk0 ((padicHardCoreConst d p : ℚ_[p]) - 1) hneQ) :=
    Units.ext halg_eq
  rw [hu_eq, TauCeti.toAdd_normalizedValuation_algebraMap,
    ← TauCeti.absoluteRamificationIndex_eq_ramificationIndex L p,
    Padic.toAdd_normalizedValuation_eq_valuation]
  change (TauCeti.absoluteRamificationIndex L p : ℤ) *
      ((padicHardCoreConst d p : ℚ_[p]) - 1).valuation = _
  rw [padic_valuation_padicHardCoreConst_sub_one_of_isTamePrime htame]

/-- For every prime `𝔭 ∣ p` of a number field `K` and every tame prime `p ∈ Tame_d`, the
`𝔭`-adic valuation of `κ_d^{(p)} - 1` in `𝔭.adicCompletion K` equals `e_𝔭 * ν_p(a_d(p) - 1)`. -/
theorem toAdd_normalizedValuation_padicHardCoreConst_sub_one {K : Type*} [Field K] [NumberField K]
    {d p : ℕ} [Fact p.Prime] {𝔭 : HeightOneSpectrum (𝓞 K)}
    [CharP 𝓀[𝔭.adicCompletion K] p] (htame : IsTamePrime d p) :
    (TauCeti.normalizedValuation (𝔭.adicCompletion K)
      (Units.mk0 ((TauCeti.padicIntToIntegerRing (𝔭.adicCompletion K) p
        (padicHardCoreConst d p) : 𝔭.adicCompletion K) - 1)
        (sub_ne_zero.mpr (padicHardCoreConst_local_ne_one_of_isTamePrime htame)))).toAdd =
      (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
        (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) := by
  have h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal := (charP_residueField_adicCompletion_iff 𝔭 p).mp inferInstance
  let _ := TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
  rw [← absoluteRamificationIndex_adicCompletion_eq_ramificationIdx h𝔭]
  exact toAdd_normalizedValuation_padicHardCoreConst_sub_one_local htame

/-- Specialization of `toAdd_normalizedValuation_padicHardCoreConst_sub_one` to
`K = ℚ⟮hardCoreConst d⟯`: for `p ∈ Tame_d` and `𝔭 ∣ p`, `v_𝔭(κ_d^{(p)} - 1) = e_𝔭 * r_p`. -/
theorem toAdd_normalizedValuation_padicHardCoreConst_sub_one_adjoin {d p : ℕ} [Fact p.Prime]
    (htame : IsTamePrime d p) [NumberField ℚ⟮hardCoreConst d⟯]
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (Units.mk0 ((TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
        (padicHardCoreConst d p) : 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) - 1)
        (sub_ne_zero.mpr (padicHardCoreConst_local_ne_one_of_isTamePrime htame)))).toAdd =
      (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
        (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) :=
  toAdd_normalizedValuation_padicHardCoreConst_sub_one htame

/-! ### 6. Local Comparison Theorem and Non-Accumulation of $\kappa_d^{p^{k d}}$ -/

private theorem one_le_padicValInt_indepCountTorus_sub_one {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    1 ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1) := by
  have hp : p.Prime := Fact.out
  rw [padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos]
  have h2 : 2 ≤ indepCountTorus d p := two_le_indepCountTorus hp.pos
  have hdvd_int : (p : ℤ) ∣ ((indepCountTorus d p : ℤ) - 1) :=
    (indepCountTorus_prime_intCast_modEq_one hd hp).symm.dvd
  have hdvd_nat : p ∣ (indepCountTorus d p - 1) := by
    have hcast : ((indepCountTorus d p : ℤ) - 1) = ((indepCountTorus d p - 1 : ℕ) : ℤ) := by omega
    rw [hcast] at hdvd_int
    exact_mod_cast hdvd_int
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega), pow_one]
  exact hdvd_nat

private theorem sub_ne_and_toAdd_normalizedValuation_sub_of_lt
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (TauCeti.normalizedValuation L (Units.mk0 x hx)).toAdd <
      (TauCeti.normalizedValuation L (Units.mk0 y hy)).toAdd) :
    ∃ hne : x - y ≠ 0,
      (TauCeti.normalizedValuation L (Units.mk0 (x - y) hne)).toAdd =
        (TauCeti.normalizedValuation L (Units.mk0 x hx)).toAdd := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hπ0 : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hϖ := TauCeti.normalizedValuation_irreducible hπ
  have hanti := zpow_antitone_of_irreducible hπ
  set vx := (TauCeti.normalizedValuation L (Units.mk0 x hx)).toAdd
  set vy := (TauCeti.normalizedValuation L (Units.mk0 y hy)).toAdd
  have hvx : valuation L x = valuation L (π : L) ^ vx :=
    (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ vx _).mp rfl
  have hvy : valuation L y = valuation L (π : L) ^ vy :=
    (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ vy _).mp rfl
  have hv_lt : valuation L (-y) < valuation L x := by
    rw [(valuation L).map_neg, hvy, hvx]
    exact hanti hlt
  have hval_diff : valuation L (x - y) = valuation L (π : L) ^ vx := by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hv_lt, hvx]
  have hne : x - y ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hval_diff
    exact zpow_ne_zero vx ((valuation L).ne_zero_iff.mpr hπ0) hval_diff.symm
  exact ⟨hne, (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq_zpow hϖ vx _).mpr hval_diff⟩

/-- Number-field local comparison theorem for any `κ ∈ K` mapped to `hardCoreConst d` (`d ≥ 1`)
under `ι : K →+* ℝ`, at any tame prime `p ∈ Tame_d` and `𝔭 ∣ p`. -/
theorem local_comparison_of_ringHom {K : Type*} [Field K] [NumberField K] {d p : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (htame : IsTamePrime d p) {𝔭 : HeightOneSpectrum (𝓞 K)}
    [CharP 𝓀[𝔭.adicCompletion K] p] (ι : K →+* ℝ) {κ : K} (hκ : ι κ = hardCoreConst d) :
    let L := 𝔭.adicCompletion K
    let φ := algebraMap K L
    let hκ1 : 1 < ι κ := hκ.symm ▸ one_lt_hardCoreConst hd
    let κ_p := (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L)
    let hne0 : φ κ - 1 ≠ 0 := map_sub_one_ne_zero_of_one_lt ι φ hκ1
    ((0 < (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd →
        ∀ᶠ k in atTop, ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
          (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
            (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
              (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ)) ∧
      ((TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd ≤ 0 →
        ∀ k : ℕ,
          let hy_ne : (φ κ) ^ (p ^ (k * d)) - 1 ≠ 0 :=
            map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1
              (Nat.one_le_pow (k * d) p (Fact.out : p.Prime).pos)
          ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
            (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
              (TauCeti.normalizedValuation L (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ∧
            (TauCeti.normalizedValuation L
              (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ≤ 0) ∧
      (∀ᶠ k in atTop, κ_p ≠ (φ κ) ^ (p ^ (k * d))) ∧
      ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ (k * d))) ∧
      ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ ((k + 1) * d)))) := by
  dsimp only
  have h𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal := (charP_residueField_adicCompletion_iff 𝔭 p).mp inferInstance
  let _ : TauCeti.FinitePadicExtension (𝔭.adicCompletion K) p :=
    TauCeti.finitePadicExtensionOfCharZero (𝔭.adicCompletion K) p
  have hp : p.Prime := Fact.out
  set L := 𝔭.adicCompletion K
  set φ := algebraMap K L
  set hκ1 : 1 < ι κ := hκ.symm ▸ one_lt_hardCoreConst hd
  set u : Lˣ := Units.mk0 (φ κ) (map_ne_zero_of_one_lt ι φ hκ1)
  have hu_not_fin : ¬ IsOfFinOrder u := not_isOfFinOrder_mk0_of_one_lt ι φ hκ1
  set κ_p := (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L)
  set hne0 : φ κ - 1 ≠ 0 := map_sub_one_ne_zero_of_one_lt ι φ hκ1
  have hx_ne : κ_p - 1 ≠ 0 := sub_ne_zero.mpr (padicHardCoreConst_local_ne_one_of_isTamePrime htame)
  have hx_val := toAdd_normalizedValuation_padicHardCoreConst_sub_one (𝔭 := 𝔭) htame
  set vx := (TauCeti.normalizedValuation L (Units.mk0 (κ_p - 1) hx_ne)).toAdd
  have hu_sub_eq :
      Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin) =
        Units.mk0 (φ κ - 1) hne0 := Units.ext rfl
  have hcase1 : 0 < (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd →
      ∀ᶠ k in atTop, ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
        (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
          (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
            (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) := by
    intro hv_pos
    have hv_pos' : 0 < (TauCeti.normalizedValuation L
        (Units.mk0 ((u : L) - 1) (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin))).toAdd := by
      rwa [hu_sub_eq]
    have hkd_tend : Tendsto (fun k : ℕ ↦ k * d) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hd) tendsto_id
    have htend_k := (tendsto_toAdd_normalizedValuation_pow_prime_pow_sub_one (p := p)
      hu_not_fin hv_pos').comp hkd_tend
    filter_upwards [htend_k.eventually_gt_atTop vx] with k hk
    have hy_ne : (φ κ) ^ (p ^ (k * d)) - 1 ≠ 0 :=
      map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1 (Nat.one_le_pow (k * d) p hp.pos)
    have hu_kd_eq :
        Units.mk0 (((u ^ (p ^ (k * d)) : Lˣ) : L) - 1)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin
            (pow_ne_zero (k * d) hp.ne_zero)) =
          Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne :=
      Units.ext (by simp [u, Units.val_pow_eq_pow_val])
    have hlt : vx < (TauCeti.normalizedValuation L
        (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd := by
      dsimp only [Function.comp_apply] at hk
      rwa [hu_kd_eq] at hk
    obtain ⟨hne_xy, hval_xy⟩ := sub_ne_and_toAdd_normalizedValuation_sub_of_lt hx_ne hy_ne hlt
    have hdiff : (κ_p - 1) - ((φ κ) ^ (p ^ (k * d)) - 1) = κ_p - (φ κ) ^ (p ^ (k * d)) := by ring
    have hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0 := hdiff ▸ hne_xy
    have hu_diff : Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne =
        Units.mk0 ((κ_p - 1) - ((φ κ) ^ (p ^ (k * d)) - 1)) hne_xy :=
      Units.ext hdiff.symm
    exact ⟨hne, by rw [hu_diff, hval_xy]; exact hx_val⟩
  have hcase2 : (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd ≤ 0 →
      ∀ k : ℕ,
        let hy_ne : (φ κ) ^ (p ^ (k * d)) - 1 ≠ 0 :=
          map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1 (Nat.one_le_pow (k * d) p hp.pos)
        ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
          (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
            (TauCeti.normalizedValuation L (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ∧
          (TauCeti.normalizedValuation L
            (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ≤ 0 := by
    intro hv_nonpos k; dsimp only
    set hy_ne := map_pow_sub_one_ne_zero_of_one_lt ι φ hκ1 (Nat.one_le_pow (k * d) p hp.pos)
    have hu_kd_eq :
        Units.mk0 (((u ^ (p ^ (k * d)) : Lˣ) : L) - 1)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin
            (pow_ne_zero (k * d) hp.ne_zero)) =
          Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne :=
      Units.ext (by simp [u, Units.val_pow_eq_pow_val])
    have hvy_nonpos : (TauCeti.normalizedValuation L
        (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ≤ 0 := by
      rcases lt_or_ge (TauCeti.normalizedValuation L u).toAdd 0 with hv_neg | hv_nonneg
      · have h := toAdd_normalizedValuation_pow_sub_one_of_neg hv_neg
          (Nat.one_le_pow (k * d) p hp.pos)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin (pow_ne_zero (k * d) hp.ne_zero))
        rw [hu_kd_eq] at h
        have hpos_pow : (1 : ℤ) ≤ (p ^ (k * d) : ℕ) :=
          mod_cast Nat.one_le_pow (k * d) p hp.pos
        have hneg_prod :
            ((p ^ (k * d) : ℕ) : ℤ) * (TauCeti.normalizedValuation L u).toAdd < 0 := by nlinarith
        omega
      · have hv_nonpos' : (TauCeti.normalizedValuation L
            (Units.mk0 ((u : L) - 1)
              (sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin))).toAdd ≤ 0 := by
          rwa [hu_sub_eq]
        have h0 := toAdd_normalizedValuation_pow_prime_pow_sub_one_eq_zero_of_nonneg_of_nonpos
          (p := p) hv_nonneg hv_nonpos' (k * d)
          (pow_sub_one_ne_zero_of_not_isOfFinOrder hu_not_fin (pow_ne_zero (k * d) hp.ne_zero))
        rw [hu_kd_eq] at h0
        omega
    have he_pos : 1 ≤ (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := by
      rw [← absoluteRamificationIndex_adicCompletion_eq_ramificationIdx h𝔭]
      exact_mod_cast TauCeti.absoluteRamificationIndex_pos L p
    have hr_pos : 1 ≤ (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) := by
      exact_mod_cast one_le_padicValInt_indepCountTorus_sub_one hd
    have hvx_pos : 0 < vx := by rw [hx_val]; nlinarith
    have hlt : (TauCeti.normalizedValuation L
        (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd < vx :=
      hvy_nonpos.trans_lt hvx_pos
    obtain ⟨hne_yx, hval_yx⟩ := sub_ne_and_toAdd_normalizedValuation_sub_of_lt hy_ne hx_ne hlt
    have hneg_diff : κ_p - (φ κ) ^ (p ^ (k * d)) = -(((φ κ) ^ (p ^ (k * d)) - 1) - (κ_p - 1)) := by
      ring
    have hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0 := hneg_diff ▸ neg_ne_zero.mpr hne_yx
    have hu_neg : Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne =
        -Units.mk0 (((φ κ) ^ (p ^ (k * d)) - 1) - (κ_p - 1)) hne_yx :=
      Units.ext hneg_diff
    exact ⟨hne, by rw [hu_neg, TauCeti.normalizedValuation_neg, hval_yx], hvy_nonpos⟩
  have hbound : ∃ B : ℤ, ∀ᶠ k in atTop, ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
      (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd ≤ B := by
    rcases lt_or_ge 0 (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd with hv | hv
    · refine ⟨(𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
          (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ), ?_⟩
      filter_upwards [hcase1 hv] with k ⟨hne, heq⟩
      exact ⟨hne, heq.le⟩
    · refine ⟨0, Filter.Eventually.of_forall fun k ↦ ?_⟩
      obtain ⟨hne, heq, hle⟩ := hcase2 hv k
      exact ⟨hne, heq.trans_le hle⟩
  have hev_ne : ∀ᶠ k in atTop, κ_p ≠ (φ κ) ^ (p ^ (k * d)) := by
    obtain ⟨_, hB⟩ := hbound
    filter_upwards [hB] with k ⟨hne, _⟩
    exact sub_ne_zero.mp hne
  have hnot_cl : ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ (k * d))) := by
    obtain ⟨B, hB⟩ := hbound
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
    have hπ0 : (π : L) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
    have hϖ := TauCeti.normalizedValuation_irreducible hπ
    have hq0 : valuation L (π : L) ≠ 0 := (valuation L).ne_zero_iff.mpr hπ0
    let γ : (ValueGroupWithZero L)ˣ := (Units.mk0 (valuation L (π : L)) hq0) ^ B
    have hγ_val : (γ : ValueGroupWithZero L) = valuation L (π : L) ^ B :=
      Units.val_zpow_eq_zpow_val _ B
    set U : Set L := {z : L | valuation L (z - κ_p) < (γ : ValueGroupWithZero L)}
    have hU_nhds : U ∈ 𝓝 κ_p :=
      (IsValuativeTopology.hasBasis_nhds κ_p).mem_of_mem (i := γ) trivial
    intro hcl
    refine ((mapClusterPt_iff_frequently.mp hcl) U hU_nhds) ?_
    filter_upwards [hB] with k ⟨hne, hle⟩ hkU
    have hge := (TauCeti.toAdd_normalizedValuation_le_iff_valuation_zpow_le hϖ B
      (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).mp hle
    have hsymm : valuation L ((φ κ) ^ (p ^ (k * d)) - κ_p) =
        valuation L (κ_p - (φ κ) ^ (p ^ (k * d))) := by
      rw [← neg_sub, (valuation L).map_neg]
    have hlt : valuation L ((φ κ) ^ (p ^ (k * d)) - κ_p) < valuation L (π : L) ^ B :=
      hγ_val ▸ hkU
    rw [hsymm] at hlt
    exact not_le_of_gt hlt hge
  have hnot_cl_succ : ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ ((k + 1) * d))) := by
    intro hcl
    have hcomp : (fun k : ℕ ↦ (φ κ) ^ (p ^ ((k + 1) * d))) =
        (fun k : ℕ ↦ (φ κ) ^ (p ^ (k * d))) ∘ (fun k : ℕ ↦ k + 1) := rfl
    have hcl' : ClusterPt κ_p (Filter.map (fun k : ℕ ↦ (φ κ) ^ (p ^ (k * d))) atTop) :=
      ClusterPt.mono (by simpa only [MapClusterPt, hcomp, Filter.map_map] using hcl)
        (Filter.map_mono (tendsto_add_atTop_nat 1))
    exact hnot_cl hcl'
  exact ⟨hcase1, hcase2, hev_ne, hnot_cl, hnot_cl_succ⟩

/-- Complete local comparison theorem for `κ_d^{(p)}` versus `κ_d^{p^{k d}}` in
`𝔭.adicCompletion ℚ⟮hardCoreConst d⟯` (`1 ≤ d`, `[NumberField ℚ⟮hardCoreConst d⟯]`, `p ∈ Tame_d`,
`𝔭 ∣ p`). -/
theorem local_comparison_hardCoreConst {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
    let φ := algebraMap ℚ⟮hardCoreConst d⟯ L
    let κ := IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)
    let hκ1 : 1 < (ℚ⟮hardCoreConst d⟯).val κ := one_lt_hardCoreConst hd
    let κ_p := (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L)
    let hne0 : φ κ - 1 ≠ 0 := map_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val φ hκ1
    ((0 < (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd →
        ∀ᶠ k in atTop, ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
          (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
            (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
              (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ)) ∧
      ((TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd ≤ 0 →
        ∀ k : ℕ,
          let hy_ne : (φ κ) ^ (p ^ (k * d)) - 1 ≠ 0 :=
            map_pow_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val φ hκ1
              (Nat.one_le_pow (k * d) p (Fact.out : p.Prime).pos)
          ∃ hne : κ_p - (φ κ) ^ (p ^ (k * d)) ≠ 0,
            (TauCeti.normalizedValuation L (Units.mk0 (κ_p - (φ κ) ^ (p ^ (k * d))) hne)).toAdd =
              (TauCeti.normalizedValuation L
                (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ∧
            (TauCeti.normalizedValuation L
              (Units.mk0 ((φ κ) ^ (p ^ (k * d)) - 1) hy_ne)).toAdd ≤ 0) ∧
      (∀ᶠ k in atTop, κ_p ≠ (φ κ) ^ (p ^ (k * d))) ∧
      ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ (k * d))) ∧
      ¬ MapClusterPt κ_p atTop (fun k : ℕ ↦ (φ κ) ^ (p ^ ((k + 1) * d)))) :=
  local_comparison_of_ringHom hd htame (ℚ⟮hardCoreConst d⟯).val
    (IntermediateField.AdjoinSimple.algebraMap_gen ℚ (hardCoreConst d))

/-- Local comparison, Case 1 (`v_𝔭(κ_d - 1) > 0`): for all sufficiently large `k`,
`κ_d^{(p)} ≠ κ_d^{p^{k d}}` and `v_𝔭(κ_d^{(p)} - κ_d^{p^{k d}}) = e_𝔭 * ν_p(a_d(p) - 1)`. -/
theorem eventually_toAdd_normalizedValuation_padicHardCoreConst_sub_pow_of_pos {d p : ℕ}
    [Fact p.Prime] (hd : 1 ≤ d) [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p]
    (hv_pos : 0 < (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)) - 1)
        (map_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val _
          (one_lt_hardCoreConst hd)))).toAdd) :
    ∀ᶠ k in atTop,
      ∃ hne : (TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
          (padicHardCoreConst d p) : 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) -
          (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
            (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * d)) ≠ 0,
        (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
          (Units.mk0 _ hne)).toAdd =
          (𝔭.asIdeal.ramificationIdx ℤ : ℤ) *
            (padicValInt p ((indepCountTorus d p : ℤ) - 1) : ℤ) :=
  (local_comparison_hardCoreConst hd htame 𝔭).1 hv_pos

/-- Local comparison, Case 2 (`v_𝔭(κ_d - 1) ≤ 0`): for every `k : ℕ`,
`κ_d^{(p)} ≠ κ_d^{p^{k d}}` and
`v_𝔭(κ_d^{(p)} - κ_d^{p^{k d}}) = v_𝔭(κ_d^{p^{k d}} - 1) ≤ 0`. -/
theorem toAdd_normalizedValuation_padicHardCoreConst_sub_pow_of_nonpos {d p : ℕ}
    [Fact p.Prime] (hd : 1 ≤ d) [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p]
    (hv_nonpos : (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
      (Units.mk0 (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d)) - 1)
        (map_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val _
          (one_lt_hardCoreConst hd)))).toAdd ≤ 0)
    (k : ℕ) :
    let hy_ne := map_pow_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val
      (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯))
      (κ := IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d))
      (one_lt_hardCoreConst hd) (Nat.one_le_pow (k * d) p (Fact.out : p.Prime).pos)
    ∃ hne : (TauCeti.padicIntToIntegerRing (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) p
        (padicHardCoreConst d p) : 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯) -
        (algebraMap ℚ⟮hardCoreConst d⟯ (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
          (IntermediateField.AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * d)) ≠ 0,
      (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (Units.mk0 _ hne)).toAdd =
        (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
          (Units.mk0 _ hy_ne)).toAdd ∧
      (TauCeti.normalizedValuation (𝔭.adicCompletion ℚ⟮hardCoreConst d⟯)
        (Units.mk0 _ hy_ne)).toAdd ≤ 0 :=
  (local_comparison_hardCoreConst hd htame 𝔭).2.1 hv_nonpos k

/-- Eventual inequality `κ_d^{(p)} ≠ κ_d^{p^{k d}}` in `𝔭.adicCompletion ℚ⟮hardCoreConst d⟯`
for `1 ≤ d`, `[NumberField ℚ⟮hardCoreConst d⟯]`, `p ∈ Tame_d`, and `𝔭 ∣ p`. -/
theorem eventually_padicHardCoreConst_ne_pow_prime_pow {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
    ∀ᶠ k in atTop, (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) ≠
      (algebraMap ℚ⟮hardCoreConst d⟯ L (AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * d)) :=
  (local_comparison_hardCoreConst hd htame 𝔭).2.2.1

/-- Non-accumulation of `k ↦ κ_d^{p^{k d}}` (`k ≥ 0`) at `κ_d^{(p)}` in
`𝔭.adicCompletion ℚ⟮hardCoreConst d⟯`. -/
theorem not_mapClusterPt_padicHardCoreConst_pow_prime_pow {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
    ¬ MapClusterPt (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) atTop
      (fun k : ℕ ↦ (algebraMap ℚ⟮hardCoreConst d⟯ L
        (AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ (k * d))) :=
  (local_comparison_hardCoreConst hd htame 𝔭).2.2.2.1

/-- Positive-index version (`k ≥ 1`, i.e. `k ↦ κ_d^{p^{(k+1) d}}`): `κ_d^{(p)}` is never a
`𝔭`-adic limit point of `{κ_d^{p^{k d}}}_{k=1}^∞`. -/
theorem not_mapClusterPt_padicHardCoreConst_pow_prime_pow_succ {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    [NumberField ℚ⟮hardCoreConst d⟯] (htame : IsTamePrime d p)
    (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
    [CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p] :
    let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
    ¬ MapClusterPt (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) atTop
      (fun k : ℕ ↦ (algebraMap ℚ⟮hardCoreConst d⟯ L
        (AdjoinSimple.gen ℚ (hardCoreConst d))) ^ (p ^ ((k + 1) * d))) :=
  (local_comparison_hardCoreConst hd htame 𝔭).2.2.2.2

/-- Direct `IsAlgebraic ℚ (hardCoreConst d)` and `(p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal`
packaging of `local_comparison_hardCoreConst`. -/
theorem local_comparison_hardCoreConst_of_isAlgebraic {d p : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (htame : IsTamePrime d p) :
    let _ : NumberField ℚ⟮hardCoreConst d⟯ := numberField_adjoin_hardCoreConst halg
    ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
      (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal),
      let _ : CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p :=
        charP_residueField_adicCompletion h𝔭
      let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
      let κ := algebraMap ℚ⟮hardCoreConst d⟯ L (AdjoinSimple.gen ℚ (hardCoreConst d))
      (∀ᶠ k in atTop,
        (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) ≠ κ ^ (p ^ (k * d))) ∧
      ¬ MapClusterPt (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) atTop
        (fun k : ℕ ↦ κ ^ (p ^ ((k + 1) * d))) := by
  dsimp only; let _ := numberField_adjoin_hardCoreConst halg
  intro 𝔭 h𝔭
  let _ := charP_residueField_adicCompletion h𝔭
  exact ⟨eventually_padicHardCoreConst_ne_pow_prime_pow hd htame 𝔭,
    not_mapClusterPt_padicHardCoreConst_pow_prime_pow_succ hd htame 𝔭⟩

end Papers.arxiv_2608_28332

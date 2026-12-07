module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Covering Sequences and
   Covering-Sequences Codes", arXiv:2607.14840 (v2), https://arxiv.org/abs/2607.14840. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14840.MergingCycles
public import Papers.arxiv_2607_14840.NonBinaryHamming

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Repunit-Prime Constacyclic Orbit Classification and Construction MC Bridge

Direct coding-theoretic bridge for the repunit-prime analysis in Section 4
(`CoverCyclic.tex:551-567`) of Tuvi Etzion, *"Covering Sequences and Covering-Sequences Codes"*
(`arXiv:2607.14840v2`), connecting `repunitPrime_nontrivial_stabilizer_iff` on
`nonBinaryHammingCode F r α` to exact constacyclic-orbit transversal cardinalities and
`CycleMergeChain` (`Construction MC`) `(n, 1)_q`-covering sequences:

* `minimalPeriod_constacyclicCycle_repunitPrime_eq`: exact minimal period (`1`, `q - 1`, or
  `q ^ r - 1`) of `constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c` for
  `c ∈ nonBinaryHammingCode F r α` when `n = (q ^ r - 1) / (q - 1)` is prime.
* `repunitPrime_constacyclicOrbit_card_eq`: exact cardinality
  `(q ^ (n - r) - q) / (n * (q - 1)) + 2 = q * ((q ^ (n - r - 1) - 1) / (q ^ r - 1)) + 2` and
  exact extended-word length sum for any constacyclic-orbit transversal `T` of
  `nonBinaryHammingCode F r α`.
* `exists_repunitPrime_constacyclicOrbit_transversal`: existence of an exact constacyclic-orbit
  transversal `T` of `nonBinaryHammingCode F r α`.
* `repunitPrime_mergedSequence_isCoveringSequence` and
  `exists_repunitPrime_cycleMergeChain_isCoveringSequence`: instantiation of a `CycleMergeChain`
  on `nonBinaryHammingCode F r α` producing an `(n, 1)_q`-covering sequence whose length satisfies
  the Construction MC bound and (under the threshold `q + 2 * (n - 1) ≤ M`) the
  `q ^ (n - r) * (q / (q - 1))` upper bound.
-/

public section

open Finset Function InformationTheory Set TauCeti

namespace Papers.arxiv_2607_14840

section RepunitPrimeBridge

private lemma sub_one_dvd_pow_sub_one' (q r : ℕ) : (q - 1) ∣ (q ^ r - 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
      have h1' : 1 ≤ q * q ^ k := by rw [← pow_succ']; exact Nat.one_le_pow (k + 1) q hq
      have hsplit : q ^ (k + 1) - 1 = q * (q ^ k - 1) + (q - 1) := by
        rw [pow_succ']
        zify [hq, h1, h1']
        ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih q) dvd_rfl

private lemma repunit_mul_sub_one' (q r : ℕ) :
    ((q ^ r - 1) / (q - 1)) * (q - 1) = q ^ r - 1 :=
  Nat.div_mul_cancel (sub_one_dvd_pow_sub_one' q r)

private lemma three_le_repunit' {q r : ℕ} (hq : 1 < q) (hr : 2 ≤ r) :
    3 ≤ (q ^ r - 1) / (q - 1) := by
  have hmul : ((q ^ r - 1) / (q - 1)) * (q - 1) = q ^ r - 1 := repunit_mul_sub_one' q r
  have h2 : q ^ 2 ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr
  have h1 : 3 * (q - 1) ≤ q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    nlinarith
  have h3 : 3 * (q - 1) ≤ ((q ^ r - 1) / (q - 1)) * (q - 1) := by omega
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

private lemma constacyclicCycle_rotate_eq {F : Type*} [Field F] [Finite F]
    {n : ℕ} [NeZero n] (γ : Fˣ) (c : Fin n → F) (k : ℕ) :
    (constacyclicCycle γ c).rotate k =
      constacyclicCycle γ (((constacyclicShiftEquiv F n γ)⁻¹ ^ k) c) := by
  let m := orderOf γ * n
  have hm : 0 < m := Nat.mul_pos (orderOf_pos γ) (NeZero.pos n)
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi_m : i < orderOf γ * n := by simpa [m] using hi₂
  rw [List.getElem_rotate]
  have hlen : (constacyclicCycle γ c).length = m := length_constacyclicCycle γ c
  have hidx : (i + k) % (constacyclicCycle γ c).length = (i + k) % m := by rw [hlen]
  simp only [hidx]
  rw [getElem_constacyclicCycle]
  have hrhs := getElem_constacyclicCycle (F := F) γ
    (((constacyclicShiftEquiv F n γ)⁻¹ ^ k) c) i
  simp only [Nat.mod_eq_of_lt hi_m] at hrhs
  rw [hrhs, ← mul_apply_eq_comp, ← pow_add, add_comm i k]

private lemma isRotated_constacyclicCycle_iff {F : Type*} [Field F] [Finite F]
    {n : ℕ} [NeZero n] (γ : Fˣ) (c₁ c₂ : Fin n → F) :
    List.IsRotated (constacyclicCycle γ c₁) (constacyclicCycle γ c₂) ↔
      ∃ k : ℕ, ((constacyclicShiftEquiv F n γ) ^ k) c₁ = c₂ := by
  let T := constacyclicShiftEquiv F n γ
  let m := orderOf γ * n
  have hm : 0 < m := Nat.mul_pos (orderOf_pos γ) (NeZero.pos n)
  have hTm : T ^ m = 1 := constacyclicShiftEquiv_pow_orderOf_mul F n γ
  constructor
  · intro hrot
    have hcyc := cyclicTuples_eq_of_isRotated hrot n
    have hc2 : c₂ ∈ cyclicTuples (constacyclicCycle γ c₂) n := by
      rw [cyclicTuples_constacyclicCycle]
      exact ⟨0, by simp⟩
    rw [← hcyc, cyclicTuples_constacyclicCycle] at hc2
    obtain ⟨t, ht⟩ := hc2
    let rem := t % m
    have hrem : rem < m := Nat.mod_lt t hm
    have hpow_inv : (T⁻¹ ^ t) c₁ = (T ^ (m - rem)) c₁ := by
      have hTinv_m : T⁻¹ ^ m = 1 := by rw [inv_pow, hTm, inv_one]
      have hdiv : t = m * (t / m) + rem := (Nat.div_add_mod t m).symm
      calc
        (T⁻¹ ^ t) c₁ = (T⁻¹ ^ (m * (t / m) + rem)) c₁ := by rw [← hdiv]
        _ = ((T⁻¹ ^ m) ^ (t / m) * T⁻¹ ^ rem) c₁ := by rw [pow_add, pow_mul]
        _ = (T⁻¹ ^ rem) c₁ := by rw [hTinv_m, one_pow, one_mul]
        _ = (T⁻¹ ^ rem) ((T ^ m) c₁) := by rw [hTm]; rfl
        _ = ((T⁻¹ ^ rem) * (T ^ (rem + (m - rem)))) c₁ := by
            rw [mul_apply_eq_comp, Nat.add_sub_cancel' hrem.le]
        _ = (((T ^ rem)⁻¹ * T ^ rem) * T ^ (m - rem)) c₁ := by
            rw [pow_add, inv_pow, mul_assoc]
        _ = (T ^ (m - rem)) c₁ := by
            rw [inv_mul_cancel, one_mul]
    exact ⟨m - rem, (ht.trans hpow_inv).symm⟩
  · rintro ⟨k, rfl⟩
    let rem := k % m
    have hrem : rem < m := Nat.mod_lt k hm
    have hpow : (T ^ k) c₁ = (T⁻¹ ^ (m - rem)) c₁ := by
      have hdiv : k = m * (k / m) + rem := (Nat.div_add_mod k m).symm
      have hpow_r : (T ^ k) c₁ = (T ^ rem) c₁ := by
        calc
          (T ^ k) c₁ = (T ^ (m * (k / m) + rem)) c₁ := by rw [← hdiv]
          _ = ((T ^ m) ^ (k / m) * T ^ rem) c₁ := by rw [pow_add, pow_mul]
          _ = (T ^ rem) c₁ := by rw [hTm, one_pow, one_mul]
      rw [hpow_r]
      calc
        (T ^ rem) c₁ = (T ^ rem * T⁻¹ ^ m) c₁ := by
            rw [inv_pow, hTm, inv_one, mul_one]
        _ = (T ^ rem * (T⁻¹ ^ rem * T⁻¹ ^ (m - rem))) c₁ := by
            conv_lhs => rw [← Nat.add_sub_cancel' hrem.le, pow_add]
        _ = ((T ^ rem * (T ^ rem)⁻¹) * T⁻¹ ^ (m - rem)) c₁ := by
            rw [inv_pow, mul_assoc]
        _ = (T⁻¹ ^ (m - rem)) c₁ := by
            rw [mul_inv_cancel, one_mul]
    rw [hpow, ← constacyclicCycle_rotate_eq]
    exact ⟨m - rem, rfl⟩

private lemma constacyclicCycle_zero_eq {F : Type*} [Field F] [Finite F]
    {n : ℕ} [NeZero n] (γ : Fˣ) :
    constacyclicCycle γ (0 : Fin n → F) = List.replicate (orderOf γ * n) (0 : F) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi_lt : i < orderOf γ * n := by simpa using hi₁
  have hget := getElem_constacyclicCycle (F := F) γ (0 : Fin n → F) i
  simp only [Nat.mod_eq_of_lt hi_lt] at hget
  rw [hget]
  simp

private lemma minimalPeriod_constacyclicCycle_zero {F : Type*} [Field F] [Finite F]
    {n : ℕ} [NeZero n] (γ : Fˣ) :
    InformationTheory.minimalPeriod (constacyclicCycle γ (0 : Fin n → F)) = 1 := by
  rw [constacyclicCycle_zero_eq]
  have hm : 0 < orderOf γ * n := Nat.mul_pos (orderOf_pos γ) (NeZero.pos n)
  have hne : List.replicate (orderOf γ * n) (0 : F) ≠ [] := by simp [hm.ne']
  have hper : HasPeriod (List.replicate (orderOf γ * n) (0 : F)) 1 :=
    ⟨Nat.one_pos, one_dvd _, [0], rfl, by simp⟩
  have hle := minimalPeriod_le_of_hasPeriod hne hper
  have hpos := minimalPeriod_pos hne
  omega

private lemma constacyclicShiftEquiv_inv_repunitDegenerateWord {F : Type*} [Field F]
    {n : ℕ} [NeZero n] {γ₀ μ : Fˣ} (hμ : μ ^ n = γ₀⁻¹) (a : F) :
    (constacyclicShiftEquiv F n γ₀)⁻¹ (repunitDegenerateWord n μ a) =
      ((μ : Fˣ) : F) • repunitDegenerateWord n μ a := by
  apply (constacyclicShiftEquiv F n γ₀).injective
  have happ : (constacyclicShiftEquiv F n γ₀)
      ((constacyclicShiftEquiv F n γ₀)⁻¹ (repunitDegenerateWord n μ a)) =
      repunitDegenerateWord n μ a :=
    LinearEquiv.apply_symm_apply (constacyclicShiftEquiv F n γ₀) _
  rw [happ, LinearEquiv.map_smul, constacyclicShiftEquiv_repunitDegenerateWord hμ a,
    smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

private lemma constacyclicShiftEquiv_inv_pow_repunitDegenerateWord {F : Type*} [Field F]
    {n : ℕ} [NeZero n] {γ₀ μ : Fˣ} (hμ : μ ^ n = γ₀⁻¹) (a : F) (t : ℕ) :
    ((constacyclicShiftEquiv F n γ₀)⁻¹ ^ t) (repunitDegenerateWord n μ a) =
      (((μ : Fˣ) ^ t : Fˣ) : F) • repunitDegenerateWord n μ a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearEquiv.map_smul,
      constacyclicShiftEquiv_inv_repunitDegenerateWord hμ a, smul_smul, pow_succ', Units.val_mul,
      mul_comm]

private lemma constacyclicShiftEquiv_pow_repunitDegenerateWord {F : Type*} [Field F]
    {n : ℕ} [NeZero n] {γ₀ μ : Fˣ} (hμ : μ ^ n = γ₀⁻¹) (a : F) (t : ℕ) :
    ((constacyclicShiftEquiv F n γ₀) ^ t) (repunitDegenerateWord n μ a) =
      repunitDegenerateWord n μ (((μ⁻¹ : Fˣ) : F) ^ t * a) := by
  ext i
  have hpow :
      ((constacyclicShiftEquiv F n γ₀) ^ t) (repunitDegenerateWord n μ a) =
        (((μ⁻¹ : Fˣ) ^ t : Fˣ) : F) • repunitDegenerateWord n μ a := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearEquiv.map_smul,
        constacyclicShiftEquiv_repunitDegenerateWord hμ a, smul_smul, pow_succ', Units.val_mul,
        mul_comm]
  rw [hpow]
  simp only [Pi.smul_apply, smul_eq_mul, repunitDegenerateWord_apply, Units.val_pow_eq_pow_val]
  ring

private lemma constacyclicCycle_repunitDegenerateWord_getElem {F : Type*} [Field F] [Finite F]
    {n : ℕ} [NeZero n] {γ₀ μ : Fˣ} (hμ : μ ^ n = γ₀⁻¹) (a : F) (t : ℕ)
    (ht : t < orderOf γ₀ * n) :
    (constacyclicCycle γ₀ (repunitDegenerateWord n μ a))[t]'(by
      rw [length_constacyclicCycle]; exact ht) = a * (μ : F) ^ t := by
  have hget := getElem_constacyclicCycle (F := F) γ₀ (repunitDegenerateWord n μ a) t
  simp only [Nat.mod_eq_of_lt ht] at hget
  rw [hget, constacyclicShiftEquiv_inv_pow_repunitDegenerateWord hμ a t]
  simp only [Pi.smul_apply, smul_eq_mul, repunitDegenerateWord_apply, pow_zero,
    mul_one, Units.val_pow_eq_pow_val]
  ring

private lemma constacyclicShiftEquiv_inv_pow_zero_apply_local {F : Type*} [Field F]
    {n : ℕ} [NeZero n] (γ : Fˣ) (j : Fin n) (w : Fin n → F) :
    (((constacyclicShiftEquiv F n γ)⁻¹ ^ (j : ℕ)) w) ⟨0, NeZero.pos n⟩ = w j := by
  have haux : ∀ (k : ℕ) (hk : k < n) (v : Fin n → F),
      (((constacyclicShiftEquiv F n γ)⁻¹ ^ k) v) ⟨0, NeZero.pos n⟩ = v ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk v; simp
    | succ k ih =>
      intro hk v
      rw [pow_succ, mul_apply_eq_comp, ih (by omega)]
      have hsucc : (cyclicShiftPerm n ⟨k, by omega⟩ : ℕ) = k + 1 := by
        rw [cyclicShiftPerm_apply_val]
        exact Nat.mod_eq_of_lt hk
      have hne0 : (cyclicShiftPerm n ⟨k, by omega⟩ : ℕ) ≠ 0 := by omega
      change (constacyclicShiftEquiv F n γ).symm v ⟨k, by omega⟩ = v ⟨k + 1, hk⟩
      simp only [constacyclicShiftEquiv_symm_apply, hne0, ↓reduceIte]
      congr 1; exact Fin.ext hsucc
  exact haux j.1 j.2 w

/-- Exact minimal period (`1`, `q - 1`, or `q ^ r - 1`) of `constacyclicCycle γ₀ c` for every
codeword `c ∈ nonBinaryHammingCode F r α` when `n = (q ^ r - 1) / (q - 1)` is a repunit prime
(`2 ≤ r`). -/
theorem minimalPeriod_constacyclicCycle_repunitPrime_eq
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K] {r : ℕ}
    [NeZero ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))]
    (hr2 : 2 ≤ r) (α : Kˣ) (hr : Module.finrank F K = r)
    (hα : orderOf α = Fintype.card F ^ r - 1)
    (hn : Nat.Prime ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)))
    {μ : Fˣ}
    (hμ : μ ^ ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) =
      (nonBinaryHammingConstacyclicUnit F r α hr)⁻¹)
    {c : Fin ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) → F}
    (hc : c ∈ nonBinaryHammingCode F r α) :
    (c = 0 →
      InformationTheory.minimalPeriod
        (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c) = 1) ∧
    ((∃ a : F, a ≠ 0 ∧ c = repunitDegenerateWord
        ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) μ a) →
      InformationTheory.minimalPeriod
        (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c) =
        Fintype.card F - 1) ∧
    ((∀ a : F, c ≠ repunitDegenerateWord
        ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) μ a) →
      InformationTheory.minimalPeriod
        (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c) =
        Fintype.card F ^ r - 1) := by
  let q := Fintype.card F
  let n := (q ^ r - 1) / (q - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hn3 : 3 ≤ n := three_le_repunit' hq hr2
  let γ₀ := nonBinaryHammingConstacyclicUnit F r α hr
  have hγ₀_ord : orderOf γ₀ = q - 1 := orderOf_nonBinaryHammingConstacyclicUnit α hr hα
  have hcop : Nat.Coprime n (q - 1) := coprime_repunit_sub_one_of_prime hq hr2 hn
  have hμ_ord : orderOf μ = q - 1 := orderOf_root_inv_unit hcop hγ₀_ord hμ
  have hlen : (constacyclicCycle γ₀ c).length = q ^ r - 1 := by
    rw [length_constacyclicCycle, hγ₀_ord, mul_comm]
    exact repunit_mul_sub_one' q r
  have hcne : constacyclicCycle γ₀ c ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hlen]
    have h4 : 2 ^ 2 ≤ q ^ r :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
    omega
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact minimalPeriod_constacyclicCycle_zero γ₀
  · rintro ⟨a, ha, rfl⟩
    have hper_q1 : HasPeriod (constacyclicCycle γ₀ (repunitDegenerateWord n μ a)) (q - 1) := by
      rw [hasPeriod_iff_forall_getElem hcne]
      have hdvd : (q - 1) ∣ (constacyclicCycle γ₀ (repunitDegenerateWord n μ a)).length := by
        rw [hlen, ← repunit_mul_sub_one' q r]
        exact dvd_mul_left (q - 1) n
      refine ⟨hq1_pos, hdvd, fun i hi ↦ ?_⟩
      have hi' : i < orderOf γ₀ * n := by rwa [← length_constacyclicCycle γ₀]
      have himod : i % (q - 1) < orderOf γ₀ * n := by
        rw [← length_constacyclicCycle γ₀ (repunitDegenerateWord n μ a)]
        have hlen_pos : 0 < (constacyclicCycle γ₀ (repunitDegenerateWord n μ a)).length := by
          rw [hlen]
          have h4 : 2 ^ 2 ≤ q ^ r :=
            (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
              (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
          omega
        exact lt_of_lt_of_le (Nat.mod_lt i hq1_pos) (Nat.le_of_dvd hlen_pos hdvd)
      rw [constacyclicCycle_repunitDegenerateWord_getElem hμ a i hi',
        constacyclicCycle_repunitDegenerateWord_getElem hμ a (i % (q - 1)) himod]
      congr 1
      have hdiv := Nat.div_add_mod i (q - 1)
      have hμ_q1 : (μ : F) ^ (q - 1) = 1 := by
        simpa [hμ_ord] using congrArg Units.val (pow_orderOf_eq_one μ)
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hμ_q1, one_pow, one_mul]
    have hle := minimalPeriod_le_of_hasPeriod hcne hper_q1
    by_contra hne_mp
    set mp := InformationTheory.minimalPeriod
      (constacyclicCycle γ₀ (repunitDegenerateWord n μ a))
    have hmp_pos : 0 < mp := minimalPeriod_pos hcne
    have hmp_lt : mp < q - 1 := by
      change mp ≠ q - 1 at hne_mp
      omega
    have hm_lt : mp < orderOf γ₀ * n := by
      rw [hγ₀_ord, mul_comm, repunit_mul_sub_one' q r]
      have hqr : q - 1 < q ^ r - 1 := by
        rw [← repunit_mul_sub_one' q r]
        exact lt_mul_of_one_lt_left hq1_pos (by omega)
      omega
    have h0_lt : 0 < orderOf γ₀ * n := Nat.mul_pos (orderOf_pos γ₀) (NeZero.pos n)
    obtain ⟨_, _, hget⟩ := (hasPeriod_iff_forall_getElem hcne).mp (hasPeriod_minimalPeriod hcne)
    have heq := hget mp (by rw [length_constacyclicCycle]; exact hm_lt)
    change (constacyclicCycle γ₀ (repunitDegenerateWord n μ a))[mp]'(by
        rw [length_constacyclicCycle]; exact hm_lt) =
      (constacyclicCycle γ₀ (repunitDegenerateWord n μ a))[mp % mp]'(by
        rw [Nat.mod_self, length_constacyclicCycle]; exact h0_lt) at heq
    simp only [Nat.mod_self] at heq
    have hL := constacyclicCycle_repunitDegenerateWord_getElem hμ a mp hm_lt
    have hR := constacyclicCycle_repunitDegenerateWord_getElem hμ a 0 h0_lt
    simp only [pow_zero, mul_one] at hR
    have heq_val : a * (μ : F) ^ mp = a :=
      hL.symm.trans (heq.trans hR)
    have hμ_pow : μ ^ mp = 1 := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using mul_left_cancel₀ ha (heq_val.trans (mul_one a).symm)
    have hord_dvd := orderOf_dvd_of_pow_eq_one hμ_pow
    have := Nat.le_of_dvd hmp_pos hord_dvd
    omega
  · intro hnodeg
    have hle : InformationTheory.minimalPeriod (constacyclicCycle γ₀ c) ≤ q ^ r - 1 :=
      (minimalPeriod_le hcne).trans_eq hlen
    by_contra hne_mp
    set mp := InformationTheory.minimalPeriod (constacyclicCycle γ₀ c)
    have hmp_pos : 0 < mp := minimalPeriod_pos hcne
    have hmp_lt : mp < q ^ r - 1 := by
      change mp ≠ q ^ r - 1 at hne_mp
      omega
    have hmp_dvd : mp ∣ q ^ r - 1 := hlen ▸ minimalPeriod_dvd hcne
    obtain ⟨_, _, hget⟩ := (hasPeriod_iff_forall_getElem hcne).mp (hasPeriod_minimalPeriod hcne)
    have hfix_inv : (((constacyclicShiftEquiv F n γ₀)⁻¹) ^ mp) c = c := by
      ext j
      conv_lhs =>
        rw [← constacyclicShiftEquiv_inv_pow_zero_apply_local γ₀ j
          (((constacyclicShiftEquiv F n γ₀)⁻¹ ^ mp) c)]
      conv_rhs => rw [← constacyclicShiftEquiv_inv_pow_zero_apply_local γ₀ j c]
      rw [← mul_apply_eq_comp, ← pow_add, add_comm j.1 mp]
      have hm_ord : orderOf γ₀ * n = q ^ r - 1 := by
        rw [hγ₀_ord, mul_comm]; exact repunit_mul_sub_one' q r
      have hj_lt : (j : ℕ) < orderOf γ₀ * n := by
        have : n ≤ q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]
          exact Nat.le_mul_of_pos_right n hq1_pos
        have hj' : (j : ℕ) < n := j.2
        omega
      have hmj_lt : (mp + (j : ℕ)) % (orderOf γ₀ * n) < (constacyclicCycle γ₀ c).length := by
        rw [length_constacyclicCycle]
        exact Nat.mod_lt _ (by omega)
      have h1 := getElem_constacyclicCycle (F := F) γ₀ c (mp + (j : ℕ))
      have h2 := getElem_constacyclicCycle (F := F) γ₀ c (j : ℕ)
      have hj_len : (j : ℕ) < (constacyclicCycle γ₀ c).length := by
        rw [length_constacyclicCycle]; exact hj_lt
      have h2' : (constacyclicCycle γ₀ c)[(j : ℕ)]'hj_len =
          (((constacyclicShiftEquiv F n γ₀)⁻¹) ^ (j : ℕ)) c ⟨0, NeZero.pos n⟩ := by
        rw [← h2]
        congr 1
        exact (Nat.mod_eq_of_lt hj_lt).symm
      have hper_eq := hget ((mp + (j : ℕ)) % (orderOf γ₀ * n)) hmj_lt
      have hper_j := hget (j : ℕ) hj_len
      have hdvd_m : mp ∣ orderOf γ₀ * n := hm_ord.symm ▸ hmp_dvd
      have hmod_eq : ((mp + (j : ℕ)) % (orderOf γ₀ * n)) % mp = (j : ℕ) % mp := by
        rw [Nat.mod_mod_of_dvd _ hdvd_m, Nat.add_mod_left]
      have hmid : (constacyclicCycle γ₀ c)[((mp + (j : ℕ)) % (orderOf γ₀ * n)) % mp]'(by
            exact lt_of_lt_of_le (Nat.mod_lt _ hmp_pos) (Nat.le_of_dvd (by
              rw [length_constacyclicCycle]; exact Nat.mul_pos (orderOf_pos γ₀) (NeZero.pos n))
              (minimalPeriod_dvd hcne))) =
          (constacyclicCycle γ₀ c)[(j : ℕ) % mp]'(by
            exact lt_of_lt_of_le (Nat.mod_lt _ hmp_pos) (Nat.le_of_dvd (by
              rw [length_constacyclicCycle]; exact Nat.mul_pos (orderOf_pos γ₀) (NeZero.pos n))
              (minimalPeriod_dvd hcne))) := by
        congr 1
      exact h1.symm.trans (hper_eq.trans (hmid.trans (hper_j.symm.trans h2')))
    have hfix : ((constacyclicShiftEquiv F n γ₀) ^ mp) c = c := by
      calc
        ((constacyclicShiftEquiv F n γ₀) ^ mp) c
            = ((constacyclicShiftEquiv F n γ₀) ^ mp)
                ((((constacyclicShiftEquiv F n γ₀)⁻¹) ^ mp) c) := by rw [hfix_inv]
        _ = (((constacyclicShiftEquiv F n γ₀) ^ mp) *
              ((constacyclicShiftEquiv F n γ₀) ^ mp)⁻¹) c := by
            rw [mul_apply_eq_comp, inv_pow]
        _ = c := by rw [mul_inv_cancel]; rfl
    have hstab : ∃ a : F, c = repunitDegenerateWord n μ a :=
      (repunitPrime_nontrivial_stabilizer_iff hr2 α hr hα hn hμ hc).mp
        ⟨mp, hmp_pos, hmp_lt, hfix⟩
    obtain ⟨a, ha⟩ := hstab
    exact hnodeg a ha

/-- **Repunit-prime constacyclic-orbit classification and transversal cardinality**
(`CoverCyclic.tex:551-560`): when `n = (q ^ r - 1) / (q - 1)` is prime (`2 ≤ r`), any exact
constacyclic-orbit transversal `T` of `nonBinaryHammingCode F r α` has cardinality
`(q ^ (n - r) - q) / (n * (q - 1)) + 2 = q * ((q ^ (n - r - 1) - 1) / (q ^ r - 1)) + 2`,
consisting of the all-zero orbit (period `1`), one nonzero degenerated orbit (period `q - 1`), and
`(q ^ (n - r) - q) / (n * (q - 1))` full-period orbits (period `q ^ r - 1`), so the total extended
length is `M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1)`. -/
theorem repunitPrime_constacyclicOrbit_card_eq
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K] {r : ℕ}
    [NeZero ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))]
    (hr2 : 2 ≤ r) (α : Kˣ) (hr : Module.finrank F K = r)
    (hα : orderOf α = Fintype.card F ^ r - 1)
    (hn : Nat.Prime ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)))
    (T : Finset (List F))
    (hTsub : ∀ s ∈ T, ∃ c ∈ nonBinaryHammingCode F r α,
      s = constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c)
    (hTinj : ∀ s₁ ∈ T, ∀ s₂ ∈ T, List.IsRotated s₁ s₂ → s₁ = s₂)
    (hTorb : ∀ c ∈ nonBinaryHammingCode F r α, ∃ s ∈ T,
      List.IsRotated s (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c)) :
    let q := Fintype.card F
    let n := (q ^ r - 1) / (q - 1)
    let M := (q ^ (n - r) - q) / (n * (q - 1))
    T.card = M + 2 ∧
      T.card = q * ((q ^ (n - r - 1) - 1) / (q ^ r - 1)) + 2 ∧
      ∑ s ∈ T, (InformationTheory.minimalPeriod s + n - 1) =
        M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) := by
  classical
  intro q n M
  have hq : 1 < q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hn3 : 3 ≤ n := three_le_repunit' hq hr2
  have hn_gt_r : r + 1 ≤ n := by
    have hr_bound : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ 2 ^ k - 1 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        rw [pow_succ']
        omega
    have hr_b := hr_bound r hr2
    have hsum : n = ∑ i ∈ Finset.range r, q ^ i := by
      have hgeom : (∑ i ∈ Finset.range r, q ^ i) * (q - 1) = q ^ r - 1 := by
        have h := geom_sum_mul (q : ℤ) r
        have hpow1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
        zify [show 1 ≤ q by omega, hpow1]
        simpa using h
      exact (Nat.eq_div_of_mul_eq_left (by omega) hgeom).symm
    have hle : ∑ i ∈ Finset.range r, 2 ^ i ≤ n := by
      rw [hsum]
      exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (by omega) i
    have h2sum : ∑ i ∈ Finset.range r, 2 ^ i = 2 ^ r - 1 := by
      have h := geom_sum_mul (2 : ℤ) r
      have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      zify [hpow1]
      simpa using h
    omega
  let γ₀ := nonBinaryHammingConstacyclicUnit F r α hr
  have hγ₀_ord : orderOf γ₀ = q - 1 := orderOf_nonBinaryHammingConstacyclicUnit α hr hα
  have hcop : Nat.Coprime n (q - 1) := coprime_repunit_sub_one_of_prime hq hr2 hn
  obtain ⟨μ, hμ, _⟩ := existsUnique_root_inv_unit hcop γ₀
  have hμ_ord : orderOf μ = q - 1 := orderOf_root_inv_unit hcop hγ₀_ord hμ
  let C := nonBinaryHammingCode F r α
  let S := constacyclicShiftEquiv F n γ₀
  have hS_ord : orderOf S = q ^ r - 1 := by
    rw [orderOf_constacyclicShiftEquiv, hγ₀_ord, mul_comm]
    exact repunit_mul_sub_one' q r
  have hS_pow : S ^ (q ^ r - 1) = 1 := hS_ord ▸ pow_orderOf_eq_one S
  have hS_mem : ∀ (k : ℕ) {c : Fin n → F}, c ∈ C → (S ^ k) c ∈ C := by
    intro k c hc
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact isConstacyclicCode_nonBinaryHammingCode α hr _ ih
  let rep : C → T := fun c ↦
    ⟨Classical.choose (hTorb c.1 c.2), (Classical.choose_spec (hTorb c.1 c.2)).1⟩
  have hrep_rot : ∀ c : C, List.IsRotated (rep c).1 (constacyclicCycle γ₀ c.1) :=
    fun c ↦ (Classical.choose_spec (hTorb c.1 c.2)).2
  have hrep_eq_iff : ∀ (c : C) (s : T),
      rep c = s ↔ List.IsRotated s.1 (constacyclicCycle γ₀ c.1) := by
    intro c s
    constructor
    · rintro rfl; exact hrep_rot c
    · intro hrot
      exact Subtype.ext (hTinj (rep c).1 (rep c).2 s.1 s.2
        ((hrep_rot c).trans hrot.symm))
  let Tzero := T.filter (fun s ↦ List.IsRotated s (constacyclicCycle γ₀ (0 : Fin n → F)))
  let Tdeg := T.filter (fun s ↦
    List.IsRotated s (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1)))
  let Tfull := T.filter IsFullPeriod
  have hTzero_eq : ∃ s₀ ∈ T, Tzero = {s₀} ∧ s₀ = constacyclicCycle γ₀ (0 : Fin n → F) := by
    obtain ⟨s₀, hs₀T, hrot0⟩ := hTorb (0 : Fin n → F) C.zero_mem
    have hs₀_eq : s₀ = constacyclicCycle γ₀ (0 : Fin n → F) := by
      obtain ⟨c₀, _, rfl⟩ := hTsub s₀ hs₀T
      rw [constacyclicCycle_zero_eq] at hrot0 ⊢
      exact List.eq_replicate_iff.mpr ⟨length_constacyclicCycle γ₀ c₀,
        fun x hx ↦ List.eq_of_mem_replicate ((List.IsRotated.mem_iff hrot0).mp hx)⟩
    refine ⟨s₀, hs₀T, ?_, hs₀_eq⟩
    ext s
    simp only [Tzero, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hsT, hrot⟩
      exact hTinj s hsT s₀ hs₀T (hrot.trans hrot0.symm)
    · rintro rfl
      exact ⟨hs₀T, hrot0⟩
  obtain ⟨s₀, hs₀T, hTzero_singleton, hs₀_eq⟩ := hTzero_eq
  have hdeg_mem : repunitDegenerateWord n μ 1 ∈ C :=
    repunitDegenerateWord_mem_nonBinaryHammingCode hr2 α hr hα hμ 1
  have hTdeg_eq : ∃ s₁ ∈ T, Tdeg = {s₁} ∧
      List.IsRotated s₁ (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1)) := by
    obtain ⟨s₁, hs₁T, hrot1⟩ := hTorb _ hdeg_mem
    refine ⟨s₁, hs₁T, ?_, hrot1⟩
    ext s
    simp only [Tdeg, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hsT, hrot⟩
      exact hTinj s hsT s₁ hs₁T (hrot.trans hrot1.symm)
    · rintro rfl
      exact ⟨hs₁T, hrot1⟩
  obtain ⟨s₁, hs₁T, hTdeg_singleton, hs₁_rot⟩ := hTdeg_eq
  have hs₀_mp : InformationTheory.minimalPeriod s₀ = 1 := by
    rw [hs₀_eq]
    exact minimalPeriod_constacyclicCycle_zero γ₀
  have hs₁_mp : InformationTheory.minimalPeriod s₁ = q - 1 := by
    obtain ⟨c₁, hc₁, rfl⟩ := hTsub s₁ hs₁T
    have hrot_c₁ : List.IsRotated (constacyclicCycle γ₀ c₁)
        (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1)) := hs₁_rot
    obtain ⟨k, hk⟩ := (isRotated_constacyclicCycle_iff γ₀ c₁ _).mp hrot_c₁
    have hc₁_eq : c₁ = (S⁻¹ ^ k) (repunitDegenerateWord n μ 1) := by
      rw [← hk, ← mul_apply_eq_comp, inv_pow, inv_mul_cancel]; rfl
    have hc₁_deg : ∃ a : F, a ≠ 0 ∧ c₁ = repunitDegenerateWord n μ a := by
      refine ⟨((μ : Fˣ) ^ k : Fˣ), Units.ne_zero _, ?_⟩
      rw [hc₁_eq, constacyclicShiftEquiv_inv_pow_repunitDegenerateWord hμ 1 k]
      ext i
      simp [repunitDegenerateWord_apply]
    exact (minimalPeriod_constacyclicCycle_repunitPrime_eq hr2 α hr hα hn hμ hc₁).2.1 hc₁_deg
  have hs₀_ne_s₁ : s₀ ≠ s₁ := by
    intro heq
    have hrot01 : List.IsRotated (constacyclicCycle γ₀ (0 : Fin n → F))
        (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1)) := by
      rw [← hs₀_eq, heq]; exact hs₁_rot
    obtain ⟨k, hk⟩ := (isRotated_constacyclicCycle_iff γ₀ (0 : Fin n → F) _).mp hrot01
    have hzero : (S ^ k) (0 : Fin n → F) = 0 := map_zero _
    rw [hzero] at hk
    have h01 := congrFun hk ⟨0, NeZero.pos n⟩
    simp [repunitDegenerateWord_apply] at h01
  have hT_part : ∀ s ∈ T, s ∈ Tfull ↔ (s ≠ s₀ ∧ s ≠ s₁) := by
    intro s hsT
    obtain ⟨c, hc, rfl⟩ := hTsub s hsT
    have hmp := minimalPeriod_constacyclicCycle_repunitPrime_eq hr2 α hr hα hn hμ hc
    have hlen_s : (constacyclicCycle γ₀ c).length = q ^ r - 1 := by
      rw [length_constacyclicCycle, hγ₀_ord, mul_comm]; exact repunit_mul_sub_one' q r
    have hne_s : constacyclicCycle γ₀ c ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [hlen_s]
      have h4 : 2 ^ 2 ≤ q ^ r :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
          (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
      omega
    have hfull_iff : IsFullPeriod (constacyclicCycle γ₀ c) ↔
        InformationTheory.minimalPeriod (constacyclicCycle γ₀ c) = q ^ r - 1 := by
      rw [isFullPeriod_iff_minimalPeriod_eq hne_s, hlen_s]
    simp only [Tfull, Finset.mem_filter, hsT, true_and]
    rw [hfull_iff]
    constructor
    · intro hfull
      refine ⟨?_, ?_⟩
      · rintro rfl; rw [hs₀_mp] at hfull
        have hqr : 1 < q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]
          exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right n hq1_pos)
        omega
      · rintro rfl; rw [hs₁_mp] at hfull
        have hqr : q - 1 < q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]
          exact lt_mul_of_one_lt_left hq1_pos (by omega)
        omega
    · rintro ⟨hne0, hne1⟩
      apply hmp.2.2
      rintro a rfl
      rcases eq_or_ne a 0 with rfl | ha
      · have h0_eq : repunitDegenerateWord n μ (0 : F) = 0 := by
          ext i; simp [repunitDegenerateWord_apply]
        rw [h0_eq] at hne0 hsT
        have hrot : List.IsRotated (constacyclicCycle γ₀ (0 : Fin n → F)) s₀ := by
          rw [hs₀_eq]
        exact hne0 (hTinj _ hsT _ hs₀T hrot)
      · have hexp_a : ∃ k : ℕ, ((μ⁻¹ : Fˣ) : F) ^ k = a := by
          let u : Fˣ := Units.mk0 a ha
          let pow_map : Fin (q - 1) → Fˣ := fun k ↦ (μ⁻¹ : Fˣ) ^ (k : ℕ)
          have h_inj : Function.Injective pow_map := by
            intro k₁ k₂ hk
            suffices h_le : ∀ a b : Fin (q - 1), a.1 ≤ b.1 → pow_map a = pow_map b → a = b by
              rcases le_total k₁.1 k₂.1 with h | h
              · exact h_le k₁ k₂ h hk
              · exact (h_le k₂ k₁ h hk.symm).symm
            intro a b hab hpow
            by_contra hne
            have hlt : 0 < b.1 - a.1 := by omega
            have hlt_ord : b.1 - a.1 < orderOf (μ⁻¹ : Fˣ) := by
              rw [orderOf_inv, hμ_ord]; omega
            have hmul : (μ⁻¹ : Fˣ) ^ a.1 * (μ⁻¹ : Fˣ) ^ (b.1 - a.1) = (μ⁻¹ : Fˣ) ^ a.1 := by
              rw [← pow_add, Nat.add_sub_cancel' hab]
              exact hpow.symm
            have h1 : (μ⁻¹ : Fˣ) ^ (b.1 - a.1) = 1 :=
              mul_left_cancel (hmul.trans (mul_one _).symm)
            exact absurd (orderOf_dvd_of_pow_eq_one h1)
              (Nat.not_dvd_of_pos_of_lt hlt hlt_ord)
          have hcard_eq : Fintype.card (Fin (q - 1)) = Fintype.card Fˣ := by
            rw [Fintype.card_fin, Fintype.card_units]
          have h_surj := (Fintype.bijective_iff_injective_and_card pow_map).mpr
            ⟨h_inj, hcard_eq⟩ |>.2
          obtain ⟨k, hk⟩ := h_surj u
          exact ⟨k.1, by simpa [pow_map, u] using congrArg Units.val hk⟩
        obtain ⟨k, hk⟩ := hexp_a
        have hrot_1 : List.IsRotated (constacyclicCycle γ₀ (repunitDegenerateWord n μ a))
            (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1)) := by
          apply List.IsRotated.symm
          rw [isRotated_constacyclicCycle_iff]
          refine ⟨k, ?_⟩
          rw [constacyclicShiftEquiv_pow_repunitDegenerateWord hμ 1 k, mul_one, hk]
        exact hne1 (hTinj _ hsT _ hs₁T (hrot_1.trans hs₁_rot.symm))
  have hT_split : T.card = Tfull.card + 2 := by
    have hs₀_not_full : s₀ ∉ Tfull := by
      rw [hT_part s₀ hs₀T]; simp
    have hs₁_not_full : s₁ ∉ Tfull := by
      rw [hT_part s₁ hs₁T]; simp
    have hT_eq : T = insert s₀ (insert s₁ Tfull) := by
      ext s
      simp only [Finset.mem_insert]
      constructor
      · intro hsT
        by_cases h0 : s = s₀
        · exact Or.inl h0
        · by_cases h1 : s = s₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ((hT_part s hsT).mpr ⟨h0, h1⟩))
      · rintro (rfl | rfl | hfull)
        · exact hs₀T
        · exact hs₁T
        · exact (Finset.mem_filter.mp hfull).1
    rw [hT_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hs₁_not_full]
    · simp only [Finset.mem_insert, hs₀_ne_s₁, hs₀_not_full, or_self, not_false_eq_true]
  have hcard_C : Fintype.card C = q ^ (n - r) := by
    rw [Module.card_eq_pow_finrank (K := F),
      finrank_nonBinaryHammingCode α hr hα]
  have hsum_fibers :
      Fintype.card C = ∑ s : T, (Finset.univ.filter (fun c : C ↦ rep c = s)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun c _ ↦ Finset.mem_univ (rep c)
  have hfib_zero : (Finset.univ.filter (fun c : C ↦ rep c = ⟨s₀, hs₀T⟩)).card = 1 := by
    have hset : Finset.univ.filter (fun c : C ↦ rep c = ⟨s₀, hs₀T⟩) =
        {(⟨0, C.zero_mem⟩ : C)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hrep_eq_iff, hs₀_eq]
      constructor
      · intro hrot
        obtain ⟨k, hk⟩ := (isRotated_constacyclicCycle_iff γ₀ 0 c.1).mp hrot
        have h0 : (S ^ k) (0 : Fin n → F) = 0 := map_zero _
        exact Subtype.ext (by rw [← hk, h0])
      · rintro rfl
        exact List.IsRotated.refl _
    rw [hset, Finset.card_singleton]
  have hfib_deg : (Finset.univ.filter (fun c : C ↦ rep c = ⟨s₁, hs₁T⟩)).card = q - 1 := by
    let φ : Fˣ → C := fun u ↦
      ⟨repunitDegenerateWord n μ (u : F),
        repunitDegenerateWord_mem_nonBinaryHammingCode hr2 α hr hα hμ (u : F)⟩
    have hφ_inj : Function.Injective φ := fun u₁ u₂ hu ↦ by
      have h0 := congrFun (congrArg Subtype.val hu) ⟨0, NeZero.pos n⟩
      simp only [φ, repunitDegenerateWord_apply, pow_zero, mul_one] at h0
      exact Units.ext h0
    have hset : Finset.univ.filter (fun c : C ↦ rep c = ⟨s₁, hs₁T⟩) =
        Finset.univ.image φ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hrep_eq_iff]
      constructor
      · intro hrot
        have hrot' : List.IsRotated (constacyclicCycle γ₀ (repunitDegenerateWord n μ 1))
            (constacyclicCycle γ₀ c.1) := hs₁_rot.symm.trans hrot
        obtain ⟨k, hk⟩ := (isRotated_constacyclicCycle_iff γ₀ _ c.1).mp hrot'
        rw [constacyclicShiftEquiv_pow_repunitDegenerateWord hμ 1 k, mul_one] at hk
        refine ⟨(μ⁻¹ : Fˣ) ^ k, Subtype.ext ?_⟩
        simpa [φ] using hk
      · rintro ⟨u, rfl⟩
        have hexp_u : ∃ k : ℕ, (μ⁻¹ : Fˣ) ^ k = u := by
          let pow_map : Fin (q - 1) → Fˣ := fun k ↦ (μ⁻¹ : Fˣ) ^ (k : ℕ)
          have h_inj : Function.Injective pow_map := by
            intro k₁ k₂ hk
            suffices h_le : ∀ a b : Fin (q - 1), a.1 ≤ b.1 → pow_map a = pow_map b → a = b by
              rcases le_total k₁.1 k₂.1 with h | h
              · exact h_le k₁ k₂ h hk
              · exact (h_le k₂ k₁ h hk.symm).symm
            intro a b hab hpow
            by_contra hne
            have hlt : 0 < b.1 - a.1 := by omega
            have hlt_ord : b.1 - a.1 < orderOf (μ⁻¹ : Fˣ) := by
              rw [orderOf_inv, hμ_ord]; omega
            have hmul : (μ⁻¹ : Fˣ) ^ a.1 * (μ⁻¹ : Fˣ) ^ (b.1 - a.1) = (μ⁻¹ : Fˣ) ^ a.1 := by
              rw [← pow_add, Nat.add_sub_cancel' hab]
              exact hpow.symm
            have h1 : (μ⁻¹ : Fˣ) ^ (b.1 - a.1) = 1 :=
              mul_left_cancel (hmul.trans (mul_one _).symm)
            exact absurd (orderOf_dvd_of_pow_eq_one h1)
              (Nat.not_dvd_of_pos_of_lt hlt hlt_ord)
          have hcard_eq : Fintype.card (Fin (q - 1)) = Fintype.card Fˣ := by
            rw [Fintype.card_fin, Fintype.card_units]
          have h_surj := (Fintype.bijective_iff_injective_and_card pow_map).mpr
            ⟨h_inj, hcard_eq⟩ |>.2
          obtain ⟨k, hk⟩ := h_surj u
          exact ⟨k.1, hk⟩
        obtain ⟨k, hk⟩ := hexp_u
        refine hs₁_rot.trans ?_
        rw [isRotated_constacyclicCycle_iff]
        refine ⟨k, ?_⟩
        rw [constacyclicShiftEquiv_pow_repunitDegenerateWord hμ 1 k, mul_one, ← hk]
        simp [φ]
    rw [hset, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_units]
  have hfib_full : ∀ s (hs : s ∈ Tfull),
      (Finset.univ.filter (fun c : C ↦ rep c = ⟨s, (Finset.mem_filter.mp hs).1⟩)).card =
        n * (q - 1) := by
    intro s hs
    have hsT : s ∈ T := (Finset.mem_filter.mp hs).1
    obtain ⟨c₀, hc₀, rfl⟩ := hTsub s hsT
    have hmp_full : InformationTheory.minimalPeriod (constacyclicCycle γ₀ c₀) = q ^ r - 1 := by
      have hlen_s : (constacyclicCycle γ₀ c₀).length = q ^ r - 1 := by
        rw [length_constacyclicCycle, hγ₀_ord, mul_comm]; exact repunit_mul_sub_one' q r
      have hne_s : constacyclicCycle γ₀ c₀ ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [hlen_s]
        have h4 : 2 ^ 2 ≤ q ^ r :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
            (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
        omega
      exact ((isFullPeriod_iff_minimalPeriod_eq hne_s).mp (Finset.mem_filter.mp hs).2).trans hlen_s
    have hnodeg : ∀ a : F, c₀ ≠ repunitDegenerateWord n μ a := by
      intro a ha
      subst ha
      rcases eq_or_ne a 0 with rfl | ha0
      · have h0_eq : repunitDegenerateWord n μ (0 : F) = 0 := by
          ext i; simp [repunitDegenerateWord_apply]
        have hm0 := minimalPeriod_constacyclicCycle_zero (n := n) γ₀
        rw [h0_eq, hm0] at hmp_full
        have hqr : 1 < q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]
          exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right n hq1_pos)
        omega
      · have hm_deg := (minimalPeriod_constacyclicCycle_repunitPrime_eq hr2 α hr hα hn hμ hc₀).2.1
          ⟨a, ha0, rfl⟩
        rw [hm_deg] at hmp_full
        have hqr : q - 1 < q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]
          exact lt_mul_of_one_lt_left hq1_pos (by omega)
        omega
    let ψ : Fin (q ^ r - 1) → C := fun k ↦ ⟨(S ^ (k : ℕ)) c₀, hS_mem k.1 hc₀⟩
    have hψ_inj : Function.Injective ψ := by
      suffices h_le : ∀ k₁ k₂ : Fin (q ^ r - 1), k₁.1 ≤ k₂.1 → ψ k₁ = ψ k₂ → k₁ = k₂ by
        intro k₁ k₂ hk
        rcases le_total k₁.1 k₂.1 with h | h
        · exact h_le k₁ k₂ h hk
        · exact (h_le k₂ k₁ h hk.symm).symm
      intro k₁ k₂ hle hk
      by_cases heq : k₁ = k₂
      · exact heq
      exfalso
      have hlt : 0 < k₂.1 - k₁.1 := by omega
      have hlt_qr : k₂.1 - k₁.1 < q ^ r - 1 := by omega
      have hpow_eq : (S ^ (k₁ : ℕ)) ((S ^ (k₂.1 - k₁.1)) c₀) = (S ^ (k₁ : ℕ)) c₀ := by
        rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hle]
        exact (congrArg Subtype.val hk).symm
      have hfix : (S ^ (k₂.1 - k₁.1)) c₀ = c₀ := (S ^ (k₁ : ℕ)).injective hpow_eq
      obtain ⟨a, ha⟩ := (repunitPrime_nontrivial_stabilizer_iff hr2 α hr hα hn hμ hc₀).mp
        ⟨k₂.1 - k₁.1, hlt, hlt_qr, hfix⟩
      exact hnodeg a ha
    have hset : Finset.univ.filter (fun c : C ↦ rep c = ⟨constacyclicCycle γ₀ c₀, hsT⟩) =
        Finset.univ.image ψ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hrep_eq_iff, isRotated_constacyclicCycle_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hqr_pos : 0 < q ^ r - 1 := by
          rw [← repunit_mul_sub_one' q r]; exact Nat.mul_pos (by omega) hq1_pos
        let rem := k % (q ^ r - 1)
        refine ⟨⟨rem, Nat.mod_lt k hqr_pos⟩, Subtype.ext ?_⟩
        have hdiv : rem + (q ^ r - 1) * (k / (q ^ r - 1)) = k := by
          rw [add_comm]; exact Nat.div_add_mod k (q ^ r - 1)
        calc
          (S ^ rem) c₀ = ((S ^ rem) * (S ^ (q ^ r - 1)) ^ (k / (q ^ r - 1))) c₀ := by
              rw [hS_pow, one_pow, mul_one]
          _ = (S ^ (rem + (q ^ r - 1) * (k / (q ^ r - 1)))) c₀ := by
              rw [pow_add, pow_mul]
          _ = (S ^ k) c₀ := by rw [hdiv]
          _ = c.1 := hk
      · rintro ⟨k, rfl⟩
        exact ⟨k.1, rfl⟩
    rw [hset, Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_fin,
      ← repunit_mul_sub_one' q r]
  have hsum_val :
      (∑ s : T, (Finset.univ.filter (fun c : C ↦ rep c = s)).card) =
        1 + (q - 1) + Tfull.card * (n * (q - 1)) := by
    let f : List F → ℕ := fun s ↦
      if hs : s ∈ T then (Finset.univ.filter (fun c : C ↦ rep c = ⟨s, hs⟩)).card else 0
    have hsum_T : (∑ s : T, (Finset.univ.filter (fun c : C ↦ rep c = s)).card) =
        ∑ s ∈ T, f s := by
      rw [← Finset.sum_coe_sort T f]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [f, s.2]
    rw [hsum_T]
    have hs₀_not_full : s₀ ∉ Tfull := by
      rw [hT_part s₀ hs₀T]; simp
    have hs₁_not_full : s₁ ∉ Tfull := by
      rw [hT_part s₁ hs₁T]; simp
    have hT_eq : T = insert s₀ (insert s₁ Tfull) := by
      ext s
      simp only [Finset.mem_insert]
      constructor
      · intro hsT
        by_cases h0 : s = s₀
        · exact Or.inl h0
        · by_cases h1 : s = s₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ((hT_part s hsT).mpr ⟨h0, h1⟩))
      · rintro (rfl | rfl | hfull)
        · exact hs₀T
        · exact hs₁T
        · exact (Finset.mem_filter.mp hfull).1
    rw [hT_eq, Finset.sum_insert (by simp [hs₀_ne_s₁, hs₀_not_full]),
      Finset.sum_insert hs₁_not_full]
    have hf0 : f s₀ = 1 := by simp [f, hs₀T, hfib_zero]
    have hf1 : f s₁ = q - 1 := by simp [f, hs₁T, hfib_deg]
    have hffull : ∀ s ∈ Tfull, f s = n * (q - 1) := by
      intro s hs
      have hsT : s ∈ T := (Finset.mem_filter.mp hs).1
      simp [f, hsT, hfib_full s hs]
    rw [hf0, hf1, Finset.sum_congr rfl hffull, Finset.sum_const, smul_eq_mul]
    omega
  have hmul_eq : Tfull.card * (n * (q - 1)) = q ^ (n - r) - q := by
    have htot := hcard_C.symm.trans (hsum_fibers.trans hsum_val)
    omega
  have hTfull_eq : Tfull.card = M := by
    dsimp [M]
    rw [← hmul_eq, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) hq1_pos)]
  have hcard1 : T.card = M + 2 := by omega
  have hcard2 : T.card = q * ((q ^ (n - r - 1) - 1) / (q ^ r - 1)) + 2 := by
    have h_eq := (repunitPrime_orbit_count_eq hq hr2 hn).2.2
    change M + 2 = q * ((q ^ (n - r - 1) - 1) / (q ^ r - 1)) + 2 at h_eq
    omega
  have hsum_len :
      ∑ s ∈ T, (InformationTheory.minimalPeriod s + n - 1) =
        M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) := by
    have hs₀_not_full : s₀ ∉ Tfull := by
      rw [hT_part s₀ hs₀T]; simp
    have hs₁_not_full : s₁ ∉ Tfull := by
      rw [hT_part s₁ hs₁T]; simp
    have hT_eq : T = insert s₀ (insert s₁ Tfull) := by
      ext s
      simp only [Finset.mem_insert]
      constructor
      · intro hsT
        by_cases h0 : s = s₀
        · exact Or.inl h0
        · by_cases h1 : s = s₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ((hT_part s hsT).mpr ⟨h0, h1⟩))
      · rintro (rfl | rfl | hfull)
        · exact hs₀T
        · exact hs₁T
        · exact (Finset.mem_filter.mp hfull).1
    have hfull_term : ∀ s ∈ Tfull,
        InformationTheory.minimalPeriod s + n - 1 = q ^ r - 1 + n - 1 := by
      intro s hs
      have hsT : s ∈ T := (Finset.mem_filter.mp hs).1
      obtain ⟨c, _, rfl⟩ := hTsub s hsT
      have hlen_s : (constacyclicCycle γ₀ c).length = q ^ r - 1 := by
        rw [length_constacyclicCycle, hγ₀_ord, mul_comm]; exact repunit_mul_sub_one' q r
      have hne_s : constacyclicCycle γ₀ c ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [hlen_s]
        have h4 : 2 ^ 2 ≤ q ^ r :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
            (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
        omega
      rw [(isFullPeriod_iff_minimalPeriod_eq hne_s).mp (Finset.mem_filter.mp hs).2, hlen_s]
    rw [hT_eq, Finset.sum_insert (by simp [hs₀_ne_s₁, hs₀_not_full]),
      Finset.sum_insert hs₁_not_full, Finset.sum_congr rfl hfull_term, Finset.sum_const,
      smul_eq_mul, hs₀_mp, hs₁_mp, hTfull_eq]
    omega
  exact ⟨hcard1, hcard2, hsum_len⟩

/-- Existence of an exact constacyclic-orbit transversal `T` of `nonBinaryHammingCode F r α`. -/
theorem exists_repunitPrime_constacyclicOrbit_transversal
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [Finite K] {r : ℕ}
    [NeZero ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))]
    (α : Kˣ) (hr : Module.finrank F K = r) :
    ∃ T : Finset (List F),
      T.Nonempty ∧
      (∀ s ∈ T, ∃ c ∈ nonBinaryHammingCode F r α,
        s = constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c) ∧
      (∀ s₁ ∈ T, ∀ s₂ ∈ T, List.IsRotated s₁ s₂ → s₁ = s₂) ∧
      (∀ c ∈ nonBinaryHammingCode F r α, ∃ s ∈ T,
        List.IsRotated s (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c)) := by
  classical
  let γ₀ := nonBinaryHammingConstacyclicUnit F r α hr
  let C := nonBinaryHammingCode F r α
  let S : Setoid C :=
    { r := fun c₁ c₂ ↦ List.IsRotated (constacyclicCycle γ₀ c₁.1) (constacyclicCycle γ₀ c₂.1)
      iseqv := ⟨fun _ ↦ List.IsRotated.refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let T : Finset (List F) := Finset.univ.image fun q : Quotient S ↦ constacyclicCycle γ₀ q.out.1
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact ⟨constacyclicCycle γ₀ (Quotient.mk S ⟨0, C.zero_mem⟩).out.1,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro s hs
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨q.out.1, q.out.2, rfl⟩
  · intro s₁ hs₁ s₂ hs₂ hrot
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hs₂
    have hrel : S.r q₁.out q₂.out := hrot
    have hqeq : Quotient.mk S q₁.out = Quotient.mk S q₂.out := Quotient.sound hrel
    rw [Quotient.out_eq, Quotient.out_eq] at hqeq
    subst hqeq
    rfl
  · intro c hc
    let q := Quotient.mk S ⟨c, hc⟩
    refine ⟨constacyclicCycle γ₀ q.out.1, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    exact Quotient.exact (Quotient.out_eq q)

/-- **Repunit-prime Construction MC covering sequence**: for any exact constacyclic-orbit
transversal `T` of `nonBinaryHammingCode F r α` (`n = (q ^ r - 1) / (q - 1)` prime, `2 ≤ r`)
and any `CycleMergeChain` realizing the extended words of `T`, `mergedSequence chain` is an
`(n, 1)_q`-covering sequence whose length satisfies
`(mergedSequence chain).length ≤ M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) - ∑ i, |X_i|`. -/
theorem repunitPrime_mergedSequence_isCoveringSequence
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Finite K] {M' r : ℕ} [NeZero M']
    [NeZero ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))]
    (hr2 : 2 ≤ r) (α : Kˣ) (hr : Module.finrank F K = r)
    (hα : orderOf α = Fintype.card F ^ r - 1)
    (hn : Nat.Prime ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)))
    (chain : CycleMergeChain F M') (hS : mergedSequence chain ≠ [])
    {T : Finset (List F)}
    (hTsub : ∀ s ∈ T, ∃ c ∈ nonBinaryHammingCode F r α,
      s = constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c)
    (hTinj : ∀ s₁ ∈ T, ∀ s₂ ∈ T, List.IsRotated s₁ s₂ → s₁ = s₂)
    (hTorb : ∀ c ∈ nonBinaryHammingCode F r α, ∃ s ∈ T,
      List.IsRotated s (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) c))
    (hcov : ∀ s ∈ T, ∃ (i : Fin M') (ℓ : ℕ) (hper : HasPeriod s ℓ) (hℓc : ℓ ≤ s.length),
      chain.extWord i =
        extendedWord s ℓ ((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) hper.1 hℓc)
    (hbj : ∃ e : Fin M' ≃ T, ∀ i : Fin M',
      (chain.extWord i).length =
        InformationTheory.minimalPeriod (e i).1 +
          (Fintype.card F ^ r - 1) / (Fintype.card F - 1) - 1) :
    let q := Fintype.card F
    let n := (q ^ r - 1) / (q - 1)
    let M := (q ^ (n - r) - q) / (n * (q - 1))
    IsCoveringSequence (mergedSequence chain) n 1 ∧
      (mergedSequence chain).length ≤
        M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) -
          ∑ i : Fin M', (chain.overlap i).length := by
  intro q n M
  have hq : 1 < q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hγ₀_ord : orderOf (nonBinaryHammingConstacyclicUnit F r α hr) = q - 1 :=
    orderOf_nonBinaryHammingConstacyclicUnit α hr hα
  have hcsc_all : IsCoveringSequenceCode
      (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) ''
        (nonBinaryHammingCode F r α : Set (Fin n → F))) n (q ^ r - 1) 1 :=
    nonBinaryHammingCode_isCoveringSequenceCode hr2 α hr hα
  have hcsc_T : IsCoveringSequenceCode (T : Set (List F)) n (q ^ r - 1) 1 := by
    have hconst : IsConstacyclicCode (nonBinaryHammingConstacyclicUnit F r α hr)
        (nonBinaryHammingCode F r α) :=
      isConstacyclicCode_nonBinaryHammingCode α hr
    have hcov_rad : coveringRadius (nonBinaryHammingCode F r α : Set (Fin n → F)) ≤ 1 :=
      (coveringRadius_nonBinaryHammingCode hr2 α hr hα).le
    have hTsub' : (T : Set (List F)) ⊆
        constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) ''
          (nonBinaryHammingCode F r α : Set (Fin n → F)) := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := hTsub s hs
      exact ⟨c, hc, rfl⟩
    have hcsc' := isCoveringSequenceCode_of_isConstacyclicCode_orbits hconst hcov_rad hTsub' hTorb
    rwa [hγ₀_ord, mul_comm, repunit_mul_sub_one' q r] at hcsc'
  have hcs : IsCoveringSequence (mergedSequence chain) n 1 :=
    mergedSequence_isCoveringSequence chain hcsc_T (NeZero.pos n) hS hcov
  refine ⟨hcs, ?_⟩
  obtain ⟨_, _, hsum_len⟩ :=
    repunitPrime_constacyclicOrbit_card_eq hr2 α hr hα hn T hTsub hTinj hTorb
  change ∑ s ∈ T, (InformationTheory.minimalPeriod s + n - 1) =
    M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) at hsum_len
  obtain ⟨e, he⟩ := hbj
  have hcons := length_mergedSequence_add_sum_overlap chain
  have hsum_ext :
      (∑ i : Fin M', (chain.extWord i).length) =
        ∑ s ∈ T, (InformationTheory.minimalPeriod s + n - 1) := by
    calc
      (∑ i : Fin M', (chain.extWord i).length)
          = ∑ i : Fin M', (InformationTheory.minimalPeriod (e i).1 + n - 1) :=
        Finset.sum_congr rfl fun i _ ↦ he i
      _ = ∑ s : T, (InformationTheory.minimalPeriod s.1 + n - 1) :=
        Fintype.sum_equiv e _ (fun s : T ↦ InformationTheory.minimalPeriod s.1 + n - 1) fun _ ↦ rfl
      _ = ∑ s ∈ T, (InformationTheory.minimalPeriod s + n - 1) := by
        rw [Finset.sum_coe_sort T (fun s ↦ InformationTheory.minimalPeriod s + n - 1)]
  rw [hsum_ext, hsum_len] at hcons
  omega

/-- **Instantiation of a `CycleMergeChain` covering sequence on `nonBinaryHammingCode F r α`**
when `n = (q ^ r - 1) / (q - 1)` is a repunit prime (`2 ≤ r`): there exists a concrete
`CycleMergeChain F M'` with `M' = (q ^ (n - r) - q) / (n * (q - 1)) + 2` whose merged sequence is
an `(n, 1)_q`-covering sequence of length at most
`((q ^ (n - r) - q) / (n * (q - 1))) * (q ^ r - 1 + n - 1) + q + 2 * (n - 1)` (and at most
`q ^ (n - r) * (q / (q - 1))` whenever `q + 2 * (n - 1) ≤ (q ^ (n - r) - q) / (n * (q - 1))`).
-/
theorem exists_repunitPrime_cycleMergeChain_isCoveringSequence
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Finite K] {r : ℕ}
    [NeZero ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))]
    (hr2 : 2 ≤ r) (α : Kˣ) (hr : Module.finrank F K = r)
    (hα : orderOf α = Fintype.card F ^ r - 1)
    (hn : Nat.Prime ((Fintype.card F ^ r - 1) / (Fintype.card F - 1))) :
    let q := Fintype.card F
    let n := (q ^ r - 1) / (q - 1)
    let M := (q ^ (n - r) - q) / (n * (q - 1))
    ∃ (M' : ℕ) (_ : NeZero M') (chain : CycleMergeChain F M'),
      M' = M + 2 ∧
      IsCoveringSequence (mergedSequence chain) n 1 ∧
      (mergedSequence chain).length ≤ M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) ∧
      (q + 2 * (n - 1) ≤ M →
        ((mergedSequence chain).length : ℝ) ≤ (q : ℝ) ^ (n - r) * ((q : ℝ) / ((q : ℝ) - 1))) := by
  classical
  intro q n M
  obtain ⟨T, hTne, hTsub, hTinj, hTorb⟩ :=
    exists_repunitPrime_constacyclicOrbit_transversal α hr
  have hq : 1 < q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hn3 : 3 ≤ n := three_le_repunit' hq hr2
  have hγ₀_ord : orderOf (nonBinaryHammingConstacyclicUnit F r α hr) = q - 1 :=
    orderOf_nonBinaryHammingConstacyclicUnit α hr hα
  have : NeZero T.card := ⟨Finset.card_ne_zero.mpr hTne⟩
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hs_ne : ∀ s : T, s.1 ≠ [] := by
    intro ⟨s, hs⟩
    obtain ⟨c, _, rfl⟩ := hTsub s hs
    apply List.ne_nil_of_length_pos
    rw [length_constacyclicCycle, hγ₀_ord, mul_comm, repunit_mul_sub_one' q r]
    have h4 : 2 ^ 2 ≤ q ^ r :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr2).trans
        (Nat.pow_le_pow_left (by omega : 2 ≤ q) r)
    omega
  let ext : Fin T.card → List F := fun i ↦
    extendedWord (e i).1 (InformationTheory.minimalPeriod (e i).1) n
      (minimalPeriod_pos (hs_ne (e i))) (minimalPeriod_le (hs_ne (e i)))
  let chain : CycleMergeChain F T.card := trivialMergeChain ext
  have hS : mergedSequence chain ≠ [] := by
    apply mergedSequence_ne_nil_of_extendedWord chain (NeZero.pos n)
    refine ⟨⟨0, NeZero.pos T.card⟩, (e ⟨0, NeZero.pos T.card⟩).1,
      InformationTheory.minimalPeriod (e ⟨0, NeZero.pos T.card⟩).1,
      minimalPeriod_pos (hs_ne _), minimalPeriod_le (hs_ne _), rfl, by simp [chain]⟩
  have hcov : ∀ s ∈ T, ∃ (i : Fin T.card) (ℓ : ℕ) (hper : HasPeriod s ℓ) (hℓc : ℓ ≤ s.length),
      chain.extWord i = extendedWord s ℓ n hper.1 hℓc := by
    intro s hs
    refine ⟨e.symm ⟨s, hs⟩, InformationTheory.minimalPeriod s,
      hasPeriod_minimalPeriod (hs_ne ⟨s, hs⟩), minimalPeriod_le (hs_ne ⟨s, hs⟩), ?_⟩
    simp [chain, ext]
  have hbj : ∃ e' : Fin T.card ≃ T, ∀ i : Fin T.card,
      (chain.extWord i).length = InformationTheory.minimalPeriod (e' i).1 + n - 1 :=
    ⟨e, fun i ↦ by simp [chain, ext, length_extendedWord]⟩
  obtain ⟨hcard, _, _⟩ :=
    repunitPrime_constacyclicOrbit_card_eq hr2 α hr hα hn T hTsub hTinj hTorb
  obtain ⟨hcs, hlen_nat⟩ :=
    repunitPrime_mergedSequence_isCoveringSequence hr2 α hr hα hn chain hS hTsub hTinj hTorb
      hcov hbj
  have hsum0 : ∑ i : Fin T.card, (chain.overlap i).length = 0 := by simp [chain]
  rw [hsum0, Nat.sub_zero] at hlen_nat
  refine ⟨T.card, inferInstance, chain, hcard, hcs, hlen_nat, fun hthresh ↦ ?_⟩
  obtain ⟨hineq1, hineq2⟩ := repunitPrime_coveringSequence_length_le hq hr2 hn hthresh
  have hcast : ((mergedSequence chain).length : ℝ) ≤
      ((M * (q ^ r - 1 + n - 1) + q + 2 * (n - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlen_nat
  have hqr_ge1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have hn_ge1 : 1 ≤ n := by omega
  have hqrn_ge1 : 1 ≤ q ^ r - 1 + n := by omega
  push_cast [hqr_ge1, hn_ge1, hqrn_ge1] at hcast
  linarith

/-- Concrete non-vacuity witness for `exists_repunitPrime_cycleMergeChain_isCoveringSequence`
over `ZMod 3` with `r = 3` (`n = 13` prime, `K = GaloisField 3 3`): yields a concrete
`CycleMergeChain (ZMod 3) 2273` whose merged sequence is a `(13, 1)_3`-covering sequence of
length at most `2271 * 38 + 27 ≤ 3 ^ 10 * (3 / 2)`. -/
theorem repunitPrime_zmod_three_r_three_cycleMergeChain_witness :
    ∃ (M' : ℕ) (_ : NeZero M') (chain : CycleMergeChain (ZMod 3) M'),
      M' = 2273 ∧
      IsCoveringSequence (mergedSequence chain) 13 1 ∧
      (mergedSequence chain).length ≤ 2271 * 38 + 27 ∧
      ((mergedSequence chain).length : ℝ) ≤ (3 : ℝ) ^ 10 * ((3 : ℝ) / 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcardK : Nat.card (GaloisField 3 3) = 27 := GaloisField.card 3 3 (by decide)
  have hr : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 3)
    rw [hcardK, Nat.card_eq_fintype_card, ZMod.card] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 3) hc).symm
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 3)ˣ)
  have hα : orderOf α = Fintype.card (ZMod 3) ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, Nat.card_units, hcardK, ZMod.card]
    decide
  have hq3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hn13 : (Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1) = 13 := by
    rw [hq3]; decide
  have : NeZero ((Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1)) := by
    rw [hn13]; exact ⟨by decide⟩
  have hn : Nat.Prime ((Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1)) :=
    hn13.symm ▸ (by decide : Nat.Prime 13)
  obtain ⟨M', hM', chain, hM'eq, hcs, hlen_nat, hlen_real⟩ :=
    exists_repunitPrime_cycleMergeChain_isCoveringSequence (by decide : 2 ≤ 3) α hr hα hn
  have hthresh : Fintype.card (ZMod 3) +
      2 * ((Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1) - 1) ≤
      (Fintype.card (ZMod 3) ^
          ((Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1) - 3) -
        Fintype.card (ZMod 3)) /
        (((Fintype.card (ZMod 3) ^ 3 - 1) / (Fintype.card (ZMod 3) - 1)) *
          (Fintype.card (ZMod 3) - 1)) := by
    rw [hn13, hq3]; decide
  have hreal := hlen_real hthresh
  rw [hq3] at hreal
  norm_num at hM'eq hlen_nat
  rw [hn13] at hcs
  refine ⟨M', hM', chain, hM'eq, hcs, hlen_nat, ?_⟩
  norm_num at hreal ⊢
  exact hreal

end RepunitPrimeBridge

end Papers.arxiv_2607_14840

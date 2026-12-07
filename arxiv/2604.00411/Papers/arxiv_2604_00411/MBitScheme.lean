module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00411.Preliminaries

import Papers.arxiv_2604_00411.BinaryScheme
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Single-Key Ring-Based itED-PIR for $m$-Bit Databases

This module formalizes Appendix A (`arxiv_ver.tex:847-972`) of Ke, Zhang, Wang, and
Wang (`arXiv:2604.00411v1`), generalizing the single-key ring-based itED-PIR construction over
`ZMod (p ^ τ)` from binary databases to `m`-bit database entries `Fin m → Bool`:

1. **Bit-string encoding and decoding**: `bitsToNat`, `bitsToZMod`, and `zmodToBits`,
   converting between `Fin m → Bool` and `ZMod (p ^ τ)` via little-endian binary representation
   and verifying injectivity and round-trip inversion whenever `2 ^ m ≤ p ^ τ`.
2. **Construction**: `mBitRingEDPIR m dpf`, the `ℓ`-server
   single-DPF-key itED-PIR scheme for `m`-bit entries over `ZMod (p ^ τ)`.
3. **Correctness**: `mBitRingEDPIR_isCorrect`, proving correctness
   whenever `1 ≤ τ`, `2 ^ m ≤ p ^ τ`, and `dpf.IsCorrect`.
4. **Privacy**: `mBitRingEDPIR_isPerfectPrivate`,
   `mBitRingEDPIR_isStatisticallyPrivateWith`, and `mBitRingEDPIR_isStatisticallyPrivate`.
5. **Verifiability**:
   `mBitRingEDPIR_offset_falseAcceptance_le` bounding the false-acceptance probability under fixed
   non-zero offsets by `(2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹`,
   `mBitRingEDPIR_isVerifiable_of_perfectPrivate` establishing
   `(t, (2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiability under perfect `t`-privacy, and
   `mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith` establishing
   `(t, (2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹ + δ lam)`-verifiability under statistical
   `t`-privacy.

## Main declarations

- `Papers.arxiv_2604_00411.bitsToNat`, `bitsToNat_lt_two_pow`, `bitsToNat_injective`
- `Papers.arxiv_2604_00411.bitsToZMod`, `val_bitsToZMod`, `bitsToZMod_injective`
- `Papers.arxiv_2604_00411.zmodToBits`, `zmodToBits_bitsToZMod`, `zmodToBits_eq_some_iff`
- `Papers.arxiv_2604_00411.mBitRingEDPIR`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isCorrect`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isPerfectPrivate`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isStatisticallyPrivateWith`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isStatisticallyPrivate`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_offset_falseAcceptance_le`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isVerifiable_of_perfectPrivate`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith`

## Source correspondence

- `arxiv_ver.tex` (Appendix A, Fig. 4, Theorems 5–7, Lemma 2).

## Formalization Notes

- In Fig. 4 (`arxiv_ver.tex:892`) and Lemma 2 (`arxiv_ver.tex:925`), the compiled paper
  writes `{0,1}` in the reconstruction check and lemma display where `{0,1}^m` is
  intended (matching the proof body). `mBitRingEDPIR` and `mBitRingEDPIR_offset_falseAcceptance_le`
  use the `m`-bit verification set decoded via `zmodToBits`.
- Theorem 5 (`arxiv_ver.tex:906-908`) omits the embedding bound `2 ^ m ≤ p ^ τ` required for
  `m`-bit strings to embed injectively into `ZMod (p ^ τ)` (if `p ^ τ < 2 ^ m`, distinct entries
  collide modulo `p ^ τ`); `mBitRingEDPIR_isCorrect` assumes `hm : 2 ^ m ≤ p ^ τ`.
- In the proof of Lemma 2 (`arxiv_ver.tex:957-960`), the paper asserts that for each
  target `x̂_α ≠ x_α`, the constraint `Δ = β · (x̂_α - x_α)` has at most one solution
  `β ∈ (ZMod (p ^ τ))ˣ`. When `τ ≥ 2`, zero divisors exist and a single nonzero `Δ` divisible
  by `p ^ k` can yield `p ^ k > 1` solutions `β` for a fixed `x̂_α - x_α`. The stated total bound
  `(2 ^ m - 1) / (p ^ τ - p ^ (τ - 1))` remains valid via the `p`-adic stabilizer and multiple
  counting argument proved here.
- Theorem 7 (`arxiv_ver.tex:965-967`) is separated into exact verifiability under perfect
  `t`-privacy (`mBitRingEDPIR_isVerifiable_of_perfectPrivate`) and statistical verifiability with
  additive distance `δ(λ)` (`mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith`).
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2604_00411

/-! ### Bit-String Encoding and Decoding -/

section BitEncoding

/-- Natural-number encoding of an `m`-bit string `b : Fin m → Bool` via little-endian binary
expansion `∑ i : Fin m, if b i then 2 ^ (i : ℕ) else 0`. -/
@[expose] def bitsToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ (i : ℕ) else 0

/-- Definitional unfolding of `bitsToNat`. -/
theorem bitsToNat_def {m : ℕ} (b : Fin m → Bool) :
    bitsToNat b = ∑ i : Fin m, if b i then 2 ^ (i : ℕ) else 0 := rfl

private lemma sum_fin_two_pow_eq (m : ℕ) :
    ∑ i : Fin m, 2 ^ (i : ℕ) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Every `m`-bit string encodes to a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt_two_pow {m : ℕ} (b : Fin m → Bool) : bitsToNat b < 2 ^ m := by
  rw [bitsToNat_def]
  have hle : ∑ i : Fin m, (if b i then 2 ^ (i : ℕ) else 0) ≤ ∑ i : Fin m, 2 ^ (i : ℕ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> simp
  rw [sum_fin_two_pow_eq] at hle
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

private lemma bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = Nat.bit (b 0) (bitsToNat fun j : Fin m ↦ b j.succ) := by
  rw [bitsToNat_def, Fin.sum_univ_succ, Nat.bit_val]
  have htail : ∑ i : Fin m, (if b i.succ then 2 ^ (i.succ : ℕ) else 0) =
      2 * bitsToNat (fun j : Fin m ↦ b j.succ) := by
    rw [bitsToNat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [Fin.val_succ, pow_succ']
  rw [htail, Fin.val_zero, pow_zero]
  cases b 0 <;> simp [add_comm]

/-- Extracting bit `i` of `bitsToNat b` recovers `b i`. -/
@[simp]
theorem testBit_bitsToNat {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    (bitsToNat b).testBit (i : ℕ) = b i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Nat.testBit_bit_succ, ih]

/-- Decoding the low `m` bits of any `k < 2 ^ m` and re-encoding via `bitsToNat` recovers `k`. -/
theorem bitsToNat_testBit {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (fun i : Fin m ↦ k.testBit (i : ℕ)) = k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [bitsToNat_def]
  | succ m ih =>
    have hk2 : k / 2 < 2 ^ m := by
      rw [pow_succ'] at hk
      omega
    have hbit : k = Nat.bit (k.testBit 0) (k / 2) := by
      rw [Nat.bit_val, Nat.testBit_zero]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      rcases hmod with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega
    have hsub : (fun j : Fin m ↦ k.testBit (j.succ : ℕ)) =
        (fun j : Fin m ↦ (k / 2).testBit (j : ℕ)) := by
      ext j
      rw [Fin.val_succ, Nat.testBit_succ]
    rw [bitsToNat_succ, hsub, ih hk2]
    exact hbit.symm

/-- `bitsToNat` is injective on `Fin m → Bool`. -/
theorem bitsToNat_injective {m : ℕ} : Function.Injective (bitsToNat (m := m)) := by
  intro b₁ b₂ h
  ext i
  rw [← testBit_bitsToNat b₁ i, ← testBit_bitsToNat b₂ i, h]

/-- Ring encoding of an `m`-bit string `b : Fin m → Bool` in `ZMod (p ^ τ)`. -/
@[expose] def bitsToZMod (p τ : ℕ) {m : ℕ} (b : Fin m → Bool) : ZMod (p ^ τ) :=
  (bitsToNat b : ZMod (p ^ τ))

/-- Definitional unfolding of `bitsToZMod`. -/
theorem bitsToZMod_def (p τ : ℕ) {m : ℕ} (b : Fin m → Bool) :
    bitsToZMod p τ b = (bitsToNat b : ZMod (p ^ τ)) := rfl

/-- When `2 ^ m ≤ p ^ τ`, `(bitsToZMod p τ b).val` equals `bitsToNat b`. -/
theorem val_bitsToZMod {p τ m : ℕ} (hm : 2 ^ m ≤ p ^ τ) (b : Fin m → Bool) :
    (bitsToZMod p τ b).val = bitsToNat b := by
  rw [bitsToZMod_def]
  exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (bitsToNat_lt_two_pow b) hm)

/-- When `2 ^ m ≤ p ^ τ`, `bitsToZMod p τ` is injective on `Fin m → Bool`. -/
theorem bitsToZMod_injective {p τ m : ℕ} (hm : 2 ^ m ≤ p ^ τ) :
    Function.Injective (bitsToZMod p τ (m := m)) := by
  intro b₁ b₂ h
  apply bitsToNat_injective
  rw [← val_bitsToZMod hm b₁, ← val_bitsToZMod hm b₂, h]

/-- Partial decoding from `ZMod (p ^ τ)` to `Option (Fin m → Bool)`: returns `some b` when
`u.val < 2 ^ m` (with `b i = u.val.testBit i`) and `none` (`⊥`) otherwise. -/
@[expose] def zmodToBits {p τ : ℕ} (m : ℕ) (u : ZMod (p ^ τ)) : Option (Fin m → Bool) :=
  if u.val < 2 ^ m then some (fun i : Fin m ↦ u.val.testBit (i : ℕ)) else none

/-- Definitional unfolding of `zmodToBits`. -/
theorem zmodToBits_def {p τ : ℕ} (m : ℕ) (u : ZMod (p ^ τ)) :
    zmodToBits m u =
      if u.val < 2 ^ m then some (fun i : Fin m ↦ u.val.testBit (i : ℕ)) else none := rfl

/-- When `2 ^ m ≤ p ^ τ`, `zmodToBits m (bitsToZMod p τ b)` recovers `some b`. -/
theorem zmodToBits_bitsToZMod {p τ m : ℕ} (hm : 2 ^ m ≤ p ^ τ) (b : Fin m → Bool) :
    zmodToBits m (bitsToZMod p τ b) = some b := by
  rw [zmodToBits_def, val_bitsToZMod hm b]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (bitsToNat_lt_two_pow b) h]
  congr 1
  ext i
  exact testBit_bitsToNat b i

/-- When `2 ^ m ≤ p ^ τ`, `zmodToBits m u = some b` if and only if `u = bitsToZMod p τ b`. -/
theorem zmodToBits_eq_some_iff {p τ m : ℕ} (hm : 2 ^ m ≤ p ^ τ) (u : ZMod (p ^ τ))
    (b : Fin m → Bool) :
    zmodToBits m u = some b ↔ u = bitsToZMod p τ b := by
  constructor
  · intro h
    rw [zmodToBits_def] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq] at h
    have hnat : bitsToNat b = u.val := by
      rw [← h]
      exact bitsToNat_testBit hlt
    have hpos : 0 < p ^ τ := lt_of_lt_of_le (Nat.two_pow_pos m) hm
    have : NeZero (p ^ τ) := ⟨Nat.ne_of_gt hpos⟩
    rw [bitsToZMod_def, hnat, ZMod.natCast_zmod_val]
  · rintro rfl
    exact zmodToBits_bitsToZMod hm b

/-- `zmodToBits m u = none` if and only if `2 ^ m ≤ u.val`. -/
theorem zmodToBits_eq_none_iff {p τ m : ℕ} (u : ZMod (p ^ τ)) :
    zmodToBits m u = none ↔ 2 ^ m ≤ u.val := by
  rw [zmodToBits_def]
  split_ifs with hlt
  · simp [not_le_of_gt hlt]
  · simp [not_lt.mp hlt]

/-- When `2 ^ m ≤ p ^ τ`, `zmodToBits m u ≠ none` if and only if `u` encodes an `m`-bit string. -/
theorem zmodToBits_ne_none_iff_exists {p τ m : ℕ} (hm : 2 ^ m ≤ p ^ τ) (u : ZMod (p ^ τ)) :
    zmodToBits m u ≠ none ↔ ∃ b : Fin m → Bool, u = bitsToZMod p τ b := by
  constructor
  · intro hne
    rw [ne_eq, zmodToBits_eq_none_iff, not_le] at hne
    refine ⟨fun i : Fin m ↦ u.val.testBit (i : ℕ), ?_⟩
    have hpos : 0 < p ^ τ := lt_of_lt_of_le (Nat.two_pow_pos m) hm
    have : NeZero (p ^ τ) := ⟨Nat.ne_of_gt hpos⟩
    rw [bitsToZMod_def, bitsToNat_testBit hne, ZMod.natCast_zmod_val]
  · rintro ⟨b, rfl⟩
    rw [zmodToBits_bitsToZMod hm b]
    simp

end BitEncoding

/-! ### Generalized Single-Key Ring-Based itED-PIR Construction (Fig. 4) -/

section Construction

private lemma mBit_mem_dpf_support_of_mem_bind_pure {ℓ n : ℕ} {G Key Aux : Type*}
    {μ : PMF Aux} {f : Aux → Fin n → G} {dpf : ItDPFScheme ℓ n G Key} {lam : ℕ}
    {p : (Fin ℓ → Key) × Aux}
    (hp : p ∈ (μ.bind fun β ↦ (dpf.gen lam (f β)).bind fun k ↦ PMF.pure (k, β)).support) :
    p.1 ∈ (dpf.gen lam (f p.2)).support := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨β, _, k, hk, rfl⟩ := hp
  exact hk

/-- Generalized single-key `ℓ`-server itED-PIR scheme `Γ' = (Que, Ans, Rec)` for `m`-bit
databases over the residue ring `ZMod (p ^ τ)` constructed from an itDPF scheme `dpf` with
output group `(ZMod (p ^ τ), +)` (Fig. 4). -/
@[expose] noncomputable def mBitRingEDPIR {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) :
    ItEDPIRScheme ℓ n (Fin m → Bool) Key (ZMod (p ^ τ)) (ZMod (p ^ τ))ˣ where
  que lam α :=
    (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
        PMF.pure (k, β)
  ans x q j :=
    ∑ i : Fin n, bitsToZMod p τ (x i) * dpf.eval j q i
  reconstruct a β :=
    let rAgg : ZMod (p ^ τ) := ∑ j : Fin ℓ, a j
    let u : ZMod (p ^ τ) := (β⁻¹ : (ZMod (p ^ τ))ˣ) * rAgg
    zmodToBits m u
  encodeQuery := dpf.encodeKey
  encodeQuery_injective := dpf.encodeKey_injective
  encodeAns := zmodEncode (p ^ τ)
  encodeAns_injective := zmodEncode_injective (p ^ τ)
  queryBitLen_bdd lam := by
    rcases dpf.keyBitLen_bdd lam with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro m ⟨α, q, j, hq, rfl⟩
    exact hB ⟨pointFunction n α (q.2 : ZMod (p ^ τ)), q.1, j,
      mBit_mem_dpf_support_of_mem_bind_pure hq, rfl⟩
  ansBitLen_bdd lam := by
    refine ⟨Nat.clog 2 (p ^ τ), ?_⟩
    rintro m ⟨x, α, q, j, _, rfl⟩
    simp [zmodEncode_length]

/-- Unfolding lemma for `(mBitRingEDPIR m dpf).que`. -/
@[simp]
theorem mBitRingEDPIR_que {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) :
    (mBitRingEDPIR m dpf).que lam α =
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
          PMF.pure (k, β) := rfl

/-- Unfolding lemma for `(mBitRingEDPIR m dpf).ans`. -/
@[simp]
theorem mBitRingEDPIR_ans {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (x : Fin n → (Fin m → Bool)) (q : Key)
    (j : Fin ℓ) :
    (mBitRingEDPIR m dpf).ans x q j =
      ∑ i : Fin n, bitsToZMod p τ (x i) * dpf.eval j q i := rfl

/-- Unfolding lemma for `(mBitRingEDPIR m dpf).reconstruct`. -/
@[simp]
theorem mBitRingEDPIR_reconstruct {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (a : Fin ℓ → ZMod (p ^ τ))
    (β : (ZMod (p ^ τ))ˣ) :
    (mBitRingEDPIR m dpf).reconstruct a β =
      zmodToBits m (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, a j) := rfl

/-- Unfolding lemma for `(mBitRingEDPIR m dpf).encodeQuery`. -/
@[simp]
theorem mBitRingEDPIR_encodeQuery {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (q : Key) :
    (mBitRingEDPIR m dpf).encodeQuery q = dpf.encodeKey q := rfl

/-- Unfolding lemma for `(mBitRingEDPIR m dpf).encodeAns`. -/
@[simp]
theorem mBitRingEDPIR_encodeAns {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (a : ZMod (p ^ τ)) :
    (mBitRingEDPIR m dpf).encodeAns a = zmodEncode (p ^ τ) a := rfl

/-- Per-server query bit-length in `mBitRingEDPIR m dpf` is bounded by `dpf.keyBitLen lam`. -/
theorem mBitRingEDPIR_queryBitLen_le {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ) :
    (mBitRingEDPIR m dpf).queryBitLen lam α j ≤ dpf.keyBitLen lam := by
  apply csSup_le'
  rintro k ⟨q, hq, rfl⟩
  exact dpf.encodeKey_length_le_keyBitLen lam α (q.2 : ZMod (p ^ τ)) q.1 j
    (mBit_mem_dpf_support_of_mem_bind_pure hq)

/-- Per-server query bit-length in `mBitRingEDPIR m dpf` equals `dpf.keyBitLen lam` when every
key generated for `(lam, α, j)` has constant encoded bit-length `dpf.keyBitLen lam`. -/
theorem mBitRingEDPIR_queryBitLen {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (α : Fin n) (j : Fin ℓ)
    (hconst : ∀ (β : (ZMod (p ^ τ))ˣ) (k : Fin ℓ → Key),
      k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support →
        (dpf.encodeKey (k j)).length = dpf.keyBitLen lam) :
    (mBitRingEDPIR m dpf).queryBitLen lam α j = dpf.keyBitLen lam := by
  rcases ((mBitRingEDPIR m dpf).que lam α).support_nonempty with ⟨q₀, hq₀⟩
  have hk₀ := mBit_mem_dpf_support_of_mem_bind_pure hq₀
  have hmem : dpf.keyBitLen lam ∈
      { k : ℕ | ∃ q ∈ ((mBitRingEDPIR m dpf).que lam α).support,
        k = ((mBitRingEDPIR m dpf).encodeQuery (q.1 j)).length } :=
    ⟨q₀, hq₀, (hconst q₀.2 q₀.1 hk₀).symm⟩
  exact le_antisymm (mBitRingEDPIR_queryBitLen_le m dpf lam α j)
    (le_csSup ((mBitRingEDPIR m dpf).queryBitLen_local_bdd lam α j) hmem)

/-- Per-server answer bit-length in `mBitRingEDPIR m dpf` equals `Nat.clog 2 (p ^ τ)`. -/
@[simp]
theorem mBitRingEDPIR_ansBitLen {ℓ n p τ : ℕ} [Fact p.Prime] {Key : Type*} (m : ℕ)
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (lam : ℕ) (x : Fin n → (Fin m → Bool))
    (α : Fin n) (j : Fin ℓ) :
    (mBitRingEDPIR m dpf).ansBitLen lam x α j = Nat.clog 2 (p ^ τ) := by
  rcases ((mBitRingEDPIR m dpf).que lam α).support_nonempty with ⟨q₀, hq₀⟩
  have hmem : Nat.clog 2 (p ^ τ) ∈
      { k : ℕ | ∃ q ∈ (mBitRingEDPIR m dpf).que lam α |>.support,
        k = ((mBitRingEDPIR m dpf).encodeAns ((mBitRingEDPIR m dpf).ans x (q.1 j) j)).length } :=
    ⟨q₀, hq₀, by simp only [mBitRingEDPIR_encodeAns, zmodEncode_length]⟩
  refine le_antisymm ?_ (le_csSup ((mBitRingEDPIR m dpf).ansBitLen_local_bdd lam x α j) hmem)
  apply csSup_le'
  rintro k ⟨q, _, rfl⟩
  simp only [mBitRingEDPIR_encodeAns, zmodEncode_length]
  exact le_refl _

end Construction

/-! ### Correctness (Theorem 5) -/

section Correctness

/-- When `dpf` is correct and `k` lies in the support of `dpf.gen lam (pointFunction n α β)`,
the sum of honest server responses equals `β * bitsToZMod p τ (x α)`. -/
theorem mBitRingEDPIR_honest_agg {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → (Fin m → Bool)) (α : Fin n) (β : (ZMod (p ^ τ))ˣ)
    (k : Fin ℓ → Key) (hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support) :
    ∑ j : Fin ℓ, (mBitRingEDPIR m dpf).ans x (k j) j =
      (β : ZMod (p ^ τ)) * bitsToZMod p τ (x α) := by
  calc ∑ j : Fin ℓ, (mBitRingEDPIR m dpf).ans x (k j) j
      = ∑ j : Fin ℓ, ∑ i : Fin n, bitsToZMod p τ (x i) * dpf.eval j (k j) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mBitRingEDPIR_ans]
    _ = ∑ i : Fin n, ∑ j : Fin ℓ, bitsToZMod p τ (x i) * dpf.eval j (k j) i := Finset.sum_comm
    _ = ∑ i : Fin n, bitsToZMod p τ (x i) * ∑ j : Fin ℓ, dpf.eval j (k j) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ i : Fin n, bitsToZMod p τ (x i) * pointFunction n α (β : ZMod (p ^ τ)) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcorr lam α (β : ZMod (p ^ τ)) k hk i]
    _ = bitsToZMod p τ (x α) * (β : ZMod (p ^ τ)) := by
        rw [Finset.sum_eq_single α]
        · simp [pointFunction_self]
        · intro i _ hi
          simp [pointFunction_of_ne n _ hi]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ α))
    _ = (β : ZMod (p ^ τ)) * bitsToZMod p τ (x α) := mul_comm _ _

/-- **Theorem 5**: For `1 ≤ τ` and `2 ^ m ≤ p ^ τ`, the generalized
`m`-bit scheme `mBitRingEDPIR m dpf` is correct whenever `dpf` is correct. -/
theorem mBitRingEDPIR_isCorrect {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hm : 2 ^ m ≤ p ^ τ)
    (hcorr : dpf.IsCorrect) :
    (mBitRingEDPIR m dpf).IsCorrect := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  intro lam x α qaux hqaux
  rcases qaux with ⟨k, β⟩
  simp only [mBitRingEDPIR_que, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hqaux
  obtain ⟨β', _, k', hk', rfl, rfl⟩ := hqaux
  have hagg := mBitRingEDPIR_honest_agg hcorr lam x α β k hk'
  have hu : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) *
      ∑ j : Fin ℓ, (mBitRingEDPIR m dpf).ans x (k j) j =
      bitsToZMod p τ (x α) := by
    rw [hagg, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [mBitRingEDPIR_reconstruct, hu]
  exact zmodToBits_bitsToZMod hm (x α)

end Correctness

/-! ### Privacy (Theorem 6) -/

section Privacy

/-- The `T`-coalition query marginal of `mBitRingEDPIR m dpf` is the mixture of
`dpf.genMarginal` over `β ← PMF.uniformFintype (ZMod (p ^ τ))ˣ`. -/
theorem mBitRingEDPIR_queMarginal_eq_genMarginal {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (T : Finset (Fin ℓ)) (lam : ℕ) (α : Fin n) :
    (mBitRingEDPIR m dpf).queMarginal T lam α =
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        dpf.genMarginal T lam (pointFunction n α (β : ZMod (p ^ τ))) := by
  simp only [ItEDPIRScheme.queMarginal_def, mBitRingEDPIR_que, ItDPFScheme.genMarginal_def,
    PMF.map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **Theorem 6 (perfect privacy)**: `mBitRingEDPIR m dpf` is perfectly
`t`-private whenever `dpf` is perfectly `t`-private. -/
theorem mBitRingEDPIR_isPerfectPrivate {ℓ n m p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hpriv : dpf.IsPerfectPrivate t) :
    (mBitRingEDPIR m dpf).IsPerfectPrivate t := by
  intro lam α₀ α₁ T hT
  rw [mBitRingEDPIR_queMarginal_eq_genMarginal, mBitRingEDPIR_queMarginal_eq_genMarginal]
  congr 1
  funext β
  exact hpriv lam α₀ α₁ (β : ZMod (p ^ τ)) (β : ZMod (p ^ τ)) T hT

/-- **Theorem 6 (quantitative statistical privacy)**: if `dpf` is
statistically `t`-private with distance bound `δ`, then `mBitRingEDPIR m dpf` is statistically
`t`-private with the same bound `δ`. -/
theorem mBitRingEDPIR_isStatisticallyPrivateWith {ℓ n m p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} {δ : ℕ → ℝ}
    (hpriv : dpf.IsStatisticallyPrivateWith t δ) :
    (mBitRingEDPIR m dpf).IsStatisticallyPrivateWith t δ := by
  intro lam α₀ α₁ T hT
  have h := ringEDPIR_isStatisticallyPrivateWith hpriv lam α₀ α₁ T hT
  rw [ringEDPIR_queMarginal_eq_genMarginal, ringEDPIR_queMarginal_eq_genMarginal] at h
  rw [mBitRingEDPIR_queMarginal_eq_genMarginal, mBitRingEDPIR_queMarginal_eq_genMarginal]
  exact h

/-- **Theorem 6 (statistical privacy)**: `mBitRingEDPIR m dpf` is
statistically `t`-private whenever `dpf` is statistically `t`-private. -/
theorem mBitRingEDPIR_isStatisticallyPrivate {ℓ n m p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key}
    (hpriv : dpf.IsStatisticallyPrivate t) :
    (mBitRingEDPIR m dpf).IsStatisticallyPrivate t := by
  obtain ⟨δ, hneg, hstat⟩ := hpriv
  exact ⟨δ, hneg, mBitRingEDPIR_isStatisticallyPrivateWith hstat⟩

end Privacy

/-! ### Verifiability (Lemma 2 & Theorem 7) -/

section Verifiability

private lemma mBitRingEDPIR_false_accept_iff {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (hm : 2 ^ m ≤ p ^ τ) (b : Fin m → Bool)
    (β : (ZMod (p ^ τ))ˣ) (a' : Fin ℓ → ZMod (p ^ τ)) (Δ : ZMod (p ^ τ))
    (hsum : ∑ j : Fin ℓ, a' j = (β : ZMod (p ^ τ)) * bitsToZMod p τ b + Δ) :
    ((mBitRingEDPIR m dpf).reconstruct a' β ≠ some b ∧
        (mBitRingEDPIR m dpf).reconstruct a' β ≠ none) ↔
      (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ b ∧
        ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
          bitsToZMod p τ y - bitsToZMod p τ b) := by
  have hu : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, a' j =
      bitsToZMod p τ b + ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ := by
    rw [hsum, mul_add, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [mBitRingEDPIR_reconstruct, hu]
  constructor
  · rintro ⟨hne, hnot_none⟩
    obtain ⟨y, hy⟩ := (zmodToBits_ne_none_iff_exists hm _).mp hnot_none
    have hy_ne : y ≠ b := by
      intro hyb
      apply hne
      rw [hy, hyb]
      exact zmodToBits_bitsToZMod hm b
    have hdiff : ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
        bitsToZMod p τ y - bitsToZMod p τ b := by
      rw [← hy]
      ring
    have hΔ : Δ ≠ 0 := by
      intro hΔ0
      rw [hΔ0, mul_zero] at hdiff
      exact hy_ne (bitsToZMod_injective hm (sub_eq_zero.mp hdiff.symm))
    exact ⟨hΔ, y, hy_ne, hdiff⟩
  · rintro ⟨_, y, hy_ne, hdiff⟩
    have hueq : bitsToZMod p τ b + ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
        bitsToZMod p τ y := by
      rw [hdiff]
      ring
    rw [hueq, zmodToBits_bitsToZMod hm y]
    refine ⟨?_, by simp⟩
    intro hsome
    exact hy_ne (Option.some.inj hsome)

private lemma card_stabilizer_zmod_prime_pow_le {p τ k : ℕ} [Fact p.Prime] (hτ : 1 ≤ τ)
    (hk : k < τ) (w : (ZMod (p ^ τ))ˣ) :
    (Finset.univ.filter fun u : (ZMod (p ^ τ))ˣ ↦
      (u : ZMod (p ^ τ)) * ((p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))) =
        (p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))).card ≤ p ^ k := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  have : NeZero (p ^ τ) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hgt1)⟩
  let S := Finset.univ.filter fun u : (ZMod (p ^ τ))ˣ ↦
    (u : ZMod (p ^ τ)) * ((p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))) =
      (p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))
  have hdvd : ∀ u ∈ S, p ^ (τ - k) ∣ ((u : ZMod (p ^ τ)).val - 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hmul : (u : ZMod (p ^ τ)) * (p : ZMod (p ^ τ)) ^ k = (p : ZMod (p ^ τ)) ^ k := by
      calc (u : ZMod (p ^ τ)) * (p : ZMod (p ^ τ)) ^ k
          = ((u : ZMod (p ^ τ)) * ((p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ)))) *
              ((w⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) := by
            rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
        _ = ((p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))) *
              ((w⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) := by rw [hu.2]
        _ = (p : ZMod (p ^ τ)) ^ k := by rw [mul_assoc, Units.mul_inv, mul_one]
    have hu_pos : 1 ≤ (u : ZMod (p ^ τ)).val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ τ)), h0]; simp)
    have hzero : ((((u : ZMod (p ^ τ)).val - 1) * p ^ k : ℕ) : ZMod (p ^ τ)) = 0 := by
      have hadd :
          ((u : ZMod (p ^ τ)).val - 1) * p ^ k + p ^ k = (u : ZMod (p ^ τ)).val * p ^ k := by
        calc ((u : ZMod (p ^ τ)).val - 1) * p ^ k + p ^ k =
              ((u : ZMod (p ^ τ)).val - 1 + 1) * p ^ k := by ring
          _ = (u : ZMod (p ^ τ)).val * p ^ k := by rw [Nat.sub_add_cancel hu_pos]
      have hcast : ((((u : ZMod (p ^ τ)).val - 1) * p ^ k : ℕ) : ZMod (p ^ τ)) +
          (p : ZMod (p ^ τ)) ^ k = (p : ZMod (p ^ τ)) ^ k := by
        calc ((((u : ZMod (p ^ τ)).val - 1) * p ^ k : ℕ) : ZMod (p ^ τ)) +
              (p : ZMod (p ^ τ)) ^ k
            = (((((u : ZMod (p ^ τ)).val - 1) * p ^ k + p ^ k : ℕ)) : ZMod (p ^ τ)) := by
              push_cast; rfl
          _ = (((u : ZMod (p ^ τ)).val * p ^ k : ℕ) : ZMod (p ^ τ)) := by rw [hadd]
          _ = (u : ZMod (p ^ τ)) * (p : ZMod (p ^ τ)) ^ k := by
            push_cast; rw [ZMod.natCast_zmod_val]
          _ = (p : ZMod (p ^ τ)) ^ k := hmul
      simpa using hcast
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hpow : p ^ τ = p ^ (τ - k) * p ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    rw (occs := [1]) [hpow] at hzero
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k)).mp hzero
  have hdiv_lt : ∀ u : (ZMod (p ^ τ))ˣ, (u : ZMod (p ^ τ)).val / p ^ (τ - k) < p ^ k := by
    intro u
    refine Nat.div_lt_of_lt_mul ?_
    calc (u : ZMod (p ^ τ)).val < p ^ τ := ZMod.val_lt (u : ZMod (p ^ τ))
      _ = p ^ (k + (τ - k)) := by congr 1; omega
      _ = p ^ (τ - k) * p ^ k := by rw [pow_add, mul_comm]
  let g : (ZMod (p ^ τ))ˣ → Fin (p ^ k) := fun u ↦ ⟨(u : ZMod (p ^ τ)).val / p ^ (τ - k), hdiv_lt u⟩
  have hinj : Set.InjOn g S := by
    intro u₁ hu₁ u₂ hu₂ hgeq
    have hq : (u₁ : ZMod (p ^ τ)).val / p ^ (τ - k) =
        (u₂ : ZMod (p ^ τ)).val / p ^ (τ - k) := congrArg Fin.val hgeq
    have hgt1_sub : 1 < p ^ (τ - k) := Nat.one_lt_pow (by omega) hp.one_lt
    have hval_eq : ∀ u ∈ S,
        (u : ZMod (p ^ τ)).val = p ^ (τ - k) * ((u : ZMod (p ^ τ)).val / p ^ (τ - k)) + 1 := by
      intro u hu
      have hu_pos : 1 ≤ (u : ZMod (p ^ τ)).val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ τ)), h0]; simp)
      obtain ⟨q, hq_mul⟩ := hdvd u hu
      have hu_repr : (u : ZMod (p ^ τ)).val = p ^ (τ - k) * q + 1 := by omega
      have hdiv_q : (u : ZMod (p ^ τ)).val / p ^ (τ - k) = q := by
        rw [hu_repr, Nat.mul_add_div (pow_pos hp.pos (τ - k)),
          Nat.div_eq_of_lt hgt1_sub, add_zero]
      rw [hdiv_q]
      exact hu_repr
    have hvals : (u₁ : ZMod (p ^ τ)).val = (u₂ : ZMod (p ^ τ)).val := by
      rw [hval_eq u₁ hu₁, hval_eq u₂ hu₂, hq]
    exact Units.ext (ZMod.val_injective (p ^ τ) hvals)
  calc S.card ≤ (Finset.univ : Finset (Fin (p ^ k))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = p ^ k := Fintype.card_fin (p ^ k)

private lemma card_fiber_unit_mul_zmod_prime_pow_le {p τ : ℕ} [Fact p.Prime] (hτ : 1 ≤ τ)
    {Δ : ZMod (p ^ τ)} (hΔ : Δ ≠ 0) (d : ZMod (p ^ τ)) :
    (Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦
      ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ = d).card ≤
      p ^ (Δ.val.factorization p) := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  have : NeZero (p ^ τ) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hgt1)⟩
  have hΔval : Δ.val ≠ 0 := fun h0 ↦ hΔ (by rw [← ZMod.natCast_zmod_val Δ, h0]; simp)
  let k := Δ.val.factorization p
  obtain ⟨w₀, hsplit0⟩ := Nat.ordProj_dvd Δ.val p
  have hsplit : p ^ k * w₀ = Δ.val := hsplit0.symm
  have hw0_pos : 0 < w₀ := Nat.pos_of_ne_zero fun hw ↦ by
    rw [hw, mul_zero] at hsplit
    exact hΔval hsplit.symm
  have hk_lt : k < τ := by
    have hp_le : p ^ k ≤ Δ.val := hsplit ▸ Nat.le_mul_of_pos_right (p ^ k) hw0_pos
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hp_le (ZMod.val_lt Δ))
  have hnot_dvd : ¬ p ∣ w₀ := by
    intro hdvd
    have hfac : Δ.val.factorization p = k + w₀.factorization p := by
      rw [← hsplit, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (Nat.ne_of_gt hw0_pos),
        Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    have hw_pos : 1 ≤ w₀.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hw0_pos)).mp hdvd
    omega
  have hcop : Nat.Coprime w₀ (p ^ τ) :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right τ
  let w : (ZMod (p ^ τ))ˣ := ZMod.unitOfCoprime w₀ hcop
  have hΔeq : Δ = (p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ)) := by
    calc Δ = (Δ.val : ZMod (p ^ τ)) := (ZMod.natCast_zmod_val Δ).symm
      _ = ((p ^ k * w₀ : ℕ) : ZMod (p ^ τ)) := by rw [hsplit]
      _ = (p : ZMod (p ^ τ)) ^ k * (w₀ : ZMod (p ^ τ)) := by push_cast; rfl
      _ = (p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ)) := by rw [ZMod.coe_unitOfCoprime]
  let F := Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦
    ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ = d
  let S := Finset.univ.filter fun u : (ZMod (p ^ τ))ˣ ↦
    (u : ZMod (p ^ τ)) * ((p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))) =
      (p : ZMod (p ^ τ)) ^ k * (w : ZMod (p ^ τ))
  by_cases hne : F.Nonempty
  · obtain ⟨β₀, hβ₀⟩ := hne
    rw [Finset.mem_filter] at hβ₀
    have hmaps : ∀ β ∈ F, β₀ * β⁻¹ ∈ S := by
      intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hΔeq]
      calc ((β₀ * β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ
          = (β₀ : ZMod (p ^ τ)) * (((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ) := by
            push_cast; rw [mul_assoc]
        _ = (β₀ : ZMod (p ^ τ)) * d := by rw [hβ.2]
        _ = (β₀ : ZMod (p ^ τ)) * (((β₀⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ) := by
            rw [hβ₀.2]
        _ = Δ := by rw [← mul_assoc, Units.mul_inv, one_mul]
    have hinj : Set.InjOn (fun β : (ZMod (p ^ τ))ˣ ↦ β₀ * β⁻¹) F := by
      intro β₁ _ β₂ _ heq
      have hinv : β₁⁻¹ = β₂⁻¹ := mul_left_cancel heq
      simpa using congrArg Inv.inv hinv
    calc F.card ≤ S.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ p ^ k := card_stabilizer_zmod_prime_pow_le hτ hk_lt w
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change F.card ≤ p ^ k
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_filter_dvd_sub_le (m q a : ℕ) (hq : 0 < q) (ha : a < 2 ^ m) :
    ((Finset.Ico 0 (2 ^ m)).filter fun b ↦
      b ≠ a ∧ (q : ℤ) ∣ ((b : ℤ) - (a : ℤ))).card ≤ (2 ^ m - 1) / q := by
  let B := (Finset.Ico 0 (2 ^ m)).filter fun b ↦ b ≠ a ∧ (q : ℤ) ∣ ((b : ℤ) - (a : ℤ))
  let B₁ := (Finset.Ico 0 (2 ^ m)).filter fun b ↦ a < b ∧ (q : ℤ) ∣ ((b : ℤ) - (a : ℤ))
  let B₂ := (Finset.Ico 0 (2 ^ m)).filter fun b ↦ b < a ∧ (q : ℤ) ∣ ((b : ℤ) - (a : ℤ))
  have hsub : B ⊆ B₁ ∪ B₂ := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_or_gt_of_ne hb.2.1 with hlt | hgt
    · exact Or.inr ⟨hb.1, hlt, hb.2.2⟩
    · exact Or.inl ⟨hb.1, hgt, hb.2.2⟩
  have hB₁_sub : B₁ ⊆ (Finset.Icc 1 ((2 ^ m - 1 - a) / q)).image (fun r ↦ a + q * r) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Ico] at hb
    have hdvd_int : (q : ℤ) ∣ ((b - a : ℕ) : ℤ) := by
      have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) :=
        Int.ofNat_sub (le_of_lt hb.2.1)
      rw [hcast]
      exact hb.2.2
    have hdvd : q ∣ (b - a) := Int.natCast_dvd_natCast.mp hdvd_int
    obtain ⟨r, hr⟩ := hdvd
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr
      omega
    have hr_le : r ≤ (2 ^ m - 1 - a) / q := by
      have hba_le : q * r ≤ 2 ^ m - 1 - a := by omega
      exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hba_le)
    rw [Finset.mem_image]
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, ?_⟩
    omega
  have hB₂_sub : B₂ ⊆ (Finset.Icc 1 (a / q)).image (fun r ↦ a - q * r) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Ico] at hb
    have hdvd_int : (q : ℤ) ∣ ((a - b : ℕ) : ℤ) := by
      have hcast : ((a - b : ℕ) : ℤ) = -((b : ℤ) - (a : ℤ)) := by
        rw [Int.ofNat_sub (le_of_lt hb.2.1)]
        ring
      rw [hcast]
      exact dvd_neg.mpr hb.2.2
    have hdvd : q ∣ (a - b) := Int.natCast_dvd_natCast.mp hdvd_int
    obtain ⟨r, hr⟩ := hdvd
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr
      omega
    have hr_le : r ≤ a / q := by
      have hab_le : q * r ≤ a := by omega
      exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hab_le)
    rw [Finset.mem_image]
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, ?_⟩
    omega
  have hcard₁ : B₁.card ≤ (2 ^ m - 1 - a) / q := by
    calc B₁.card ≤ ((Finset.Icc 1 ((2 ^ m - 1 - a) / q)).image (fun r ↦ a + q * r)).card :=
          Finset.card_le_card hB₁_sub
      _ ≤ (Finset.Icc 1 ((2 ^ m - 1 - a) / q)).card := Finset.card_image_le
      _ = (2 ^ m - 1 - a) / q := by simp
  have hcard₂ : B₂.card ≤ a / q := by
    calc B₂.card ≤ ((Finset.Icc 1 (a / q)).image (fun r ↦ a - q * r)).card :=
          Finset.card_le_card hB₂_sub
      _ ≤ (Finset.Icc 1 (a / q)).card := Finset.card_image_le
      _ = a / q := by simp
  have ha_le : a ≤ 2 ^ m - 1 := by omega
  calc B.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
    _ ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    _ ≤ (2 ^ m - 1 - a) / q + a / q := Nat.add_le_add hcard₁ hcard₂
    _ ≤ (2 ^ m - 1 - a + a) / q := Nat.div_add_div_le_add_div
    _ = (2 ^ m - 1) / q := by rw [Nat.sub_add_cancel ha_le]

private lemma card_bad_units_mbit_le {m p τ : ℕ} [Fact p.Prime] (hτ : 1 ≤ τ)
    {Δ : ZMod (p ^ τ)} (hΔ : Δ ≠ 0) (x₀ : Fin m → Bool) :
    (Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦
      ∃ y : Fin m → Bool, y ≠ x₀ ∧
        ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
          bitsToZMod p τ y - bitsToZMod p τ x₀).card ≤ 2 ^ m - 1 := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  have : NeZero (p ^ τ) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hgt1)⟩
  have hΔval : Δ.val ≠ 0 := fun h0 ↦ hΔ (by rw [← ZMod.natCast_zmod_val Δ, h0]; simp)
  let k := Δ.val.factorization p
  obtain ⟨w₀, hsplit0⟩ := Nat.ordProj_dvd Δ.val p
  have hsplit : p ^ k * w₀ = Δ.val := hsplit0.symm
  have hw0_pos : 0 < w₀ := Nat.pos_of_ne_zero fun hw ↦ by
    rw [hw, mul_zero] at hsplit
    exact hΔval hsplit.symm
  have hk_lt : k < τ := by
    have hp_le : p ^ k ≤ Δ.val := hsplit ▸ Nat.le_mul_of_pos_right (p ^ k) hw0_pos
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hp_le (ZMod.val_lt Δ))
  have hpk_dvd : p ^ k ∣ p ^ τ := Nat.pow_dvd_pow p (le_of_lt hk_lt)
  let S := Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦
    ∃ y : Fin m → Bool, y ≠ x₀ ∧
      ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
        bitsToZMod p τ y - bitsToZMod p τ x₀
  let f : (ZMod (p ^ τ))ˣ → ZMod (p ^ τ) := fun β ↦
    ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ
  have hcard_mul : S.card ≤ p ^ k * (S.image f).card := by
    refine Finset.card_le_mul_card_image S (p ^ k) fun d _ ↦ ?_
    calc (S.filter fun β ↦ f β = d).card
        ≤ (Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦ f β = d).card := by
          refine Finset.card_le_card fun β hβ ↦ ?_
          rw [Finset.mem_filter] at hβ ⊢
          exact ⟨Finset.mem_univ _, hβ.2⟩
      _ ≤ p ^ k := card_fiber_unit_mul_zmod_prime_pow_le hτ hΔ d
  let a := bitsToNat x₀
  let B := (Finset.Ico 0 (2 ^ m)).filter fun b ↦
    b ≠ a ∧ (p ^ k : ℤ) ∣ ((b : ℤ) - (a : ℤ))
  have himg_sub : S.image f ⊆
      B.image (fun b : ℕ ↦ ((b : ℕ) : ZMod (p ^ τ)) - ((a : ℕ) : ZMod (p ^ τ))) := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨β, hβ, rfl⟩ := hd
    rw [Finset.mem_filter] at hβ
    obtain ⟨_, y, hy_ne, hy_eq⟩ := hβ
    have hdvd_zmod : (((bitsToNat y : ℤ) - (a : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
      have hΔcast : ZMod.castHom hpk_dvd (ZMod (p ^ k)) Δ = 0 := by
        have hΔeq : Δ = (p : ZMod (p ^ τ)) ^ k * (w₀ : ZMod (p ^ τ)) := by
          calc Δ = (Δ.val : ZMod (p ^ τ)) := (ZMod.natCast_zmod_val Δ).symm
            _ = ((p ^ k * w₀ : ℕ) : ZMod (p ^ τ)) := by rw [hsplit]
            _ = (p : ZMod (p ^ τ)) ^ k * (w₀ : ZMod (p ^ τ)) := by push_cast; rfl
        rw [hΔeq, map_mul, map_pow, map_natCast]
        have hpk0 : ((p : ZMod (p ^ k)) ^ k) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hpk0, zero_mul]
      have hLHS : ZMod.castHom hpk_dvd (ZMod (p ^ k)) (f β) = 0 := by
        dsimp only [f]
        rw [map_mul, hΔcast, mul_zero]
      have hRHS : ZMod.castHom hpk_dvd (ZMod (p ^ k))
          (bitsToZMod p τ y - bitsToZMod p τ x₀) =
          (((bitsToNat y : ℤ) - (a : ℤ) : ℤ) : ZMod (p ^ k)) := by
        simp only [bitsToZMod_def, a, map_sub, map_natCast]
        push_cast
        rfl
      rw [← hRHS, ← hy_eq]
      exact hLHS
    have hdvd_int : (p ^ k : ℤ) ∣ ((bitsToNat y : ℤ) - (a : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdvd_zmod
    rw [Finset.mem_image]
    refine ⟨bitsToNat y, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.zero_le _, bitsToNat_lt_two_pow y⟩, ?_, hdvd_int⟩
      exact fun heq ↦ hy_ne (bitsToNat_injective heq)
    · dsimp only [f, a]
      rw [← bitsToZMod_def, ← bitsToZMod_def, ← hy_eq]
  have himg_card : (S.image f).card ≤ (2 ^ m - 1) / p ^ k := by
    calc (S.image f).card
        ≤ (B.image (fun b : ℕ ↦ ((b : ℕ) : ZMod (p ^ τ)) - ((a : ℕ) : ZMod (p ^ τ)))).card :=
          Finset.card_le_card himg_sub
      _ ≤ B.card := Finset.card_image_le
      _ ≤ (2 ^ m - 1) / p ^ k :=
          card_filter_dvd_sub_le m (p ^ k) a (pow_pos hp.pos k) (bitsToNat_lt_two_pow x₀)
  calc S.card ≤ p ^ k * (S.image f).card := hcard_mul
    _ ≤ p ^ k * ((2 ^ m - 1) / p ^ k) := Nat.mul_le_mul_left (p ^ k) himg_card
    _ ≤ 2 ^ m - 1 := Nat.mul_div_le (2 ^ m - 1) (p ^ k)

private lemma prob_uniform_unit_mbit_false_accept_le {m p τ : ℕ} [Fact p.Prime]
    (hτ : 1 ≤ τ) {Δ : ZMod (p ^ τ)} (hΔ : Δ ≠ 0) (x₀ : Fin m → Bool) :
    (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x₀ ∧
        ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
          bitsToZMod p τ y - bitsToZMod p τ x₀))) true).toReal ≤
      ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · let S := Finset.univ.filter fun β : (ZMod (p ^ τ))ˣ ↦
      ∃ y : Fin m → Bool, y ≠ x₀ ∧
        ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
          bitsToZMod p τ y - bitsToZMod p τ x₀
    have hsum : ∑ β : (ZMod (p ^ τ))ˣ,
        ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
          PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x₀ ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
              bitsToZMod p τ y - bitsToZMod p τ x₀)) true).toReal =
        (S.card : ℝ) * (Fintype.card (ZMod (p ^ τ))ˣ : ℝ)⁻¹ := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hβ : ∃ y : Fin m → Bool, y ≠ x₀ ∧
          ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
            bitsToZMod p τ y - bitsToZMod p τ x₀
      · simp [hβ, PMF.uniformFintype_apply]
      · simp [hβ]
    rw [hsum, card_units_zmod_prime_pow p τ hτ]
    have hcard : (S.card : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_bad_units_mbit_le hτ hΔ x₀
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · intro β _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private lemma pmf_toReal_le_one {α : Type*} (P : PMF α) (a : α) :
    (P a).toReal ≤ 1 := by
  have h1 : P a ≤ (1 : ℝ≥0∞) := PMF.coe_le_one P a
  simpa using (ENNReal.toReal_le_toReal (PMF.apply_ne_top P a) ENNReal.one_ne_top).mpr h1

private lemma one_le_mbit_bound {m p τ : ℕ} [Fact p.Prime] (hτ : 1 ≤ τ)
    (hm : ¬ 2 ^ m ≤ p ^ τ) :
    (1 : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ τ < 2 ^ m := not_le.mp hm
  have hsub_pos : 0 < p ^ τ - p ^ (τ - 1) := by
    have hpow_lt : p ^ (τ - 1) < p ^ τ :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hp_sub_pos : 1 ≤ p ^ (τ - 1) := Nat.one_le_pow (τ - 1) p hp.pos
  have hle_nat : p ^ τ - p ^ (τ - 1) ≤ 2 ^ m - 1 := by omega
  have hpos_real : (0 : ℝ) < ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ) := by exact_mod_cast hsub_pos
  have hle_real : ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  rw [← div_eq_mul_inv, one_le_div hpos_real]
  exact hle_real

/-- **Lemma 2**: For any fixed non-zero tampering offsets
`Δ : Fin ℓ → ZMod (p ^ τ)` supported on a coalition `T` (`|T| ≤ t`, `∑ j, Δ j ≠ 0`), the
probability that `mBitRingEDPIR m dpf` outputs a valid `m`-bit string distinct from `x α` is
at most `(2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹`. -/
theorem mBitRingEDPIR_offset_falseAcceptance_le {ℓ n m p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → (Fin m → Bool)) (α : Fin n) (T : Finset (Fin ℓ))
    (_hT : T.card ≤ t) (Δ : Fin ℓ → ZMod (p ^ τ)) (_hsupp : ∀ j ∉ T, Δ j = 0)
    (hΔ : ∑ j : Fin ℓ, Δ j ≠ 0) :
    (((mBitRingEDPIR m dpf).que lam α).bind (fun qaux ↦
      let a' : Fin ℓ → ZMod (p ^ τ) := fun j ↦ (mBitRingEDPIR m dpf).ans x (qaux.1 j) j + Δ j
      let y := (mBitRingEDPIR m dpf).reconstruct a' qaux.2
      PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true).toReal ≤
      ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  by_cases hm : 2 ^ m ≤ p ^ τ
  · have hinner : ∀ β : (ZMod (p ^ τ))ˣ,
        ((dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun k ↦
          let a' : Fin ℓ → ZMod (p ^ τ) :=
            fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j
          let y := (mBitRingEDPIR m dpf).reconstruct a' β
          PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true =
        PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x α ∧
          ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, Δ j =
            bitsToZMod p τ y - bitsToZMod p τ (x α))) true := by
      intro β
      rw [PMF.bind_apply]
      have heq : (fun k ↦ dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ))) k *
          PMF.pure (decide (let a' : Fin ℓ → ZMod (p ^ τ) :=
              fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j
            let y := (mBitRingEDPIR m dpf).reconstruct a' β
            y ≠ some (x α) ∧ y ≠ none)) true) =
          fun k ↦ dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ))) k *
            PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, Δ j =
                bitsToZMod p τ y - bitsToZMod p τ (x α))) true := by
        ext k
        by_cases hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support
        · have hsum : ∑ j : Fin ℓ, ((mBitRingEDPIR m dpf).ans x (k j) j + Δ j) =
              (β : ZMod (p ^ τ)) * bitsToZMod p τ (x α) + ∑ j : Fin ℓ, Δ j := by
            rw [Finset.sum_add_distrib, mBitRingEDPIR_honest_agg hcorr lam x α β k hk]
          have hiff := mBitRingEDPIR_false_accept_iff dpf hm (x α) β
            (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j) (∑ j : Fin ℓ, Δ j) hsum
          by_cases hcond : ∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, Δ j =
                bitsToZMod p τ y - bitsToZMod p τ (x α)
          · have hleft : (mBitRingEDPIR m dpf).reconstruct
                (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
                (mBitRingEDPIR m dpf).reconstruct
                (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j) β ≠ none :=
              hiff.mpr ⟨hΔ, hcond⟩
            rw [decide_eq_true hleft, decide_eq_true hcond]
          · have hleft : ¬ ((mBitRingEDPIR m dpf).reconstruct
                (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j) β ≠ some (x α) ∧
                (mBitRingEDPIR m dpf).reconstruct
                (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j + Δ j) β ≠ none) :=
              fun hl ↦ hcond (hiff.mp hl).2
            rw [decide_eq_false hleft, decide_eq_false hcond]
        · rw [PMF.mem_support_iff, not_not] at hk
          simp [hk]
      rw [heq, ENNReal.tsum_mul_right,
        (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).tsum_coe, one_mul]
    have houter : (((mBitRingEDPIR m dpf).que lam α).bind (fun qaux ↦
        let a' : Fin ℓ → ZMod (p ^ τ) :=
          fun j ↦ (mBitRingEDPIR m dpf).ans x (qaux.1 j) j + Δ j
        let y := (mBitRingEDPIR m dpf).reconstruct a' qaux.2
        PMF.pure (decide (y ≠ some (x α) ∧ y ≠ none))) true) =
        ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
          PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x α ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * ∑ j : Fin ℓ, Δ j =
              bitsToZMod p τ y - bitsToZMod p τ (x α)))) true := by
      simp only [mBitRingEDPIR_que, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun β ↦ ?_
      rw [hinner β]
    rw [houter]
    exact prob_uniform_unit_mbit_false_accept_le hτ hΔ (x α)
  · exact le_trans (pmf_toReal_le_one _ true) (one_le_mbit_bound hτ hm)

private lemma sum_ite_mem_eq_sum_add_sub {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] (V : Finset α) (f : V → M) (g : α → M) :
    (∑ j : α, if hj : j ∈ V then f ⟨j, hj⟩ else g j) =
      (∑ j : α, g j) + ∑ j : V, (f j - g j.1) := by
  have hpoint : ∀ j : α, (if hj : j ∈ V then f ⟨j, hj⟩ else g j) =
      g j + if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0 := by
    intro j
    by_cases hj : j ∈ V <;> simp [hj]
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  let h' : α → M := fun j ↦ if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0
  have h1 : (∑ j : α, if hj : j ∈ V then f ⟨j, hj⟩ - g j else 0) =
      ∑ j ∈ Finset.univ, if j ∈ V then h' j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ V <;> simp [h', hj]
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_attach V h']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [h', j.2]

private lemma mBitRingEDPIR_verExperiment_eq_marginal {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hm : 2 ^ m ≤ p ^ τ) (hcorr : dpf.IsCorrect)
    (lam : ℕ) (x : Fin n → (Fin m → Bool)) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Key) → PMF (V → ZMod (p ^ τ))) :
    ((mBitRingEDPIR m dpf).verExperiment lam x α V adv) true =
      ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
            PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                bitsToZMod p τ y - bitsToZMod p τ (x α)))) true := by
  simp only [ItEDPIRScheme.verExperiment_def, mBitRingEDPIR_que, ItDPFScheme.genMarginal_def,
    PMF.map, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun β ↦ ?_
  congr 1
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ (dpf.gen lam (pointFunction n α (β : ZMod (p ^ τ)))).support
  · congr 1
    simp only [Function.comp_apply, PMF.pure_bind]
    rw [PMF.bind_apply (adv _), PMF.bind_apply (adv _)]
    refine tsum_congr fun aHat ↦ ?_
    congr 1
    have hsum : ∑ j : Fin ℓ, (if hj : j ∈ V then aHat ⟨j, hj⟩ else
        (mBitRingEDPIR m dpf).ans x (k j) j) =
        (β : ZMod (p ^ τ)) * bitsToZMod p τ (x α) +
          ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (k j.1) j.1) := by
      rw [sum_ite_mem_eq_sum_add_sub V aHat (fun j ↦ (mBitRingEDPIR m dpf).ans x (k j) j),
        mBitRingEDPIR_honest_agg hcorr lam x α β k hk]
    have hiff := mBitRingEDPIR_false_accept_iff dpf hm (x α) β
      (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (mBitRingEDPIR m dpf).ans x (k j) j)
      (∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (k j.1) j.1)) hsum
    by_cases hcond :
        (∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (k j.1) j.1)) ≠ 0 ∧
        ∃ y : Fin m → Bool, y ≠ x α ∧
          ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) *
            (∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (k j.1) j.1)) =
            bitsToZMod p τ y - bitsToZMod p τ (x α)
    · have hdec : decide ((mBitRingEDPIR m dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (mBitRingEDPIR m dpf).ans x (k j) j) β ≠
          some (x α) ∧ (mBitRingEDPIR m dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (mBitRingEDPIR m dpf).ans x (k j) j) β ≠
          none) = true := decide_eq_true (hiff.mpr hcond)
      rw [hdec, decide_eq_true hcond]
    · have hdec : decide ((mBitRingEDPIR m dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (mBitRingEDPIR m dpf).ans x (k j) j) β ≠
          some (x α) ∧ (mBitRingEDPIR m dpf).reconstruct
          (fun j ↦ if hj : j ∈ V then aHat ⟨j, hj⟩ else (mBitRingEDPIR m dpf).ans x (k j) j) β ≠
          none) = false := decide_eq_false (fun hl ↦ hcond (hiff.mp hl))
      rw [hdec, decide_eq_false hcond]
  · rw [PMF.mem_support_iff, not_not] at hk
    simp [hk]

private lemma prob_marginal_uniform_unit_mbit_le {ℓ n m p τ : ℕ} [Fact p.Prime] {Key : Type*}
    (dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key) (hτ : 1 ≤ τ)
    (x : Fin n → (Fin m → Bool)) (α : Fin n) (V : Finset (Fin ℓ))
    (adv : (V → Key) → PMF (V → ZMod (p ^ τ))) (μ₀ : PMF (V → Key)) :
    (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      μ₀.bind fun qV ↦
        (adv qV).bind fun aHat ↦
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
          PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
              bitsToZMod p τ y - bitsToZMod p τ (x α)))) true).toReal ≤
      ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hgt1 : 1 < p ^ τ := Nat.one_lt_pow (Nat.ne_of_gt hτ) hp.one_lt
  have : Fact (1 < p ^ τ) := ⟨hgt1⟩
  let invBound : ℝ≥0∞ := ENNReal.ofReal (((2 ^ m - 1 : ℕ) : ℝ) *
    ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹)
  have hpoint : ∀ (qV : V → Key) (aHat : V → ZMod (p ^ τ)),
      (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
        PMF.pure (decide (
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
          Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
              bitsToZMod p τ y - bitsToZMod p τ (x α))) true) ≤ invBound := by
    intro qV aHat
    set Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
    by_cases hΔ : Δ = 0
    · simp [hΔ]
    · have hle_real := prob_uniform_unit_mbit_false_accept_le hτ hΔ (x α)
      rw [PMF.bind_apply] at hle_real
      have hterm_eq : (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
          PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
              bitsToZMod p τ y - bitsToZMod p τ (x α))) true) =
          (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
            PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                bitsToZMod p τ y - bitsToZMod p τ (x α))) true) := by
        refine tsum_congr fun β ↦ ?_
        simp [hΔ]
      rw [hterm_eq]
      have hfin_ne_top :
          (∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
            PMF.pure (decide (∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                bitsToZMod p τ y - bitsToZMod p τ (x α))) true) ≠ ⊤ := by
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun β _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      rw [← ENNReal.ofReal_toReal hfin_ne_top]
      exact ENNReal.ofReal_le_ofReal hle_real
  have henn : (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
      μ₀.bind fun qV ↦
        (adv qV).bind fun aHat ↦
          let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
          PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
            ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
              bitsToZMod p τ y - bitsToZMod p τ (x α)))) true) ≤ invBound := by
    simp only [PMF.bind_apply]
    calc ∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
          ∑' qV : V → Key, μ₀ qV *
            ∑' aHat : V → ZMod (p ^ τ), adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
                Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
                  ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                    bitsToZMod p τ y - bitsToZMod p τ (x α))) true
        = ∑' β : (ZMod (p ^ τ))ˣ, ∑' qV : V → Key, ∑' aHat : V → ZMod (p ^ τ),
            (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β * (μ₀ qV * (adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
                Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
                  ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                    bitsToZMod p τ y - bitsToZMod p τ (x α))) true)) := by
          refine tsum_congr fun β ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun qV ↦ ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      _ = ∑' qV : V → Key, ∑' aHat : V → ZMod (p ^ τ), ∑' β : (ZMod (p ^ τ))ˣ,
            (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β * (μ₀ qV * (adv qV aHat *
              PMF.pure (decide (
                let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
                Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
                  ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                    bitsToZMod p τ y - bitsToZMod p τ (x α))) true)) := by
          rw [tsum_comm]
          refine tsum_congr fun qV ↦ ?_
          rw [tsum_comm]
      _ = ∑' qV : V → Key, μ₀ qV *
            ∑' aHat : V → ZMod (p ^ τ), adv qV aHat *
              ∑' β : (ZMod (p ^ τ))ˣ, (PMF.uniformFintype (ZMod (p ^ τ))ˣ) β *
                PMF.pure (decide (
                  let Δ : ZMod (p ^ τ) :=
                    ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
                  Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
                    ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                      bitsToZMod p τ y - bitsToZMod p τ (x α))) true := by
          refine tsum_congr fun qV ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun aHat ↦ ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun β ↦ ?_
          ring
      _ ≤ ∑' qV : V → Key, μ₀ qV * ∑' aHat : V → ZMod (p ^ τ), adv qV aHat * invBound := by
          refine tsum_le_tsum fun qV ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun aHat ↦
            mul_le_mul_of_nonneg_left (hpoint qV aHat) zero_le
      _ = ∑' qV : V → Key, μ₀ qV * ((∑' aHat : V → ZMod (p ^ τ), adv qV aHat) * invBound) := by
          refine tsum_congr fun qV ↦ ?_
          rw [ENNReal.tsum_mul_right]
      _ = ∑' qV : V → Key, μ₀ qV * invBound := by
          refine tsum_congr fun qV ↦ ?_
          rw [(adv qV).tsum_coe, one_mul]
      _ = (∑' qV : V → Key, μ₀ qV) * invBound := ENNReal.tsum_mul_right
      _ = invBound := by rw [μ₀.tsum_coe, one_mul]
  have hinv_ne_top : invBound ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        μ₀.bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
            PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                bitsToZMod p τ y - bitsToZMod p τ (x α)))) true).toReal
      ≤ invBound.toReal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hinv_ne_top).mpr henn
    _ = ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ :=
        ENNReal.toReal_ofReal (by positivity)

/-- **Theorem 7 (perfect privacy)**: For `τ ≥ 1`, if `dpf` is correct
and perfectly `t`-private, then `mBitRingEDPIR m dpf` is
`(t, (2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiable. -/
theorem mBitRingEDPIR_isVerifiable_of_perfectPrivate {ℓ n m p τ t : ℕ} [Fact p.Prime] {Key : Type*}
    {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect)
    (hpriv : dpf.IsPerfectPrivate t) :
    (mBitRingEDPIR m dpf).IsVerifiable t
      (((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹) := by
  intro lam x α V adv hV
  by_cases hm : 2 ^ m ≤ p ^ τ
  · rw [mBitRingEDPIR_verExperiment_eq_marginal hm hcorr lam x α V adv]
    have heq : ((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
        (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind fun qV ↦
          (adv qV).bind fun aHat ↦
            let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
            PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
              ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                bitsToZMod p τ y - bitsToZMod p τ (x α)))) =
        (PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
          (dpf.genMarginal V lam (pointFunction n α 0)).bind fun qV ↦
            (adv qV).bind fun aHat ↦
              let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
              PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
                ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
                  bitsToZMod p τ y - bitsToZMod p τ (x α))) := by
      congr 1
      ext β
      rw [hpriv lam α α (β : ZMod (p ^ τ)) 0 V hV]
    rw [heq]
    exact prob_marginal_uniform_unit_mbit_le dpf hτ x α V adv
      (dpf.genMarginal V lam (pointFunction n α 0))
  · exact le_trans (pmf_toReal_le_one _ true) (one_le_mbit_bound hτ hm)

/-- **Theorem 7 (statistical privacy with explicit slack)**: For
`τ ≥ 1`, if `dpf` is correct and statistically `t`-private with distance bound `δ`, then
`mBitRingEDPIR m dpf` is `(t, (2 ^ m - 1) * (p ^ τ - p ^ (τ - 1))⁻¹ + δ lam)`-verifiable. -/
theorem mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith {ℓ n m p τ t : ℕ} [Fact p.Prime]
    {Key : Type*} {dpf : ItDPFScheme ℓ n (ZMod (p ^ τ)) Key} {δ : ℕ → ℝ}
    (hτ : 1 ≤ τ) (hcorr : dpf.IsCorrect) (hpriv : dpf.IsStatisticallyPrivateWith t δ) :
    (mBitRingEDPIR m dpf).IsStatisticallyVerifiable t
      (fun lam ↦ ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ + δ lam) := by
  intro lam x α V adv hV
  by_cases hm : 2 ^ m ≤ p ^ τ
  · rw [mBitRingEDPIR_verExperiment_eq_marginal hm hcorr lam x α V adv]
    let badAt (β : (ZMod (p ^ τ))ˣ) : (V → Key) → PMF Bool := fun qV ↦
      (adv qV).bind fun aHat ↦
        let Δ : ZMod (p ^ τ) := ∑ j : V, (aHat j - (mBitRingEDPIR m dpf).ans x (qV j) j.1)
        PMF.pure (decide (Δ ≠ 0 ∧ ∃ y : Fin m → Bool, y ≠ x α ∧
          ((β⁻¹ : (ZMod (p ^ τ))ˣ) : ZMod (p ^ τ)) * Δ =
            bitsToZMod p τ y - bitsToZMod p τ (x α)))
    let μ₀ : PMF (V → Key) := dpf.genMarginal V lam (pointFunction n α 0)
    have hpoint : ∀ β : (ZMod (p ^ τ))ˣ,
        (((dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
          (badAt β)) true).toReal ≤ ((μ₀.bind (badAt β)) true).toReal + δ lam := by
      intro β
      have hdist := distinguishing_advantage_le_pmfStatDist
        (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))) μ₀ (badAt β) true
      have hstat := hpriv lam α α (β : ZMod (p ^ τ)) 0 V hV
      linarith [(abs_le.mp hdist).2]
    have hbind : ∀ (f : (ZMod (p ^ τ))ˣ → PMF Bool),
        (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind f) true).toReal =
          ∑ β : (ZMod (p ^ τ))ˣ,
            ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal * (f β true).toReal := by
      intro f
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
      · intro β _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    have hsum1 : ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal = 1 :=
      (PMF.uniformFintype (ZMod (p ^ τ))ˣ).isProbDist_toProbDist.sum_eq_one
    calc (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦
            (dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
              (badAt β)) true).toReal
        = ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
            (((dpf.genMarginal V lam (pointFunction n α (β : ZMod (p ^ τ)))).bind
              (badAt β)) true).toReal :=
          hbind _
      _ ≤ ∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
            (((μ₀.bind (badAt β)) true).toReal + δ lam) := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hpoint β) ENNReal.toReal_nonneg
      _ = (∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal *
            ((μ₀.bind (badAt β)) true).toReal) +
          (∑ β : (ZMod (p ^ τ))ˣ, ((PMF.uniformFintype (ZMod (p ^ τ))ˣ) β).toReal) * δ lam := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (((PMF.uniformFintype (ZMod (p ^ τ))ˣ).bind fun β ↦ μ₀.bind (badAt β)) true).toReal +
            δ lam := by
          rw [hbind _, hsum1, one_mul]
      _ ≤ ((2 ^ m - 1 : ℕ) : ℝ) * ((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹ + δ lam := by
          gcongr
          exact prob_marginal_uniform_unit_mbit_le dpf hτ x α V adv μ₀
  · have hδ : 0 ≤ δ lam := by
      have hstat := hpriv lam α α 0 0 ∅ (Nat.zero_le t)
      rw [pmfStatDist_self] at hstat
      exact hstat
    linarith [pmf_toReal_le_one ((mBitRingEDPIR m dpf).verExperiment lam x α V adv) true,
      one_le_mbit_bound hτ hm]

end Verifiability

end Papers.arxiv_2604_00411

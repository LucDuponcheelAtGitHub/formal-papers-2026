module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Asynchronous Unsourced Random Access

This module defines the fundamental packet modulation, asynchronous channel, preamble correlator,
adaptive threshold, CRC removal, and collision specification primitives from Section II and
Section III (`nearestIntDiv`) of Alireza Karami and Dmitry Trukhachev,
*"An Approach to Asynchronous Unsourced Random Access"*, `arXiv:2609.00236v1`.

## Main declarations

- `Papers.arxiv_2609_00236.IsBPSKValue`, `Papers.arxiv_2609_00236.IsBPSKSeq`,
  `Papers.arxiv_2609_00236.prependPreambleOnes`, `Papers.arxiv_2609_00236.repeatBitsBlock`,
  `Papers.arxiv_2609_00236.repeatBits`: BPSK codewords in `{-1, 1}`, `N_p`-bit preamble
  attachment, and `M`-fold bit repetition (Section II-A, Eqs. (1)–(2)).
- `Papers.arxiv_2609_00236.IsPreamblePreservingPerm`,
  `Papers.arxiv_2609_00236.liftPayloadPerm`, `Papers.arxiv_2609_00236.IsSignatureValue`,
  `Papers.arxiv_2609_00236.IsSignatureSeq`, `Papers.arxiv_2609_00236.modulatePacket`,
  `Papers.arxiv_2609_00236.PreamblePayloadPool`: preamble-preserving interleavers, `±1 / √M`
  signature sequences, packet modulation, and preamble-payload pool (Section II-A and II-B.4).
- `Papers.arxiv_2609_00236.packetSampleAt`, `Papers.arxiv_2609_00236.receivedSignalSlot`,
  `Papers.arxiv_2609_00236.globalSignalStream`, `Papers.arxiv_2609_00236.preambleCorrelator`,
  `Papers.arxiv_2609_00236.twoSlotStream`: three-slot asynchronous AWGN received signal
  (Eq. (3)), continuous global signal stream, and cross-slot preamble correlator (Eq. (4)).
- `Papers.arxiv_2609_00236.detectsArrival`,
  `Papers.arxiv_2609_00236.IsAdaptiveThresholdSchedule`,
  `Papers.arxiv_2609_00236.removeCRCPassedPackets`,
  `Papers.arxiv_2609_00236.TransmittedPacket`, `Papers.arxiv_2609_00236.IsPacketCollision`,
  `Papers.arxiv_2609_00236.nearestIntDiv`: threshold detection, adaptive threshold monotonicity,
  CRC packet removal, packet collision predicate, and nearest-integer rounding.

## Source correspondence

- Section II-A, Eqs. (1)–(3).
- Section II-B, Eq. (4) and Figs. 2–4.
- Section III, nearest-integer segment rounding.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for Section II Eq. (2) notation notes.
-/

public section

namespace Papers.arxiv_2609_00236

open Finset

/-! ### 1. BPSK Codewords, Preamble Attachment, and Repetition (Section II-A, Eqs. (1)–(2)) -/

/-- A real number is a BPSK symbol if it belongs to `{-1, 1}`. -/
def IsBPSKValue (x : ℝ) : Prop :=
  x = -1 ∨ x = 1

@[simp]
lemma isBPSKValue_iff (x : ℝ) : IsBPSKValue x ↔ x = -1 ∨ x = 1 :=
  Iff.rfl

/-- An `n`-element sequence `v : Fin n → ℝ` is a BPSK sequence if every entry lies in `{-1, 1}`
(Section II-A, Eq. (1)). -/
def IsBPSKSeq {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, IsBPSKValue (v i)

@[simp]
lemma isBPSKSeq_iff {n : ℕ} (v : Fin n → ℝ) :
    IsBPSKSeq v ↔ ∀ i : Fin n, IsBPSKValue (v i) :=
  Iff.rfl

/-- Prepending `N_p` ones `[1, ..., 1]` to an `N`-bit codeword `v` produces the length-`(N_p + N)`
sequence `v̂_l^{(j)} = [1, v_l^{(j)}]` (Section II-A). -/
def prependPreambleOnes (N_p : ℕ) {N : ℕ} (v : Fin N → ℝ) (i : Fin (N_p + N)) : ℝ :=
  if _h : i.1 < N_p then 1 else v ⟨i.1 - N_p, by omega⟩

lemma prependPreambleOnes_def (N_p : ℕ) {N : ℕ} (v : Fin N → ℝ) (i : Fin (N_p + N)) :
    prependPreambleOnes N_p v i =
      if _h : i.1 < N_p then 1 else v ⟨i.1 - N_p, by omega⟩ := by
  unfold prependPreambleOnes
  rfl

@[simp]
lemma prependPreambleOnes_of_lt {N_p N : ℕ} (v : Fin N → ℝ) {i : Fin (N_p + N)}
    (hi : i.1 < N_p) :
    prependPreambleOnes N_p v i = 1 := by
  simp [prependPreambleOnes, hi]

@[simp]
lemma prependPreambleOnes_of_ge {N_p N : ℕ} (v : Fin N → ℝ) {i : Fin (N_p + N)}
    (hi : N_p ≤ i.1) :
    prependPreambleOnes N_p v i = v ⟨i.1 - N_p, by omega⟩ := by
  have hnot : ¬ i.1 < N_p := Nat.not_lt.mpr hi
  simp [prependPreambleOnes, hnot]

/-- Block view of `M`-fold repetition: the `n`-th bit of `v` is repeated `M` times to form the
constant `1 × M` vector `[v_n, ..., v_n]` (Section II-A, Eq. (2)). -/
def repeatBitsBlock (_M : ℕ) {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (_m : Fin _M) : ℝ :=
  v i

@[simp]
lemma repeatBitsBlock_apply (M : ℕ) {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (m : Fin M) :
    repeatBitsBlock M v i m = v i := by
  unfold repeatBitsBlock
  rfl

/-- Bound `k / M < n` whenever `k < M * n`. -/
lemma div_lt_of_lt_mul {M n k : ℕ} (hk : k < M * n) : k / M < n := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at hk
  · rw [Nat.div_lt_iff_lt_mul hM]
    simpa [Nat.mul_comm] using hk

/-- Flattened `M`-fold repetition of a length-`n` sequence `v : Fin n → ℝ` into a length-`(M * n)`
chip sequence, where chip index `k` belongs to bit `k / M` (Section II-A, Eq. (2)). -/
def repeatBits (M : ℕ) {n : ℕ} (v : Fin n → ℝ) (k : Fin (M * n)) : ℝ :=
  v ⟨k.1 / M, div_lt_of_lt_mul k.2⟩

lemma repeatBits_def (M : ℕ) {n : ℕ} (v : Fin n → ℝ) (k : Fin (M * n)) :
    repeatBits M v k = v ⟨k.1 / M, div_lt_of_lt_mul k.2⟩ := by
  unfold repeatBits
  rfl

/-! ### 2. Preamble-Preserving Interleavers, Signatures, and Packet Modulation -/

/-- A permutation `π` of `Fin (M * (N_p + N))` is preamble-preserving if it leaves the first
`M * N_p` preamble positions invariant (Section II-A). -/
def IsPreamblePreservingPerm (M N_p N : ℕ) (π : Equiv.Perm (Fin (M * (N_p + N)))) : Prop :=
  ∀ k : Fin (M * (N_p + N)), k.1 < M * N_p → π k = k

@[simp]
lemma isPreamblePreservingPerm_iff (M N_p N : ℕ) (π : Equiv.Perm (Fin (M * (N_p + N)))) :
    IsPreamblePreservingPerm M N_p N π ↔
      ∀ k : Fin (M * (N_p + N)), k.1 < M * N_p → π k = k :=
  Iff.rfl

/-- Canonical embedding of a payload permutation `π_pay : Equiv.Perm (Fin (M * N))` into a full
packet permutation `Equiv.Perm (Fin (M * (N_p + N)))` fixing the first `M * N_p` preamble
positions and permuting the remaining `M * N` payload positions. -/
def liftPayloadPerm (M N_p N : ℕ) (π_pay : Equiv.Perm (Fin (M * N))) :
    Equiv.Perm (Fin (M * (N_p + N))) where
  toFun k :=
    if _h : k.1 < M * N_p then k
    else
      let idx : Fin (M * N) := ⟨k.1 - M * N_p, by
        have hk := k.2
        have hmul : M * (N_p + N) = M * N_p + M * N := Nat.mul_add M N_p N
        omega⟩
      ⟨M * N_p + (π_pay idx).1, by
        have hp := (π_pay idx).2
        have hmul : M * (N_p + N) = M * N_p + M * N := Nat.mul_add M N_p N
        omega⟩
  invFun k :=
    if _h : k.1 < M * N_p then k
    else
      let idx : Fin (M * N) := ⟨k.1 - M * N_p, by
        have hk := k.2
        have hmul : M * (N_p + N) = M * N_p + M * N := Nat.mul_add M N_p N
        omega⟩
      ⟨M * N_p + (π_pay.symm idx).1, by
        have hp := (π_pay.symm idx).2
        have hmul : M * (N_p + N) = M * N_p + M * N := Nat.mul_add M N_p N
        omega⟩
  left_inv k := by
    ext
    dsimp only
    split_ifs with h hnot
    · rfl
    · dsimp only at hnot; omega
    · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    ext
    dsimp only
    split_ifs with h hnot
    · rfl
    · dsimp only at hnot; omega
    · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega

@[simp]
lemma liftPayloadPerm_apply_of_lt (M N_p N : ℕ) (π_pay : Equiv.Perm (Fin (M * N)))
    {k : Fin (M * (N_p + N))} (hk : k.1 < M * N_p) :
    liftPayloadPerm M N_p N π_pay k = k := by
  simp [liftPayloadPerm, hk]

@[simp]
lemma liftPayloadPerm_apply_of_ge (M N_p N : ℕ) (π_pay : Equiv.Perm (Fin (M * N)))
    {k : Fin (M * (N_p + N))} (hk : M * N_p ≤ k.1) :
    (liftPayloadPerm M N_p N π_pay k).1 =
      M * N_p + (π_pay ⟨k.1 - M * N_p, by
        have hmul : M * (N_p + N) = M * N_p + M * N := Nat.mul_add M N_p N
        omega⟩).1 := by
  have hnot : ¬ k.1 < M * N_p := Nat.not_lt.mpr hk
  simp [liftPayloadPerm, hnot]

/-- A chip value `x : ℝ` is a valid signature entry for repetition factor `M` if
`x ∈ {-1 / √M, 1 / √M}` (Section II-A). -/
def IsSignatureValue (M : ℕ) (x : ℝ) : Prop :=
  x = -1 / √(M : ℝ) ∨ x = 1 / √(M : ℝ)

@[simp]
lemma isSignatureValue_iff (M : ℕ) (x : ℝ) :
    IsSignatureValue M x ↔ x = -1 / √(M : ℝ) ∨ x = 1 / √(M : ℝ) :=
  Iff.rfl

/-- A sequence `s : Fin n → ℝ` is a signature sequence for repetition factor `M` if every entry
belongs to `{-1 / √M, 1 / √M}` (Section II-A). -/
def IsSignatureSeq (M : ℕ) {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, IsSignatureValue M (s k)

@[simp]
lemma isSignatureSeq_iff (M : ℕ) {n : ℕ} (s : Fin n → ℝ) :
    IsSignatureSeq M s ↔ ∀ k : Fin n, IsSignatureValue M (s k) :=
  Iff.rfl

/-- Permuting the repeated sequence by `π` and multiplying chipwise by the signature sequence `s`
produces the transmitted packet `ṽ_l^{(j)}` of length `M * (N_p + N)` (Section II-A). -/
def modulatePacket (M N_p N : ℕ) (v : Fin N → ℝ)
    (π : Equiv.Perm (Fin (M * (N_p + N)))) (s : Fin (M * (N_p + N)) → ℝ)
    (k : Fin (M * (N_p + N))) : ℝ :=
  repeatBits M (prependPreambleOnes N_p v) (π k) * s k

@[simp]
lemma modulatePacket_apply (M N_p N : ℕ) (v : Fin N → ℝ)
    (π : Equiv.Perm (Fin (M * (N_p + N)))) (s : Fin (M * (N_p + N)) → ℝ)
    (k : Fin (M * (N_p + N))) :
    modulatePacket M N_p N v π s k =
      repeatBits M (prependPreambleOnes N_p v) (π k) * s k := by
  unfold modulatePacket
  rfl

/-- A pool of `L_p` (permutation, signature) pairs for asynchronous URA collision reduction
(Section II-B.4), where every permutation preserves the preamble and every signature has entries
in `{-1 / √M, 1 / √M}`. -/
@[ext]
structure PreamblePayloadPool (L_p M N_p N : ℕ) where
  /-- Interleaving permutation for pool entry `p`. -/
  perm : Fin L_p → Equiv.Perm (Fin (M * (N_p + N)))
  /-- Chipwise signature sequence for pool entry `p`. -/
  sig : Fin L_p → Fin (M * (N_p + N)) → ℝ
  /-- Each pool permutation fixes the first `M * N_p` preamble positions. -/
  perm_preamble : ∀ p, IsPreamblePreservingPerm M N_p N (perm p)
  /-- Each pool signature has entries in `{-1 / √M, 1 / √M}`. -/
  sig_valid : ∀ p, IsSignatureSeq M (sig p)
  /-- Distinct pool entries yield distinct `M * N_p`-chip preambles. -/
  preamble_inj :
    ∀ {p₁ p₂ : Fin L_p},
      (fun k : Fin (M * N_p) ↦
          sig p₁ ⟨k.1, lt_of_lt_of_le k.2 (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))⟩) =
        (fun k : Fin (M * N_p) ↦
          sig p₂ ⟨k.1, lt_of_lt_of_le k.2 (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))⟩) →
      p₁ = p₂

/-- The `p`-th preamble sequence `P^{(p)} : Fin (M * N_p) → ℝ` extracted from a pool
(Section II-B.1 and II-B.4). -/
def PreamblePayloadPool.preamble {L_p M N_p N : ℕ}
    (pool : PreamblePayloadPool L_p M N_p N) (p : Fin L_p) (k : Fin (M * N_p)) : ℝ :=
  pool.sig p ⟨k.1, lt_of_lt_of_le k.2 (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))⟩

@[simp]
lemma PreamblePayloadPool.preamble_apply {L_p M N_p N : ℕ}
    (pool : PreamblePayloadPool L_p M N_p N) (p : Fin L_p) (k : Fin (M * N_p)) :
    pool.preamble p k =
      pool.sig p ⟨k.1, lt_of_lt_of_le k.2 (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))⟩ := by
  unfold PreamblePayloadPool.preamble
  exact congrArg (pool.sig p) rfl

/-! ### 3. Three-Slot Asynchronous Received Signal and Preamble Correlator -/

/-- Zero-extended packet sample `ṽ_{l, idx}^{(s)}` for 1-based chip index `idx : ℤ` in a packet of
length `B`, returning `0` when `idx ∉ [1, B]`. -/
def packetSampleAt {B : ℕ} (pkt : Fin B → ℝ) (idx : ℤ) : ℝ :=
  if _h : 1 ≤ idx ∧ idx ≤ (B : ℤ) then
    pkt ⟨(idx - 1).toNat, by omega⟩
  else
    0

lemma packetSampleAt_def {B : ℕ} (pkt : Fin B → ℝ) (idx : ℤ) :
    packetSampleAt pkt idx =
      if _h : 1 ≤ idx ∧ idx ≤ (B : ℤ) then pkt ⟨(idx - 1).toNat, by omega⟩ else 0 := by
  unfold packetSampleAt
  rfl

@[simp]
lemma packetSampleAt_of_mem {B : ℕ} (pkt : Fin B → ℝ) {idx : ℤ}
    (h1 : 1 ≤ idx) (h2 : idx ≤ (B : ℤ)) :
    packetSampleAt pkt idx = pkt ⟨(idx - 1).toNat, by omega⟩ := by
  simp [packetSampleAt, h1, h2]

@[simp]
lemma packetSampleAt_of_not_mem {B : ℕ} (pkt : Fin B → ℝ) {idx : ℤ}
    (h : ¬ (1 ≤ idx ∧ idx ≤ (B : ℤ))) :
    packetSampleAt pkt idx = 0 := by
  simp [packetSampleAt, h]

/-- Common received signal `y_t^{(j)}` at 1-based time `t` in slot `j` of length `slotLen = M * N`
(Section II-A, Eq. (3)), using Boolean packet-start indicators `active s l`
and slot-indexed AWGN samples `noise j t`. -/
def receivedSignalSlot (K_T B slotLen : ℕ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noise : ℤ → ℤ → ℝ)
    (j t : ℤ) : ℝ :=
  (∑ l : Fin K_T,
    ((if active (j - 2) l then
        packetSampleAt (pkt (j - 2) l) (t + 2 * (slotLen : ℤ) - tau (j - 2) l + 1)
      else 0) +
     (if active (j - 1) l then
        packetSampleAt (pkt (j - 1) l) (t + (slotLen : ℤ) - tau (j - 1) l + 1)
      else 0) +
     (if active j l then
        packetSampleAt (pkt j l) (t - tau j l + 1)
      else 0))) +
    noise j t

lemma receivedSignalSlot_def (K_T B slotLen : ℕ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noise : ℤ → ℤ → ℝ) (j t : ℤ) :
    receivedSignalSlot K_T B slotLen pkt tau active noise j t =
      (∑ l : Fin K_T,
        ((if active (j - 2) l then
            packetSampleAt (pkt (j - 2) l) (t + 2 * (slotLen : ℤ) - tau (j - 2) l + 1)
          else 0) +
         (if active (j - 1) l then
            packetSampleAt (pkt (j - 1) l) (t + (slotLen : ℤ) - tau (j - 1) l + 1)
          else 0) +
         (if active j l then
            packetSampleAt (pkt j l) (t - tau j l + 1)
          else 0))) +
        noise j t := by
  unfold receivedSignalSlot
  rfl

/-- Continuous global received signal stream over a finite window of active slots `S : Finset ℤ`
at global 1-based time `s : ℤ` (`s = j * slotLen + t` for slot `j` and offset `t`). -/
def globalSignalStream (K_T B slotLen : ℕ) (S : Finset ℤ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noiseStream : ℤ → ℝ) (s : ℤ) : ℝ :=
  (∑ j' ∈ S, ∑ l : Fin K_T,
    if active j' l then
      packetSampleAt (pkt j' l) (s - j' * (slotLen : ℤ) - tau j' l + 1)
    else 0) + noiseStream s

lemma globalSignalStream_def (K_T B slotLen : ℕ) (S : Finset ℤ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noiseStream : ℤ → ℝ) (s : ℤ) :
    globalSignalStream K_T B slotLen S pkt tau active noiseStream s =
      (∑ j' ∈ S, ∑ l : Fin K_T,
        if active j' l then
          packetSampleAt (pkt j' l) (s - j' * (slotLen : ℤ) - tau j' l + 1)
        else 0) + noiseStream s := by
  unfold globalSignalStream
  rfl

/-- Cross-slot preamble correlation `C_{p,t}^{(j)}` between slot signals `y^{(j)}`, `y^{(j+1)}`
and preamble `P^{(p)}` of length `preLen = M * N_p` (Section II-B.1, Eq. (4)). -/
def preambleCorrelator (slotLen preLen : ℕ)
    (y_j y_next : ℕ → ℝ) (P : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ t_det ∈ Icc t (min (t + preLen - 1) slotLen),
      y_j t_det * P (t_det - t + 1)) +
    (∑ t_det ∈ Icc 1 (preLen + t - 1 - slotLen),
      y_next t_det * P (slotLen - t + t_det + 1))

lemma preambleCorrelator_def (slotLen preLen : ℕ)
    (y_j y_next : ℕ → ℝ) (P : ℕ → ℝ) (t : ℕ) :
    preambleCorrelator slotLen preLen y_j y_next P t =
      (∑ t_det ∈ Icc t (min (t + preLen - 1) slotLen),
          y_j t_det * P (t_det - t + 1)) +
        (∑ t_det ∈ Icc 1 (preLen + t - 1 - slotLen),
          y_next t_det * P (slotLen - t + t_det + 1)) := by
  unfold preambleCorrelator
  rfl

/-- Concatenated two-slot signal stream for slots `j` and `j + 1`. -/
def twoSlotStream (slotLen : ℕ) (y_j y_next : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s ≤ slotLen then y_j s else y_next (s - slotLen)

@[simp]
lemma twoSlotStream_of_le {slotLen : ℕ} (y_j y_next : ℕ → ℝ) {s : ℕ} (hs : s ≤ slotLen) :
    twoSlotStream slotLen y_j y_next s = y_j s := by
  simp [twoSlotStream, hs]

@[simp]
lemma twoSlotStream_of_gt {slotLen : ℕ} (y_j y_next : ℕ → ℝ) {s : ℕ} (hs : slotLen < s) :
    twoSlotStream slotLen y_j y_next s = y_next (s - slotLen) := by
  have hnot : ¬ s ≤ slotLen := Nat.not_le.mpr hs
  simp [twoSlotStream, hnot]

/-! ### 4. Detection, Adaptive Thresholds, CRC Removal, and Collisions -/

/-- Arrival detection rule `C_{p,t}^{(j)} > Thr_corr` (Section II-B.1). -/
def detectsArrival (corrVal Thr_corr : ℝ) : Prop :=
  Thr_corr < corrVal

@[simp]
lemma detectsArrival_iff (corrVal Thr_corr : ℝ) :
    detectsArrival corrVal Thr_corr ↔ Thr_corr < corrVal :=
  Iff.rfl

/-- Adaptive correlation threshold schedule `T : ℕ → ℕ → ℝ` satisfying spatial monotonicity and
iteration anti-monotonicity (Section II-B.2, Fig. 2). -/
structure IsAdaptiveThresholdSchedule (T : ℕ → ℕ → ℝ) : Prop where
  /-- Threshold increases moving right across spatial segments `τ₁ ≤ τ₂`:
  `T_{\tau_1}^{(i)} ≤ T_{\tau_2}^{(i)}`. -/
  mono_segment : ∀ i {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → T i τ₁ ≤ T i τ₂
  /-- Threshold decreases or stays unchanged across iterations `i₁ ≤ i₂`:
  `T_\tau^{(i_2)} ≤ T_\tau^{(i_1)}`. -/
  anti_iteration : ∀ {i₁ i₂ : ℕ} (τ : ℕ), i₁ ≤ i₂ → T i₂ τ ≤ T i₁ τ

/-- ITD/MUD-CRC packet removal step (Section II-B.3, Fig. 3):
subtracting reconstructed signals of CRC-verified packets from `y`. -/
def removeCRCPassedPackets {ι : Type*}
    (detected : Finset ι) (passesCRC : ι → Bool)
    (reconstructed : ι → ℤ → ℝ) (y : ℤ → ℝ) (t : ℤ) : ℝ :=
  y t - ∑ p ∈ detected with passesCRC p = true, reconstructed p t

lemma removeCRCPassedPackets_def {ι : Type*}
    (detected : Finset ι) (passesCRC : ι → Bool)
    (reconstructed : ι → ℤ → ℝ) (y : ℤ → ℝ) (t : ℤ) :
    removeCRCPassedPackets detected passesCRC reconstructed y t =
      y t - ∑ p ∈ detected with passesCRC p = true, reconstructed p t := by
  unfold removeCRCPassedPackets
  rfl

/-- A transmitted packet specification consisting of its preamble/permutation-signature pool index
`poolIdx ∈ Fin L_p` and discrete arrival time `arrivalTime : ℤ` (Section II-B.4). -/
@[ext]
structure TransmittedPacket (L_p : ℕ) where
  /-- Index `p ∈ {0, ..., L_p - 1}` of the chosen (permutation, signature, preamble) tuple. -/
  poolIdx : Fin L_p
  /-- Discrete arrival time `τ` of the packet. -/
  arrivalTime : ℤ

/-- Collision predicate for two packets sharing the same pool index and arrival time
(Section II-A and Section II-B.4). -/
def IsPacketCollision {L_p : ℕ} (pkt₁ pkt₂ : TransmittedPacket L_p) : Prop :=
  pkt₁.poolIdx = pkt₂.poolIdx ∧ pkt₁.arrivalTime = pkt₂.arrivalTime

@[simp]
lemma isPacketCollision_iff {L_p : ℕ} (pkt₁ pkt₂ : TransmittedPacket L_p) :
    IsPacketCollision pkt₁ pkt₂ ↔
      pkt₁.poolIdx = pkt₂.poolIdx ∧ pkt₁.arrivalTime = pkt₂.arrivalTime :=
  Iff.rfl

/-- Nearest-integer rounding `⌊a / b⌉` for natural numbers `a, b` (`b > 0`), defined by
`(2 * a + b) / (2 * b)` (Section III and Section IV). -/
@[expose] def nearestIntDiv (a b : ℕ) : ℕ :=
  (2 * a + b) / (2 * b)

lemma nearestIntDiv_def (a b : ℕ) :
    nearestIntDiv a b = (2 * a + b) / (2 * b) :=
  rfl

end Papers.arxiv_2609_00236

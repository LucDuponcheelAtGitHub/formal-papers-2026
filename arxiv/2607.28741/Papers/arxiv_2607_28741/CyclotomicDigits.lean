module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.PiLex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Cosets, Coset Leaders, $q$-adic Vectors, and Proposition 1

Formalizes Section II-B ("Cyclotomic cosets") of arXiv:2607.28741v3:
- $q$-cyclotomic cosets $C_a = \{a q^k \bmod n : k = 0, 1, \dots, m - 1\}$ modulo $n = q^m - 1$
  (`cyclotomicCosetNat`) and their bridge to `ZMod.cyclotomicCoset`.
- Coset leaders $\mathrm{cl}(a) = \min C_a$ (`cosetLeader`).
- The digit alphabet $\mathcal{D}_q = \{0, 1, \dots, q - 1\}$, $q$-adic digits $a_\ell$,
  $q$-adic vectors $[a]_q = (a_{m-1}, a_{m-2}, \dots, a_0) \in \mathcal{D}_q^m$ (`qAdicVec`),
  and $q$-weight $\mathrm{wt}_q(a) = \sum_{i=0}^{m-1} a_i$ (`qWeight`).
- The cyclic left-shift permutation matrix
  $Q = \begin{bmatrix} \mathbf{0} & 1 \\ I_{m-1} & \mathbf{0} \end{bmatrix}$ (`shiftMatrix`) and its
  right action $(a_{m-1}, \dots, a_0) Q = (a_{m-2}, \dots, a_0, a_{m-1})$.
- **Proposition 1**: order isomorphism between $\{0, \dots, n - 1\}$ and
  lexicographically ordered $q$-adic vectors, cyclic shift identity
  $[a q^k \bmod n]_q = [a]_q Q^k$, and coset-leader characterization
  $a = \mathrm{cl}(a) \iff \forall 1 \le k \le m - 1,\ [a]_q Q^k \ge [a]_q$.

## Main declarations

* `Papers.arxiv_2607_28741.cyclotomicCosetNat`, `Papers.arxiv_2607_28741.cosetLeader`
* `Papers.arxiv_2607_28741.qAdicDigit`, `Papers.arxiv_2607_28741.qAdicVec`,
  `Papers.arxiv_2607_28741.IsQAdicVec`, `Papers.arxiv_2607_28741.vecToNat`,
  `Papers.arxiv_2607_28741.qWeight`
* `Papers.arxiv_2607_28741.shiftMatrix`
* `Papers.arxiv_2607_28741.prop1_part1`, `Papers.arxiv_2607_28741.prop1_part2`,
  `Papers.arxiv_2607_28741.prop1_part3`

## Source correspondence

* Section II-B and Proposition 1 of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset Matrix
open scoped BigOperators

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 = 2 ^ 1 := by ring
    _ ≤ q ^ 1 := by simpa using hq
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

/-! ### 1. $q$-cyclotomic cosets and coset leaders modulo $n = q^m - 1$ -/

/-- The $q$-cyclotomic coset $C_a = \{a q^k \bmod (q^m - 1) : k = 0, 1, \dots, m - 1\}$ of an
integer $a$ modulo $n = q^m - 1$ (Section II-B). -/
def cyclotomicCosetNat (q m a : ℕ) : Finset ℕ :=
  (Finset.range m).image fun k ↦ (a * q ^ k) % (q ^ m - 1)

/-- Definitional expansion of `cyclotomicCosetNat`. -/
theorem cyclotomicCosetNat_def (q m a : ℕ) :
    cyclotomicCosetNat q m a = (Finset.range m).image fun k ↦ (a * q ^ k) % (q ^ m - 1) := by
  rfl

@[simp, grind =]
theorem mem_cyclotomicCosetNat {q m a x : ℕ} :
    x ∈ cyclotomicCosetNat q m a ↔ ∃ k < m, (a * q ^ k) % (q ^ m - 1) = x := by
  simp [cyclotomicCosetNat]

/-- Every $a < q^m - 1$ belongs to its own $q$-cyclotomic coset $C_a$ when $m \ge 1$. -/
theorem self_mem_cyclotomicCosetNat {q m a : ℕ} (hm : 1 ≤ m) (ha : a < q ^ m - 1) :
    a ∈ cyclotomicCosetNat q m a := by
  rw [mem_cyclotomicCosetNat]
  exact ⟨0, hm, by rw [pow_zero, mul_one, Nat.mod_eq_of_lt ha]⟩

/-- For $m \ge 1$, every $q$-cyclotomic coset $C_a$ is nonempty. -/
theorem cyclotomicCosetNat_nonempty {q m a : ℕ} (hm : 1 ≤ m) :
    (cyclotomicCosetNat q m a).Nonempty := by
  refine ⟨(a * q ^ 0) % (q ^ m - 1), ?_⟩
  rw [mem_cyclotomicCosetNat]
  exact ⟨0, hm, rfl⟩

/-- Every element of $C_a$ is strictly less than $q^m - 1$ when $q \ge 2$ and $m \ge 1$. -/
theorem lt_of_mem_cyclotomicCosetNat {q m a x : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hx : x ∈ cyclotomicCosetNat q m a) : x < q ^ m - 1 := by
  obtain ⟨k, _, rfl⟩ := mem_cyclotomicCosetNat.mp hx
  have hpow := two_le_pow hq hm
  exact Nat.mod_lt _ (by omega)

private lemma pow_mod_pow_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    q ^ m % (q ^ m - 1) = 1 % (q ^ m - 1) := by
  have hpow := two_le_pow hq hm
  set n := q ^ m - 1
  have h1 : q ^ m = n + 1 := by omega
  rw [h1, Nat.add_mod_left]

/-- Stability of $C_a$ under multiplication by powers of $q$ modulo $q^m - 1$. -/
theorem mod_mul_pow_mem_cyclotomicCosetNat {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) {x : ℕ}
    (hx : x ∈ cyclotomicCosetNat q m a) (j : ℕ) :
    (x * q ^ j) % (q ^ m - 1) ∈ cyclotomicCosetNat q m a := by
  obtain ⟨k, _, rfl⟩ := mem_cyclotomicCosetNat.mp hx
  rw [mem_cyclotomicCosetNat]
  refine ⟨(k + j) % m, Nat.mod_lt _ hm, ?_⟩
  set n := q ^ m - 1
  rw [Nat.mod_mul_mod, mul_assoc, ← pow_add]
  have hqm : q ^ m % n = 1 % n := pow_mod_pow_sub_one hq hm
  have hdiv : k + j = m * ((k + j) / m) + (k + j) % m := (Nat.div_add_mod (k + j) m).symm
  have hpow_eq : a * q ^ (k + j) = (q ^ m) ^ ((k + j) / m) * (a * q ^ ((k + j) % m)) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul]
    ring
  rw [hpow_eq, Nat.mul_mod ((q ^ m) ^ ((k + j) / m)), Nat.pow_mod (q ^ m), hqm, ← Nat.pow_mod,
    Nat.one_pow, ← Nat.mul_mod, one_mul]

/-- Any element $b \in C_a$ generates the same $q$-cyclotomic coset $C_b = C_a$. -/
theorem cyclotomicCosetNat_eq_of_mem {q m a b : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hb : b ∈ cyclotomicCosetNat q m a) :
    cyclotomicCosetNat q m b = cyclotomicCosetNat q m a := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_cyclotomicCosetNat.mp hx
    exact mod_mul_pow_mem_cyclotomicCosetNat hq hm hb j
  · intro hx
    obtain ⟨k, hkm, rfl⟩ := mem_cyclotomicCosetNat.mp hb
    obtain ⟨j, _, rfl⟩ := mem_cyclotomicCosetNat.mp hx
    set b₀ := (a * q ^ k) % (q ^ m - 1)
    have hb₀ : (b₀ * q ^ 0) % (q ^ m - 1) ∈ cyclotomicCosetNat q m b₀ := by
      rw [mem_cyclotomicCosetNat]; exact ⟨0, hm, rfl⟩
    have hshift := mod_mul_pow_mem_cyclotomicCosetNat hq hm hb₀ (m - k + j)
    convert hshift using 1
    set n := q ^ m - 1
    rw [pow_zero, mul_one, Nat.mod_mod, Nat.mod_mul_mod, mul_assoc, ← pow_add,
      show k + (m - k + j) = m + j by omega]
    have hpow_eq : a * q ^ (m + j) = q ^ m * (a * q ^ j) := by rw [pow_add]; ring
    rw [hpow_eq, Nat.mul_mod (q ^ m), pow_mod_pow_sub_one hq hm, ← Nat.mul_mod, one_mul]

/-- Bridge between `cyclotomicCosetNat q m a` and `ZMod.cyclotomicCoset (q^m - 1) q a`. -/
theorem cyclotomicCosetNat_eq_image_val_zmod {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    cyclotomicCosetNat q m a =
      (ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))).image ZMod.val := by
  have hpow := two_le_pow hq hm
  have : NeZero (q ^ m - 1) := ⟨by omega⟩
  ext x
  simp only [Finset.mem_image, ZMod.mem_cyclotomicCoset]
  constructor
  · intro hx
    obtain ⟨k, _, rfl⟩ := mem_cyclotomicCosetNat.mp hx
    refine ⟨(a : ZMod (q ^ m - 1)) * (q : ZMod (q ^ m - 1)) ^ k, ⟨k, rfl⟩, ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
    have h0 : (a * q ^ 0) % (q ^ m - 1) ∈ cyclotomicCosetNat q m a := by
      rw [mem_cyclotomicCosetNat]; exact ⟨0, hm, rfl⟩
    have hk := mod_mul_pow_mem_cyclotomicCosetNat hq hm h0 k
    simpa [Nat.mod_mul_mod] using hk

/-- The coset leader $\mathrm{cl}(a) = \min C_a$ of the $q$-cyclotomic coset $C_a$
(Section II-B). -/
def cosetLeader (q m a : ℕ) : ℕ :=
  if h : (cyclotomicCosetNat q m a).Nonempty then (cyclotomicCosetNat q m a).min' h else a

/-- Definitional expansion of `cosetLeader`. -/
theorem cosetLeader_def (q m a : ℕ) :
    cosetLeader q m a =
      if h : (cyclotomicCosetNat q m a).Nonempty then (cyclotomicCosetNat q m a).min' h else a := by
  rfl

/-- For $m \ge 1$, the coset leader $\mathrm{cl}(a)$ belongs to $C_a$. -/
theorem cosetLeader_mem {q m a : ℕ} (hm : 1 ≤ m) :
    cosetLeader q m a ∈ cyclotomicCosetNat q m a := by
  dsimp [cosetLeader]
  split_ifs with h
  · exact Finset.min'_mem _ h
  · exact absurd (cyclotomicCosetNat_nonempty hm) h

/-- Minimality of $\mathrm{cl}(a)$ among all elements of $C_a$. -/
theorem cosetLeader_le_of_mem {q m a x : ℕ} (hx : x ∈ cyclotomicCosetNat q m a) :
    cosetLeader q m a ≤ x := by
  dsimp [cosetLeader]
  split_ifs with h
  · exact Finset.min'_le _ x hx
  · exact absurd ⟨x, hx⟩ h

/-- For $a < q^m - 1$ and $m \ge 1$, $\mathrm{cl}(a) \le a$. -/
theorem cosetLeader_le_self {q m a : ℕ} (hm : 1 ≤ m) (ha : a < q ^ m - 1) :
    cosetLeader q m a ≤ a :=
  cosetLeader_le_of_mem (self_mem_cyclotomicCosetNat hm ha)

/-- For $q \ge 2$ and $m \ge 1$, $\mathrm{cl}(a) < q^m - 1$. -/
theorem cosetLeader_lt {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    cosetLeader q m a < q ^ m - 1 :=
  lt_of_mem_cyclotomicCosetNat hq hm (cosetLeader_mem hm)

/-- Characterization of coset leaders as coset minima. -/
theorem cosetLeader_eq_iff {q m a : ℕ} (hm : 1 ≤ m) (ha : a < q ^ m - 1) :
    cosetLeader q m a = a ↔ ∀ x ∈ cyclotomicCosetNat q m a, a ≤ x := by
  constructor
  · intro heq x hx
    rw [← heq]
    exact cosetLeader_le_of_mem hx
  · intro h
    exact le_antisymm (cosetLeader_le_self hm ha) (h _ (cosetLeader_mem hm))

/-- Any element $b \in C_a$ has the same coset leader $\mathrm{cl}(b) = \mathrm{cl}(a)$. -/
theorem cosetLeader_eq_of_mem {q m a b : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hb : b ∈ cyclotomicCosetNat q m a) :
    cosetLeader q m b = cosetLeader q m a := by
  have heq := cyclotomicCosetNat_eq_of_mem hq hm hb
  have hne := cyclotomicCosetNat_nonempty (q := q) (a := a) hm
  simp [cosetLeader, heq, hne]

/-- Idempotence of the coset leader operator $\mathrm{cl}(\mathrm{cl}(a)) = \mathrm{cl}(a)$. -/
theorem cosetLeader_idem {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    cosetLeader q m (cosetLeader q m a) = cosetLeader q m a :=
  cosetLeader_eq_of_mem hq hm (cosetLeader_mem hm)

/-- Every positive $a < q^m - 1$ has strictly positive coset leader $\mathrm{cl}(a) > 0$. -/
theorem pos_cosetLeader_of_pos {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (ha0 : 0 < a)
    (ha : a < q ^ m - 1) : 0 < cosetLeader q m a := by
  have hmem := cosetLeader_mem (q := q) (m := m) (a := a) hm
  have h_self_mem : a ∈ cyclotomicCosetNat q m (cosetLeader q m a) := by
    rw [cyclotomicCosetNat_eq_of_mem hq hm hmem]
    exact self_mem_cyclotomicCosetNat hm ha
  by_contra hle
  have hc0 : cosetLeader q m a = 0 := by omega
  rw [hc0] at h_self_mem
  obtain ⟨k, _, hk⟩ := mem_cyclotomicCosetNat.mp h_self_mem
  simp at hk
  omega

/-! ### 2. $q$-adic expansion, $q$-adic vectors $[a]_q$, and $q$-weight $\mathrm{wt}_q(a)$ -/

/-- The $\ell$-th base-$q$ digit $a_\ell = \lfloor a / q^\ell \rfloor \bmod q$ in
$a = \sum_{\ell=0}^{m-1} a_\ell q^\ell$. -/
def qAdicDigit (q a ℓ : ℕ) : ℕ := (a / q ^ ℓ) % q

/-- Definitional expansion of `qAdicDigit`. -/
theorem qAdicDigit_def (q a ℓ : ℕ) : qAdicDigit q a ℓ = (a / q ^ ℓ) % q := by rfl

@[simp]
theorem qAdicDigit_zero (q ℓ : ℕ) : qAdicDigit q 0 ℓ = 0 := by
  simp [qAdicDigit]

/-- The $q$-adic vector $[a]_q = (a_{m-1}, a_{m-2}, \dots, a_1, a_0) \in \mathcal{D}_q^m$
indexed left-to-right on `Fin m`, so index `i : Fin m` stores $a_{m - 1 - i}$ (Section II-B). -/
def qAdicVec (q m a : ℕ) : Fin m → ℕ :=
  fun i ↦ qAdicDigit q a (m - 1 - (i : ℕ))

/-- Definitional expansion of `qAdicVec`. -/
theorem qAdicVec_def (q m a : ℕ) :
    qAdicVec q m a = fun (i : Fin m) ↦ qAdicDigit q a (m - 1 - (i : ℕ)) := by rfl

/-- Coordinate evaluation of `qAdicVec`. -/
theorem qAdicVec_apply (q m a : ℕ) (i : Fin m) :
    qAdicVec q m a i = qAdicDigit q a (m - 1 - (i : ℕ)) := by rfl

@[simp]
theorem qAdicVec_zero (q m : ℕ) : qAdicVec q m 0 = 0 := by
  ext i; simp [qAdicVec]

/-- The $q$-adic digit alphabet $\mathcal{D}_q^m = \{v \in \mathbb{N}^m : \forall i, v_i < q\}$. -/
def IsQAdicVec (q m : ℕ) (v : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, v i < q

/-- Unfolding characterization of `IsQAdicVec`. -/
theorem isQAdicVec_iff {q m : ℕ} {v : Fin m → ℕ} :
    IsQAdicVec q m v ↔ ∀ i : Fin m, v i < q := by rfl

/-- Reconstruction of the integer $\sum_{i=0}^{m-1} v_i q^{m - 1 - i}$ from a length-$m$ vector
$v = (v_0, \dots, v_{m-1})$. -/
def vecToNat (q m : ℕ) (v : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, v i * q ^ (m - 1 - (i : ℕ))

/-- Definitional expansion of `vecToNat`. -/
theorem vecToNat_def (q m : ℕ) (v : Fin m → ℕ) :
    vecToNat q m v = ∑ i : Fin m, v i * q ^ (m - 1 - (i : ℕ)) := by rfl

/-- The $q$-weight $\mathrm{wt}_q(a) = \sum_{i=0}^{m-1} a_i$ of $a$ (Section II-B). -/
def qWeight (q m a : ℕ) : ℕ :=
  ∑ i : Fin m, qAdicVec q m a i

/-- Definitional expansion of `qWeight`. -/
theorem qWeight_def (q m a : ℕ) :
    qWeight q m a = ∑ i : Fin m, qAdicVec q m a i := by rfl

@[simp]
theorem qWeight_zero (q m : ℕ) : qWeight q m 0 = 0 := by
  simp [qWeight]

/-- Every base-$q$ digit is strictly less than $q$ when $q \ge 1$. -/
theorem qAdicDigit_lt {q : ℕ} (hq : 1 ≤ q) (a ℓ : ℕ) : qAdicDigit q a ℓ < q :=
  Nat.mod_lt _ hq

/-- Every $q$-adic vector $[a]_q$ lies in $\mathcal{D}_q^m$ when $q \ge 1$. -/
theorem isQAdicVec_qAdicVec {q m : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    IsQAdicVec q m (qAdicVec q m a) :=
  fun _ ↦ qAdicDigit_lt hq a _

/-- Upper bound $\mathrm{wt}_q(a) \le m(q - 1)$ for all $a \in \mathbb{N}$ when $q \ge 1$. -/
theorem qWeight_le_mul_sub_one {q m : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    qWeight q m a ≤ m * (q - 1) := by
  rw [qWeight_def]
  calc ∑ i : Fin m, qAdicVec q m a i ≤ ∑ _i : Fin m, (q - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (isQAdicVec_qAdicVec hq a i)
    _ = m * (q - 1) := by simp

/-- Stepwise Horner recursion for `vecToNat q (m + 1) v`. -/
theorem vecToNat_succ (q m : ℕ) (v : Fin (m + 1) → ℕ) :
    vecToNat q (m + 1) v = vecToNat q m (fun i ↦ v i.castSucc) * q + v (Fin.last m) := by
  rw [vecToNat, Fin.sum_univ_castSucc]
  have hlast : m + 1 - 1 - (Fin.last m : ℕ) = 0 := by simp
  rw [hlast, pow_zero, mul_one, vecToNat, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : m + 1 - 1 - (i.castSucc : ℕ) = (m - 1 - (i : ℕ)) + 1 := by
    have := i.2; simp; omega
  rw [hcast, pow_succ]
  ring

/-- Reconstructing the integer from $[a]_q$ recovers $a \bmod q^m$. -/
theorem sum_qAdicVec_mul_pow {q m a : ℕ} :
    vecToNat q m (qAdicVec q m a) = a % q ^ m := by
  induction m generalizing a with
  | zero => simp [vecToNat, Nat.mod_one]
  | succ m ih =>
    rw [vecToNat_succ]
    have hcast : (fun i : Fin m ↦ qAdicVec q (m + 1) a i.castSucc) = qAdicVec q m (a / q) := by
      ext i
      dsimp [qAdicVec, qAdicDigit]
      have hexp : m - (i : ℕ) = (m - 1 - (i : ℕ)) + 1 := by
        have := i.2; omega
      rw [hexp, pow_succ', Nat.div_div_eq_div_mul]
    have hlast : qAdicVec q (m + 1) a (Fin.last m) = a % q := by
      dsimp [qAdicVec, qAdicDigit]
      simp
    rw [hcast, @ih (a / q), hlast]
    have hdiv := Nat.div_add_mod (a % q ^ (m + 1)) q
    have h1 : a % q ^ (m + 1) / q = a / q % q ^ m := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h2 : a % q ^ (m + 1) % q = a % q :=
      Nat.mod_mod_of_dvd a (dvd_pow_self q (Nat.succ_ne_zero m))
    rw [h1, h2] at hdiv
    linarith

/-- For $a < q^m$, reconstructing from the $q$-adic vector $[a]_q$ yields $a$. -/
theorem vecToNat_qAdicVec {q m a : ℕ} (ha : a < q ^ m) :
    vecToNat q m (qAdicVec q m a) = a := by
  rw [sum_qAdicVec_mul_pow, Nat.mod_eq_of_lt ha]

/-- Every $q$-adic vector $v \in \mathcal{D}_q^m$ represents an integer strictly less than $q^m$. -/
theorem vecToNat_lt_pow {q m : ℕ} {v : Fin m → ℕ} (hv : IsQAdicVec q m v) :
    vecToNat q m v < q ^ m := by
  induction m with
  | zero => simp [vecToNat]
  | succ m ih =>
    rw [vecToNat_succ, pow_succ]
    have hlt1 : vecToNat q m (fun i ↦ v i.castSucc) < q ^ m := ih (fun i ↦ hv i.castSucc)
    have hlt2 : v (Fin.last m) < q := hv (Fin.last m)
    nlinarith

@[simp]
theorem qAdicVec_vecToNat {q m : ℕ} {v : Fin m → ℕ} (hv : IsQAdicVec q m v) :
    qAdicVec q m (vecToNat q m v) = v := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hq : 1 ≤ q := by have := hv 0; omega
    ext i
    rw [vecToNat_succ]
    set A := vecToNat q m (fun j ↦ v j.castSucc)
    have hlast_lt : v (Fin.last m) < q := hv (Fin.last m)
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hexp : qAdicVec q (m + 1) (A * q + v (Fin.last m)) j.castSucc =
          qAdicVec q m ((A * q + v (Fin.last m)) / q) j := by
        dsimp [qAdicVec, qAdicDigit]
        have h1 : m - (j : ℕ) = (m - 1 - (j : ℕ)) + 1 := by
          have := j.2; omega
        rw [h1, pow_succ', Nat.div_div_eq_div_mul]
      rw [hexp]
      have hdiv : (A * q + v (Fin.last m)) / q = A := by
        rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hlast_lt, zero_add]
      rw [hdiv]
      exact congrFun (ih (fun t ↦ hv t.castSucc)) j
    · dsimp [qAdicVec, qAdicDigit]
      simp only [Nat.sub_self, pow_zero, Nat.div_one]
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlast_lt]

/-- For $v \in \mathcal{D}_q^m$, the $q$-weight of `vecToNat q m v` equals $\sum_i v_i$. -/
theorem qWeight_vecToNat {q m : ℕ} {v : Fin m → ℕ} (hv : IsQAdicVec q m v) :
    qWeight q m (vecToNat q m v) = ∑ i : Fin m, v i := by
  rw [qWeight, qAdicVec_vecToNat hv]

/-- The constant $(q - 1)$-vector reconstructs to $q^m - 1$ for $q \ge 1$. -/
theorem vecToNat_const_sub_one (q m : ℕ) (hq : 1 ≤ q) :
    vecToNat q m (fun _ ↦ q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp [vecToNat]
  | succ m ih =>
    rw [vecToNat_succ, ih, pow_succ]
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have h1 : (q ^ m - 1) * q + (q - 1) + 1 = q ^ m * q := by
      calc (q ^ m - 1) * q + (q - 1) + 1 = (q ^ m - 1) * q + 1 * q := by omega
        _ = (q ^ m - 1 + 1) * q := ( add_mul _ _ _).symm
        _ = q ^ m * q := by rw [Nat.sub_add_cancel hpow]
    omega

/-- The $q$-adic vector of $q^m - 1$ is the constant $(q - 1)$-vector. -/
theorem qAdicVec_pow_sub_one {q m : ℕ} (hq : 1 ≤ q) :
    qAdicVec q m (q ^ m - 1) = fun _ ↦ q - 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · ext i; simp [qAdicVec, qAdicDigit]
  · rw [← vecToNat_const_sub_one q m hq, qAdicVec_vecToNat (fun _ ↦ by omega)]

/-- The $q$-weight of $q^m - 1$ equals $m(q - 1)$. -/
theorem qWeight_pow_sub_one {q m : ℕ} (hq : 1 ≤ q) :
    qWeight q m (q ^ m - 1) = m * (q - 1) := by
  rw [qWeight, qAdicVec_pow_sub_one hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Digitwise complementation identity $[q^m - 1 - a]_q = (q - 1 - a_{m-1}, \dots, q - 1 - a_0)$
for $a \le q^m - 1$. -/
theorem qAdicVec_sub_of_le_pow_sub_one {q m a : ℕ} (hq : 1 ≤ q) (ha : a ≤ q ^ m - 1) :
    qAdicVec q m (q ^ m - 1 - a) = fun i ↦ q - 1 - qAdicVec q m a i := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · ext i; simp [qAdicVec, qAdicDigit]
  · have ha_lt : a < q ^ m := lt_of_le_of_lt ha (Nat.sub_lt (Nat.pow_pos hq) zero_lt_one)
    let w : Fin m → ℕ := fun i ↦ q - 1 - qAdicVec q m a i
    have hw : IsQAdicVec q m w := fun i ↦ by dsimp [w]; omega
    have hsum : vecToNat q m w + a = q ^ m - 1 := by
      conv_lhs => rw [← vecToNat_qAdicVec ha_lt]
      rw [vecToNat, vecToNat, ← Finset.sum_add_distrib, ← vecToNat_const_sub_one q m hq, vecToNat]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      have hlt : qAdicVec q m a i < q := isQAdicVec_qAdicVec hq a i
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have heq : q ^ m - 1 - a = vecToNat q m w := by omega
    rw [heq, qAdicVec_vecToNat hw]

/-- Complement $q$-weight identity $\mathrm{wt}_q(q^m - 1 - a) = m(q - 1) - \mathrm{wt}_q(a)$
for $a \le q^m - 1$. -/
theorem qWeight_sub_pow_sub_one {q m a : ℕ} (hq : 1 ≤ q) (ha : a ≤ q ^ m - 1) :
    qWeight q m (q ^ m - 1 - a) = m * (q - 1) - qWeight q m a := by
  rw [qWeight, qAdicVec_sub_of_le_pow_sub_one hq ha, qWeight]
  set s1 := ∑ i : Fin m, (q - 1 - qAdicVec q m a i)
  set s2 := ∑ i : Fin m, qAdicVec q m a i
  have hadd : s1 + s2 = m * (q - 1) := by
    dsimp [s1, s2]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin m, q - 1 - qAdicVec q m a i + qAdicVec q m a i = q - 1 := fun i ↦ by
      have := isQAdicVec_qAdicVec (m := m) hq a i
      omega
    simp [h1]
  omega

/-! ### 3. Lexicographic order on $\mathcal{D}_q^m$ and the shift matrix $Q$ -/

/-- The $m \times m$ cyclic shift matrix $Q = \begin{bmatrix} \mathbf{0} & 1 \\ I_{m-1} & \mathbf{0}
\end{bmatrix}$ of Section II-B, satisfying $(a_{m-1}, a_{m-2}, \dots, a_0) Q =
(a_{m-2}, \dots, a_0, a_{m-1})$. -/
def shiftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j : Fin m ↦
    if (j : ℕ) + 1 < m then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)
    else (if (i : ℕ) = 0 then 1 else 0)

/-- Definitional expansion of `shiftMatrix`. -/
theorem shiftMatrix_def (m : ℕ) :
    shiftMatrix m = Matrix.of fun i j : Fin m ↦
      if (j : ℕ) + 1 < m then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)
      else (if (i : ℕ) = 0 then 1 else 0) := by
  rfl

/-- Right multiplication by $Q$ cyclically shifts $(v_0, \dots, v_{m-1})$ to
$(v_1, \dots, v_{m-1}, v_0)$. -/
theorem vecMul_shiftMatrix {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℕ) :
    Matrix.vecMul v (shiftMatrix m) =
      fun j : Fin m ↦ v ⟨((j : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ := by
  ext j
  dsimp [Matrix.vecMul, dotProduct, shiftMatrix]
  by_cases hj : (j : ℕ) + 1 < m
  · simp only [hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
    let i₀ : Fin m := ⟨(j : ℕ) + 1, hj⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, Nat.mod_eq_of_lt hj]
    · intro i _ hne
      have hval : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hjeq : (j : ℕ) + 1 = m := by have := j.2; omega
    simp only [hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
    let i₀ : Fin m := ⟨0, hm⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hjeq]
    · intro i _ hne
      have hval : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Right multiplication by $Q^k$ cyclically shifts indices by $k$ modulo $m$. -/
theorem vecMul_shiftMatrix_pow {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℕ) (k : ℕ) :
    Matrix.vecMul v (shiftMatrix m ^ k) =
      fun j : Fin m ↦ v ⟨((j : ℕ) + k) % m, Nat.mod_lt _ hm⟩ := by
  induction k with
  | zero =>
    ext j
    simp [Matrix.vecMul_one, Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, vecMul_shiftMatrix hm]
    ext j
    congr 1
    exact Fin.ext (by
      dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k])

/-- Prefix comparison criterion for the lexicographic order on `Fin m → ℕ`: if `u` and `w` agree on
all indices `< i₀` and `u i₀ < w i₀`, then `toLex u < toLex w`. -/
theorem toLex_lt_of_eq_of_lt {m : ℕ} {u w : Fin m → ℕ} (i₀ : Fin m)
    (heq : ∀ i : Fin m, (i : ℕ) < (i₀ : ℕ) → u i = w i) (hlt : u i₀ < w i₀) :
    toLex u < toLex w :=
  ⟨i₀, fun j hj ↦ heq j hj, hlt⟩

/-- First-digit comparison criterion: if `u 0 < w 0`, then `toLex u < toLex w`. -/
theorem toLex_lt_of_first_lt {m : ℕ} (hm : 1 ≤ m) {u w : Fin m → ℕ}
    (hlt : u ⟨0, hm⟩ < w ⟨0, hm⟩) :
    toLex u < toLex w :=
  toLex_lt_of_eq_of_lt ⟨0, hm⟩ (fun _ hi ↦ by simp at hi) hlt

/-! ### 4. Proposition 1 -/

/-- Strict monotonicity of `vecToNat q m` with respect to the lexicographic order on
$\mathcal{D}_q^m$. -/
theorem vecToNat_strictMono {q m : ℕ} {u w : Fin m → ℕ}
    (hu : IsQAdicVec q m u) (hw : IsQAdicVec q m w) (h : toLex u < toLex w) :
    vecToNat q m u < vecToNat q m w := by
  induction m with
  | zero =>
    obtain ⟨i₀, _, _⟩ := h
    exact Fin.elim0 i₀
  | succ m ih =>
    rw [vecToNat_succ, vecToNat_succ]
    obtain ⟨i₀, heq, hlt⟩ := h
    rcases Fin.eq_castSucc_or_eq_last i₀ with ⟨j₀, rfl⟩ | rfl
    · have hlex' : toLex (fun j : Fin m ↦ u j.castSucc) <
          toLex (fun j : Fin m ↦ w j.castSucc) :=
        ⟨j₀, fun j hj ↦ heq j.castSucc hj, hlt⟩
      have hih := ih (fun j ↦ hu j.castSucc) (fun j ↦ hw j.castSucc) hlex'
      have hlast : u (Fin.last m) < q := hu (Fin.last m)
      nlinarith
    · have hpre_eq : (fun j : Fin m ↦ u j.castSucc) = (fun j : Fin m ↦ w j.castSucc) := by
        ext j
        exact heq j.castSucc (Fin.castSucc_lt_last j)
      rw [hpre_eq]
      exact Nat.add_lt_add_left hlt _

/-- **Proposition 1(1)**: For $0 \le a, b \le n - 1$ (indeed all
$a, b < q^m$), $a = b \iff [a]_q = [b]_q$ and $a < b \iff [a]_q < [b]_q$. -/
theorem prop1_part1 {q m a b : ℕ} (hq : 1 ≤ q) (ha : a < q ^ m) (hb : b < q ^ m) :
    (a = b ↔ qAdicVec q m a = qAdicVec q m b) ∧
    (a < b ↔ toLex (qAdicVec q m a) < toLex (qAdicVec q m b)) := by
  have hlt_iff : a < b ↔ toLex (qAdicVec q m a) < toLex (qAdicVec q m b) := by
    constructor
    · intro hab
      rcases lt_trichotomy (toLex (qAdicVec q m a)) (toLex (qAdicVec q m b)) with h | h | h
      · exact h
      · have heq : qAdicVec q m a = qAdicVec q m b := h
        have := congrArg (vecToNat q m) heq
        rw [vecToNat_qAdicVec ha, vecToNat_qAdicVec hb] at this
        omega
      · have := vecToNat_strictMono (isQAdicVec_qAdicVec hq b) (isQAdicVec_qAdicVec hq a) h
        rw [vecToNat_qAdicVec ha, vecToNat_qAdicVec hb] at this
        omega
    · intro hlex
      have := vecToNat_strictMono (isQAdicVec_qAdicVec hq a) (isQAdicVec_qAdicVec hq b) hlex
      rwa [vecToNat_qAdicVec ha, vecToNat_qAdicVec hb] at this
  refine ⟨⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩, hlt_iff⟩
  have := congrArg (vecToNat q m) h
  rwa [vecToNat_qAdicVec ha, vecToNat_qAdicVec hb] at this

/-- **Proposition 1(2)**: For $0 \le a \le n - 1 = q^m - 2$ and
$0 \le k \le m - 1$ (indeed all $k \in \mathbb{N}$), $[a q^k \bmod n]_q = [a]_q Q^k$. -/
theorem prop1_part2 {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (ha : a < q ^ m - 1) (k : ℕ) :
    qAdicVec q m ((a * q ^ k) % (q ^ m - 1)) =
      Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ k) := by
  have hq1 : 1 ≤ q := by omega
  have h1 : ∀ x < q ^ m - 1,
      qAdicVec q m ((x * q) % (q ^ m - 1)) =
        Matrix.vecMul (qAdicVec q m x) (shiftMatrix m) := by
    intro x hx
    have hx_pow : x < q ^ m := lt_of_lt_of_le hx (Nat.sub_le _ _)
    let v := qAdicVec q m x
    let w := Matrix.vecMul v (shiftMatrix m)
    have hv : IsQAdicVec q m v := isQAdicVec_qAdicVec hq1 x
    have hw : IsQAdicVec q m w := by
      intro i
      change (Matrix.vecMul v (shiftMatrix m)) i < q
      rw [vecMul_shiftMatrix hm]
      exact hv _
    have hvec_eq : x * q = v ⟨0, hm⟩ * (q ^ m - 1) + vecToNat q m w := by
      conv_lhs => rw [← vecToNat_qAdicVec hx_pow]
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [vecToNat, vecToNat, Finset.sum_mul]
      have hsplit_u : (∑ i : Fin m, v i * q ^ (m - 1 - (i : ℕ)) * q) =
          v ⟨0, hm⟩ * q ^ m +
          ∑ i ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩,
            v i * q ^ (m - (i : ℕ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hm⟩)]
        congr 1
        · change v ⟨0, hm⟩ * q ^ (m - 1) * q = v ⟨0, hm⟩ * q ^ m
          rw [mul_assoc, ← pow_succ, ← hm_eq]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
          have hexp : m - 1 - (i : ℕ) + 1 = m - (i : ℕ) := by have := i.2; omega
          rw [mul_assoc, ← pow_succ, hexp]
      have hsplit_w : (∑ j : Fin m, w j * q ^ (m - 1 - (j : ℕ))) =
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩,
            w j * q ^ (m - 1 - (j : ℕ))) +
          w ⟨m - 1, by omega⟩ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨m - 1, by omega⟩)]
        simp
      have hw_last : w ⟨m - 1, by omega⟩ = v ⟨0, hm⟩ := by
        change (Matrix.vecMul v (shiftMatrix m)) ⟨m - 1, by omega⟩ = v ⟨0, hm⟩
        rw [vecMul_shiftMatrix hm]
        apply congrArg v
        exact Fin.ext (by dsimp; rw [Nat.sub_add_cancel hm, Nat.mod_self])
      have hsum_match :
          (∑ i ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩, v i * q ^ (m - (i : ℕ))) =
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩,
            w j * q ^ (m - 1 - (j : ℕ))) := by
        refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ) - 1, by
            have := i.2
            have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
            omega⟩)
          (fun i hi ↦ by
            rw [Finset.mem_erase]
            have := i.2
            have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
            refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
            have hval := congrArg Fin.val h; dsimp at hval; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have hi₁0 : (i₁ : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi₁) (Fin.ext h0)
            have hi₂0 : (i₂ : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi₂) (Fin.ext h0)
            have hval := congrArg Fin.val h; dsimp at hval
            exact Fin.ext (by omega))
          (fun j hj ↦ by
            have hjm : (j : ℕ) ≠ m - 1 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h0)
            have := j.2
            refine ⟨⟨(j : ℕ) + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
            rw [Finset.mem_erase]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              Finset.mem_univ _⟩)
          (fun i hi ↦ by
            have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
            have := i.2
            change v i * q ^ (m - (i : ℕ)) =
              (Matrix.vecMul v (shiftMatrix m)) ⟨(i : ℕ) - 1, by omega⟩ *
                q ^ (m - 1 - ((i : ℕ) - 1))
            rw [vecMul_shiftMatrix hm]
            have h1 : ((i : ℕ) - 1 + 1) % m = (i : ℕ) := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
            have h2 : m - 1 - ((i : ℕ) - 1) = m - (i : ℕ) := by omega
            rw [h2]
            congr 2
            exact Fin.ext h1.symm)
      rw [hsplit_u, hsplit_w, hw_last, hsum_match]
      have hpow1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq1
      zify [hpow1]
      ring
    have hw_lt : vecToNat q m w < q ^ m - 1 := by
      have hle : vecToNat q m w ≤ q ^ m - 1 :=
        Nat.le_sub_one_of_lt (vecToNat_lt_pow hw)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hconst : w = fun _ ↦ q - 1 := by
          rw [← qAdicVec_vecToNat hw, heq, qAdicVec_pow_sub_one hq1]
        have hv_const : v = fun _ ↦ q - 1 := by
          ext i
          have hi := congrFun hconst ⟨((i : ℕ) + (m - 1)) % m, Nat.mod_lt _ hm⟩
          change (Matrix.vecMul v (shiftMatrix m)) _ = q - 1 at hi
          rw [vecMul_shiftMatrix hm] at hi
          have hmod : (((i : ℕ) + (m - 1)) % m + 1) % m = (i : ℕ) := by
            rw [Nat.mod_add_mod, show (i : ℕ) + (m - 1) + 1 = (i : ℕ) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          convert hi using 2
          exact Fin.ext hmod.symm
        have hx_eq : x = q ^ m - 1 := by
          rw [← vecToNat_qAdicVec hx_pow]
          change vecToNat q m v = q ^ m - 1
          rw [hv_const, vecToNat_const_sub_one q m hq1]
        omega
      · exact hlt
    have hmod_eq : (x * q) % (q ^ m - 1) = vecToNat q m w := by
      rw [hvec_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw_lt]
    rw [hmod_eq, qAdicVec_vecToNat hw]
  induction k with
  | zero =>
    rw [pow_zero, mul_one, Nat.mod_eq_of_lt ha, pow_zero, Matrix.vecMul_one]
  | succ k ih =>
    have hpow := two_le_pow hq hm
    have hlt_k : (a * q ^ k) % (q ^ m - 1) < q ^ m - 1 := Nat.mod_lt _ (by omega)
    have hstep : (a * q ^ (k + 1)) % (q ^ m - 1) =
        (((a * q ^ k) % (q ^ m - 1)) * q) % (q ^ m - 1) := by
      rw [pow_succ, ← mul_assoc, Nat.mod_mul_mod]
    rw [hstep, h1 _ hlt_k, ih, Matrix.vecMul_vecMul, ← pow_succ]

/-- Invariance of $q$-weight $\mathrm{wt}_q$ under cyclic shift $a \mapsto a q^k \bmod (q^m - 1)$
for $0 \le a < q^m - 1$. -/
theorem qWeight_mul_pow_mod {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (ha : a < q ^ m - 1) (k : ℕ) :
    qWeight q m ((a * q ^ k) % (q ^ m - 1)) = qWeight q m a := by
  rw [qWeight, prop1_part2 hq hm ha k, vecMul_shiftMatrix_pow hm, qWeight]
  have hk_lt : k % m < m := Nat.mod_lt k hm
  have hkm1 : (k + (m - k % m)) % m = 0 := by
    rw [← Nat.mod_add_mod, show k % m + (m - k % m) = m by omega, Nat.mod_self]
  have hkm2 : (m - k % m + k) % m = 0 := by
    rw [add_comm (m - k % m) k, hkm1]
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ ⟨((j : ℕ) + k) % m, Nat.mod_lt _ hm⟩
      invFun := fun j ↦ ⟨((j : ℕ) + (m - k % m)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun j ↦ Fin.ext (by
        dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod (j : ℕ), hkm1, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt j.2])
      right_inv := fun j ↦ Fin.ext (by
        dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod (j : ℕ), hkm2, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt j.2]) }
  exact Equiv.sum_comp σ (qAdicVec q m a)

/-- **Proposition 1(3)**: For $0 \le a \le n - 1 = q^m - 2$,
$a = \mathrm{cl}(a)$ if and only if $[a]_q Q^k \ge [a]_q$ for all $1 \le k \le m - 1$. -/
theorem prop1_part3 {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (ha : a < q ^ m - 1) :
    a = cosetLeader q m a ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
        toLex (qAdicVec q m a) ≤ toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ k)) := by
  have hq1 : 1 ≤ q := by omega
  have ha_pow : a < q ^ m := lt_of_lt_of_le ha (Nat.sub_le _ _)
  rw [eq_comm, cosetLeader_eq_iff hm ha]
  constructor
  · intro h k hk1 hkm
    have hk_lt : k < m := by omega
    have hmem : (a * q ^ k) % (q ^ m - 1) ∈ cyclotomicCosetNat q m a := by
      rw [mem_cyclotomicCosetNat]; exact ⟨k, hk_lt, rfl⟩
    have hle := h _ hmem
    have hlt_pow : (a * q ^ k) % (q ^ m - 1) < q ^ m :=
      lt_of_lt_of_le (lt_of_mem_cyclotomicCosetNat hq hm hmem) (Nat.sub_le _ _)
    rw [← prop1_part2 hq hm ha k]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]
    · exact le_of_lt ((prop1_part1 hq1 ha_pow hlt_pow).2.mp hlt)
  · intro h x hx
    obtain ⟨k, hkm, rfl⟩ := mem_cyclotomicCosetNat.mp hx
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero, mul_one, Nat.mod_eq_of_lt ha]
    · have hlex := h k (by omega) (by omega)
      rw [← prop1_part2 hq hm ha k] at hlex
      have hlt_pow : (a * q ^ k) % (q ^ m - 1) < q ^ m :=
        lt_of_lt_of_le (lt_of_mem_cyclotomicCosetNat hq hm hx) (Nat.sub_le _ _)
      rcases eq_or_lt_of_le hlex with heq | hlt
      · have hvec : qAdicVec q m a = qAdicVec q m ((a * q ^ k) % (q ^ m - 1)) := heq
        exact le_of_eq ((prop1_part1 hq1 ha_pow hlt_pow).1.mpr hvec)
      · exact le_of_lt ((prop1_part1 hq1 ha_pow hlt_pow).2.mpr hlt)

/-- Strict shift sufficiency for coset leaders (Equation (10) `\label{suf}`): if
$[a]_q Q^k > [a]_q$ for all $1 \le k \le m - 1$, then $\mathrm{cl}(a) = a$. -/
theorem cosetLeader_eq_self_of_shift_gt {q m a : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (ha : a < q ^ m - 1)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 →
      toLex (qAdicVec q m a) < toLex (Matrix.vecMul (qAdicVec q m a) (shiftMatrix m ^ k))) :
    cosetLeader q m a = a :=
  ((prop1_part3 hq hm ha).mpr fun k hk1 hkm ↦ le_of_lt (h k hk1 hkm)).symm

end Papers.arxiv_2607_28741

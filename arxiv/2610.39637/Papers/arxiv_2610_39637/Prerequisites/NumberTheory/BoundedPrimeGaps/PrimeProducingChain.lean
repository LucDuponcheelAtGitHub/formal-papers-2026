module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import Mathlib.Data.Fin.VecNotation

import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.BoundedPrimeGaps.PrimeProducingCompactness
import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockPositiveDensity
import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockSimplexWeight

/-!
# Prime-Producing Tuples and the Tao–Ziegler Prime-Producing Chain Theorem

This module formalizes *prime-producing tuples* `h : Fin k → ℕ` — finite shift tuples for which
infinitely many `n : ℕ` make `n + h i` simultaneously prime for all `i : Fin k` — together with
their elementary structural properties, local congruence obstructions, and the **Tao–Ziegler
prime-producing chain theorem** (Tao and Ziegler 2023) proved unconditionally under standard Lean
axioms:
* **Prime-producing tuples (`Nat.IsPrimeProducingTuple`)**: definition as infinitude of
  `{n : ℕ | ∀ i : Fin k, Nat.Prime (n + h i)}`, cofinal characterizations (`∀ N, ∃ n > N, ...` and
  `∀ N, ∃ n ≥ N, ...`), unconditional base cases at `k = 0` and `k = 1` (via Euclid's theorem on the
  infinitude of primes), functoriality under index reindexing (`h ∘ f`), and invariance under
  downward and upward constant shift translations (`fun i ↦ h i - c` when `∀ i, c ≤ h i`, and
  `fun i ↦ h i + c`);
* **Prime-admissibility necessity and sharpness under standard Lean axioms**: every prime-producing
  tuple has prime-admissible image `(Finset.univ.image h).IsPrimeAdmissible` and constant parity
  across coordinates (`h i % 2 = h j % 2`), yielding concrete unconditional non-existence results
  for `![0, 1]` and for `fun i : Fin k ↦ (i : ℕ)` whenever `2 ≤ k`;
* **Tao–Ziegler prime-producing chain (`Nat.tao_ziegler_exists_primeProducing_chain`) and
  corollaries**: proved under standard Lean axioms by combining the multi-block positive prime-hit
  density theorem (`Nat.exists_block_sieve_positive_density`) on factorial admissible blocks
  `Nat.factorialBlock Nat.blockSize` with the weak-* compactness and Bergelson intersectivity
  extraction theorem (`Nat.exists_strictMono_infinite_primes_of_block_density`), yielding a strictly
  increasing sequence `h : ℕ → ℕ` whose every initial `k`-tuple is prime-producing, tail-shifted
  chains with `m ≤ h 0`, normalized chains with `h 0 = 0`, strictly increasing prime-producing
  `k`-tuples for every `k : ℕ`, and `k`-element prime-admissible finite subsets `H ⊆ ℕ` realizing
  simultaneous primality of `n + H` infinitely often.

## Main declarations

* `Nat.IsPrimeProducingTuple`, `Nat.isPrimeProducingTuple_def`, `Nat.isPrimeProducingTuple_iff`,
  `Nat.isPrimeProducingTuple_iff_forall_exists_gt`,
  `Nat.isPrimeProducingTuple_iff_forall_exists_ge`: prime-producing tuples and cofinal
  characterizations.
* `Nat.isPrimeProducingTuple_empty`, `Nat.isPrimeProducingTuple_singleton`,
  `Nat.IsPrimeProducingTuple.comp`, `Nat.IsPrimeProducingTuple.sub_const`,
  `Nat.IsPrimeProducingTuple.add_const`: unconditional `k = 0, 1` base cases, reindexing closure,
  and additive/subtractive shift invariance under standard Lean axioms.
* `Nat.IsPrimeProducingTuple.isPrimeAdmissible_image`, `Nat.IsPrimeProducingTuple.mod_two_eq`,
  `Nat.not_isPrimeProducingTuple_zero_one`, `Nat.not_isPrimeProducingTuple_val_of_two_le`:
  necessity of `Finset.IsPrimeAdmissible`, parity constancy, and sharpness counterexamples under
  standard Lean axioms.
* `Nat.tao_ziegler_exists_primeProducing_chain`: Tao–Ziegler prime-producing chain theorem, proved
  unconditionally under standard Lean axioms.
* `Nat.exists_primeProducing_chain_ge`, `Nat.exists_primeProducing_chain_zero_eq_zero`,
  `Nat.exists_isPrimeProducingTuple_strictMono`,
  `Nat.exists_finset_isPrimeAdmissible_infinite_forall_prime`: normalized chains and finite
  prime-producing tuple/set corollaries.
-/

@[expose] public section

namespace Nat

/-! ### 1. Prime-Producing Tuples, Base Cases, and Shift Invariance -/

/-- A finite tuple `h : Fin k → ℕ` is *prime-producing* if there are infinitely many `n : ℕ` such
that `n + h i` is prime for every index `i : Fin k`. -/
def IsPrimeProducingTuple {k : ℕ} (h : Fin k → ℕ) : Prop :=
  {n : ℕ | ∀ i : Fin k, Nat.Prime (n + h i)}.Infinite

/-- Definitional equality for `Nat.IsPrimeProducingTuple`. -/
theorem isPrimeProducingTuple_def {k : ℕ} (h : Fin k → ℕ) :
    IsPrimeProducingTuple h = {n : ℕ | ∀ i : Fin k, Nat.Prime (n + h i)}.Infinite :=
  rfl

/-- Unfolding characterization of `Nat.IsPrimeProducingTuple` as infinitude of simultaneous prime
shifts. -/
@[simp, grind =]
lemma isPrimeProducingTuple_iff {k : ℕ} {h : Fin k → ℕ} :
    IsPrimeProducingTuple h ↔ {n : ℕ | ∀ i : Fin k, Nat.Prime (n + h i)}.Infinite :=
  Iff.rfl

/-- Cofinal strict-inequality characterization of `Nat.IsPrimeProducingTuple`: `h` is
prime-producing if and only if for every threshold `N : ℕ`, some `n > N` makes `n + h i` prime for
all `i : Fin k`. -/
theorem isPrimeProducingTuple_iff_forall_exists_gt {k : ℕ} {h : Fin k → ℕ} :
    IsPrimeProducingTuple h ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i : Fin k, Nat.Prime (n + h i) := by
  rw [isPrimeProducingTuple_iff, Set.infinite_iff_exists_gt]
  exact forall_congr' fun N ↦ ⟨fun ⟨n, hn, hN⟩ ↦ ⟨n, hN, hn⟩, fun ⟨n, hN, hn⟩ ↦ ⟨n, hn, hN⟩⟩

/-- Cofinal weak-inequality characterization of `Nat.IsPrimeProducingTuple`: `h` is prime-producing
if and only if for every threshold `N : ℕ`, some `n ≥ N` makes `n + h i` prime for all
`i : Fin k`. -/
theorem isPrimeProducingTuple_iff_forall_exists_ge {k : ℕ} {h : Fin k → ℕ} :
    IsPrimeProducingTuple h ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i : Fin k, Nat.Prime (n + h i) := by
  rw [isPrimeProducingTuple_iff_forall_exists_gt]
  refine ⟨fun hgt N ↦ ?_, fun hge N ↦ ?_⟩
  · obtain ⟨n, hNn, hn⟩ := hgt N
    exact ⟨n, hNn.le, hn⟩
  · obtain ⟨n, hNn, hn⟩ := hge (N + 1)
    exact ⟨n, Nat.lt_of_succ_le hNn, hn⟩

/-- Every empty tuple `h : Fin 0 → ℕ` is unconditionally prime-producing under standard Lean
axioms. -/
theorem isPrimeProducingTuple_empty (h : Fin 0 → ℕ) : IsPrimeProducingTuple h :=
  isPrimeProducingTuple_iff_forall_exists_gt.mpr fun N ↦
    ⟨N + 1, Nat.lt_succ_self N, fun i ↦ i.elim0⟩

/-- Every singleton tuple `h : Fin 1 → ℕ` is unconditionally prime-producing under standard Lean
axioms (proved from Euclid's theorem on the infinitude of primes). -/
theorem isPrimeProducingTuple_singleton (h : Fin 1 → ℕ) : IsPrimeProducingTuple h := by
  rw [isPrimeProducingTuple_iff_forall_exists_gt]
  intro N
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (N + h 0 + 1)
  refine ⟨p - h 0, by omega, fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  have heq : p - h 0 + h 0 = p := by omega
  rwa [heq]

/-- Reindexing functoriality: pulling back a prime-producing tuple `h : Fin k → ℕ` along any map
`f : Fin m → Fin k` yields a prime-producing tuple `h ∘ f`. -/
theorem IsPrimeProducingTuple.comp {k m : ℕ} {h : Fin k → ℕ} (hh : IsPrimeProducingTuple h)
    (f : Fin m → Fin k) : IsPrimeProducingTuple (h ∘ f) := by
  rw [isPrimeProducingTuple_iff] at hh ⊢
  refine hh.mono fun _ hn i ↦ ?_
  exact hn (f i)

/-- Downward constant-shift invariance: if `h : Fin k → ℕ` is prime-producing and `c ≤ h i` for all
`i : Fin k`, then `fun i ↦ h i - c` is prime-producing. -/
theorem IsPrimeProducingTuple.sub_const {k : ℕ} {h : Fin k → ℕ} (hh : IsPrimeProducingTuple h)
    (c : ℕ) (hc : ∀ i : Fin k, c ≤ h i) : IsPrimeProducingTuple (fun i ↦ h i - c) := by
  rw [isPrimeProducingTuple_iff_forall_exists_gt] at hh ⊢
  intro N
  obtain ⟨n, hNn, hn⟩ := hh N
  refine ⟨n + c, by omega, fun i ↦ ?_⟩
  have hci : c ≤ h i := hc i
  have heq : n + c + (h i - c) = n + h i := by omega
  rw [heq]
  exact hn i

/-- Upward constant-shift invariance: if `h : Fin k → ℕ` is prime-producing and `c : ℕ`, then
`fun i ↦ h i + c` is prime-producing. -/
theorem IsPrimeProducingTuple.add_const {k : ℕ} {h : Fin k → ℕ} (hh : IsPrimeProducingTuple h)
    (c : ℕ) : IsPrimeProducingTuple (fun i ↦ h i + c) := by
  rw [isPrimeProducingTuple_iff_forall_exists_gt] at hh ⊢
  intro N
  obtain ⟨n, hNcn, hn⟩ := hh (N + c)
  refine ⟨n - c, by omega, fun i ↦ ?_⟩
  have heq : n - c + (h i + c) = n + h i := by omega
  rw [heq]
  exact hn i

/-! ### 2. Prime-Admissibility Necessity and Sharpness Counterexamples -/

/-- Local congruence necessity: the coordinate image `Finset.univ.image h` of every prime-producing
tuple `h : Fin k → ℕ` is prime-admissible (`Finset.IsPrimeAdmissible`). -/
theorem IsPrimeProducingTuple.isPrimeAdmissible_image {k : ℕ} {h : Fin k → ℕ}
    (hh : IsPrimeProducingTuple h) : (Finset.univ.image h).IsPrimeAdmissible := by
  by_contra hnot
  refine not_prime_clusters_card_of_not_isPrimeAdmissible hnot fun N ↦ ?_
  obtain ⟨n, hNn, hn⟩ := isPrimeProducingTuple_iff_forall_exists_ge.mp hh N
  refine ⟨n, hNn, ?_⟩
  have hfilt : (Finset.univ.image h).filter (fun x ↦ Nat.Prime (n + x)) = Finset.univ.image h := by
    refine Finset.filter_eq_self.mpr fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn i
  rw [hfilt]

/-- Parity constancy: all coordinates of a prime-producing tuple `h : Fin k → ℕ` lie in the same
residue class modulo `2`. -/
theorem IsPrimeProducingTuple.mod_two_eq {k : ℕ} {h : Fin k → ℕ} (hh : IsPrimeProducingTuple h)
    (i j : Fin k) : h i % 2 = h j % 2 := by
  obtain ⟨n, hn2, hn⟩ := isPrimeProducingTuple_iff_forall_exists_gt.mp hh 2
  have hpi : (n + h i) % 2 = 1 := by
    rcases (hn i).eq_two_or_odd with heq | hodd
    · omega
    · exact hodd
  have hpj : (n + h j) % 2 = 1 := by
    rcases (hn j).eq_two_or_odd with heq | hodd
    · omega
    · exact hodd
  omega

/-- Concrete sharpness counterexample: the consecutive pair `![0, 1]` is not prime-producing. -/
theorem not_isPrimeProducingTuple_zero_one : ¬ IsPrimeProducingTuple ![0, 1] := by
  intro hh
  have himg : (Finset.univ : Finset (Fin 2)).image ![0, 1] = {0, 1} := by decide
  exact Finset.not_isPrimeAdmissible_zero_one (himg ▸ hh.isPrimeAdmissible_image)

/-- Discrete-interval sharpness: for every `k ≥ 2`, the consecutive tuple
`fun i : Fin k ↦ (i : ℕ)` is not prime-producing. -/
theorem not_isPrimeProducingTuple_val_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPrimeProducingTuple (fun i : Fin k ↦ (i : ℕ)) := by
  intro hh
  have himg : (Finset.univ : Finset (Fin k)).image (fun i : Fin k ↦ (i : ℕ)) = Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact Finset.not_isPrimeAdmissible_range hk (himg ▸ hh.isPrimeAdmissible_image)

/-! ### 3. The Tao–Ziegler Prime-Producing Chain Theorem and Corollaries -/

/-- **Tao–Ziegler Prime-Producing Chain Theorem** (Tao and Ziegler 2023, *J. Anal. Math.* 151,
375–389, Theorem 1.5): there exists a strictly increasing sequence `h : ℕ → ℕ` such that for
every `k : ℕ`, the initial `k`-tuple `fun i : Fin k ↦ h i` is prime-producing. -/
theorem tao_ziegler_exists_primeProducing_chain :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ k : ℕ, IsPrimeProducingTuple (fun i : Fin k ↦ h i) := by
  obtain ⟨c₀, hc₀, hdens⟩ := exists_block_sieve_positive_density
  have hH_ne : ∀ j : ℕ, (factorialBlock blockSize j).Nonempty := fun j ↦
    Finset.card_pos.mp ((card_factorialBlock blockSize j).symm ▸
      Nat.lt_of_lt_of_le (by norm_num) (eight_le_blockSize j))
  have hH_mono : ∀ j₁ j₂ : ℕ, j₁ < j₂ →
      ∀ x ∈ factorialBlock blockSize j₁, ∀ y ∈ factorialBlock blockSize j₂, x < y :=
    fun _ _ hj _ hx _ hy ↦ factorialBlock_lt_of_lt hj hx hy
  obtain ⟨h, hh_mono, hh_inf⟩ :=
    exists_strictMono_infinite_primes_of_block_density (factorialBlock blockSize)
      hH_ne hH_mono hc₀ hdens
  exact ⟨h, hh_mono, fun k ↦ isPrimeProducingTuple_iff.mpr (hh_inf k)⟩

/-- Tail-shifted Tao–Ziegler chain: for every lower bound `m : ℕ`, there exists a strictly
increasing sequence `h : ℕ → ℕ` with `m ≤ h 0` whose every initial `k`-tuple is prime-producing. -/
theorem exists_primeProducing_chain_ge (m : ℕ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ m ≤ h 0 ∧
      ∀ k : ℕ, IsPrimeProducingTuple (fun i : Fin k ↦ h i) := by
  obtain ⟨h, hh_mono, hh_chain⟩ := tao_ziegler_exists_primeProducing_chain
  refine ⟨fun n ↦ h (n + m), fun a b hab ↦ hh_mono (Nat.add_lt_add_right hab m), ?_, fun k ↦ ?_⟩
  · have hm : m ≤ h m := hh_mono.id_le m
    simpa only [Nat.zero_add] using hm
  · let f : Fin k → Fin (k + m) := fun i ↦ ⟨(i : ℕ) + m, Nat.add_lt_add_right i.isLt m⟩
    exact (hh_chain (k + m)).comp f

/-- Zero-anchored Tao–Ziegler chain: there exists a strictly increasing sequence `h : ℕ → ℕ` with
`h 0 = 0` whose every initial `k`-tuple is prime-producing. -/
theorem exists_primeProducing_chain_zero_eq_zero :
    ∃ h : ℕ → ℕ, StrictMono h ∧ h 0 = 0 ∧
      ∀ k : ℕ, IsPrimeProducingTuple (fun i : Fin k ↦ h i) := by
  obtain ⟨h, hh_mono, hh_chain⟩ := tao_ziegler_exists_primeProducing_chain
  refine ⟨fun n ↦ h n - h 0, ?_, Nat.sub_self (h 0), fun k ↦ ?_⟩
  · intro a b hab
    exact Nat.sub_lt_sub_right (hh_mono.monotone (Nat.zero_le a)) (hh_mono hab)
  · exact (hh_chain k).sub_const (h 0) fun i ↦ hh_mono.monotone (Nat.zero_le i)

/-- Existence of strictly increasing prime-producing `k`-tuples: for every `k : ℕ`, there exists a
strictly increasing tuple `h : Fin k → ℕ` that is prime-producing. -/
theorem exists_isPrimeProducingTuple_strictMono (k : ℕ) :
    ∃ h : Fin k → ℕ, StrictMono h ∧ IsPrimeProducingTuple h := by
  obtain ⟨h, hh_mono, hh_chain⟩ := tao_ziegler_exists_primeProducing_chain
  exact ⟨fun i ↦ h i, fun _ _ hij ↦ hh_mono hij, hh_chain k⟩

/-- Existential finite-set form of prime-producing `k`-tuples: for every `k : ℕ`, there exists a
prime-admissible finite set `H : Finset ℕ` of cardinality `k` such that infinitely many `n : ℕ`
make `n + x` prime for every `x ∈ H`. -/
theorem exists_finset_isPrimeAdmissible_infinite_forall_prime (k : ℕ) :
    ∃ H : Finset ℕ, H.card = k ∧ H.IsPrimeAdmissible ∧
      {n : ℕ | ∀ x ∈ H, Nat.Prime (n + x)}.Infinite := by
  obtain ⟨h, hh_mono, hh⟩ := exists_isPrimeProducingTuple_strictMono k
  refine ⟨Finset.univ.image h, ?_, hh.isPrimeAdmissible_image, ?_⟩
  · rw [Finset.card_image_of_injective _ hh_mono.injective, Finset.card_fin]
  · refine (isPrimeProducingTuple_iff.mp hh).mono fun n hn x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn i

end Nat

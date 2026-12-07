module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24936.Sequences
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collision-Free Prime Modulus and the FLLJ-POLY Cipher

This module formalizes Section 2.2 of Karagöz and Özgür (`arXiv:2606.24936v1`), comprising:
1. The discriminant-like product $\Delta = \prod_{1 \le i < j \le N} (x_i - x_j)$, collision-free
   primes $P$ for a finite alphabet $\mathcal{C} \subseteq \mathbb{Z}$, the finite set
   $\mathcal{F}$ of forbidden primes, existence of infinitely many admissible primes, and the
   well-defined inverse modular reduction map $\rho_P^{-1}$.
2. The position-dependent alphabet selector $\sigma = (v^2 + i + j) \bmod 3$, symbol-to-sequence
   assignment using Fibonacci, Leonardo, Jacobsthal, and Lucas sequences, and the quadratic
   non-autonomous per-block key schedule $a_0, a_1, \ldots, a_{k-1}$.
3. The $3 \times 3$ block decomposition of $3m \times 3m$ matrices, block encryption and decryption
   with powers of the Leonardo $Q$-matrix, determinant-and-cofactor entry hiding and recovery,
   and the end-to-end FLLJ-POLY round-trip theorem.

## Main declarations

- `Papers.arxiv_2606_24936.discriminantProd`,
  `Papers.arxiv_2606_24936.discriminantProd_ne_zero`: the discriminant-like product $\Delta$ and
  its nonvanishing for injective sequences.
- `Papers.arxiv_2606_24936.IsCollisionFreePrime`, `Papers.arxiv_2606_24936.forbiddenPrimes`,
  `Papers.arxiv_2606_24936.exists_collisionFreePrime_gt`,
  `Papers.arxiv_2606_24936.invReduceModP_intCast`: collision-free prime modulus criterion and
  well-defined inverse reduction $\rho_P^{-1}$.
- `Papers.arxiv_2606_24936.selector`, `Papers.arxiv_2606_24936.symbolValue`,
  `Papers.arxiv_2606_24936.letterOccurrenceCount`,
  `Papers.arxiv_2606_24936.separatorOccurrenceCount`,
  `Papers.arxiv_2606_24936.substituteMatrix`, `Papers.arxiv_2606_24936.TablesDisjoint`,
  `Papers.arxiv_2606_24936.decodeSymbolValue`,
  `Papers.arxiv_2606_24936.keySchedule`, `Papers.arxiv_2606_24936.keySchedule_eq_of_modEq`:
  polyalphabetic selector, character occurrence counting, substitution, reverse lookup, and key
  schedule.
- `Papers.arxiv_2606_24936.blockOf`, `Papers.arxiv_2606_24936.assembleBlocks`,
  `Papers.arxiv_2606_24936.encryptBlock`, `Papers.arxiv_2606_24936.decryptBlock`,
  `Papers.arxiv_2606_24936.entryCofactor`, `Papers.arxiv_2606_24936.recoverHiddenEntry_eq`,
  `Papers.arxiv_2606_24936.rowWiseScanOrder`, `Papers.arxiv_2606_24936.selectHiddenPos`,
  `Papers.arxiv_2606_24936.flljPolyMatrixEncode`, `Papers.arxiv_2606_24936.flljPolyMatrixDecode`,
  `Papers.arxiv_2606_24936.flljPolyEncode`, `Papers.arxiv_2606_24936.flljPolyDecode`,
  `Papers.arxiv_2606_24936.flljPolyDecode_encode`: block decomposition, cofactor recovery, and
  end-to-end FLLJ-POLY encryption/decryption correctness.

## Source correspondence

`Karagoz-Ozgur.tex` (Section 2.2):
- Section 2.1.1 (Definition 2.1): `discriminantProd`,
  `discriminantProd_ne_zero`, `IsCollisionFreePrime`, `forbiddenPrimes`,
  `not_isCollisionFreePrime_iff_mem_forbiddenPrimes`,
  `isCollisionFreePrime_iff_not_dvd_discriminant`, `isCollisionFreePrime_iff_injOn_intCast`,
  `exists_collisionFreePrime_gt`, `invReduceModP`, `invReduceModP_intCast`
- Encoding Steps 3--5: `keySchedule`, `keyScheduleOfResidue`, `keySchedule_eq_of_modEq`,
  `selector`, `symbolValue`, `cipherAlphabet`, `letterOccurrenceCount`,
  `separatorOccurrenceCount`, `substituteMatrix`, `TablesDisjoint`, `decodeSymbolValue`
- Encoding Steps 6--9 and Decoding Steps 1--6: `blockOf`, `assembleBlocks`,
  `assembleBlocks_blockOf`, `blockOf_assembleBlocks`, `encryptBlock`, `decryptBlock`,
  `decryptBlock_encryptBlock`, `det_encryptBlock`, `entryCofactor`,
  `det_eq_det_update_zero_add_mul_cofactor`, `recoverHiddenEntry`, `recoverHiddenEntry_eq`,
  `reconstructBlock`, `reconstructBlock_eq`, `baseRowWiseOrder`, `rowWiseScanOrder`,
  `selectHiddenPos`, `CiphertextBlock`, `encodeBlockPacket`, `decodeBlockPacket`,
  `flljPolyMatrixEncode`, `flljPolyMatrixDecode`, `flljPolyMatrixDecode_encode`,
  `flljPolyEncode`, `flljPolyDecode`, `flljPolyDecode_encode`

## Formalization Notes

- In Step 8 (`Karagoz-Ozgur.tex`, lines 692--696), the manuscript mentions selecting the
  `((k + 1) mod 9)`-th entry when the `(k mod 9)`-th cofactor vanishes modulo `P` and also
  states that the encoder selects the first entry in row-wise order whose cofactor is nonzero
  modulo `P`, transmitting its index (or the full block if none exists). `rowWiseScanOrder k`
  unifies both by starting at the `(k mod 9)`-th entry (1-indexed, wrapping `0 ↦ 9`) and
  scanning cyclically in row-wise order, so `(k + 1) mod 9` is checked immediately after
  `k mod 9`, and `CiphertextBlock` records `hiddenPos : Option (Fin 3 × Fin 3)` with `none`
  fallback when all nine cofactors vanish.
- `IsCollisionFreePrime.mono` is provided so collision-freeness on any subset (e.g., the
  97-element alphabet of Tables 1--3 or the used entries of Example 2.1) follows directly from
  the full alphabet.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### 1. Collision-free prime modulus -/

private lemma natPrime_dvd_prod_iff {α : Type*} {P : ℕ} (hP : P.Prime)
    (s : Finset α) (f : α → ℕ) :
    P ∣ ∏ a ∈ s, f a ↔ ∃ a ∈ s, P ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hP.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hP.dvd_mul, ih]
    simp

private lemma intPrime_dvd_prod_iff {α : Type*} {p : ℤ} (hp : Prime p)
    (s : Finset α) (f : α → ℤ) :
    p ∣ ∏ a ∈ s, f a ↔ ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- The discriminant-like product $\Delta = \prod_{1 \le i < j \le N} (x_i - x_j)$
for a finite tuple $x : \mathrm{Fin}\, N \to \mathbb{Z}$. -/
@[expose] def discriminantProd {N : ℕ} (x : Fin N → ℤ) : ℤ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (x i - x j)

/-- Definitional equation for `discriminantProd`. -/
theorem discriminantProd_def {N : ℕ} (x : Fin N → ℤ) :
    discriminantProd x =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (x i - x j) := rfl

/-- If $x : \mathrm{Fin}\, N \to \mathbb{Z}$ is injective, then $\Delta \neq 0$. -/
theorem discriminantProd_ne_zero {N : ℕ} {x : Fin N → ℤ} (hx : Function.Injective x) :
    discriminantProd x ≠ 0 := by
  rw [discriminantProd_def, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact sub_ne_zero.mpr (fun h ↦ hj.ne (hx h))

/-- A prime $P$ is *collision-free* for a finite alphabet $\mathcal{C} \subseteq \mathbb{Z}$ if
$P \nmid (x - y)$ for all distinct $x, y \in \mathcal{C}$ (Definition 2.1). -/
@[expose] def IsCollisionFreePrime (P : ℕ) (C : Finset ℤ) : Prop :=
  P.Prime ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ ((P : ℤ) ∣ x - y)

/-- Definitional equivalence for `IsCollisionFreePrime`. -/
theorem isCollisionFreePrime_def (P : ℕ) (C : Finset ℤ) :
    IsCollisionFreePrime P C ↔
      P.Prime ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ ((P : ℤ) ∣ x - y) := Iff.rfl

/-- Collision-freeness is antitone in the alphabet: a collision-free prime for `C₂` is also
collision-free for any subset `C₁ ⊆ C₂`. -/
theorem IsCollisionFreePrime.mono {P : ℕ} {C₁ C₂ : Finset ℤ}
    (hsub : C₁ ⊆ C₂) (hP : IsCollisionFreePrime P C₂) :
    IsCollisionFreePrime P C₁ :=
  ⟨hP.1, fun x hx y hy hxy ↦ hP.2 x (hsub hx) y (hsub hy) hxy⟩

/-- The finite set $\mathcal{F}$ of forbidden primes dividing the product of pairwise differences
of distinct elements of $\mathcal{C}$. -/
@[expose] def forbiddenPrimes (C : Finset ℤ) : Finset ℕ :=
  (∏ p ∈ C.offDiag, (p.1 - p.2).natAbs).primeFactors

/-- Definitional equation for `forbiddenPrimes`. -/
theorem forbiddenPrimes_def (C : Finset ℤ) :
    forbiddenPrimes C = (∏ p ∈ C.offDiag, (p.1 - p.2).natAbs).primeFactors := rfl

/-- A prime $P$ fails to be collision-free for $\mathcal{C}$ if and only if
$P \in \mathcal{F}$. -/
theorem not_isCollisionFreePrime_iff_mem_forbiddenPrimes {P : ℕ} (hP : P.Prime) (C : Finset ℤ) :
    ¬ IsCollisionFreePrime P C ↔ P ∈ forbiddenPrimes C := by
  have hprod_ne : (∏ p ∈ C.offDiag, (p.1 - p.2).natAbs) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hp.2.2)
  rw [forbiddenPrimes_def, Nat.mem_primeFactors, and_iff_left hprod_ne, and_iff_right hP,
    natPrime_dvd_prod_iff hP, isCollisionFreePrime_def, not_and_or,
    or_iff_right (not_not.mpr hP)]
  push Not
  simp only [Finset.mem_offDiag, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hdvd⟩
    exact ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hdvd⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hdvd⟩
    exact ⟨x, hx, y, hy, hxy, hdvd⟩

/-- For an injective enumeration $x : \mathrm{Fin}\, N \to \mathbb{Z}$ of
$\mathcal{C} = \mathrm{im}(x)$, a prime $P$ is collision-free for $\mathcal{C}$ if and
only if $P \nmid \Delta$ (Definition 2.1). -/
theorem isCollisionFreePrime_iff_not_dvd_discriminant {P N : ℕ} (hP : P.Prime)
    {x : Fin N → ℤ} (hx : Function.Injective x) :
    IsCollisionFreePrime P (Finset.univ.image x) ↔ ¬ ((P : ℤ) ∣ discriminantProd x) := by
  have hPint : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
  rw [isCollisionFreePrime_def, discriminantProd_def, intPrime_dvd_prod_iff hPint]
  simp only [and_iff_right hP, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, intPrime_dvd_prod_iff hPint,
    Finset.mem_filter]
  push Not
  constructor
  · intro h i j hij
    exact h i j (hx.ne hij.ne)
  · intro h i j hij
    rcases lt_or_gt_of_ne (hx.ne_iff.mp hij) with hlt | hgt
    · exact h i j hlt
    · intro hdvd
      have hdvd' : (P : ℤ) ∣ x j - x i := by
        convert dvd_neg.mpr hdvd using 1
        ring
      exact h j i hgt hdvd'

/-- A prime $P$ is collision-free for $\mathcal{C}$ if and only if modular reduction
$\rho_P : \mathbb{Z} \to \mathbb{Z}/P\mathbb{Z}$ is injective on $\mathcal{C}$. -/
theorem isCollisionFreePrime_iff_injOn_intCast {P : ℕ} (hP : P.Prime) (C : Finset ℤ) :
    IsCollisionFreePrime P C ↔ Set.InjOn (Int.cast : ℤ → ZMod P) (C : Set ℤ) := by
  rw [isCollisionFreePrime_def, and_iff_right hP]
  constructor
  · intro h x hx y hy hcast
    by_contra hne
    have hzero : ((x - y : ℤ) : ZMod P) = 0 := by
      rw [Int.cast_sub, hcast, sub_self]
    exact h x hx y hy hne ((ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) P).mp hzero)
  · intro hinj x hx y hy hne hdvd
    have hzero : ((x - y : ℤ) : ZMod P) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) P).mpr hdvd
    have hcast : (x : ZMod P) = (y : ZMod P) := sub_eq_zero.mp (by simpa using hzero)
    exact hne (hinj hx hy hcast)

/-- Existence of infinitely many admissible collision-free primes: for every finite alphabet
$\mathcal{C} \subseteq \mathbb{Z}$ and bound $B \in \mathbb{N}$, there exists a collision-free
prime $P > B$ for $\mathcal{C}$. -/
theorem exists_collisionFreePrime_gt (C : Finset ℤ) (B : ℕ) :
    ∃ P > B, IsCollisionFreePrime P C := by
  let M := (forbiddenPrimes C).sup id + B
  obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes (M + 1)
  have hPB : B < P := by omega
  refine ⟨P, hPB, ?_⟩
  by_contra hnot
  have hmem : P ∈ forbiddenPrimes C :=
    (not_isCollisionFreePrime_iff_mem_forbiddenPrimes hP C).mp hnot
  have hle : P ≤ (forbiddenPrimes C).sup id := Finset.le_sup (f := id) hmem
  omega

/-- The well-defined inverse modular reduction map $\rho_P^{-1}$ on a collision-free alphabet
$\mathcal{C} \subseteq \mathbb{Z}$, returning the unique $x \in \mathcal{C}$ with
$x \equiv u \pmod{P}$ when $u \in \rho_P(\mathcal{C})$, and $0$ otherwise. -/
noncomputable def invReduceModP {P : ℕ} {C : Finset ℤ}
    (_hP : IsCollisionFreePrime P C) (u : ZMod P) : ℤ :=
  @dite ℤ (∃ x ∈ C, (x : ZMod P) = u) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Left inverse property $\rho_P^{-1}(\rho_P(x)) = x$ for every $x \in \mathcal{C}$ when $P$ is
collision-free for $\mathcal{C}$. -/
@[simp]
theorem invReduceModP_intCast {P : ℕ} {C : Finset ℤ}
    (hP : IsCollisionFreePrime P C) {x : ℤ} (hx : x ∈ C) :
    invReduceModP hP (x : ZMod P) = x := by
  classical
  rw [invReduceModP]
  split_ifs with hex
  · obtain ⟨hyC, hyu⟩ := hex.choose_spec
    exact (isCollisionFreePrime_iff_injOn_intCast hP.1 C).mp hP hyC hx hyu
  · exact False.elim (hex ⟨x, hx, rfl⟩)

/-! ### 2. Position-dependent selector, character tables, and key schedule -/

/-- Position-dependent alphabet selector $\sigma = (v^2 + i + j) \bmod 3 \in \mathrm{Fin}\, 3$
(in 0-indexed row $i$ and column $j$, matching $(v^2 + (i-1) + (j-1)) \bmod 3$ for 1-indexed
coordinates), selecting Leonardo ($0$), Fibonacci ($1$), or Jacobsthal ($2$). -/
@[expose] def selector (v i j : ℕ) : Fin 3 :=
  ⟨(v ^ 2 + i + j) % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional equation for `selector`. -/
theorem selector_def (v i j : ℕ) :
    selector v i j = ⟨(v ^ 2 + i + j) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Numeric value of `selector v i j`. -/
@[simp, grind =]
theorem selector_val (v i j : ℕ) : (selector v i j).val = (v ^ 2 + i + j) % 3 := rfl

/-- Sequence representative assigned by Step 5 of FLLJ-POLY to a symbol `sym : Option (Fin N)`
(`some c` for a character appearing for the $v$-th time at 0-indexed position $(i, j)$, or `none`
for the $t$-th occurrence of the word separator `*`). -/
@[expose] def symbolValue {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ : ℕ)
    (sym : Option (Fin N)) (v i j t : ℕ) : ℕ :=
  match sym with
  | some c =>
    match selector v i j with
    | 0 => leoTab c
    | 1 => fibTab c
    | 2 => jacTab c
  | none => Nat.lucas (a₀ + t)

/-- Evaluation of `symbolValue` on a letter `some c`. -/
@[simp, grind =]
theorem symbolValue_some {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ : ℕ)
    (c : Fin N) (v i j t : ℕ) :
    symbolValue fibTab leoTab jacTab a₀ (some c) v i j t =
      match selector v i j with
      | 0 => leoTab c
      | 1 => fibTab c
      | 2 => jacTab c := rfl

/-- Evaluation of `symbolValue` on the word separator `none` (`*`). -/
@[simp, grind =]
theorem symbolValue_none {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ v i j t : ℕ) :
    symbolValue fibTab leoTab jacTab a₀ none v i j t = Nat.lucas (a₀ + t) := rfl

/-- The finite set $\mathcal{C} \subseteq \mathbb{Z}$ of all numerical representatives in the
three character tables together with the Lucas word separators $\{L_{a_0 + 1}, \ldots,
L_{a_0 + T_{\max}}\}$. -/
@[expose] def cipherAlphabet {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ T_max : ℕ) :
    Finset ℤ :=
  (Finset.univ.image (fun c ↦ (fibTab c : ℤ))) ∪
    ((Finset.univ.image (fun c ↦ (leoTab c : ℤ))) ∪
      ((Finset.univ.image (fun c ↦ (jacTab c : ℤ))) ∪
        ((Finset.Icc 1 T_max).image (fun t ↦ (Nat.lucas (a₀ + t) : ℤ)))))

/-- Definitional equation for `cipherAlphabet`. -/
theorem cipherAlphabet_def {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ T_max : ℕ) :
    cipherAlphabet fibTab leoTab jacTab a₀ T_max =
      (Finset.univ.image (fun c ↦ (fibTab c : ℤ))) ∪
        ((Finset.univ.image (fun c ↦ (leoTab c : ℤ))) ∪
          ((Finset.univ.image (fun c ↦ (jacTab c : ℤ))) ∪
            ((Finset.Icc 1 T_max).image (fun t ↦ (Nat.lucas (a₀ + t) : ℤ))))) :=
  rfl

/-- Membership characterization for `cipherAlphabet`. -/
theorem mem_cipherAlphabet {N : ℕ} {fibTab leoTab jacTab : Fin N → ℕ} {a₀ T_max : ℕ}
    {x : ℤ} :
    x ∈ cipherAlphabet fibTab leoTab jacTab a₀ T_max ↔
      (∃ c : Fin N, (fibTab c : ℤ) = x) ∨
        (∃ c : Fin N, (leoTab c : ℤ) = x) ∨
        (∃ c : Fin N, (jacTab c : ℤ) = x) ∨
        (∃ t : ℕ, (1 ≤ t ∧ t ≤ T_max) ∧ (Nat.lucas (a₀ + t) : ℤ) = x) := by
  simp only [cipherAlphabet_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_Icc]

/-- Every encoded letter lies in `cipherAlphabet`. -/
theorem symbolValue_some_mem_cipherAlphabet {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ)
    (a₀ T_max : ℕ) (c : Fin N) (v i j t : ℕ) :
    (symbolValue fibTab leoTab jacTab a₀ (some c) v i j t : ℤ) ∈
      cipherAlphabet fibTab leoTab jacTab a₀ T_max := by
  rw [symbolValue_some, mem_cipherAlphabet]
  rcases selector v i j with ⟨_ | _ | _ | k, hlt⟩
  · exact Or.inr (Or.inl ⟨c, rfl⟩)
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))
  · omega

/-- Every encoded separator with occurrence index $1 \le t \le T_{\max}$ lies in
`cipherAlphabet`. -/
theorem symbolValue_none_mem_cipherAlphabet {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ)
    {a₀ T_max t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T_max) (v i j : ℕ) :
    (symbolValue fibTab leoTab jacTab a₀ none v i j t : ℤ) ∈
      cipherAlphabet fibTab leoTab jacTab a₀ T_max := by
  rw [symbolValue_none, mem_cipherAlphabet]
  exact Or.inr (Or.inr (Or.inr ⟨t, ⟨ht1, ht2⟩, rfl⟩))

/-- Row-major 1-indexed occurrence count of symbol `sym` in a matrix `M` up to and including
position `(i, j)`. -/
@[expose] def symbolOccurrenceCount {R C α : Type*} [Fintype R] [Fintype C]
    [LinearOrder R] [LinearOrder C] [DecidableEq α]
    (M : Matrix R C α) (sym : α) (i : R) (j : C) : ℕ :=
  (Finset.univ.filter fun p : R × C ↦
    (p.1 < i ∨ (p.1 = i ∧ p.2 ≤ j)) ∧ M p.1 p.2 = sym).card

/-- 1-indexed occurrence count $v$ of a letter at position `(i, j)` in a plaintext matrix `M`. -/
@[expose] def letterOccurrenceCount {R C α : Type*} [Fintype R] [Fintype C]
    [LinearOrder R] [LinearOrder C] [DecidableEq α]
    (M : Matrix R C (Option α)) (i : R) (j : C) : ℕ :=
  symbolOccurrenceCount M (M i j) i j

/-- 1-indexed occurrence count $t$ of the word separator `*` (`none`) up to `(i, j)` in a
plaintext matrix `M`. -/
@[expose] def separatorOccurrenceCount {R C α : Type*} [Fintype R] [Fintype C]
    [LinearOrder R] [LinearOrder C] [DecidableEq α]
    (M : Matrix R C (Option α)) (i : R) (j : C) : ℕ :=
  symbolOccurrenceCount M none i j

/-- If `M i j = none`, then `1 ≤ separatorOccurrenceCount M i j`. -/
theorem one_le_separatorOccurrenceCount {R C α : Type*} [Fintype R] [Fintype C]
    [LinearOrder R] [LinearOrder C] [DecidableEq α]
    {M : Matrix R C (Option α)} {i : R} {j : C} (hij : M i j = none) :
    1 ≤ separatorOccurrenceCount M i j := by
  refine Finset.card_pos.mpr ⟨(i, j), ?_⟩
  simp [hij]

/-- Step 5 polyalphabetic substitution: converts a symbol matrix `M` to an integer sequence matrix
using occurrence counts `v`, `t`, selector $\sigma = (v^2 + i + j) \bmod 3$, the three character
tables, and Lucas separators $L_{a_0 + t}$. -/
@[expose] def substituteMatrix {N m : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N))) :
    Matrix (Fin (3 * m)) (Fin (3 * m)) ℤ :=
  Matrix.of fun i j ↦
    (symbolValue fibTab leoTab jacTab a₀ (M i j)
      (letterOccurrenceCount M i j) i.val j.val (separatorOccurrenceCount M i j) : ℤ)

/-- Entry-wise evaluation of `substituteMatrix`. -/
theorem substituteMatrix_apply {N m : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N))) (i j : Fin (3 * m)) :
    substituteMatrix fibTab leoTab jacTab a₀ M i j =
      (symbolValue fibTab leoTab jacTab a₀ (M i j)
        (letterOccurrenceCount M i j) i.val j.val (separatorOccurrenceCount M i j) : ℤ) :=
  rfl

/-- Every entry of `substituteMatrix` lies in `cipherAlphabet` when separator counts are bounded
by `T_max`. -/
theorem substituteMatrix_mem_cipherAlphabet {N m : ℕ}
    (fibTab leoTab jacTab : Fin N → ℕ) (a₀ T_max : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N)))
    (hsep : ∀ i j, M i j = none → separatorOccurrenceCount M i j ≤ T_max)
    (i j : Fin (3 * m)) :
    substituteMatrix fibTab leoTab jacTab a₀ M i j ∈
      cipherAlphabet fibTab leoTab jacTab a₀ T_max := by
  simp only [substituteMatrix, Matrix.of_apply]
  cases hM : M i j with
  | some c =>
    exact symbolValue_some_mem_cipherAlphabet fibTab leoTab jacTab a₀ T_max c _ i.val j.val _
  | none =>
    exact symbolValue_none_mem_cipherAlphabet fibTab leoTab jacTab
      (one_le_separatorOccurrenceCount hM) (hsep i j hM) _ i.val j.val

/-- Pairwise disjointness and injectivity condition on the three character tables and the
shifted Lucas separator sequence $L_{a_0 + t}$ ($t \ge 1$) before modular reduction. -/
@[expose] def TablesDisjoint {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (a₀ : ℕ) : Prop :=
  Function.Injective fibTab ∧
    Function.Injective leoTab ∧
    Function.Injective jacTab ∧
    (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → Nat.lucas (a₀ + t₁) = Nat.lucas (a₀ + t₂) → t₁ = t₂) ∧
    (∀ c₁ c₂ : Fin N, leoTab c₁ ≠ fibTab c₂) ∧
    (∀ c₁ c₂ : Fin N, leoTab c₁ ≠ jacTab c₂) ∧
    (∀ c₁ c₂ : Fin N, fibTab c₁ ≠ jacTab c₂) ∧
    (∀ c : Fin N, ∀ t : ℕ, 1 ≤ t → leoTab c ≠ Nat.lucas (a₀ + t)) ∧
    (∀ c : Fin N, ∀ t : ℕ, 1 ≤ t → fibTab c ≠ Nat.lucas (a₀ + t)) ∧
    (∀ c : Fin N, ∀ t : ℕ, 1 ≤ t → jacTab c ≠ Nat.lucas (a₀ + t))

/-- Inverse sequence-to-symbol lookup for Decoding Step 4: maps an unreduced sequence value
`x : ℤ` back to `some c` if `x` appears in the Fibonacci, Leonardo, or Jacobsthal table, and
to `none` (`*`) otherwise. -/
noncomputable def decodeSymbolValue {N : ℕ} (fibTab leoTab jacTab : Fin N → ℕ) (x : ℤ) :
    Option (Fin N) :=
  @dite (Option (Fin N))
    (∃ c : Fin N, (fibTab c : ℤ) = x ∨ (leoTab c : ℤ) = x ∨ (jacTab c : ℤ) = x)
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

/-- Exact left-inverse property of `decodeSymbolValue` on `symbolValue` under `TablesDisjoint`. -/
theorem decodeSymbolValue_symbolValue {N : ℕ} {fibTab leoTab jacTab : Fin N → ℕ} {a₀ : ℕ}
    (hdisj : TablesDisjoint fibTab leoTab jacTab a₀)
    (sym : Option (Fin N)) (v i j t : ℕ) (ht : sym = none → 1 ≤ t) :
    decodeSymbolValue fibTab leoTab jacTab
      (symbolValue fibTab leoTab jacTab a₀ sym v i j t : ℤ) = sym := by
  classical
  obtain ⟨hf_inj, hl_inj, hj_inj, _, hlf, hlj, hfj, hlL, hfL, hjL⟩ := hdisj
  rw [decodeSymbolValue]
  rcases sym with _ | c
  · split_ifs with hex
    · let c' := hex.choose
      have hc' : (fibTab c' : ℤ) = _ ∨ (leoTab c' : ℤ) = _ ∨ (jacTab c' : ℤ) = _ :=
        hex.choose_spec
      have ht1 := ht rfl
      rw [symbolValue_none] at hc'
      rcases hc' with h1 | h2 | h3
      · exact False.elim (hfL c' t ht1 (by exact_mod_cast h1))
      · exact False.elim (hlL c' t ht1 (by exact_mod_cast h2))
      · exact False.elim (hjL c' t ht1 (by exact_mod_cast h3))
    · rfl
  · split_ifs with hex
    · set c' := hex.choose
      have hc' : (fibTab c' : ℤ) = _ ∨ (leoTab c' : ℤ) = _ ∨ (jacTab c' : ℤ) = _ :=
        hex.choose_spec
      congr 1
      rw [symbolValue_some] at hc'
      rcases hsel : selector v i j with ⟨_ | _ | _ | k, hlt⟩ <;>
        simp only [hsel] at hc'
      · rcases hc' with h1 | h2 | h3
        · exact False.elim (hlf c c' (by exact_mod_cast h1.symm))
        · exact hl_inj (by exact_mod_cast h2)
        · exact False.elim (hlj c c' (by exact_mod_cast h3.symm))
      · rcases hc' with h1 | h2 | h3
        · exact hf_inj (by exact_mod_cast h1)
        · exact False.elim (hlf c' c (by exact_mod_cast h2))
        · exact False.elim (hfj c c' (by exact_mod_cast h3.symm))
      · rcases hc' with h1 | h2 | h3
        · exact False.elim (hfj c' c (by exact_mod_cast h1))
        · exact False.elim (hlj c' c (by exact_mod_cast h2))
        · exact hj_inj (by exact_mod_cast h3)
      · omega
    · exfalso
      apply hex
      refine ⟨c, ?_⟩
      rw [symbolValue_some]
      rcases selector v i j with ⟨_ | _ | _ | k, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · omega

/-- The per-block private key schedule $a_0, a_1, \ldots$ generated from seed $s$,
key-generation prime $p$, and block parameter $k = m^2$ (Eqs. (2.2)--(2.3)):
$a_0 = (\mathcal{L}_s \cdot k) \bmod p + 1$ and
$a_{i+1} = (\mathcal{L}_s a_i + a_i^2 + i) \bmod p$. -/
@[expose] def keySchedule (s p k : ℕ) : ℕ → ℕ
  | 0 => (leonardo s * k) % p + 1
  | i + 1 => (leonardo s * keySchedule s p k i + keySchedule s p k i ^ 2 + i) % p

/-- Initial key $a_0 = (\mathcal{L}_s \cdot k) \bmod p + 1$. -/
@[simp, grind =]
theorem keySchedule_zero (s p k : ℕ) :
    keySchedule s p k 0 = (leonardo s * k) % p + 1 := rfl

/-- Recursive step $a_{i+1} = (\mathcal{L}_s a_i + a_i^2 + i) \bmod p$. -/
@[simp, grind =]
theorem keySchedule_succ (s p k i : ℕ) :
    keySchedule s p k (i + 1) =
      (leonardo s * keySchedule s p k i + keySchedule s p k i ^ 2 + i) % p := rfl

/-- Reduced key schedule generated from the seed residue $\lambda_s = \mathcal{L}_s \bmod p$
(Encoding Step 3). -/
@[expose] def keyScheduleOfResidue (lam p k : ℕ) : ℕ → ℕ
  | 0 => (lam * k) % p + 1
  | i + 1 => (lam * keyScheduleOfResidue lam p k i + keyScheduleOfResidue lam p k i ^ 2 + i) % p

/-- Initial reduced key $a_0 = (\lambda_s \cdot k) \bmod p + 1$. -/
@[simp, grind =]
theorem keyScheduleOfResidue_zero (lam p k : ℕ) :
    keyScheduleOfResidue lam p k 0 = (lam * k) % p + 1 := rfl

/-- Recursive reduced step $a_{i+1} = (\lambda_s a_i + a_i^2 + i) \bmod p$. -/
@[simp, grind =]
theorem keyScheduleOfResidue_succ (lam p k i : ℕ) :
    keyScheduleOfResidue lam p k (i + 1) =
      (lam * keyScheduleOfResidue lam p k i + keyScheduleOfResidue lam p k i ^ 2 + i) % p := rfl

/-- The seed $s$ affects the key sequence solely through the residue $\lambda_s = \mathcal{L}_s
\bmod p$ (Encoding Step 3). -/
theorem keySchedule_eq_of_modEq (s p k i : ℕ) :
    keySchedule s p k i = keyScheduleOfResidue (leonardo s % p) p k i := by
  induction i with
  | zero =>
    simp [Nat.mul_mod]
  | succ i ih =>
    simp only [keySchedule_succ, keyScheduleOfResidue_succ, ih]
    rw [Nat.add_mod, Nat.add_mod (leonardo s * _), Nat.mul_mod (leonardo s)]
    simp [Nat.add_mod, Nat.mul_mod]

/-! ### 3. Block decomposition, matrix encryption, cofactor recovery, and FLLJ-POLY round-trip -/

/-- Extracts the $b$-th $3 \times 3$ submatrix ($0 \le b < m^2$, ordered row by row from left to
right as in Step 6) from a $3m \times 3m$ matrix $M$. -/
@[expose] def blockOf {R : Type*} {m : ℕ} (M : Matrix (Fin (3 * m)) (Fin (3 * m)) R)
    (b : Fin (m * m)) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c ↦
    have hm : 0 < m := Nat.pos_of_mul_pos_left b.pos
    have hdiv : b.val / m < m := Nat.div_lt_of_lt_mul b.isLt
    have hmod : b.val % m < m := Nat.mod_lt b.val hm
    M ⟨3 * (b.val / m) + r.val, by omega⟩ ⟨3 * (b.val % m) + c.val, by omega⟩

/-- Assembles $m^2$ submatrices of size $3 \times 3$ into a $3m \times 3m$ matrix in row-major
block order (Decoding Step 3). -/
@[expose] def assembleBlocks {R : Type*} {m : ℕ}
    (B : Fin (m * m) → Matrix (Fin 3) (Fin 3) R) : Matrix (Fin (3 * m)) (Fin (3 * m)) R :=
  Matrix.of fun i j ↦
    have hi := i.isLt
    have hj := j.isLt
    have hbr : i.val / 3 < m := by omega
    have hbc : j.val / 3 < m := by omega
    have hb : i.val / 3 * m + j.val / 3 < m * m := by nlinarith
    B ⟨i.val / 3 * m + j.val / 3, hb⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Assembling the $3 \times 3$ blocks of $M$ recovers $M$. -/
@[simp]
theorem assembleBlocks_blockOf {R : Type*} {m : ℕ}
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) R) :
    assembleBlocks (blockOf M) = M := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have hm : 0 < m := by omega
  have hbc : j.val / 3 < m := by omega
  have hdiv : (i.val / 3 * m + j.val / 3) / m = i.val / 3 := by
    rw [Nat.mul_comm (i.val / 3) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hbc, Nat.add_zero]
  have hmod : (i.val / 3 * m + j.val / 3) % m = j.val / 3 := by
    rw [Nat.mul_comm (i.val / 3) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hbc]
  simp only [assembleBlocks, blockOf, Matrix.of_apply]
  congr 1 <;> ext <;> simp [hdiv, hmod] <;> omega

/-- Extracting block $b$ from an assembled matrix recovers $B_b$. -/
@[simp]
theorem blockOf_assembleBlocks {R : Type*} {m : ℕ}
    (B : Fin (m * m) → Matrix (Fin 3) (Fin 3) R) (b : Fin (m * m)) :
    blockOf (assembleBlocks B) b = B b := by
  ext r c
  have hdiv1 : (3 * (b.val / m) + r.val) / 3 = b.val / m := by omega
  have hdiv2 : (3 * (b.val % m) + c.val) / 3 = b.val % m := by omega
  have hmod1 : (3 * (b.val / m) + r.val) % 3 = r.val := by omega
  have hmod2 : (3 * (b.val % m) + c.val) % 3 = c.val := by omega
  have hb : b.val / m * m + b.val % m = b.val := Nat.div_add_mod' b.val m
  simp only [blockOf, assembleBlocks, Matrix.of_apply]
  congr 1
  · ext
    simp [hdiv1, hdiv2, hb]
  · ext
    simp [hmod1]
  · ext
    simp [hmod2]

/-- Encrypts a $3 \times 3$ modular block $B$ with key exponent $a$ via
$K \equiv B Q^a \pmod{P}$ (Step 7, Eq. (2.4)). -/
@[expose] def encryptBlock (P : ℕ) (B : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod P) :=
  B * (leonardoQMod P ^ a)

/-- Decrypts a $3 \times 3$ modular ciphertext block $K$ with key exponent $a$ via
$K (Q^a)^{-1} \pmod{P}$ (Decoding Step 3, Eq. (2.6)). -/
@[expose] noncomputable def decryptBlock (P : ℕ) (K : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod P) :=
  K * (leonardoQMod P ^ a)⁻¹

/-- Block decryption inverts block encryption for every modulus $P \in \mathbb{N}$ and key $a$. -/
@[simp]
theorem decryptBlock_encryptBlock (P : ℕ) (B : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) :
    decryptBlock P (encryptBlock P B a) a = B := by
  have hdet : IsUnit (leonardoQMod P ^ a).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leonardoQMod_pow P a)
  rw [decryptBlock, encryptBlock, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Determinant of an encrypted block: $\det(B Q^a) = \det(B) (-1)^a$ in
$\mathbb{Z}/P\mathbb{Z}$. -/
theorem det_encryptBlock (P : ℕ) (B : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) :
    (encryptBlock P B a).det = B.det * (-1 : ZMod P) ^ a := by
  rw [encryptBlock, Matrix.det_mul, det_leonardoQMod_pow]

/-- The $(r, c)$-cofactor of a $3 \times 3$ matrix $K$, realized as the determinant of $K$ with
row $r$ replaced by the $c$-th standard basis vector. -/
@[expose] def entryCofactor {R : Type*} [CommRing R] (K : Matrix (Fin 3) (Fin 3) R)
    (r c : Fin 3) : R :=
  (Matrix.of (Function.update K r (Pi.single c 1))).det

/-- Cofactor expansion at entry $(r, c)$:
$\det(K) = \det(K[r, c \mapsto 0]) + K_{r, c} \cdot C_{r, c}(K)$. -/
theorem det_eq_det_update_zero_add_mul_cofactor {R : Type*} [CommRing R]
    (K : Matrix (Fin 3) (Fin 3) R) (r c : Fin 3) :
    K.det = (Matrix.of (Function.update K r (Function.update (K r) c 0))).det +
      K r c * entryCofactor K r c := by
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.det_fin_three, entryCofactor, Function.update, Pi.single] <;> ring

/-- Recovers a hidden entry at $(r, c)$ from the block determinant $d = \det(K)$ and the partial
matrix $K_0 = K[r, c \mapsto 0]$ via $(d - \det(K_0)) \cdot C_{r, c}(K_0)^{-1}$
(Decoding Step 2). -/
@[expose] def recoverHiddenEntry {P : ℕ} (d : ZMod P)
    (K₀ : Matrix (Fin 3) (Fin 3) (ZMod P)) (r c : Fin 3) : ZMod P :=
  (d - K₀.det) * (entryCofactor K₀ r c)⁻¹

/-- Exactness of hidden-entry recovery whenever the cofactor $C_{r, c}(K) \neq 0 \pmod{P}$. -/
theorem recoverHiddenEntry_eq {P : ℕ} [Fact P.Prime]
    (K : Matrix (Fin 3) (Fin 3) (ZMod P)) (r c : Fin 3)
    (hcof : entryCofactor K r c ≠ 0) :
    recoverHiddenEntry K.det
      (Matrix.of (Function.update K r (Function.update (K r) c 0))) r c = K r c := by
  let K₀ : Matrix (Fin 3) (Fin 3) (ZMod P) :=
    Matrix.of (Function.update K r (Function.update (K r) c 0))
  have hcof₀ : entryCofactor K₀ r c = entryCofactor K r c := by
    simp only [entryCofactor]
    congr 1
    ext i j
    by_cases hi : i = r <;> simp [K₀, Function.update, hi]
  have hdet : K.det - K₀.det = K r c * entryCofactor K r c := by
    have h := det_eq_det_update_zero_add_mul_cofactor K r c
    change K.det = K₀.det + K r c * entryCofactor K r c at h
    linear_combination h
  calc
    recoverHiddenEntry K.det K₀ r c
      = (K.det - K₀.det) * (entryCofactor K₀ r c)⁻¹ := rfl
    _ = (K r c * entryCofactor K r c) * (entryCofactor K r c)⁻¹ := by rw [hdet, hcof₀]
    _ = K r c := mul_inv_cancel_right₀ hcof (K r c)

/-- Reconstructs a full $3 \times 3$ ciphertext block $K$ from its determinant $d$, partial
matrix $K_0$, and hidden coordinates $(r, c)$. -/
@[expose] def reconstructBlock {P : ℕ} (d : ZMod P)
    (K₀ : Matrix (Fin 3) (Fin 3) (ZMod P)) (r c : Fin 3) :
    Matrix (Fin 3) (Fin 3) (ZMod P) :=
  Matrix.of (Function.update K₀ r (Function.update (K₀ r) c (recoverHiddenEntry d K₀ r c)))

/-- Reconstructing a block with a nonvanishing cofactor restores $K$ identically. -/
theorem reconstructBlock_eq {P : ℕ} [Fact P.Prime]
    (K : Matrix (Fin 3) (Fin 3) (ZMod P)) (r c : Fin 3)
    (hcof : entryCofactor K r c ≠ 0) :
    reconstructBlock K.det
      (Matrix.of (Function.update K r (Function.update (K r) c 0))) r c = K := by
  ext i j
  simp only [reconstructBlock, recoverHiddenEntry_eq K r c hcof, Matrix.of_apply]
  by_cases hi : i = r <;> by_cases hj : j = c <;> simp [Function.update, hi, hj]

/-- Standard row-wise coordinate ordering of a $3 \times 3$ block (`(0, 0)` through `(2, 2)`). -/
@[expose] def baseRowWiseOrder : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Cyclic row-wise scan order starting at the `(k mod 9)`-th entry (1-indexed, with `0 mod 9`
mapped to the 9th entry `(2, 2)`) and wrapping modulo `9` (Step 8). For `k = 4`, this starts at
`(1, 0)` (`K_{21}` in 1-indexed notation). -/
@[expose] def rowWiseScanOrder (k : ℕ) : List (Fin 3 × Fin 3) :=
  let start := (k - 1) % 9
  baseRowWiseOrder.drop start ++ baseRowWiseOrder.take start

/-- Selects the first entry in `rowWiseScanOrder k` whose cofactor is nonzero modulo $P$,
returning `none` if all nine cofactors vanish (Step 8 fallback rule). -/
@[expose] def selectHiddenPos {P : ℕ} (k : ℕ) (K : Matrix (Fin 3) (Fin 3) (ZMod P)) :
    Option (Fin 3 × Fin 3) :=
  (rowWiseScanOrder k).find? fun rc ↦ decide (entryCofactor K rc.1 rc.2 ≠ 0)

/-- Any position returned by `selectHiddenPos` has a nonzero cofactor modulo $P$. -/
theorem entryCofactor_ne_zero_of_selectHiddenPos {P : ℕ} {k : ℕ}
    {K : Matrix (Fin 3) (Fin 3) (ZMod P)} {rc : Fin 3 × Fin 3}
    (h : selectHiddenPos k K = some rc) : entryCofactor K rc.1 rc.2 ≠ 0 := by
  simpa using List.find?_some h

/-- A transmitted $3 \times 3$ block packet in Step 8 of FLLJ-POLY, carrying the block
determinant $d_j = \det(K_j)$, the partial matrix with the hidden entry zeroed out (or the full
block when `hiddenPos = none`), and the optional hidden coordinate. -/
structure CiphertextBlock (P : ℕ) where
  /-- The block determinant $\det(K_j) \in \mathbb{Z}/P\mathbb{Z}$. -/
  det : ZMod P
  /-- The $3 \times 3$ partial ciphertext matrix with the hidden entry replaced by $0$. -/
  partialBlock : Matrix (Fin 3) (Fin 3) (ZMod P)
  /-- The 0-indexed coordinates of the hidden entry (`none` if all cofactors vanish). -/
  hiddenPos : Option (Fin 3 × Fin 3)

/-- Encodes a $3 \times 3$ modular block $B$ with key exponent $a$ and block parameter $k = m^2$,
applying Step 8 determinant-and-cofactor entry hiding starting at the `(k mod 9)`-th entry. -/
@[expose] def encodeBlockPacket {P : ℕ} (k : ℕ)
    (B : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) : CiphertextBlock P :=
  let K := encryptBlock P B a
  match selectHiddenPos k K with
  | some rc =>
    { det := K.det
      partialBlock := Matrix.of (Function.update K rc.1 (Function.update (K rc.1) rc.2 0))
      hiddenPos := some rc }
  | none =>
    { det := K.det
      partialBlock := K
      hiddenPos := none }

/-- Recovers the modular plaintext block $B$ from a `CiphertextBlock` and key exponent $a$
(Decoding Steps 2--3). -/
@[expose] noncomputable def decodeBlockPacket {P : ℕ}
    (pkt : CiphertextBlock P) (a : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod P) :=
  let K := match pkt.hiddenPos with
    | some rc => reconstructBlock pkt.det pkt.partialBlock rc.1 rc.2
    | none => pkt.partialBlock
  decryptBlock P K a

/-- Block packet decoding inverts block packet encoding. -/
@[simp]
theorem decodeBlockPacket_encodeBlockPacket {P : ℕ} [Fact P.Prime] (k : ℕ)
    (B : Matrix (Fin 3) (Fin 3) (ZMod P)) (a : ℕ) :
    decodeBlockPacket (encodeBlockPacket k B a) a = B := by
  simp only [encodeBlockPacket, decodeBlockPacket]
  cases hsel : selectHiddenPos k (encryptBlock P B a) with
  | none =>
    exact decryptBlock_encryptBlock P B a
  | some rc =>
    have hcof : entryCofactor (encryptBlock P B a) rc.1 rc.2 ≠ 0 :=
      entryCofactor_ne_zero_of_selectHiddenPos hsel
    dsimp only
    rw [reconstructBlock_eq (encryptBlock P B a) rc.1 rc.2 hcof]
    exact decryptBlock_encryptBlock P B a

/-- Matrix-level FLLJ-POLY encoder (Steps 5--9 after sequence substitution): reduces a
$3m \times 3m$ sequence matrix $M_{\mathrm{seq}}$ modulo $P$, splits $\widehat{M}$ into $m^2$
blocks of size $3 \times 3$, and encrypts each block with `keySchedule s p (m * m)`. -/
@[expose] def flljPolyMatrixEncode {P m : ℕ} (s p : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) ℤ) : Fin (m * m) → CiphertextBlock P :=
  fun b ↦ encodeBlockPacket (m * m) (blockOf (M.map (Int.cast : ℤ → ZMod P)) b)
    (keySchedule s p (m * m) b.val)

/-- Matrix-level FLLJ-POLY decoder (Decoding Steps 1--3 and modular inversion): reconstructs and
decrypts each $3 \times 3$ ciphertext block, assembles $\widehat{M}$, and applies $\rho_P^{-1}$
entrywise. -/
@[expose] noncomputable def flljPolyMatrixDecode {P m : ℕ} {C : Finset ℤ}
    (hP : IsCollisionFreePrime P C) (s p : ℕ)
    (ct : Fin (m * m) → CiphertextBlock P) : Matrix (Fin (3 * m)) (Fin (3 * m)) ℤ :=
  (assembleBlocks fun b ↦
    decodeBlockPacket (ct b) (keySchedule s p (m * m) b.val)).map (invReduceModP hP)

/-- Matrix-level FLLJ-POLY round-trip theorem: for any $3m \times 3m$ integer sequence matrix
$M_{\mathrm{seq}}$ whose entries belong to a collision-free alphabet $\mathcal{C}$, encoding and
decoding recovers $M_{\mathrm{seq}}$ identically. -/
theorem flljPolyMatrixDecode_encode {P m : ℕ} {C : Finset ℤ}
    (hP : IsCollisionFreePrime P C) (s p : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) ℤ)
    (hM : ∀ i j, M i j ∈ C) :
    flljPolyMatrixDecode hP s p (flljPolyMatrixEncode s p M) = M := by
  let : Fact P.Prime := ⟨hP.1⟩
  have hblocks :
      (fun b : Fin (m * m) ↦
        decodeBlockPacket (flljPolyMatrixEncode (P := P) s p M b)
          (keySchedule s p (m * m) b.val)) =
      blockOf (M.map (Int.cast : ℤ → ZMod P)) := by
    funext b
    exact decodeBlockPacket_encodeBlockPacket (P := P) (m * m) _ _
  simp only [flljPolyMatrixDecode, hblocks, assembleBlocks_blockOf]
  ext i j
  simp only [Matrix.map_apply]
  exact invReduceModP_intCast hP (hM i j)

/-- Full FLLJ-POLY encoder (Steps 3--9): substitutes symbols of the $3m \times 3m$ plaintext
matrix `M` using character/separator occurrence counts, the selector $\sigma$, the three sequence
tables, and Lucas separators with $a_0 = \mathrm{keySchedule}\ s\ p\ (m^2)\ 0$, reduces modulo
$P$, splits into $m^2$ blocks, encrypts each block with $Q^{a_b}$, and applies Step 8 entry hiding
starting at the `(m^2 mod 9)`-th position. -/
@[expose] def flljPolyEncode {P N m : ℕ}
    (fibTab leoTab jacTab : Fin N → ℕ) (s p : ℕ)
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N))) :
    Fin (m * m) → CiphertextBlock P :=
  flljPolyMatrixEncode s p
    (substituteMatrix fibTab leoTab jacTab (keySchedule s p (m * m) 0) M)

/-- Full FLLJ-POLY decoder (Decoding Steps 1--5): reconstructs and decrypts each $3 \times 3$
ciphertext block, assembles $\widehat{M}$, applies $\rho_P^{-1}$ entrywise, and maps unreduced
sequence values back to symbols via `decodeSymbolValue`. -/
@[expose] noncomputable def flljPolyDecode {P N m : ℕ} {C : Finset ℤ}
    (hP : IsCollisionFreePrime P C) (fibTab leoTab jacTab : Fin N → ℕ) (s p : ℕ)
    (ct : Fin (m * m) → CiphertextBlock P) :
    Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N)) :=
  (flljPolyMatrixDecode hP s p ct).map (decodeSymbolValue fibTab leoTab jacTab)

/-- **End-to-end FLLJ-POLY round-trip theorem**: for any $3m \times 3m$ symbol plaintext matrix
`M` with at most `T_max` word separators, disjoint character/separator tables under
`a₀ = keySchedule s p (m * m) 0`, and a collision-free prime `P` for `cipherAlphabet`, full
FLLJ-POLY encoding and decoding recovers `M` identically. -/
theorem flljPolyDecode_encode {P N m : ℕ}
    (fibTab leoTab jacTab : Fin N → ℕ) (s p T_max : ℕ)
    (hP : IsCollisionFreePrime P
      (cipherAlphabet fibTab leoTab jacTab (keySchedule s p (m * m) 0) T_max))
    (hdisj : TablesDisjoint fibTab leoTab jacTab (keySchedule s p (m * m) 0))
    (M : Matrix (Fin (3 * m)) (Fin (3 * m)) (Option (Fin N)))
    (hsep : ∀ i j, M i j = none → separatorOccurrenceCount M i j ≤ T_max) :
    flljPolyDecode hP fibTab leoTab jacTab s p
      (flljPolyEncode fibTab leoTab jacTab s p M) = M := by
  have hmat :
      flljPolyMatrixDecode hP s p
        (flljPolyMatrixEncode (P := P) s p
          (substituteMatrix fibTab leoTab jacTab (keySchedule s p (m * m) 0) M)) =
      substituteMatrix fibTab leoTab jacTab (keySchedule s p (m * m) 0) M :=
    flljPolyMatrixDecode_encode hP s p _
      (substituteMatrix_mem_cipherAlphabet fibTab leoTab jacTab _ T_max M hsep)
  rw [flljPolyDecode, flljPolyEncode, hmat]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, substituteMatrix, Matrix.of_apply]
  exact decodeSymbolValue_symbolValue hdisj (M i j)
    (letterOccurrenceCount M i j) i.val j.val (separatorOccurrenceCount M i j)
    one_le_separatorOccurrenceCount

end Papers.arxiv_2606_24936

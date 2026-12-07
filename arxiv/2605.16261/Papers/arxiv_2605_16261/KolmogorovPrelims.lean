module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.ConditionalSymmetry
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Foundations.Data.List.Primrec
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Computability.Primrec.List

/-!
# Binary-String Kolmogorov Complexity Preliminaries (`arXiv:2605.16261`, §2)

This module defines binary-string plain and conditional decompressors (`IsPartrecBits`,
`IsUniversalBits`, `IsCondPartrecBits`, `IsCondUniversalBits`), constructs the canonical base
universal decompressor `baseV` (`condBaseV []`), proves the Kolmogorov–Solomonoff invariance
theorem on binary strings, establishes computable string pairing `bitPair` and binary natural
encodings `natBits`, and lifts every result of §2 of `arXiv:2605.16261` to `List Bool`:

* **Kolmogorov–Solomonoff Theorem** (`isCondUniversalBits_condBaseV`, `isUniversalBits_baseV`),
* Basic properties of plain complexity (bounded by length, computable transformations, counting
  descriptions, binary natural complexity),
* **Basic properties of prefix complexity** (`main.tex:569–577`),
* **Conditional Coding Theorem** (`theorem:coding_theorem`) and maximality of
  `condUniversalProbBits`,
* **Conditional Chain Rule** (`theorem:chain_rule`), **Corollary `cor:ch`**,
  **Proposition `prop:self_sufficiency`**, **Proposition `prop:plain_prefix`**, and
  **Corollary `cor:equivalence_bounds`**.

## Main definitions

* `Papers.«arxiv-2605.16261».bitPair`, `bitFst`, `bitSnd`, `natBits`, `bitsToNat`: computable
  injective encodings on binary strings.
* `Papers.«arxiv-2605.16261».IsPartrecBits`, `IsUniversalBits`, `IsCondPartrecBits`,
  `IsCondUniversalBits`: binary-string decompressors and universality.
* `Papers.«arxiv-2605.16261».condBaseV`, `baseV`: canonical base universal decompressor `V`.
* `Papers.«arxiv-2605.16261».condUniversalProbBits`: conditional algorithmic probability on
  `List Bool`.

## Main results

* `Papers.«arxiv-2605.16261».isCondUniversalBits_condBaseV` and `isUniversalBits_baseV`:
  Kolmogorov–Solomonoff invariance theorem.
* `Papers.«arxiv-2605.16261».cond_levin_coding_bits`,
  `exists_abs_complexity_add_logb_condUniversalProbBits_le`, and
  `exists_mul_condUniversalProbBits_ge`: Conditional Coding Theorem and maximality.
* `Papers.«arxiv-2605.16261».exists_abs_complexity_condUniversalPrefixBits_pair_sub_le`:
  Conditional Chain Rule (`theorem:chain_rule`).
* `Papers.«arxiv-2605.16261».exists_complexity_condUniversalPrefixBits_triangle`: Corollary
  `cor:ch`.
* `Papers.«arxiv-2605.16261».exists_abs_complexity_condUniversalPrefixBits_self_sufficiency`:
  Proposition `prop:self_sufficiency`.
* `Papers.«arxiv-2605.16261».exists_abs_complexity_baseV_sub_condUniversalPrefixBits_le`:
  Proposition `prop:plain_prefix`.
* `Papers.«arxiv-2605.16261».exists_complexity_condUniversalPrefixBits_le_of_baseV_le` and
  `exists_complexity_baseV_le_of_condUniversalPrefixBits_le`: Corollary `cor:equivalence_bounds`.
-/

public section

open scoped BigOperators Filter Topology

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Encodable Denumerable Nat.Partrec Filter

/-! ### Computable pairing and binary-number encodings on `List Bool` -/

/-- Self-delimiting computable pairing `[x, y] := selfDelimitingCode x ++ y` on binary strings. -/
def bitPair (x y : List Bool) : List Bool :=
  selfDelimitingCode x ++ y

/-- First projection for `bitPair`. -/
def bitFst (p : List Bool) : List Bool :=
  ((decodeSelfDelimiting? p).map Prod.fst).getD []

/-- Second projection for `bitPair`. -/
def bitSnd (p : List Bool) : List Bool :=
  ((decodeSelfDelimiting? p).map Prod.snd).getD []

/-- Right-nested triple encoding on `List Bool`. -/
def bitPair3 (x y z : List Bool) : List Bool :=
  bitPair x (bitPair y z)

/-- Defining equation for `bitPair3`. -/
theorem bitPair3_eq (x y z : List Bool) : bitPair3 x y z = bitPair x (bitPair y z) := by
  rfl

/-- Right-nested quadruple encoding on `List Bool`. -/
def bitPair4 (x y z w : List Bool) : List Bool :=
  bitPair x (bitPair y (bitPair z w))

/-- Defining equation for `bitPair4`. -/
theorem bitPair4_eq (x y z w : List Bool) :
    bitPair4 x y z w = bitPair x (bitPair y (bitPair z w)) := by
  rfl

/-- Binary representation of a natural number as a `List Bool` of length `n.size`. -/
def natBits (n : ℕ) : List Bool :=
  n.bits

/-- Decoding a little-endian binary string back to `ℕ`. -/
def bitsToNat (b : List Bool) : ℕ :=
  b.foldr Nat.bit 0

@[simp]
theorem bitFst_bitPair (x y : List Bool) : bitFst (bitPair x y) = x := by
  simp [bitFst, bitPair, decodeSelfDelimiting?_selfDelimitingCode_append]

@[simp]
theorem bitSnd_bitPair (x y : List Bool) : bitSnd (bitPair x y) = y := by
  simp [bitSnd, bitPair, decodeSelfDelimiting?_selfDelimitingCode_append]

/-- `bitPair` is injective. -/
theorem bitPair_injective :
    Function.Injective (fun p : List Bool × List Bool ↦ bitPair p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h1 := congrArg bitFst h
  have h2 := congrArg bitSnd h
  simp only [bitFst_bitPair, bitSnd_bitPair] at h1 h2
  exact Prod.ext h1 h2

/-- Length bound for `bitPair`: `|bitPair x y| ≤ |x| + |y| + 2 * |x|.size + 1`. -/
theorem length_bitPair_le (x y : List Bool) :
    (bitPair x y).length ≤ x.length + y.length + 2 * x.length.size + 1 := by
  simp only [bitPair, List.length_append, selfDelimitingCode, List.length_replicate,
    List.length_cons, Nat.size_eq_bits_len]
  omega

/-- `natBits n` has length `n.size`. -/
@[simp]
theorem length_natBits (n : ℕ) : (natBits n).length = n.size :=
  Nat.size_eq_bits_len n

/-- `bitsToNat (natBits n) = n`. -/
@[simp]
theorem bitsToNat_natBits (n : ℕ) : bitsToNat (natBits n) = n := by
  dsimp only [bitsToNat, natBits]
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit m b (fun hm ↦ by cases b <;> simp_all), List.foldr_cons, ih]

/-- `natBits` is injective. -/
theorem natBits_injective : Function.Injective natBits :=
  Function.LeftInverse.injective bitsToNat_natBits

/-- `bitsToNat` is primitive recursive. -/
theorem primrec_bitsToNat : Primrec bitsToNat :=
  Primrec.list_foldr_nat_bit

/-- `natBits` is primitive recursive. -/
theorem primrec_natBits : Primrec natBits := by
  let step : Unit → List (List Bool) → Option (List Bool) := fun _ L ↦
    if L.length = 0 then some []
    else some (decide (L.length % 2 = 1) :: (L[L.length / 2]?.getD []))
  have hstep : Primrec₂ step := by
    have hL : Primrec fun arg : Unit × List (List Bool) ↦ arg.2 := Primrec.snd
    have hn : Primrec fun arg : Unit × List (List Bool) ↦ arg.2.length :=
      Primrec.list_length.comp hL
    have hbit : Primrec fun arg : Unit × List (List Bool) ↦ decide (arg.2.length % 2 = 1) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 1)
    have hrec : Primrec fun arg : Unit × List (List Bool) ↦
        (arg.2[arg.2.length / 2]?).getD [] :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hL (Primrec.nat_div.comp hn (Primrec.const 2)))
        (Primrec.const [])
    exact Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp hn (Primrec.const 0))
      (Primrec.const (some ([] : List Bool)))
      (Primrec.option_some.comp (Primrec.list_cons.comp hbit hrec))
  have hrec := Primrec.nat_strong_rec (f := fun (_ : Unit) (n : ℕ) ↦ natBits n) hstep fun _ n ↦ by
    dsimp only [step, natBits]
    rw [List.length_map, List.length_range]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Option.some.injEq]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_map, List.getElem_range]
      simp only [Option.getD_some]
      have hdiv : n = Nat.bit (decide (n % 2 = 1)) (n / 2) := by
        rw [Nat.bit_val]
        cases hmod : decide (n % 2 = 1) <;> simp_all <;> omega
      conv_rhs => rw [hdiv]
      rw [Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun hm ↦ by
        cases h' : decide (n % 2 = 1) with
        | true => rfl
        | false =>
          rw [h', hm, Nat.bit_false] at hdiv
          exact False.elim (h0 (by simpa using hdiv)))]
  exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun _ ↦ rfl

/-- `selfDelimitingCode` is primitive recursive. -/
theorem primrec_selfDelimitingCode : Primrec selfDelimitingCode := by
  have hlen : Primrec fun b : List Bool ↦ b.length := Primrec.list_length
  have hbits : Primrec fun b : List Bool ↦ b.length.bits := primrec_natBits.comp hlen
  have hk : Primrec fun b : List Bool ↦ b.length.bits.length := Primrec.list_length.comp hbits
  have hrep : Primrec fun b : List Bool ↦ (List.range b.length.bits.length).map fun _ ↦ true :=
    Primrec.list_map (Primrec.list_range.comp hk) (Primrec.const true).to₂
  exact (Primrec.list_append.comp hrep
    (Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_append.comp hbits Primrec.id))).of_eq fun b ↦ by
    simp [selfDelimitingCode, Nat.size_eq_bits_len]

/-- `bitPair` is primitive recursive. -/
theorem primrec₂_bitPair : Primrec₂ bitPair :=
  Primrec₂.mk <| (Primrec.list_append.comp
    (primrec_selfDelimitingCode.comp Primrec.fst) Primrec.snd).of_eq fun _ ↦ rfl

/-- `bitPair3` is primitive recursive in `((x, y), z)`. -/
theorem primrec_bitPair3 :
    Primrec fun arg : (List Bool × List Bool) × List Bool ↦ bitPair3 arg.1.1 arg.1.2 arg.2 :=
  (primrec₂_bitPair.comp (Primrec.fst.comp Primrec.fst)
    (primrec₂_bitPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq fun _ ↦ rfl

/-- Every `bitPair a b` contains at least one `false` bit (from the self-delimiting delimiter). -/
theorem false_mem_bitPair (a b : List Bool) : false ∈ bitPair a b := by
  simp [bitPair, selfDelimitingCode]

/-- `bitFst` is primitive recursive. -/
theorem primrec_bitFst : Primrec bitFst :=
  (Primrec.option_getD.comp
    (Primrec.option_map primrec_decodeSelfDelimiting?
      (Primrec₂.mk (Primrec.fst.comp Primrec.snd)))
    (Primrec.const [])).of_eq fun _ ↦ rfl

/-- `bitSnd` is primitive recursive. -/
theorem primrec_bitSnd : Primrec bitSnd :=
  (Primrec.option_getD.comp
    (Primrec.option_map primrec_decodeSelfDelimiting?
      (Primrec₂.mk (Primrec.snd.comp Primrec.snd)))
    (Primrec.const [])).of_eq fun _ ↦ rfl

/-! ### Binary-string decompressors and Kolmogorov–Solomonoff invariance -/

/-- A binary-string description method `U : DescriptionMethod (List Bool)` is *partial recursive*
(a decompressor, `arXiv:2605.16261`, §2) when a partial recursive function `f : List Bool →. List
Bool` has exactly its outputs. -/
def IsPartrecBits (U : DescriptionMethod (List Bool)) : Prop :=
  ∃ f : List Bool →. List Bool, Partrec f ∧ ∀ p x, U.Produces p x ↔ x ∈ f p

/-- Unfolding characterization of `IsPartrecBits`. -/
theorem isPartrecBits_iff {U : DescriptionMethod (List Bool)} :
    IsPartrecBits U ↔ ∃ f : List Bool →. List Bool, Partrec f ∧ ∀ p x, U.Produces p x ↔ x ∈ f p :=
  Iff.rfl

/-- A binary-string decompressor `U` is *universal* (`arXiv:2605.16261`, §2) if it is partial
recursive and additively minorizes every partial recursive binary-string decompressor `U'`. -/
def IsUniversalBits (U : DescriptionMethod (List Bool)) : Prop :=
  IsPartrecBits U ∧ ∀ U', IsPartrecBits U' → ∃ M : ℕ, ∀ x, U.ecomplexity x ≤ U'.ecomplexity x + M

/-- Unfolding characterization of `IsUniversalBits`. -/
theorem isUniversalBits_iff {U : DescriptionMethod (List Bool)} :
    IsUniversalBits U ↔
      IsPartrecBits U ∧
        ∀ U', IsPartrecBits U' → ∃ M : ℕ, ∀ x, U.ecomplexity x ≤ U'.ecomplexity x + M :=
  Iff.rfl

/-- A conditional binary-string description method `D : List Bool → DescriptionMethod (List Bool)`
is *partial recursive* (`arXiv:2605.16261`, §2) when a partial recursive function `f` of two binary
strings has exactly its outputs. -/
def IsCondPartrecBits (D : List Bool → DescriptionMethod (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool →. List Bool, Partrec₂ f ∧ ∀ y p x, (D y).Produces p x ↔ x ∈ f y p

/-- A conditional binary-string decompressor `D` is *universal* (`arXiv:2605.16261`, §2) if it is
partial recursive and uniformly additively minorizes every conditional decompressor `D'`. -/
def IsCondUniversalBits (D : List Bool → DescriptionMethod (List Bool)) : Prop :=
  IsCondPartrecBits D ∧
    ∀ D', IsCondPartrecBits D' → ∃ M : ℕ, ∀ x y, (D y).ecomplexity x ≤ (D' y).ecomplexity x + M

/-- Canonical universal conditional plain decompressor on `List Bool`. -/
def condBaseV (y : List Bool) : DescriptionMethod (List Bool) :=
  (condUniversal (encode y)).map fun n ↦ (decode (α := List Bool) n).getD []

/-- Canonical universal unconditional plain decompressor `V` on `List Bool`, defined by restricting
`condBaseV` to the empty condition string (`arXiv:2605.16261`, §2). -/
def baseV : DescriptionMethod (List Bool) :=
  condBaseV []

private theorem complexity_le_of_ecomplexity_le'' {α : Type*} {M : DescriptionMethod α} {x : α}
    {n : ℕ} (h : M.ecomplexity x ≤ n) : M.complexity x ≤ n :=
  ENat.natCast_le_natCast.mp
    ((natCast_complexity (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)).trans_le h)

private theorem exists_length_eq_complexity'' {α : Type*} {M : DescriptionMethod α} {x : α}
    (h : M.ecomplexity x ≠ ⊤) : ∃ p, M.Produces p x ∧ p.length = M.complexity x := by
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity h
  exact ⟨p, hp, ENat.natCast_inj.mp (hlen.trans (natCast_complexity h).symm)⟩

/-- Every string has finite complexity under `condBaseV y`. -/
theorem ecomplexity_condBaseV_ne_top (y x : List Bool) : (condBaseV y).ecomplexity x ≠ ⊤ := by
  have hle : (condBaseV y).ecomplexity x ≤ (condUniversal (encode y)).ecomplexity (encode x) := by
    simpa [condBaseV, encodek] using
      (condUniversal (encode y)).ecomplexity_map_le
        (fun n ↦ (decode (α := List Bool) n).getD []) (encode x)
  exact ne_top_of_le_ne_top (ecomplexity_condUniversal_ne_top (encode y) (encode x)) hle

/-- Every string has finite complexity under `baseV`. -/
theorem ecomplexity_baseV_ne_top (x : List Bool) : baseV.ecomplexity x ≠ ⊤ :=
  ecomplexity_condBaseV_ne_top [] x

@[simp]
theorem natCast_complexity_condBaseV (y x : List Bool) :
    ((condBaseV y).complexity x : ℕ∞) = (condBaseV y).ecomplexity x :=
  natCast_complexity (ecomplexity_condBaseV_ne_top y x)

@[simp]
theorem natCast_complexity_baseV (x : List Bool) :
    (baseV.complexity x : ℕ∞) = baseV.ecomplexity x :=
  natCast_complexity (ecomplexity_baseV_ne_top x)

/-- The empty program halts under `baseV` (so `{x | C_V(x) ≤ n}` is nonempty for every `n`). -/
theorem exists_baseV_produces_nil : ∃ x₀ : List Bool, baseV.Produces [] x₀ := by
  refine ⟨(decode (α := List Bool) 0).getD [], ?_⟩
  rw [baseV, condBaseV, map_produces_iff]
  refine ⟨0, ?_, rfl⟩
  rw [condUniversal_produces_iff]
  simp only [decodeSelfDelimiting, List.idxOf_nil, List.drop_nil, List.take_nil, List.foldr_nil]
  have hof : ofNat Code 0 = Code.zero := by
    rw [Code.ofNatCode_eq]
    simp [Code.ofNatCode]
  rw [hof]
  change 0 ∈ (Code.const 0).eval _
  rw [Code.eval_const]
  exact Part.mem_some 0

/-- `condBaseV` is a partial recursive conditional decompressor. -/
theorem isCondPartrecBits_condBaseV : IsCondPartrecBits condBaseV := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversal
  let decList : ℕ → List Bool := fun n ↦ (decode (α := List Bool) n).getD []
  have hdecList : Computable decList :=
    Computable.option_getD Computable.decode (Computable.const ([] : List Bool))
  let f : List Bool → List Bool →. List Bool := fun y p ↦ (evalC (encode y) p).map decList
  have hf : Partrec₂ f :=
    (hevalC.comp (Primrec.encode.to_comp.comp Computable.fst) Computable.snd).map
      (hdecList.comp Computable.snd).to₂
  refine ⟨f, hf, fun y p x ↦ ?_⟩
  rw [condBaseV, map_produces_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (Part.mem_map_iff _).mpr ⟨n, (hC (encode y) p n).mp hn, rfl⟩
  · intro hx
    obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hx
    exact ⟨n, (hC (encode y) p n).mpr hn, rfl⟩

/-- **Kolmogorov–Solomonoff Theorem** (`arXiv:2605.16261`, §2, Theorem): `condBaseV` is a universal
conditional decompressor on binary strings. -/
theorem isCondUniversalBits_condBaseV : IsCondUniversalBits condBaseV := by
  refine ⟨isCondPartrecBits_condBaseV, fun D' hD' ↦ ?_⟩
  obtain ⟨f, hf, hDf⟩ := hD'
  let g : ℕ → List Bool →. ℕ := fun yn p ↦
    (f ((decode (α := List Bool) yn).getD []) p).map encode
  have hg : Partrec₂ g :=
    (hf.comp
      ((Computable.option_getD Computable.decode (Computable.const ([] : List Bool))).comp
        Computable.fst)
      Computable.snd).map (Primrec.encode.to_comp.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hg
  refine ⟨c, fun x y ↦ ?_⟩
  by_cases htop : (D' y).ecomplexity x = ⊤
  · simp [htop]
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity htop
  have hmem : encode x ∈ g (encode y) p := by
    dsimp only [g]
    rw [encodek, Option.getD_some]
    exact Part.mem_map encode ((hDf y p x).mp hp)
  have h1 := hc (encode y) p (encode x) hmem
  have h2 : (condBaseV y).ecomplexity x ≤ (condUniversal (encode y)).ecomplexity (encode x) := by
    simpa [condBaseV, encodek] using
      (condUniversal (encode y)).ecomplexity_map_le
        (fun n ↦ (decode (α := List Bool) n).getD []) (encode x)
  rw [← hlen]
  exact h2.trans h1

/-- Restricting any universal conditional decompressor to the empty condition yields a universal
unconditional decompressor (`arXiv:2605.16261`, §2). -/
theorem IsCondUniversalBits.restrictEmpty_isUniversalBits
    {D : List Bool → DescriptionMethod (List Bool)} (hD : IsCondUniversalBits D) :
    IsUniversalBits (D []) := by
  obtain ⟨⟨f, hf, hDf⟩, huniv⟩ := hD
  refine ⟨⟨fun p ↦ f [] p, hf.comp (Computable.const []) Computable.id,
    fun p x ↦ hDf [] p x⟩, fun U' ⟨g, hg, hUg⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := huniv (fun _ ↦ U') ⟨fun _ p ↦ g p, hg.comp Computable.snd, fun _ ↦ hUg⟩
  exact ⟨M, fun x ↦ hM x []⟩

/-- `baseV` is a universal unconditional decompressor on binary strings. -/
theorem isUniversalBits_baseV : IsUniversalBits baseV :=
  isCondUniversalBits_condBaseV.restrictEmpty_isUniversalBits

/-- Any universal binary-string decompressor gives finite complexity to every string. -/
theorem IsUniversalBits.ecomplexity_ne_top {U : DescriptionMethod (List Bool)}
    (hU : IsUniversalBits U) (x : List Bool) : U.ecomplexity x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hU.2 baseV isUniversalBits_baseV.1
  exact ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨ecomplexity_baseV_ne_top x, ENat.natCast_ne_top M⟩) (hM x)

/-- **Bounded by length** (`arXiv:2605.16261`, §2): for every universal decompressor `U`,
`C_U(x) ≤ |x| + M`. -/
theorem IsUniversalBits.exists_complexity_le_length_add {U : DescriptionMethod (List Bool)}
    (hU : IsUniversalBits U) :
    ∃ M : ℕ, ∀ x : List Bool, U.complexity x ≤ x.length + M := by
  let idM : DescriptionMethod (List Bool) :=
    { run := fun p ↦ Computation.pure p }
  have hid : IsPartrecBits idM :=
    ⟨fun p ↦ Part.some p, Partrec.some.comp Computable.id, fun p x ↦ by
      simp [idM, Produces, eq_comm]⟩
  obtain ⟨M, hM⟩ := hU.2 idM hid
  refine ⟨M, fun x ↦ complexity_le_of_ecomplexity_le'' ?_⟩
  have hle : idM.ecomplexity x ≤ x.length := ecomplexity_le_length (by simp [idM, Produces])
  exact (hM x).trans (by rw [Nat.cast_add]; exact add_le_add_left hle (M : ℕ∞))

/-- **Computable transformations** (`arXiv:2605.16261`, §2): for every universal decompressor `U`
and total computable `f : List Bool → List Bool`, `C_U(f x) ≤ C_U(x) + M`. -/
theorem IsUniversalBits.exists_complexity_comp_le {U : DescriptionMethod (List Bool)}
    (hU : IsUniversalBits U) {f : List Bool → List Bool} (hf : Computable f) :
    ∃ M : ℕ, ∀ x : List Bool, U.complexity (f x) ≤ U.complexity x + M := by
  obtain ⟨evalU, hevalU, hUe⟩ := hU.1
  have hmap : IsPartrecBits (U.map f) := by
    refine ⟨fun p ↦ (evalU p).map f, hevalU.map (hf.comp Computable.snd).to₂, fun p y ↦ ?_⟩
    rw [map_produces_iff, Part.mem_map_iff]
    exact exists_congr fun x ↦ and_congr_left' (hUe p x)
  obtain ⟨M, hM⟩ := hU.2 (U.map f) hmap
  refine ⟨M, fun x ↦ complexity_le_of_ecomplexity_le'' ?_⟩
  have h1 := hM (f x)
  have h2 := U.ecomplexity_map_le f x
  have h3 : U.ecomplexity (f x) ≤ U.ecomplexity x + M := h1.trans (add_le_add_left h2 (M : ℕ∞))
  rwa [← natCast_complexity (hU.ecomplexity_ne_top x), ← Nat.cast_add] at h3

/-- **Counting descriptions** (`arXiv:2605.16261`, §2): for every `D` and `y, k`, the set of
strings with `(D y).ecomplexity x ≤ k` is finite of cardinality `< 2 ^ (k + 1)`. -/
theorem ncard_setOf_ecomplexity_le_lt (D : List Bool → DescriptionMethod (List Bool))
    (y : List Bool) (k : ℕ) :
    {x : List Bool | (D y).ecomplexity x ≤ k}.Finite ∧
      {x : List Bool | (D y).ecomplexity x ≤ k}.ncard < 2 ^ (k + 1) := by
  rw [← Set.encard_lt_coe_iff_finite_ncard_lt]
  exact_mod_cast (D y).encard_setOf_ecomplexity_le_lt Function.injective_id k

/-- **Natural number complexity bound** (`arXiv:2605.16261`, §2): `C_U(n.bits) ≤ n.size + M`. -/
theorem IsUniversalBits.exists_complexity_natBits_le {U : DescriptionMethod (List Bool)}
    (hU : IsUniversalBits U) :
    ∃ M : ℕ, ∀ n : ℕ, U.complexity (natBits n) ≤ n.size + M := by
  obtain ⟨M, hM⟩ := hU.exists_complexity_le_length_add
  exact ⟨M, fun n ↦ by simpa using hM (natBits n)⟩

/-! ### Exact equivalence between `List Bool` and `ℕ` complexities -/

/-- `condBaseV` agrees with `condUniversal` up to `O(1)`. -/
theorem exists_abs_complexity_condBaseV_sub_condUniversal_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      |((condBaseV y).complexity x : ℤ) -
        (condUniversal (encode y)).complexity (encode x)| ≤ c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversal
  let decEnc : ℕ → ℕ := fun n ↦ encode ((decode (α := List Bool) n).getD [])
  have hdecEnc : Computable decEnc :=
    Primrec.encode.to_comp.comp
      (Computable.option_getD Computable.decode (Computable.const ([] : List Bool)))
  let g : ℕ → List Bool →. ℕ := fun m q ↦ (evalC m q).map decEnc
  have hg : Partrec₂ g := hevalC.map (hdecEnc.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hg
  refine ⟨c, fun x y ↦ ?_⟩
  have hlo : (condBaseV y).complexity x ≤ (condUniversal (encode y)).complexity (encode x) := by
    refine complexity_le_of_ecomplexity_le'' ?_
    have hle : (condBaseV y).ecomplexity x ≤ (condUniversal (encode y)).ecomplexity (encode x) := by
      simpa [condBaseV, encodek] using
        (condUniversal (encode y)).ecomplexity_map_le
          (fun n ↦ (decode (α := List Bool) n).getD []) (encode x)
    rwa [← natCast_complexity_condUniversal] at hle
  have hhi : (condUniversal (encode y)).complexity (encode x) ≤ (condBaseV y).complexity x + c := by
    obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity'' (ecomplexity_condBaseV_ne_top y x)
    obtain ⟨n, hpn, hnx⟩ := map_produces_iff.mp hp
    have hmem : encode x ∈ g (encode y) p :=
      (Part.mem_map_iff _).mpr ⟨n, (hC (encode y) p n).mp hpn, congrArg encode hnx⟩
    have hle := hc (encode y) p (encode x) hmem
    rw [hlen] at hle
    exact complexity_le_of_ecomplexity_le'' (mod_cast hle)
  rw [abs_le]
  constructor <;> omega

/-- `baseV` agrees with `universal` on `encode x` up to `O(1)`. -/
theorem exists_abs_complexity_baseV_sub_universal_le :
    ∃ c : ℕ, ∀ x : List Bool,
      |(baseV.complexity x : ℤ) - universal.complexity (encode x)| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_condBaseV_sub_condUniversal_le
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversal_le
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversal
  obtain ⟨c₃, h₃⟩ := exists_ecomplexity_universal_le_of_partrec
    (hevalC.comp (Computable.const (encode ([] : List Bool))) Computable.id)
  refine ⟨c₁ + max c₂ c₃, fun x ↦ ?_⟩
  have e1 := abs_le.mp (h₁ x [])
  have e2 := h₂ (encode ([] : List Bool)) (encode x)
  have e3 : universal.complexity (encode x) ≤
      (condUniversal (encode ([] : List Bool))).complexity (encode x) + c₃ := by
    obtain ⟨p, hp, hlen⟩ :=
      exists_length_eq_complexity''
        (ecomplexity_condUniversal_ne_top (encode ([] : List Bool)) (encode x))
    have hle := h₃ p (encode x) ((hC (encode ([] : List Bool)) p (encode x)).mp hp)
    rw [hlen] at hle
    exact complexity_le_of_ecomplexity_le'' (mod_cast hle)
  change |( (condBaseV []).complexity x : ℤ) - universal.complexity (encode x)| ≤ _
  rw [abs_le]
  constructor <;> omega

/-- `condUniversalPrefixBits y` agrees with `condUniversalPrefix (encode y)` up to `O(1)`. -/
theorem exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      |((condUniversalPrefixBits y).complexity x : ℤ) -
        (condUniversalPrefix (encode y)).complexity (encode x)| ≤ c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  let decEnc : ℕ → ℕ := fun n ↦ encode ((decode (α := List Bool) n).getD [])
  have hdecEnc : Computable decEnc :=
    Primrec.encode.to_comp.comp
      (Computable.option_getD Computable.decode (Computable.const ([] : List Bool)))
  let g : ℕ → List Bool →. ℕ := fun m q ↦ (evalC m q).map decEnc
  have hg : Partrec₂ g := hevalC.map (hdecEnc.comp Computable.snd).to₂
  have hpf : ∀ m : ℕ, InformationTheory.IsPrefixFree {q | (g m q).Dom} := fun m ↦
    (isPrefixFree_condUniversalPrefix m).anti fun q h ↦ by
      obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
      obtain ⟨n, hn, -⟩ := (Part.mem_map_iff _).mp hw
      exact ⟨n, (hC m q n).mpr hn⟩
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ hg hpf
  refine ⟨c, fun x y ↦ ?_⟩
  have hlo : (condUniversalPrefixBits y).complexity x ≤
      (condUniversalPrefix (encode y)).complexity (encode x) := by
    refine complexity_le_of_ecomplexity_le'' ?_
    have hle : (condUniversalPrefixBits y).ecomplexity x ≤
        (condUniversalPrefix (encode y)).ecomplexity (encode x) := by
      simpa [condUniversalPrefixBits, encodek] using
        (condUniversalPrefix (encode y)).ecomplexity_map_le
          (fun n ↦ (decode (α := List Bool) n).getD []) (encode x)
    rwa [← natCast_complexity_condUniversalPrefix] at hle
  have hhi : (condUniversalPrefix (encode y)).complexity (encode x) ≤
      (condUniversalPrefixBits y).complexity x + c := by
    obtain ⟨p, hp, hlen⟩ :=
      exists_length_eq_complexity'' (ecomplexity_condUniversalPrefixBits_ne_top y x)
    obtain ⟨n, hpn, hnx⟩ := map_produces_iff.mp hp
    have hmem : encode x ∈ g (encode y) p :=
      (Part.mem_map_iff _).mpr ⟨n, (hC (encode y) p n).mp hpn, congrArg encode hnx⟩
    have hle := hc (encode y) p (encode x) hmem
    rw [hlen] at hle
    exact complexity_le_of_ecomplexity_le'' (mod_cast hle)
  rw [abs_le]
  constructor <;> omega

/-- Conditional computable postprocessing on `List Bool`:
`K(φ y x | y) ≤ K(x | y) + c`. -/
theorem exists_complexity_condUniversalPrefixBits_comp_le {φ : List Bool → List Bool → List Bool}
    (hφ : Computable₂ φ) :
    ∃ c : ℕ, ∀ y x : List Bool,
      (condUniversalPrefixBits y).complexity (φ y x) ≤
        (condUniversalPrefixBits y).complexity x + c := by
  let ψ : ℕ → ℕ → ℕ := fun my mx ↦
    encode (φ ((decode (α := List Bool) my).getD []) ((decode (α := List Bool) mx).getD []))
  have hψ : Computable₂ ψ :=
    (Primrec.encode.to_comp.comp <| hφ.comp
      ((Computable.option_getD Computable.decode (Computable.const ([] : List Bool))).comp
        Computable.fst)
      ((Computable.option_getD Computable.decode (Computable.const ([] : List Bool))).comp
        Computable.snd)).to₂
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_comp_le hψ
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨c₁ + 2 * c₂, fun y x ↦ ?_⟩
  have e0 : (condUniversalPrefix (encode y)).complexity (encode (φ y x)) ≤
      (condUniversalPrefix (encode y)).complexity (encode x) + c₁ := by
    simpa [ψ, encodek] using h₁ (encode y) (encode x)
  have e1 := abs_le.mp (h₂ (φ y x) y)
  have e2 := abs_le.mp (h₂ x y)
  omega

/-- Conditional condition-transformation on `List Bool`:
if `g : List Bool → List Bool` is computable, then `K(x | y) ≤ K(x | g y) + c`. -/
theorem exists_complexity_condUniversalPrefixBits_cond_comp_le {g : List Bool → List Bool}
    (hg : Computable g) :
    ∃ c : ℕ, ∀ x y : List Bool,
      (condUniversalPrefixBits y).complexity x ≤
        (condUniversalPrefixBits (g y)).complexity x + c := by
  let h : ℕ →. ℕ := fun m ↦ Part.some (encode (g ((decode (α := List Bool) m).getD [])))
  have hh : Partrec h := Partrec.some.comp
    (Primrec.encode.to_comp.comp (hg.comp
      (Computable.option_getD Computable.decode (Computable.const ([] : List Bool)))))
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hh
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨c₁ + 2 * c₂, fun x y ↦ ?_⟩
  have e0 : (condUniversalPrefix (encode y)).complexity (encode x) ≤
      (condUniversalPrefix (encode (g y))).complexity (encode x) + c₁ :=
    h₁ (encode y) (encode (g y)) (encode x) (by simp [h, encodek])
  have e1 := abs_le.mp (h₂ x y)
  have e2 := abs_le.mp (h₂ x (g y))
  omega

/-- Conversion between `encode (bitPair x y)` and `Nat.pair (encode x) (encode y)` changes
conditional prefix complexity by at most `O(1)`. -/
theorem exists_abs_complexity_condUniversalPrefix_bitPair_sub_natPair_le :
    ∃ c : ℕ, ∀ x y : List Bool, ∀ z : ℕ,
      |((condUniversalPrefix z).complexity (encode (bitPair x y)) : ℤ) -
        (condUniversalPrefix z).complexity (Nat.pair (encode x) (encode y))| ≤ c := by
  let decL : ℕ → List Bool := fun n ↦ (decode (α := List Bool) n).getD []
  have hdecL : Computable decL :=
    Computable.option_getD Computable.decode (Computable.const ([] : List Bool))
  have hf : Computable₂ fun (_ : ℕ) (w : ℕ) ↦
      encode (bitPair (decL w.unpair.1) (decL w.unpair.2)) :=
    (Primrec.encode.to_comp.comp
      (primrec₂_bitPair.to_comp.comp
        (hdecL.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp)
        (hdecL.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp))).to₂
  have hg : Computable₂ fun (_ : ℕ) (w : ℕ) ↦
      Nat.pair (encode (bitFst (decL w))) (encode (bitSnd (decL w))) :=
    (Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (primrec_bitFst.to_comp.comp (hdecL.comp Computable.snd)))
      (Primrec.encode.to_comp.comp (primrec_bitSnd.to_comp.comp (hdecL.comp Computable.snd)))).to₂
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_comp_le hf
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_comp_le hg
  refine ⟨max c₁ c₂, fun x y z ↦ ?_⟩
  have e1 : (condUniversalPrefix z).complexity (encode (bitPair x y)) ≤
      (condUniversalPrefix z).complexity (Nat.pair (encode x) (encode y)) + c₁ := by
    simpa [decL, encodek] using h₁ z (Nat.pair (encode x) (encode y))
  have e2 : (condUniversalPrefix z).complexity (Nat.pair (encode x) (encode y)) ≤
      (condUniversalPrefix z).complexity (encode (bitPair x y)) + c₂ := by
    simpa [decL, encodek] using h₂ z (encode (bitPair x y))
  rw [abs_le]
  constructor <;> omega

/-- Conversion between conditioning on `encode (bitPair x y)` and `Nat.pair (encode x) (encode y)`
changes conditional prefix complexity by at most `O(1)`. -/
theorem exists_abs_complexity_condUniversalPrefix_cond_bitPair_sub_natPair_le :
    ∃ c : ℕ, ∀ x y : List Bool, ∀ w : ℕ,
      |((condUniversalPrefix (encode (bitPair x y))).complexity w : ℤ) -
        (condUniversalPrefix (Nat.pair (encode x) (encode y))).complexity w| ≤ c := by
  let decL : ℕ → List Bool := fun n ↦ (decode (α := List Bool) n).getD []
  have hdecL : Computable decL :=
    Computable.option_getD Computable.decode (Computable.const ([] : List Bool))
  have hf : Partrec fun m : ℕ ↦
      Part.some (Nat.pair (encode (bitFst (decL m))) (encode (bitSnd (decL m)))) :=
    Partrec.some.comp <| Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (primrec_bitFst.to_comp.comp hdecL))
      (Primrec.encode.to_comp.comp (primrec_bitSnd.to_comp.comp hdecL))
  have hg : Partrec fun m : ℕ ↦
      Part.some (encode (bitPair (decL m.unpair.1) (decL m.unpair.2))) :=
    Partrec.some.comp <| Primrec.encode.to_comp.comp <|
      primrec₂_bitPair.to_comp.comp
        (hdecL.comp (Primrec.fst.comp Primrec.unpair).to_comp)
        (hdecL.comp (Primrec.snd.comp Primrec.unpair).to_comp)
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hf
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hg
  refine ⟨max c₁ c₂, fun x y w ↦ ?_⟩
  have e1 := h₁ (encode (bitPair x y)) (Nat.pair (encode x) (encode y)) w
    (by simp [decL, encodek])
  have e2 := h₂ (Nat.pair (encode x) (encode y)) (encode (bitPair x y)) w
    (by simp [decL, encodek])
  rw [abs_le]
  constructor <;> omega

/-! ### Section 2 Propositions, Theorems, and Corollaries on `List Bool` -/

/-- **Basic properties of prefix complexity** (`arXiv:2605.16261`, §2, Proposition):
1. `K(x | [y, z]) ≤ K(x | y) + c`,
2. `K(x | z) ≤ K([x, y] | z) + c`,
3. `C_V(x | y) ≤ K(x | y) + c`,
4. `K(x | y) ≤ C_V(x | y) + 2 * (C_V(x | y)).size + c`. -/
theorem prefix_basic_properties_bits :
    ∃ c : ℕ,
      (∀ x y z : List Bool,
        (condUniversalPrefixBits (bitPair y z)).complexity x ≤
          (condUniversalPrefixBits y).complexity x + c) ∧
      (∀ x y z : List Bool,
        (condUniversalPrefixBits z).complexity x ≤
          (condUniversalPrefixBits z).complexity (bitPair x y) + c) ∧
      (∀ x y : List Bool,
        (condBaseV y).complexity x ≤ (condUniversalPrefixBits y).complexity x + c) ∧
      (∀ x y : List Bool,
        (condUniversalPrefixBits y).complexity x ≤
          (condBaseV y).complexity x + 2 * ((condBaseV y).complexity x).size + c) := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefixBits_cond_comp_le primrec_bitFst.to_comp
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun _ p ↦ bitFst p) (primrec_bitFst.to_comp.comp Computable.snd).to₂
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversal_le_condUniversalPrefix
  obtain ⟨c₄, h₄⟩ := exists_complexity_condUniversalPrefix_le_condUniversal_add_log
  obtain ⟨c₅, h₅⟩ := exists_abs_complexity_condBaseV_sub_condUniversal_le
  obtain ⟨c₆, h₆⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨max (max c₁ c₂) (max (c₃ + c₅ + c₆) (c₄ + 3 * c₅ + c₆ + 4)), ?_, ?_, ?_, ?_⟩
  · intro x y z
    have e := h₁ x (bitPair y z)
    rw [bitFst_bitPair] at e
    omega
  · intro x y z
    have e := h₂ z (bitPair x y)
    rw [bitFst_bitPair] at e
    omega
  · intro x y
    have e3 := h₃ (encode x) (encode y)
    have e5 := abs_le.mp (h₅ x y)
    have e6 := abs_le.mp (h₆ x y)
    omega
  · intro x y
    have e4 := h₄ (encode x) (encode y)
    have e5 := abs_le.mp (h₅ x y)
    have e6 := abs_le.mp (h₆ x y)
    have hsz : ((condUniversal (encode y)).complexity (encode x)).size ≤
        ((condBaseV y).complexity x).size + c₅ + 2 := by
      have hle : (condUniversal (encode y)).complexity (encode x) ≤
          (condBaseV y).complexity x + c₅ := by omega
      have hpow : (condBaseV y).complexity x + c₅ <
          2 ^ (((condBaseV y).complexity x).size + c₅ + 2) := by
        have hlt1 : (condBaseV y).complexity x < 2 ^ ((condBaseV y).complexity x).size :=
          Nat.lt_size_self _
        have hlt2 : c₅ < 2 ^ (c₅ + 1) :=
          Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self c₅))
        have hpos1 : 1 ≤ 2 ^ ((condBaseV y).complexity x).size := Nat.one_le_pow _ _ (by omega)
        have hpos2 : 1 ≤ 2 ^ (c₅ + 1) := Nat.one_le_pow _ _ (by omega)
        have hadd : ((condBaseV y).complexity x).size + c₅ + 2 =
            (((condBaseV y).complexity x).size + (c₅ + 1)) + 1 := by omega
        have hmul : 2 ^ ((condBaseV y).complexity x).size + 2 ^ (c₅ + 1) ≤
            2 ^ (((condBaseV y).complexity x).size + c₅ + 2) := by
          conv_rhs => rw [hadd, pow_succ, pow_add]
          nlinarith
        omega
      exact Nat.size_le.mpr (lt_of_le_of_lt hle hpow)
    omega

/-- Conditional universal semimeasure on binary strings:
`m(x | y) := (condUniversalPrefixBits y).universalProb x`. -/
noncomputable def condUniversalProbBits (y x : List Bool) : ℝ :=
  (condUniversalPrefixBits y).universalProb x

/-- Defining equation for `condUniversalProbBits`. -/
theorem condUniversalProbBits_eq (y x : List Bool) :
    condUniversalProbBits y x = (condUniversalPrefixBits y).universalProb x := by
  rfl

/-- Nonnegativity of `condUniversalProbBits`. -/
theorem condUniversalProbBits_nonneg (y x : List Bool) : 0 ≤ condUniversalProbBits y x :=
  universalProb_nonneg _ _

/-- Summability of `condUniversalProbBits y`. -/
theorem summable_condUniversalProbBits (y : List Bool) : Summable (condUniversalProbBits y) :=
  (isPrefixFree_condUniversalPrefixBits y).summable_universalProb

/-- Semimeasure bound `∑' x, condUniversalProbBits y x ≤ 1`. -/
theorem tsum_condUniversalProbBits_le_one (y : List Bool) :
    ∑' x : List Bool, condUniversalProbBits y x ≤ 1 := by
  simp only [condUniversalProbBits]
  rw [(isPrefixFree_condUniversalPrefixBits y).tsum_universalProb_eq_chaitinOmega]
  exact (isPrefixFree_condUniversalPrefixBits y).chaitinOmega_le_one

/-- `condUniversalProbBits` is lower semicomputable. -/
theorem isCondLowerSemicomputable_condUniversalProbBits :
    IsCondLowerSemicomputable condUniversalProbBits := by
  let flt : ℕ → ℕ → Bool := fun bx n ↦
    decide (((decode (α := List Bool) n).getD []) = ((decode (α := List Bool) bx).getD []))
  have hdecL : Primrec fun n : ℕ ↦ (decode (α := List Bool) n).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hflt : Primrec₂ flt :=
    Primrec₂.mk <| Primrec.eq.decide.comp (hdecL.comp Primrec.snd) (hdecL.comp Primrec.fst)
  have hbase := isCondLowerSemicomputable_condUniversalPrefix_filtered hflt
  have hmap : Computable fun p : (List Bool × List Bool) × ℕ × ℕ ↦
      ((encode p.1.1, encode p.1.2), p.2) :=
    Computable.pair
      (Computable.pair (Primrec.encode.to_comp.comp (Computable.fst.comp Computable.fst))
        (Primrec.encode.to_comp.comp (Computable.snd.comp Computable.fst)))
      Computable.snd
  refine (hbase.comp hmap).of_eq fun ⟨⟨y, x⟩, a, b⟩ ↦ ?_
  dsimp only [condUniversalProbBits, universalProb]
  have heq :
      (∑' p : {p : List Bool //
        ∃ n, (condUniversalPrefix (encode y)).Produces p n ∧ flt (encode x) n = true},
        (2 : ℝ)⁻¹ ^ p.1.length) =
      ∑' p : {p : List Bool // (condUniversalPrefixBits y).Produces p x},
        (2 : ℝ)⁻¹ ^ p.1.length := by
    let e : {p : List Bool //
        ∃ n, (condUniversalPrefix (encode y)).Produces p n ∧ flt (encode x) n = true} ≃
        {p : List Bool // (condUniversalPrefixBits y).Produces p x} :=
      { toFun := fun p ↦ ⟨p.1, by
          obtain ⟨n, hn, hfl⟩ := p.2
          rw [condUniversalPrefixBits, map_produces_iff]
          exact ⟨n, hn, by simpa [flt, encodek] using of_decide_eq_true hfl⟩⟩
        invFun := fun p ↦ ⟨p.1, by
          obtain ⟨n, hn, hnx⟩ := map_produces_iff.mp p.2
          exact ⟨n, hn, by simp [flt, encodek, hnx]⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq fun p ↦ (2 : ℝ)⁻¹ ^ p.1.length
  rw [heq]

/-- Uniform coding bound for lower-semicomputable conditional semimeasures on `List Bool`. -/
theorem exists_le_two_pow_mul_condUniversalPrefixBits_of_isCondLowerSemicomputable
    {μ : List Bool → List Bool → ℝ} (hnonneg : ∀ y x, 0 ≤ μ y x)
    (hsummable : ∀ y, Summable (μ y)) (hle : ∀ y, ∑' x, μ y x ≤ 1)
    (hμ : IsCondLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ y x : List Bool,
      μ y x ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x := by
  let μ' : ℕ → ℕ → ℝ := fun my mx ↦
    match decode₂ (List Bool) my, decode₂ (List Bool) mx with
    | some y, some x => μ y x
    | _, _ => 0
  have hnonneg' : ∀ my mx, 0 ≤ μ' my mx := fun my mx ↦ by
    dsimp only [μ']
    cases decode₂ (List Bool) my <;> cases decode₂ (List Bool) mx <;>
      first | exact le_rfl | exact hnonneg _ _
  have hsum' : ∀ my, Summable (μ' my) ∧ ∑' mx, μ' my mx ≤ 1 := by
    intro my
    cases hmy : decode₂ (List Bool) my with
    | none =>
      have h0 : μ' my = fun _ ↦ 0 := funext fun _ ↦ by simp [μ', hmy]
      rw [h0]
      exact ⟨summable_zero, by simp⟩
    | some y =>
      have hsupp : Function.support (μ' my) ⊆ Set.range (encode (α := List Bool)) := by
        intro mx hmx
        by_contra hnr
        have hnone : decode₂ (List Bool) mx = Option.none := by
          cases hd : decode₂ (List Bool) mx with
          | none => rfl
          | some x => exact (hnr ⟨x, mem_decode₂.mp hd⟩).elim
        exact hmx (by simp [μ', hmy, hnone])
      have hcomp : (fun x : List Bool ↦ μ' my (encode x)) = μ y :=
        funext fun x ↦ by simp [μ', hmy, decode₂_encode]
      have hs : Summable (μ' my) :=
        (Function.Injective.summable_iff encode_injective (fun mx hmx ↦ by
          by_contra h0
          exact hmx (hsupp h0))).mp (hcomp.symm ▸ hsummable y)
      refine ⟨hs, ?_⟩
      have hts : ∑' mx, μ' my mx = ∑' x, μ y x := by
        rw [← hcomp]
        exact (tsum_range (f := μ' my) encode_injective).symm.trans
          (tsum_subtype_eq_of_support_subset hsupp) |>.symm
      exact hts.le.trans (hle y)
  have hμ' : IsCondLowerSemicomputable μ' := by
    obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hμ
    let p : ((ℕ × ℕ) × ℕ × ℕ) → Prop := fun q ↦
      ∃ y x, decode₂ (List Bool) q.1.1 = some y ∧ decode₂ (List Bool) q.1.2 = some x ∧
        (c.eval (encode ((y, x), q.2))).Dom
    have hp_re : REPred p := by
      let g : ((ℕ × ℕ) × ℕ × ℕ) →. ℕ := fun q ↦
        ((decode₂ (List Bool) q.1.1 : Option (List Bool)) : Part (List Bool)).bind fun y ↦
          ((decode₂ (List Bool) q.1.2 : Option (List Bool)) : Part (List Bool)).bind fun x ↦
            c.eval (encode ((y, x), q.2))
      have hg : Partrec g := by
        have hd1 : Partrec fun q : (ℕ × ℕ) × ℕ × ℕ ↦
            ((decode₂ (List Bool) q.1.1 : Option (List Bool)) : Part (List Bool)) :=
          Computable.ofOption (Primrec.decode₂.comp (Primrec.fst.comp Primrec.fst)).to_comp
        have hd2 : Partrec fun arg : ((ℕ × ℕ) × ℕ × ℕ) × List Bool ↦
            ((decode₂ (List Bool) arg.1.1.2 : Option (List Bool)) : Part (List Bool)) :=
          Computable.ofOption
            (Primrec.decode₂.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
        have hev : Partrec fun arg : (((ℕ × ℕ) × ℕ × ℕ) × List Bool) × List Bool ↦
            c.eval (encode ((arg.1.2, arg.2), arg.1.1.2)) :=
          (Code.eval_part.comp (Computable.const c)
            (Primrec.encode.to_comp.comp <|
              Computable.pair
                (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
                (Computable.snd.comp (Computable.fst.comp Computable.fst))))
        exact Partrec.bind hd1 (Partrec.bind hd2 hev)
      exact hg.dom_re.of_eq fun q ↦ by
        dsimp only [g, p]
        simp only [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
        constructor
        · rintro ⟨v, y, hy, x, hx, hv⟩
          exact ⟨y, x, hy, hx, v, hv⟩
        · rintro ⟨y, x, hy, hx, v, hv⟩
          exact ⟨v, y, hy, x, hx, hv⟩
    refine hp_re.of_eq fun ⟨⟨my, mx⟩, a, b⟩ ↦ ?_
    dsimp only [p, μ']
    cases h1 : decode₂ (List Bool) my with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, false_iff, not_lt]
      positivity
    | some y =>
      cases h2 : decode₂ (List Bool) mx with
      | none =>
        simp only [reduceCtorEq, false_and, and_false, exists_false, false_iff, not_lt]
        positivity
      | some x =>
        simp only [Option.some.injEq]
        refine ⟨fun ⟨y₁, x₁, hy, hx, hd⟩ ↦ ?_, fun h ↦ ⟨y, x, rfl, rfl, (hc ((y, x), a, b)).mp h⟩⟩
        subst hy; subst hx
        exact (hc ((y, x), a, b)).mpr hd
  obtain ⟨c₁, h₁⟩ := exists_le_two_pow_mul_condUniversalPrefix_of_isCondLowerSemicomputable
    hnonneg' (fun my ↦ (hsum' my).1) (fun my ↦ (hsum' my).2) hμ'
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨c₁ + c₂, fun y x ↦ ?_⟩
  have heq : μ' (encode y) (encode x) = μ y x := by simp [μ', decode₂_encode]
  have h1 := h₁ (encode y) (encode x)
  rw [heq] at h1
  have hleK : (condUniversalPrefixBits y).complexity x ≤
      (condUniversalPrefix (encode y)).complexity (encode x) + c₂ := by
    have := abs_le.mp (h₂ x y); omega
  calc μ y x ≤ (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ (condUniversalPrefix (encode y)).complexity (encode x) :=
        h1
    _ ≤ (2 : ℝ) ^ (c₁ + c₂) * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x := by
        rw [pow_add, mul_assoc]
        gcongr
        have hpow_anti : (2 : ℝ)⁻¹ ^ ((condUniversalPrefix (encode y)).complexity (encode x) + c₂) ≤
            (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hleK
        calc (2 : ℝ)⁻¹ ^ (condUniversalPrefix (encode y)).complexity (encode x)
            = (2 : ℝ) ^ c₂ *
                (2 : ℝ)⁻¹ ^ ((condUniversalPrefix (encode y)).complexity (encode x) + c₂) := by
              rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
          _ ≤ (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x :=
              mul_le_mul_of_nonneg_left hpow_anti (by positivity)

/-- **Maximality of the conditional universal semimeasure on `List Bool`**:
`condUniversalProbBits` multiplicatively dominates every lower-semicomputable conditional
semimeasure on `List Bool`. -/
theorem exists_mul_condUniversalProbBits_ge
    {μ : List Bool → List Bool → ℝ} (hnonneg : ∀ y x, 0 ≤ μ y x)
    (hsummable : ∀ y, Summable (μ y)) (hle : ∀ y, ∑' x, μ y x ≤ 1)
    (hμ : IsCondLowerSemicomputable μ) :
    ∃ c : ℕ, ∀ y x : List Bool, μ y x ≤ (2 : ℝ) ^ c * condUniversalProbBits y x := by
  obtain ⟨c, hc⟩ := exists_le_two_pow_mul_condUniversalPrefixBits_of_isCondLowerSemicomputable
    hnonneg hsummable hle hμ
  exact ⟨c, fun y x ↦ (hc y x).trans (mul_le_mul_of_nonneg_left
    (two_inv_pow_complexity_le_universalProb (isPrefixFree_condUniversalPrefixBits y)
      (ecomplexity_condUniversalPrefixBits_ne_top y x)) (by positivity))⟩

/-- **Conditional Levin Coding Theorem on `List Bool`** (exponential form, `arXiv:2605.16261`,
Theorem `theorem:coding_theorem`). -/
theorem cond_levin_coding_bits :
    ∃ c : ℕ, ∀ y x : List Bool,
      (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x ≤ condUniversalProbBits y x ∧
      condUniversalProbBits y x ≤
        (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x := by
  obtain ⟨c, hc⟩ := exists_le_two_pow_mul_condUniversalPrefixBits_of_isCondLowerSemicomputable
    condUniversalProbBits_nonneg summable_condUniversalProbBits tsum_condUniversalProbBits_le_one
    isCondLowerSemicomputable_condUniversalProbBits
  exact ⟨c, fun y x ↦ ⟨two_inv_pow_complexity_le_universalProb
    (isPrefixFree_condUniversalPrefixBits y) (ecomplexity_condUniversalPrefixBits_ne_top y x),
    hc y x⟩⟩

/-- **Conditional Levin Coding Theorem on `List Bool`** (logarithmic form, `arXiv:2605.16261`,
Theorem `theorem:coding_theorem`): `|K(x | y) + log₂ m(x | y)| ≤ c`. -/
theorem exists_abs_complexity_add_logb_condUniversalProbBits_le :
    ∃ c : ℕ, ∀ y x : List Bool,
      |((condUniversalPrefixBits y).complexity x : ℝ) +
        Real.logb 2 (condUniversalProbBits y x)| ≤ c := by
  obtain ⟨c, hc⟩ := cond_levin_coding_bits
  refine ⟨c, fun y x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hc y x
  have hm_pos : 0 < condUniversalProbBits y x := lt_of_lt_of_le (by positivity) hlo
  have hlog_lo := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have hlog_hi := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm_pos hhi
  have h1 : Real.logb 2 ((2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x) =
      -((condUniversalPrefixBits y).complexity x : ℝ) := by
    rw [show (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x =
        (2 : ℝ) ^ (-((condUniversalPrefixBits y).complexity x : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have h2 : Real.logb 2 ((2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x) =
      (c : ℝ) - ((condUniversalPrefixBits y).complexity x : ℝ) := by
    rw [show (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ (condUniversalPrefixBits y).complexity x =
        (2 : ℝ) ^ ((c : ℝ) - ((condUniversalPrefixBits y).complexity x : ℝ)) by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv,
        inv_pow]]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [h1] at hlog_lo
  rw [h2] at hlog_hi
  rw [abs_le]
  constructor <;> linarith

/-- **Conditional Chain Rule on `List Bool`** (`arXiv:2605.16261`, Theorem `theorem:chain_rule`):
`|K([x, y] | z) - K(x | z) - K(y | [x, K(x | z), z])| ≤ c`. -/
theorem exists_abs_complexity_condUniversalPrefixBits_pair_sub_le :
    ∃ c : ℕ, ∀ x y z : List Bool,
      |((condUniversalPrefixBits z).complexity (bitPair x y) : ℤ) -
        (condUniversalPrefixBits z).complexity x -
        (condUniversalPrefixBits
          (bitPair3 x (natBits ((condUniversalPrefixBits z).complexity x)) z)).complexity y| ≤
          c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_condUniversalPrefix_pair_sub_le
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  obtain ⟨c₃, h₃⟩ := exists_abs_complexity_condUniversalPrefix_bitPair_sub_natPair_le
  -- Bound the condition change between `encode (bitPair3 x (natBits K_bits) z)` and
  -- `Nat.pair (Nat.pair (encode x) K_nat) (encode z)` using the `O(1)` gap `|K_bits - K_nat| ≤ c₂`:
  let decL : ℕ → List Bool := fun n ↦ (decode (α := List Bool) n).getD []
  have hdecL : Computable decL :=
    Computable.option_getD Computable.decode (Computable.const ([] : List Bool))
  -- For each shift `s : ℤ` with `|s| ≤ c₂`, condition conversion is computable!
  have hshift_fwd : ∀ δ : ℕ, ∃ C : ℕ, ∀ (a b c₀ : ℕ) (w : ℕ),
      (condUniversalPrefix (Nat.pair (Nat.pair a (b + δ)) c₀)).complexity w ≤
        (condUniversalPrefix (Nat.pair (Nat.pair a b) c₀)).complexity w + C ∧
      (condUniversalPrefix (Nat.pair (Nat.pair a b) c₀)).complexity w ≤
        (condUniversalPrefix (Nat.pair (Nat.pair a (b + δ)) c₀)).complexity w + C := by
    intro δ
    have hf : Partrec fun m : ℕ ↦
        Part.some (Nat.pair (Nat.pair m.unpair.1.unpair.1 (m.unpair.1.unpair.2 - δ)) m.unpair.2) :=
      Partrec.some.comp <| (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.nat_sub.comp
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
            (Primrec.const δ)))
        (Primrec.snd.comp Primrec.unpair)).to_comp
    have hg : Partrec fun m : ℕ ↦
        Part.some (Nat.pair (Nat.pair m.unpair.1.unpair.1 (m.unpair.1.unpair.2 + δ)) m.unpair.2) :=
      Partrec.some.comp <| (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.nat_add.comp
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
            (Primrec.const δ)))
        (Primrec.snd.comp Primrec.unpair)).to_comp
    obtain ⟨C₁, hC₁⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hf
    obtain ⟨C₂, hC₂⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hg
    exact ⟨max C₁ C₂, fun a b c₀ w ↦
      ⟨(hC₁ (Nat.pair (Nat.pair a (b + δ)) c₀) (Nat.pair (Nat.pair a b) c₀) w
          (by simp)).trans (by omega),
       (hC₂ (Nat.pair (Nat.pair a b) c₀) (Nat.pair (Nat.pair a (b + δ)) c₀) w
          (by simp)).trans (by omega)⟩⟩
  choose Cshift hCshift using hshift_fwd
  let Cmax := (Finset.range (c₂ + 1)).sup Cshift
  -- Convert `encode (bitPair3 x (natBits k) z)` ↔ `Nat.pair (Nat.pair (encode x) k) (encode z)`
  have hconv1 : Partrec fun m : ℕ ↦
      let u := decL m
      let x := bitFst u
      let rest := bitSnd u
      Part.some (Nat.pair (Nat.pair (encode x) (bitsToNat (bitFst rest))) (encode (bitSnd rest))) :=
    Partrec.some.comp <| Primrec₂.natPair.to_comp.comp
      (Primrec₂.natPair.to_comp.comp
        (Primrec.encode.to_comp.comp (primrec_bitFst.to_comp.comp hdecL))
        (primrec_bitsToNat.to_comp.comp (primrec_bitFst.to_comp.comp
          (primrec_bitSnd.to_comp.comp hdecL))))
      (Primrec.encode.to_comp.comp (primrec_bitSnd.to_comp.comp
        (primrec_bitSnd.to_comp.comp hdecL)))
  have hconv2 : Partrec fun m : ℕ ↦
      Part.some (encode (bitPair3 (decL m.unpair.1.unpair.1)
        (natBits m.unpair.1.unpair.2) (decL m.unpair.2))) :=
    Partrec.some.comp <| Primrec.encode.to_comp.comp <|
      primrec₂_bitPair.to_comp.comp
        (hdecL.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp)
        (primrec₂_bitPair.to_comp.comp
          (primrec_natBits.to_comp.comp
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp)
          (hdecL.comp (Primrec.snd.comp Primrec.unpair).to_comp))
  obtain ⟨c₄, h₄⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hconv1
  obtain ⟨c₅, h₅⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hconv2
  refine ⟨c₁ + 3 * c₂ + c₃ + Cmax + max c₄ c₅, fun x y z ↦ ?_⟩
  set kb := (condUniversalPrefixBits z).complexity x
  set kn := (condUniversalPrefix (encode z)).complexity (encode x)
  have hdiff : |(kb : ℤ) - kn| ≤ c₂ := h₂ x z
  have hsh :
      |((condUniversalPrefix (Nat.pair (Nat.pair (encode x) kb) (encode z))).complexity
          (encode y) : ℤ) -
        (condUniversalPrefix (Nat.pair (Nat.pair (encode x) kn) (encode z))).complexity
          (encode y)| ≤ Cmax := by
    rcases le_total kb kn with hle | hle
    · set δ := kn - kb
      have hδ : δ ≤ c₂ := by rw [abs_le] at hdiff; omega
      have hC : Cshift δ ≤ Cmax := Finset.le_sup (f := Cshift) (Finset.mem_range.mpr (by omega))
      have hkn : kb + δ = kn := by omega
      have ⟨ha, hb⟩ := hCshift δ (encode x) kb (encode z) (encode y)
      rw [hkn] at ha hb
      rw [abs_le]; constructor <;> omega
    · set δ := kb - kn
      have hδ : δ ≤ c₂ := by rw [abs_le] at hdiff; omega
      have hC : Cshift δ ≤ Cmax := Finset.le_sup (f := Cshift) (Finset.mem_range.mpr (by omega))
      have hkb : kn + δ = kb := by omega
      have ⟨ha, hb⟩ := hCshift δ (encode x) kn (encode z) (encode y)
      rw [hkb] at ha hb
      rw [abs_le]; constructor <;> omega
  have hc1 := h₄ (encode (bitPair3 x (natBits kb) z))
    (Nat.pair (Nat.pair (encode x) kb) (encode z)) (encode y)
    (by simp [decL, bitPair3, encodek])
  have hc2 := h₅ (Nat.pair (Nat.pair (encode x) kb) (encode z))
    (encode (bitPair3 x (natBits kb) z)) (encode y)
    (by simp [decL, bitPair3, encodek])
  have e1 := abs_le.mp (h₁ (encode x) (encode y) (encode z))
  have e2xy := abs_le.mp (h₂ (bitPair x y) z)
  have e2x := abs_le.mp hdiff
  have e2y := abs_le.mp (h₂ y (bitPair3 x (natBits kb) z))
  have e3 := abs_le.mp (h₃ x y (encode z))
  have esh := abs_le.mp hsh
  dsimp only [kb, kn] at *
  rw [abs_le]
  constructor <;> omega

/-- **Corollary `cor:ch` on `List Bool`** (`arXiv:2605.16261`, §2):
`K(y | z) ≤ K(x | z) + K(y | x) + c`. -/
theorem exists_complexity_condUniversalPrefixBits_triangle :
    ∃ c : ℕ, ∀ x y z : List Bool,
      (condUniversalPrefixBits z).complexity y ≤
        (condUniversalPrefixBits z).complexity x +
          (condUniversalPrefixBits x).complexity y + c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_triangle
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨c₁ + 3 * c₂, fun x y z ↦ ?_⟩
  have e1 := h₁ (encode x) (encode y) (encode z)
  have e2 := abs_le.mp (h₂ y z)
  have e3 := abs_le.mp (h₂ x z)
  have e4 := abs_le.mp (h₂ y x)
  omega

/-- **Proposition `prop:self_sufficiency` on `List Bool`** (`arXiv:2605.16261`, §2):
`|K([x, K(x | y)] | y) - K(x | y)| ≤ c`. -/
theorem exists_abs_complexity_condUniversalPrefixBits_self_sufficiency :
    ∃ c : ℕ, ∀ x y : List Bool,
      |((condUniversalPrefixBits y).complexity
          (bitPair x (natBits ((condUniversalPrefixBits y).complexity x))) : ℤ) -
        (condUniversalPrefixBits y).complexity x| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_condUniversalPrefixBits_pair_sub_le
  obtain ⟨c₂, h₂⟩ := exists_complexity_condUniversalPrefixBits_comp_le
    (φ := fun cond _ ↦ bitFst (bitSnd cond))
    (primrec_bitFst.to_comp.comp (primrec_bitSnd.to_comp.comp Computable.fst)).to₂
  obtain ⟨c₃, h₃⟩ := exists_complexity_condUniversalPrefix_self_le
  obtain ⟨c₄, h₄⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  refine ⟨c₁ + c₂ + c₃ + c₄, fun x y ↦ ?_⟩
  set k := (condUniversalPrefixBits y).complexity x
  have e1 := abs_le.mp (h₁ x (natBits k) y)
  have e2 : (condUniversalPrefixBits (bitPair3 x (natBits k) y)).complexity (natBits k) ≤
      (condUniversalPrefixBits (bitPair3 x (natBits k) y)).complexity (bitPair3 x (natBits k) y) +
        c₂ := by
    simpa [bitPair3] using h₂ (bitPair3 x (natBits k) y) (bitPair3 x (natBits k) y)
  have e3 := h₃ (encode (bitPair3 x (natBits k) y))
  have e4 := abs_le.mp (h₄ (bitPair3 x (natBits k) y) (bitPair3 x (natBits k) y))
  dsimp only [k] at *
  rw [abs_le]
  constructor <;> omega

/-- **Proposition `prop:plain_prefix` on `List Bool`** (`arXiv:2605.16261`, §2):
`|C_V(x) - K(x | C_V(x))| ≤ c`. -/
theorem exists_abs_complexity_baseV_sub_condUniversalPrefixBits_le :
    ∃ c : ℕ, ∀ x : List Bool,
      |(baseV.complexity x : ℤ) -
        (condUniversalPrefixBits (natBits (baseV.complexity x))).complexity x| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_universal_sub_condUniversalPrefix_le
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_baseV_sub_universal_le
  obtain ⟨c₃, h₃⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  -- Convert between `encode (natBits k)` and `k`:
  have hf : Partrec fun m : ℕ ↦ Part.some (bitsToNat ((decode (α := List Bool) m).getD [])) :=
    Partrec.some.comp <| primrec_bitsToNat.to_comp.comp
      (Computable.option_getD Computable.decode (Computable.const ([] : List Bool)))
  have hg : Partrec fun k : ℕ ↦ Part.some (encode (natBits k)) :=
    Partrec.some.comp (Primrec.encode.to_comp.comp primrec_natBits.to_comp)
  obtain ⟨c₄, h₄⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hf
  obtain ⟨c₅, h₅⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hg
  -- Shift condition by `δ ≤ c₂`:
  have hsh : ∀ δ : ℕ, ∃ C : ℕ, ∀ k w : ℕ,
      (condUniversalPrefix (k + δ)).complexity w ≤ (condUniversalPrefix k).complexity w + C ∧
      (condUniversalPrefix k).complexity w ≤ (condUniversalPrefix (k + δ)).complexity w + C := by
    intro δ
    obtain ⟨Ca, hCa⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map
      (Partrec.some.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const δ)).to_comp)
    obtain ⟨Cb, hCb⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map
      (Partrec.some.comp (Primrec.nat_add.comp Primrec.id (Primrec.const δ)).to_comp)
    exact ⟨max Ca Cb, fun k w ↦
      ⟨(hCa (k + δ) k w (by simp)).trans (by omega), (hCb k (k + δ) w (by simp)).trans (by omega)⟩⟩
  choose Csh hCsh using hsh
  let Cmax := (Finset.range (c₂ + 1)).sup Csh
  refine ⟨c₁ + c₂ + c₃ + max c₄ c₅ + Cmax, fun x ↦ ?_⟩
  set kv := baseV.complexity x
  set ku := universal.complexity (encode x)
  have hdiff : |(kv : ℤ) - ku| ≤ c₂ := h₂ x
  have hshift :
      |((condUniversalPrefix kv).complexity (encode x) : ℤ) -
        (condUniversalPrefix ku).complexity (encode x)| ≤ Cmax := by
    rcases le_total kv ku with hle | hle
    · set δ := ku - kv
      have hδ : δ ≤ c₂ := by rw [abs_le] at hdiff; omega
      have hC : Csh δ ≤ Cmax := Finset.le_sup (f := Csh) (Finset.mem_range.mpr (by omega))
      have ⟨ha, hb⟩ := hCsh δ kv (encode x)
      rw [show kv + δ = ku by omega] at ha hb
      rw [abs_le]; constructor <;> omega
    · set δ := kv - ku
      have hδ : δ ≤ c₂ := by rw [abs_le] at hdiff; omega
      have hC : Csh δ ≤ Cmax := Finset.le_sup (f := Csh) (Finset.mem_range.mpr (by omega))
      have ⟨ha, hb⟩ := hCsh δ ku (encode x)
      rw [show ku + δ = kv by omega] at ha hb
      rw [abs_le]; constructor <;> omega
  have e1 := abs_le.mp (h₁ (encode x))
  have e2 := abs_le.mp hdiff
  have e3 := abs_le.mp (h₃ x (natBits kv))
  have e4 := h₄ (encode (natBits kv)) kv (encode x) (by simp [encodek])
  have e5 := h₅ kv (encode (natBits kv)) (encode x) (by simp)
  have esh := abs_le.mp hshift
  dsimp only [kv, ku] at *
  rw [abs_le]
  constructor <;> omega

/-- **Corollary `cor:equivalence_bounds`, Item 1 on `List Bool`** (`arXiv:2605.16261`, §2):
if `C_V(x) ≤ q`, then `K(x | q) ≤ q + c`. -/
theorem exists_complexity_condUniversalPrefixBits_le_of_baseV_le :
    ∃ c : ℕ, ∀ (x : List Bool) (q : ℕ), baseV.complexity x ≤ q →
      (condUniversalPrefixBits (natBits q)).complexity x ≤ q + c := by
  obtain ⟨c₁, h₁⟩ := exists_complexity_condUniversalPrefix_le_of_universal_le
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_baseV_sub_universal_le
  obtain ⟨c₃, h₃⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  have hf : Partrec fun m : ℕ ↦
      Part.some (bitsToNat ((decode (α := List Bool) m).getD []) + c₂) :=
    Partrec.some.comp <| (Primrec.nat_add.comp
      (primrec_bitsToNat.comp (Primrec.option_getD.comp Primrec.decode (Primrec.const [])))
      (Primrec.const c₂)).to_comp
  obtain ⟨c₄, h₄⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map hf
  refine ⟨c₁ + c₂ + c₃ + c₄, fun x q hxq ↦ ?_⟩
  have hu : universal.complexity (encode x) ≤ q + c₂ := by
    have := abs_le.mp (h₂ x); omega
  have e1 := h₁ (encode x) (q + c₂) hu
  have e3 := abs_le.mp (h₃ x (natBits q))
  have e4 := h₄ (encode (natBits q)) (q + c₂) (encode x) (by simp [encodek])
  omega

/-- **Corollary `cor:equivalence_bounds`, Item 2 on `List Bool`** (`arXiv:2605.16261`, §2):
if `K(x | q) ≤ q`, then `C_V(x) ≤ q + c`. -/
theorem exists_complexity_baseV_le_of_condUniversalPrefixBits_le :
    ∃ c : ℕ, ∀ (x : List Bool) (q : ℕ), (condUniversalPrefixBits (natBits q)).complexity x ≤ q →
      baseV.complexity x ≤ q + c := by
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_baseV_sub_universal_le
  obtain ⟨c₃, h₃⟩ := exists_abs_complexity_condUniversalPrefixBits_sub_condUniversalPrefix_le
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  let dPlain : List Bool →. ℕ := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun bp ↦ evalC (encode (natBits (bp.2.length + bp.1.foldr Nat.bit 0 - c₃))) bp.2
  have hdPlain : Partrec dPlain := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hq : Computable fun arg : List Bool × (List Bool × List Bool) ↦
        encode (natBits (arg.2.2.length + arg.2.1.foldr Nat.bit 0 - c₃)) :=
      Primrec.encode.to_comp.comp <| primrec_natBits.to_comp.comp <|
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp
            (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const c₃)).to_comp
    exact Partrec.bind hopt (hevalC.comp hq (Computable.snd.comp Computable.snd))
  obtain ⟨c_u, hc_u⟩ := exists_ecomplexity_universal_le_of_partrec hdPlain
  refine ⟨c_u + c₂ + c₃ + 9, fun x q hle ↦ ?_⟩
  have hkn : (condUniversalPrefix (encode (natBits q))).complexity (encode x) ≤ q + c₃ := by
    have := abs_le.mp (h₃ x (natBits q)); omega
  obtain ⟨p, hp, hplen⟩ := exists_length_eq_complexity''
    (ecomplexity_condUniversalPrefix_ne_top (encode (natBits q)) (encode x))
  set δ := q + c₃ - p.length
  have hmem : encode x ∈ dPlain (selfDelimitingCode δ.bits ++ p) := by
    refine Part.mem_bind_iff.mpr ⟨(δ.bits, p), ?_, ?_⟩
    · exact Part.mem_coe.mpr (decodeSelfDelimiting?_selfDelimitingCode_append δ.bits p)
    · have hq_eq : p.length + δ.bits.foldr Nat.bit 0 - c₃ = q := by
        have hbits : δ.bits.foldr Nat.bit 0 = δ := bitsToNat_natBits δ
        rw [hbits]; omega
      rw [hq_eq]
      exact (hC (encode (natBits q)) p (encode x)).mp hp
  have hcx : universal.complexity (encode x) ≤ (selfDelimitingCode δ.bits ++ p).length + c_u :=
    complexity_le_of_ecomplexity_le'' (mod_cast hc_u _ (encode x) hmem)
  have hsd : (selfDelimitingCode δ.bits).length ≤ δ.size + 2 * δ.size.size + 1 := by
    have := length_bitPair_le δ.bits []
    simp only [bitPair, List.append_nil, List.length_nil, add_zero, Nat.size_eq_bits_len] at this
    exact this
  have htwo_sz : ∀ n : ℕ, 2 * n.size ≤ n + 4 := by
    intro n
    by_cases hn : n ≤ 8
    · interval_cases n <;> decide
    · have hge : 4 ≤ n.size := by
        by_contra hlt
        have hlt' : n < 2 ^ 3 := Nat.size_le.mp (by omega)
        omega
      have hpow : 2 ^ (n.size - 1) ≤ n := Nat.le_of_not_lt fun hlt ↦ by
        have := Nat.size_le.mpr hlt; omega
      have hlin : ∀ s : ℕ, 4 ≤ s → 2 * s ≤ 2 ^ (s - 1) + 4 := by
        intro s hs
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
        induction k with
        | zero => norm_num
        | succ k ih =>
          have := ih (by omega)
          have h2 : 2 ^ (k + 1 + 4 - 1) = 2 * 2 ^ (k + 4 - 1) := by
            rw [show k + 1 + 4 - 1 = (k + 4 - 1) + 1 by omega, pow_succ']
          have hpos : 4 ≤ 2 ^ (k + 4 - 1) :=
            (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
      exact (hlin n.size hge).trans (by omega)
  have hsz1 := htwo_sz δ.size
  have hsz2 := htwo_sz δ
  have e2 := abs_le.mp (h₂ x)
  rw [List.length_append] at hcx
  omega

/-! ### Clocked evaluation of `baseV` -/

/-- Clocked evaluation of `baseV` on program `q` with fuel `t`. -/
def baseVRunFor (q : List Bool) (t : ℕ) : Option (List Bool) :=
  (Code.evaln t (ofNat Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0))
    (Nat.pair (encode ([] : List Bool)) (encode (decodeSelfDelimiting q).2))).map
    fun n ↦ (decode (α := List Bool) n).getD []

/-- `baseVRunFor` is monotone in the fuel `t`. -/
theorem baseVRunFor_mono {q x : List Bool} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : baseVRunFor q t₁ = some x) : baseVRunFor q t₂ = some x := by
  simp only [baseVRunFor, Option.map_eq_some_iff] at h ⊢
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨n, Code.evaln_mono ht hn, rfl⟩

/-- `baseV.Produces q x` holds iff `baseVRunFor q t = some x` for some fuel `t`. -/
theorem baseV_produces_iff_exists_baseVRunFor {q x : List Bool} :
    baseV.Produces q x ↔ ∃ t, baseVRunFor q t = some x := by
  rw [baseV, condBaseV, map_produces_iff]
  simp only [condUniversal_produces_iff, baseVRunFor, Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨t, ht⟩ := Code.evaln_complete.mp hn
    exact ⟨t, n, ht, rfl⟩
  · rintro ⟨t, n, ht, rfl⟩
    exact ⟨n, Code.evaln_complete.mpr ⟨t, ht⟩, rfl⟩

/-- `baseVRunFor` is primitive recursive in `(q, t)`. -/
theorem primrec₂_baseVRunFor : Primrec₂ baseVRunFor := by
  have hd := primrec_decodeSelfDelimiting
  have hcode : Primrec fun qt : List Bool × ℕ ↦
      ofNat Code ((decodeSelfDelimiting qt.1).1.foldr Nat.bit 0) :=
    (Primrec.ofNat Code).comp
      (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp (hd.comp Primrec.fst)))
  have harg : Primrec fun qt : List Bool × ℕ ↦
      Nat.pair (encode ([] : List Bool)) (encode (decodeSelfDelimiting qt.1).2) :=
    Primrec₂.natPair.comp (Primrec.const (encode ([] : List Bool)))
      (Primrec.encode.comp (Primrec.snd.comp (hd.comp Primrec.fst)))
  have heval : Primrec fun qt : List Bool × ℕ ↦
      Code.evaln qt.2 (ofNat Code ((decodeSelfDelimiting qt.1).1.foldr Nat.bit 0))
        (Nat.pair (encode ([] : List Bool)) (encode (decodeSelfDelimiting qt.1).2)) :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd hcode) harg)
  have hdec : Primrec fun n : ℕ ↦ (decode (α := List Bool) n).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  exact Primrec₂.mk <|
    (Primrec.option_map heval (Primrec₂.mk (hdec.comp Primrec.snd))).of_eq fun _ ↦ rfl

/-- Defining equation for `bitsToNat`. -/
theorem bitsToNat_eq (L : List Bool) : bitsToNat L = L.foldr Nat.bit 0 := by
  rfl

/-- `baseV` is characterized by a partial recursive evaluator. -/
theorem exists_partrec_baseV :
    ∃ evalV : List Bool →. List Bool, Partrec evalV ∧ ∀ q x, baseV.Produces q x ↔ x ∈ evalV q :=
  isUniversalBits_baseV.1

/-- `condBaseV` is characterized by a binary partial recursive evaluator. -/
theorem exists_partrec₂_condBaseV :
    ∃ evalC : List Bool → List Bool →. List Bool, Partrec₂ evalC ∧
      ∀ y p x, (condBaseV y).Produces p x ↔ x ∈ evalC y p :=
  isCondUniversalBits_condBaseV.1

/-- Any partial recursive decoder on binary strings is additively minorized by `baseV`. -/
theorem exists_complexity_baseV_le_of_partrec {f : List Bool →. List Bool} (hf : Partrec f) :
    ∃ c : ℕ, ∀ p x, x ∈ f p → baseV.complexity x ≤ p.length + c := by
  obtain ⟨c₁, h₁⟩ := exists_ecomplexity_universal_le_of_partrec
    (hf.map (Primrec.encode.to_comp.comp Computable.snd).to₂)
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_baseV_sub_universal_le
  refine ⟨c₁ + c₂, fun p x hx ↦ ?_⟩
  have hmem : encode x ∈ (f p).map encode := Part.mem_map encode hx
  have hu : universal.complexity (encode x) ≤ p.length + c₁ := by
    have hle := h₁ p (encode x) hmem
    rw [← natCast_complexity_universal] at hle
    exact_mod_cast hle
  have e2 := abs_le.mp (h₂ x)
  omega

/-- Any binary partial recursive decoder on binary strings is additively minorized by
`condBaseV`. -/
theorem exists_complexity_condBaseV_le_of_partrec₂ {f : List Bool → List Bool →. List Bool}
    (hf : Partrec₂ f) :
    ∃ c : ℕ, ∀ y p x, x ∈ f y p → (condBaseV y).complexity x ≤ p.length + c := by
  let g : ℕ → List Bool →. ℕ := fun ny p ↦
    ((decode₂ (List Bool) ny : Option (List Bool)) : Part (List Bool)).bind fun y ↦
      (f y p).map encode
  have hg : Partrec₂ g := by
    have hd : Partrec fun arg : ℕ × List Bool ↦
        ((decode₂ (List Bool) arg.1 : Option (List Bool)) : Part (List Bool)) :=
      Computable.ofOption (Primrec.decode₂.comp Primrec.fst).to_comp
    have hf' : Partrec fun arg : (ℕ × List Bool) × List Bool ↦ (f arg.2 arg.1.2).map encode :=
      (hf.comp Computable.snd (Computable.snd.comp Computable.fst)).map
        (Primrec.encode.to_comp.comp Computable.snd).to₂
    exact Partrec.bind hd hf'
  obtain ⟨c₁, h₁⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hg
  obtain ⟨c₂, h₂⟩ := exists_abs_complexity_condBaseV_sub_condUniversal_le
  refine ⟨c₁ + c₂, fun y p x hx ↦ ?_⟩
  have hmem : encode x ∈ g (encode y) p := by
    simp only [g, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, decode₂_encode,
      Option.some.injEq, Part.mem_map_iff]
    exact ⟨y, rfl, x, hx, rfl⟩
  have hu : (condUniversal (encode y)).complexity (encode x) ≤ p.length + c₁ := by
    have hle := h₁ (encode y) p (encode x) hmem
    rw [← natCast_complexity_condUniversal] at hle
    exact_mod_cast hle
  have e2 := abs_le.mp (h₂ x y)
  omega

end Papers.arxiv_2605_16261

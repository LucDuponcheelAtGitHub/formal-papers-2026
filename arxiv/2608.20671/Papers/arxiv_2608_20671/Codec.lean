module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v3),
   https://arxiv.org/abs/2608.20671v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.SplitIfs

/-!
# RFC 4648 Base64 and Canonical JSON Record Serialization

This module formalizes the canonical JSON record serialization and RFC 4648 Base64 codec
underlying the `PyReflect` and `NixReflect` transpilers in Section 2.2 and Appendix C of
Takuma Imamura, *Bootstrapping Mutual Attestation with Kleene's Second Recursion Theorem*
(`arXiv:2608.20671v3`):

1. **RFC 4648 Base64 codec**: `encodeBase64` and `decodeBase64` with unconditional round-trip
   decodability `decodeBase64_encodeBase64`, exact length formula `encodeBase64_length`, and
   delimiter disjointness `encodeBase64_ne_quote`.
2. **RFC 8259 canonical JSON record framing**: lossless byte-string JSON escaping
   (`encodeJsonString`, `decodeJsonStringPrefix`), JSON array/object codecs (`encodeJsonStringList`,
   `decodeJsonStringListPrefix`, `encodeJsonAssoc`, `decodeJsonAssocPrefix`), and canonical JSON
   record serialization (`encodeCanonicalJson`, `decodeCanonicalJson`, `encodeRecord`,
   `decodeRecord`) with unconditional round-trip decoding `decodeRecord_encodeRecord` and explicit
   linear byte-size bounds `encodeRecord_length_bounds`.

## Main declarations

- `Papers.arxiv_2608_20671.Bytes`
- `Papers.arxiv_2608_20671.base64Char`, `Papers.arxiv_2608_20671.unbase64Char`,
  `Papers.arxiv_2608_20671.encodeBase64`, `Papers.arxiv_2608_20671.decodeBase64`,
  `Papers.arxiv_2608_20671.decodeBase64_encodeBase64`,
  `Papers.arxiv_2608_20671.encodeBase64_length`,
  `Papers.arxiv_2608_20671.encodeBase64_ne_quote`
- `Papers.arxiv_2608_20671.CanonicalRecord`,
  `Papers.arxiv_2608_20671.encodeJsonString`, `Papers.arxiv_2608_20671.decodeJsonStringPrefix`,
  `Papers.arxiv_2608_20671.encodeJsonStringList`,
  `Papers.arxiv_2608_20671.decodeJsonStringListPrefix`,
  `Papers.arxiv_2608_20671.encodeJsonAssoc`, `Papers.arxiv_2608_20671.decodeJsonAssocPrefix`,
  `Papers.arxiv_2608_20671.encodeCanonicalJson`, `Papers.arxiv_2608_20671.decodeCanonicalJson`,
  `Papers.arxiv_2608_20671.encodeRecord`, `Papers.arxiv_2608_20671.decodeRecord`,
  `Papers.arxiv_2608_20671.decodeRecord_encodeRecord`,
  `Papers.arxiv_2608_20671.encodeRecord_length_bounds`,
  `Papers.arxiv_2608_20671.encodeRecord_ne_quote`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v3`):
  - Section 2.2 (lines 291–295), Section 4.1 (line 602), and Appendix C (lines 1170–1187):
    `CanonicalRecord`, `encodeBase64`, `decodeBase64`, `decodeBase64_encodeBase64`,
    `encodeCanonicalJson`, `decodeCanonicalJson`, `encodeRecord`, `decodeRecord`,
    `decodeRecord_encodeRecord`, `encodeRecord_length_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20671

/-- A raw byte sequence (`List UInt8`) representing source text or serialized data. -/
abbrev Bytes := List UInt8

/-! ### RFC 4648 Base64 Codec -/

/-- RFC 4648 Base64 alphabet character byte for a 6-bit value `n < 64`. -/
def base64Char (n : ℕ) : UInt8 :=
  if n < 26 then UInt8.ofNat (65 + n)
  else if n < 52 then UInt8.ofNat (97 + (n - 26))
  else if n < 62 then UInt8.ofNat (48 + (n - 52))
  else if n = 62 then 43
  else 47

/-- Inverse RFC 4648 Base64 sextet lookup for an ASCII byte. -/
def unbase64Char (b : UInt8) : Option ℕ :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then some (b.toNat - 65)
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 122 then some (b.toNat - 97 + 26)
  else if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48 + 52)
  else if b.toNat = 43 then some 62
  else if b.toNat = 47 then some 63
  else none

private lemma unbase64Char_base64Char {n : ℕ} (hn : n < 64) :
    unbase64Char (base64Char n) = some n := by
  by_cases h1 : n < 26
  · have hb : (base64Char n).toNat = 65 + n := by
      simp only [base64Char, h1, ↓reduceIte, UInt8.toNat_ofNat']; omega
    unfold unbase64Char; rw [hb]
    split_ifs <;> first | omega | (congr 1; omega)
  · by_cases h2 : n < 52
    · have hb : (base64Char n).toNat = 97 + (n - 26) := by
        simp only [base64Char, h1, h2, ↓reduceIte, UInt8.toNat_ofNat']; omega
      unfold unbase64Char; rw [hb]
      split_ifs <;> first | omega | (congr 1; omega)
    · by_cases h3 : n < 62
      · have hb : (base64Char n).toNat = 48 + (n - 52) := by
          simp only [base64Char, h1, h2, h3, ↓reduceIte, UInt8.toNat_ofNat']; omega
        unfold unbase64Char; rw [hb]
        split_ifs <;> first | omega | (congr 1; omega)
      · by_cases h4 : n = 62
        · subst h4; rfl
        · have h5 : n = 63 := by omega
          subst h5; rfl

private lemma base64Char_ne_quote (n : ℕ) : base64Char n ≠ 39 := by
  unfold base64Char
  intro h
  have h' := congrArg UInt8.toNat h
  have h39 : (39 : UInt8).toNat = 39 := rfl
  rw [h39] at h'
  split_ifs at h'
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · have h43 : (43 : UInt8).toNat = 43 := rfl
    rw [h43] at h'; omega
  · have h47 : (47 : UInt8).toNat = 47 := rfl
    rw [h47] at h'; omega

private lemma base64Char_ne_pad (n : ℕ) : base64Char n ≠ 61 := by
  unfold base64Char
  intro h
  have h' := congrArg UInt8.toNat h
  have h61 : (61 : UInt8).toNat = 61 := rfl
  rw [h61] at h'
  split_ifs at h'
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · rw [UInt8.toNat_ofNat'] at h'; omega
  · have h43 : (43 : UInt8).toNat = 43 := rfl
    rw [h43] at h'; omega
  · have h47 : (47 : UInt8).toNat = 47 := rfl
    rw [h47] at h'; omega

/-- Encode an arbitrary byte list into an ASCII Base64 byte list (`4 * ⌈len / 3⌉` bytes). -/
def encodeBase64 : Bytes → Bytes
  | [] => []
  | [b0] =>
      let n := b0.toNat
      [base64Char (n / 4), base64Char ((n % 4) * 16), 61, 61]
  | [b0, b1] =>
      let n := b0.toNat * 256 + b1.toNat
      [base64Char (n / 1024), base64Char ((n / 16) % 64), base64Char ((n % 16) * 4), 61]
  | b0 :: b1 :: b2 :: rest =>
      let n := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
      base64Char (n / 262144) :: base64Char ((n / 4096) % 64) ::
        base64Char ((n / 64) % 64) :: base64Char (n % 64) :: encodeBase64 rest

/-- Decode an ASCII Base64 byte list back to its raw bytes. -/
def decodeBase64 : Bytes → Option Bytes
  | [] => some []
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | c0 :: c1 :: c2 :: c3 :: rest =>
      if rest.isEmpty && c2 == 61 && c3 == 61 then do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        some [UInt8.ofNat (v0 * 4 + v1 / 16)]
      else if rest.isEmpty && c3 == 61 then do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        let v2 ← unbase64Char c2
        let n := v0 * 1024 + v1 * 16 + v2 / 4
        some [UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]
      else do
        let v0 ← unbase64Char c0
        let v1 ← unbase64Char c1
        let v2 ← unbase64Char c2
        let v3 ← unbase64Char c3
        let tail ← decodeBase64 rest
        let n := v0 * 262144 + v1 * 4096 + v2 * 64 + v3
        some (UInt8.ofNat (n / 65536) :: UInt8.ofNat ((n / 256) % 256) ::
          UInt8.ofNat (n % 256) :: tail)

private lemma decodeBase64_encodeBase64_one (b0 : UInt8) :
    decodeBase64 (encodeBase64 [b0]) = some [b0] := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hc0 : unbase64Char (base64Char (b0.toNat / 4)) = some (b0.toNat / 4) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((b0.toNat % 4) * 16)) = some ((b0.toNat % 4) * 16) :=
    unbase64Char_base64Char (by omega)
  dsimp only [encodeBase64, decodeBase64]
  simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    hc0, hc1, Bind.bind, Option.bind]
  congr 1; congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  omega

private lemma decodeBase64_encodeBase64_two (b0 b1 : UInt8) :
    decodeBase64 (encodeBase64 [b0, b1]) = some [b0, b1] := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  let n := b0.toNat * 256 + b1.toNat
  have hc0 : unbase64Char (base64Char (n / 1024)) = some (n / 1024) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((n / 16) % 64)) = some ((n / 16) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc2 : unbase64Char (base64Char ((n % 16) * 4)) = some ((n % 16) * 4) :=
    unbase64Char_base64Char (by omega)
  have hne2 : (base64Char ((n % 16) * 4) == 61) = false :=
    beq_false_of_ne (base64Char_ne_pad _)
  dsimp only [encodeBase64]
  dsimp only [n] at hc0 hc1 hc2 hne2
  dsimp only [decodeBase64]
  simp only [List.isEmpty_nil, hne2, beq_self_eq_true, Bool.and_false,
    Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hc0, hc1, hc2,
    Bind.bind, Option.bind]
  congr 1
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega

private lemma decodeBase64_encodeBase64_three (b0 b1 b2 : UInt8) (rest : Bytes)
    (ih : decodeBase64 (encodeBase64 rest) = some rest) :
    decodeBase64 (encodeBase64 (b0 :: b1 :: b2 :: rest)) = some (b0 :: b1 :: b2 :: rest) := by
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
  have hb2 : b2.toNat < 256 := UInt8.toNat_lt b2
  let n := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
  have hc0 : unbase64Char (base64Char (n / 262144)) = some (n / 262144) :=
    unbase64Char_base64Char (by omega)
  have hc1 : unbase64Char (base64Char ((n / 4096) % 64)) = some ((n / 4096) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc2 : unbase64Char (base64Char ((n / 64) % 64)) = some ((n / 64) % 64) :=
    unbase64Char_base64Char (by omega)
  have hc3 : unbase64Char (base64Char (n % 64)) = some (n % 64) :=
    unbase64Char_base64Char (by omega)
  have hne3 : (base64Char (n % 64) == 61) = false :=
    beq_false_of_ne (base64Char_ne_pad _)
  dsimp only [encodeBase64]
  dsimp only [n] at hc0 hc1 hc2 hc3 hne3
  dsimp only [decodeBase64]
  simp only [hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hc0, hc1, hc2, hc3, ih, Bind.bind, Option.bind]
  congr 1
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega
  · apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat']; omega

/-- Exact round-trip decoding for `encodeBase64` / `decodeBase64`. -/
@[simp]
theorem decodeBase64_encodeBase64 : ∀ b : Bytes, decodeBase64 (encodeBase64 b) = some b
  | [] => by rfl
  | [b0] => decodeBase64_encodeBase64_one b0
  | [b0, b1] => decodeBase64_encodeBase64_two b0 b1
  | b0 :: b1 :: b2 :: rest =>
      decodeBase64_encodeBase64_three b0 b1 b2 rest (decodeBase64_encodeBase64 rest)

/-- Exact Base64 output length formula: `|(encodeBase64 b)| = 4 * ((|b| + 2) / 3)`. -/
@[simp]
theorem encodeBase64_length : ∀ b : Bytes, (encodeBase64 b).length = 4 * ((b.length + 2) / 3)
  | [] => by rfl
  | [_] => by simp [encodeBase64]
  | [_, _] => by simp [encodeBase64]
  | _ :: _ :: _ :: rest => by
      dsimp only [encodeBase64, List.length_cons]
      rw [encodeBase64_length rest]
      omega

/-- Every byte emitted by `encodeBase64` is distinct from the ASCII single quote `39` (`'`). -/
theorem encodeBase64_ne_quote : ∀ (b : Bytes) (c : UInt8), c ∈ encodeBase64 b → c ≠ 39
  | [], _, hc => by cases hc
  | [b0], c, hc => by
      have h61 : (61 : UInt8) ≠ 39 := fun h ↦ by
        have := congrArg UInt8.toNat h; change 61 = 39 at this; omega
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact h61
      · exact h61
  | [b0, b1], c, hc => by
      have h61 : (61 : UInt8) ≠ 39 := fun h ↦ by
        have := congrArg UInt8.toNat h; change 61 = 39 at this; omega
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact h61
  | b0 :: b1 :: b2 :: rest, c, hc => by
      dsimp only [encodeBase64] at hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | hrest
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact base64Char_ne_quote _
      · exact encodeBase64_ne_quote rest c hrest

/-! ### RFC 8259 Canonical JSON Record Framing -/

/-- Canonical record $\mathcal{D} = \langle \mathcal{N}, \{N \mapsto \widehat{P}_N\}, H, F \rangle$
packaged into every emitted node (Section 2.2, line 292; Section 4.1, line 602; Appendix C,
line 1174). -/
structure CanonicalRecord where
  /-- Shared header bytes `H`. -/
  header : Bytes
  /-- Shared reconstruction framework bytes `F`. -/
  framework : Bytes
  /-- Association list of `(nodeId, rewrittenBody)` entries. -/
  entries : List (Bytes × Bytes)
  deriving DecidableEq

/-- Lowercase hexadecimal ASCII digit for `n < 16`. -/
def hexChar (n : ℕ) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

/-- Inverse hexadecimal ASCII digit lookup (`0`–`9`, `a`–`f`, `A`–`F`). -/
def unhexChar (c : UInt8) : Option ℕ :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

private lemma unhexChar_hexChar {n : ℕ} (hn : n < 16) :
    unhexChar (hexChar n) = some n := by
  by_cases h1 : n < 10
  · have hc : (hexChar n).toNat = 48 + n := by
      simp only [hexChar, h1, ↓reduceIte, UInt8.toNat_ofNat']; omega
    unfold unhexChar; rw [hc]
    split_ifs <;> first | omega | (congr 1; omega)
  · have hc : (hexChar n).toNat = 87 + n := by
      simp only [hexChar, h1, ↓reduceIte, UInt8.toNat_ofNat']; omega
    unfold unhexChar; rw [hc]
    split_ifs <;> first | omega | (congr 1; omega)

/-- Encode a single byte inside an RFC 8259 JSON string using standard escapes (`\"`, `\\`, `\n`,
`\r`, `\t`), printable ASCII (`0x20`..`0x7e`), or `\u00xx` lowercase hex escape. -/
def encodeJsonByte (b : UInt8) : Bytes :=
  if b == 34 then [92, 34]
  else if b == 92 then [92, 92]
  else if b == 10 then [92, 110]
  else if b == 13 then [92, 114]
  else if b == 9 then [92, 116]
  else if 32 ≤ b.toNat ∧ b.toNat < 127 then [b]
  else [92, 117, 48, 48, hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

private lemma encodeJsonByte_length_bounds (b : UInt8) :
    1 ≤ (encodeJsonByte b).length ∧ (encodeJsonByte b).length ≤ 6 := by
  unfold encodeJsonByte
  split_ifs <;> simp

/-- Encode a byte sequence as the interior of a JSON string (without surrounding quotes). -/
def encodeJsonBody : Bytes → Bytes
  | [] => []
  | b :: rest => encodeJsonByte b ++ encodeJsonBody rest

private lemma encodeJsonBody_length_bounds (bs : Bytes) :
    bs.length ≤ (encodeJsonBody bs).length ∧ (encodeJsonBody bs).length ≤ 6 * bs.length := by
  induction bs with
  | nil => simp [encodeJsonBody]
  | cons b rest ih =>
    simp only [encodeJsonBody, List.length_append, List.length_cons]
    have hb := encodeJsonByte_length_bounds b
    omega

/-- Encode a byte sequence as a quoted RFC 8259 JSON string literal. -/
def encodeJsonString (bs : Bytes) : Bytes :=
  34 :: encodeJsonBody bs ++ [34]

private lemma encodeJsonString_length_bounds (bs : Bytes) :
    bs.length + 2 ≤ (encodeJsonString bs).length ∧
      (encodeJsonString bs).length ≤ 6 * bs.length + 2 := by
  have hb := encodeJsonBody_length_bounds bs
  simp only [encodeJsonString, List.length_cons, List.length_append, List.length_nil]
  omega

private def decodeJsonEscape : Bytes → Option (UInt8 × Bytes)
  | [] => none
  | c :: rest =>
      if c == 34 then some (34, rest)
      else if c == 92 then some (92, rest)
      else if c == 110 then some (10, rest)
      else if c == 114 then some (13, rest)
      else if c == 116 then some (9, rest)
      else if c == 117 then
        match rest with
        | 48 :: 48 :: h1 :: h0 :: tail =>
            (unhexChar h1).bind fun v1 ↦
              (unhexChar h0).bind fun v0 ↦
                some (UInt8.ofNat (v1 * 16 + v0), tail)
        | _ => none
      else none

private lemma decodeJsonEscape_length_le (buf : Bytes) {b : UInt8} {rem : Bytes}
    (h : decodeJsonEscape buf = some (b, rem)) : rem.length ≤ buf.length := by
  cases buf with
  | nil => simp [decodeJsonEscape] at h
  | cons c rest =>
    by_cases h34 : c = 34
    · subst h34
      simp only [decodeJsonEscape, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
    · by_cases h92 : c = 92
      · subst h92
        simp only [decodeJsonEscape, show ((92 : UInt8) == 34) = false from rfl,
          beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
          Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; simp
      · by_cases h110 : c = 110
        · subst h110
          simp only [decodeJsonEscape, show ((110 : UInt8) == 34) = false from rfl,
            show ((110 : UInt8) == 92) = false from rfl, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; simp
        · by_cases h114 : c = 114
          · subst h114
            simp only [decodeJsonEscape, show ((114 : UInt8) == 34) = false from rfl,
              show ((114 : UInt8) == 92) = false from rfl,
              show ((114 : UInt8) == 110) = false from rfl, beq_self_eq_true, ↓reduceIte,
              Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩; simp
          · by_cases h116 : c = 116
            · subst h116
              simp only [decodeJsonEscape, show ((116 : UInt8) == 34) = false from rfl,
                show ((116 : UInt8) == 92) = false from rfl,
                show ((116 : UInt8) == 110) = false from rfl,
                show ((116 : UInt8) == 114) = false from rfl, beq_self_eq_true, ↓reduceIte,
                Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩; simp
            · by_cases h117 : c = 117
              · subst h117
                rcases rest with _ | ⟨a, _ | ⟨d, _ | ⟨h1, _ | ⟨h0, tail⟩⟩⟩⟩
                · simp [decodeJsonEscape] at h
                · simp [decodeJsonEscape] at h
                · simp [decodeJsonEscape] at h
                · simp [decodeJsonEscape] at h
                · by_cases ha : a = 48 <;> by_cases hd : d = 48
                  · subst ha hd
                    unfold decodeJsonEscape at h
                    simp only [show ((117 : UInt8) == 34) = false from rfl,
                      show ((117 : UInt8) == 92) = false from rfl,
                      show ((117 : UInt8) == 110) = false from rfl,
                      show ((117 : UInt8) == 114) = false from rfl,
                      show ((117 : UInt8) == 116) = false from rfl,
                      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at h
                    cases h1c : unhexChar h1 <;> rw [h1c] at h
                    · cases h
                    · cases h0c : unhexChar h0 <;> rw [h0c] at h
                      · cases h
                      · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨_, rfl⟩
                        simp only [List.length_cons]; omega
                  · simp [decodeJsonEscape, ha, hd] at h
                  · simp [decodeJsonEscape, ha] at h
                  · simp [decodeJsonEscape, ha] at h
              · simp [decodeJsonEscape, h34, h92, h110, h114, h116, h117] at h

/-- Decode the interior of a JSON string up to its closing `"` (`34`), returning the unescaped
bytes and remaining suffix. -/
def decodeJsonBody : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest =>
      if b == 34 then some ([], rest)
      else if b == 92 then
        match _hesc : decodeJsonEscape rest with
        | none => none
        | some (c, afterEsc) =>
            (decodeJsonBody afterEsc).bind fun (tail, rem) ↦ some (c :: tail, rem)
      else if 32 ≤ b.toNat ∧ b.toNat < 127 then
        (decodeJsonBody rest).bind fun (tail, rem) ↦ some (b :: tail, rem)
      else
        none
termination_by buf => buf.length
decreasing_by
  · have hle := decodeJsonEscape_length_le rest (by assumption)
    simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega

private lemma decodeJsonBody_length_lt (buf : Bytes) :
    ∀ {s rem : Bytes}, decodeJsonBody buf = some (s, rem) → rem.length < buf.length := by
  induction hn : buf.length using Nat.strongRecOn generalizing buf with
  | ind n ih =>
    intro s rem h
    cases buf with
    | nil => simp [decodeJsonBody] at h
    | cons b rest =>
      rw [decodeJsonBody.eq_2] at h
      by_cases h34 : (b == 34) = true
      · simp only [h34, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        rw [← hn, List.length_cons]; omega
      · simp only [h34, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h92 : (b == 92) = true
        · simp only [h92, ↓reduceIte] at h
          split at h <;> rename_i hesc
          · cases h
          · rename_i c afterEsc
            cases hrec : decodeJsonBody afterEsc with
            | none => rw [hrec] at h; cases h
            | some p' =>
              rcases p' with ⟨tail, rem'⟩
              rw [hrec] at h
              simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hle := decodeJsonEscape_length_le rest hesc
              have hlen : afterEsc.length < n := by
                rw [← hn, List.length_cons]; omega
              have hlt := ih afterEsc.length hlen afterEsc rfl hrec
              rw [← hn, List.length_cons]; omega
        · simp only [h92, Bool.false_eq_true, ↓reduceIte] at h
          split_ifs at h with hpr
          cases hrec : decodeJsonBody rest with
          | none => rw [hrec] at h; cases h
          | some p' =>
            rcases p' with ⟨tail, rem'⟩
            rw [hrec] at h
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            have hlen : rest.length < n := by
              rw [← hn, List.length_cons]; omega
            have hlt := ih rest.length hlen rest rfl hrec
            rw [← hn, List.length_cons]; omega

private lemma decodeJsonBody_encodeJsonBody (bs rest : Bytes) :
    decodeJsonBody (encodeJsonBody bs ++ (34 :: rest)) = some (bs, rest) := by
  induction bs with
  | nil => dsimp [encodeJsonBody]; rw [decodeJsonBody.eq_2]; simp
  | cons b tail ih =>
    simp only [encodeJsonBody, List.append_assoc]
    by_cases h34 : b = 34
    · subst h34
      have henc : encodeJsonByte 34 = [92, 34] := by decide
      rw [henc, List.cons_append, List.singleton_append, decodeJsonBody.eq_2]
      simp [decodeJsonEscape, ih]
    · by_cases h92 : b = 92
      · subst h92
        have henc : encodeJsonByte 92 = [92, 92] := by decide
        rw [henc, List.cons_append, List.singleton_append, decodeJsonBody.eq_2]
        simp [decodeJsonEscape, ih]
      · by_cases h10 : b = 10
        · subst h10
          have henc : encodeJsonByte 10 = [92, 110] := by decide
          rw [henc, List.cons_append, List.singleton_append, decodeJsonBody.eq_2]
          simp [decodeJsonEscape, ih]
        · by_cases h13 : b = 13
          · subst h13
            have henc : encodeJsonByte 13 = [92, 114] := by decide
            rw [henc, List.cons_append, List.singleton_append, decodeJsonBody.eq_2]
            simp [decodeJsonEscape, ih]
          · by_cases h9 : b = 9
            · subst h9
              have henc : encodeJsonByte 9 = [92, 116] := by decide
              rw [henc, List.cons_append, List.singleton_append, decodeJsonBody.eq_2]
              simp [decodeJsonEscape, ih]
            · have hb34 : (b == 34) = false := beq_false_of_ne h34
              have hb92 : (b == 92) = false := beq_false_of_ne h92
              have hb10 : (b == 10) = false := beq_false_of_ne h10
              have hb13 : (b == 13) = false := beq_false_of_ne h13
              have hb9 : (b == 9) = false := beq_false_of_ne h9
              by_cases hpr : 32 ≤ b.toNat ∧ b.toNat < 127
              · have henc : encodeJsonByte b = [b] := by
                  simp [encodeJsonByte, hb34, hb92, hb10, hb13, hb9, hpr]
                rw [henc, List.singleton_append, decodeJsonBody.eq_2]
                simp [hb34, hb92, hpr, ih]
              · have henc : encodeJsonByte b =
                    [92, 117, 48, 48, hexChar (b.toNat / 16), hexChar (b.toNat % 16)] := by
                  simp [encodeJsonByte, hb34, hb92, hb10, hb13, hb9, hpr]
                have hlt : b.toNat < 256 := UInt8.toNat_lt b
                have hh1 : unhexChar (hexChar (b.toNat / 16)) = some (b.toNat / 16) :=
                  unhexChar_hexChar (by omega)
                have hh0 : unhexChar (hexChar (b.toNat % 16)) = some (b.toNat % 16) :=
                  unhexChar_hexChar (by omega)
                have hesc : decodeJsonEscape
                    (117 :: 48 :: 48 :: hexChar (b.toNat / 16) :: hexChar (b.toNat % 16) ::
                      (encodeJsonBody tail ++ (34 :: rest))) =
                    some (b, encodeJsonBody tail ++ (34 :: rest)) := by
                  rw [decodeJsonEscape]
                  have hbyte : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
                    apply UInt8.toNat_inj.mp
                    rw [UInt8.toNat_ofNat']
                    omega
                  simp only [show ((117 : UInt8) == 34) = false from rfl,
                    show ((117 : UInt8) == 92) = false from rfl,
                    show ((117 : UInt8) == 110) = false from rfl,
                    show ((117 : UInt8) == 114) = false from rfl,
                    show ((117 : UInt8) == 116) = false from rfl,
                    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hh1, hh0,
                    Option.bind_some, hbyte]
                rw [henc]
                simp only [List.cons_append, List.nil_append]
                rw [decodeJsonBody.eq_2]
                simp only [show ((92 : UInt8) == 34) = false from rfl,
                  beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                split <;> rename_i hsp
                · rw [hesc] at hsp; cases hsp
                · rw [hesc] at hsp; injection hsp with hsp'; cases hsp'
                  simp only [ih, Option.bind_some]

/-- Parse a quoted RFC 8259 JSON string prefix from a byte stream. -/
def decodeJsonStringPrefix : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest => if b == 34 then decodeJsonBody rest else none

private lemma decodeJsonStringPrefix_encodeJsonString (bs rest : Bytes) :
    decodeJsonStringPrefix (encodeJsonString bs ++ rest) = some (bs, rest) := by
  simp only [encodeJsonString, List.cons_append, List.append_assoc, decodeJsonStringPrefix,
    beq_self_eq_true, ↓reduceIte]
  exact decodeJsonBody_encodeJsonBody bs rest

/-- Encode comma-separated elements of a JSON string array (without outer `[` `]`). -/
def encodeJsonStringListElems : List Bytes → Bytes
  | [] => []
  | [x] => encodeJsonString x
  | x :: y :: rest => encodeJsonString x ++ [44] ++ encodeJsonStringListElems (y :: rest)

/-- Encode a list of byte strings as an RFC 8259 JSON array of strings. -/
def encodeJsonStringList (xs : List Bytes) : Bytes :=
  [91] ++ encodeJsonStringListElems xs ++ [93]

private lemma encodeJsonStringList_length_bounds (xs : List Bytes) :
    (xs.map List.length).sum ≤ (encodeJsonStringList xs).length ∧
      (encodeJsonStringList xs).length ≤
        3 * xs.length + 6 * (xs.map List.length).sum + 2 := by
  have hElems : ∀ l : List Bytes,
      (l.map List.length).sum ≤ (encodeJsonStringListElems l).length ∧
        (encodeJsonStringListElems l).length ≤
          3 * l.length + 6 * (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp [encodeJsonStringListElems]
    | cons x rest ih =>
      cases rest with
      | nil =>
        have hx := encodeJsonString_length_bounds x
        simp only [encodeJsonStringListElems, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_singleton]
        omega
      | cons y tail =>
        have hx := encodeJsonString_length_bounds x
        simp only [encodeJsonStringListElems, List.length_append, List.length_cons,
          List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
        omega
  have h := hElems xs
  simp only [encodeJsonStringList, List.length_append, List.length_singleton]
  omega

private lemma length_le_encodeJsonStringListElems :
    ∀ l : List Bytes, l.length ≤ (encodeJsonStringListElems l).length
  | [] => by simp [encodeJsonStringListElems]
  | [x] => by
      have hx := encodeJsonString_length_bounds x
      simp only [encodeJsonStringListElems, List.length_singleton]
      omega
  | x :: y :: tail => by
      have hx := encodeJsonString_length_bounds x
      have iht := length_le_encodeJsonStringListElems (y :: tail)
      simp only [encodeJsonStringListElems, List.length_append, List.length_cons,
        List.length_nil] at iht ⊢
      omega

/-- Parse a non-empty comma-separated tail of a JSON string array up to `]` (`93`). -/
def decodeJsonStringListTail : ℕ → Bytes → Option (List Bytes × Bytes)
  | 0, _ => none
  | fuel + 1, buf =>
      match decodeJsonStringPrefix buf with
      | none => none
      | some (x, 93 :: rest) => some ([x], rest)
      | some (x, 44 :: rest) => do
          let (tail, rem) ← decodeJsonStringListTail fuel rest
          some (x :: tail, rem)
      | some (_, _) => none

private lemma decodeJsonStringListTail_encode :
    ∀ (fuel : ℕ) (x : Bytes) (tail : List Bytes) (r : Bytes),
      (x :: tail).length ≤ fuel →
      decodeJsonStringListTail fuel
        (encodeJsonStringListElems (x :: tail) ++ (93 :: r)) = some (x :: tail, r)
  | 0, _, _, _, h => by simp at h
  | fuel + 1, x, [], r, _ => by
      simp only [decodeJsonStringListTail, encodeJsonStringListElems,
        decodeJsonStringPrefix_encodeJsonString]
  | fuel + 1, x, y :: ys, r, h => by
      have ih := decodeJsonStringListTail_encode fuel y ys r (by simp at h; omega)
      simp only [decodeJsonStringListTail, encodeJsonStringListElems, List.append_assoc,
        List.cons_append, List.nil_append]
      rw [decodeJsonStringPrefix_encodeJsonString]
      simp [ih]

/-- Parse an RFC 8259 JSON string array prefix from a byte stream. -/
def decodeJsonStringListPrefix : Bytes → Option (List Bytes × Bytes)
  | [] => none
  | b :: rest =>
      if b == 91 then
        match rest with
        | [] => none
        | c :: cs =>
            if c == 93 then some ([], cs) else decodeJsonStringListTail (c :: cs).length (c :: cs)
      else none

private lemma decodeJsonStringListPrefix_encodeJsonStringList (l : List Bytes) (r : Bytes) :
    decodeJsonStringListPrefix (encodeJsonStringList l ++ r) = some (l, r) := by
  cases l with
  | nil => simp [encodeJsonStringList, encodeJsonStringListElems, decodeJsonStringListPrefix]
  | cons x tail =>
    have hhead : encodeJsonStringList (x :: tail) ++ r =
        91 :: (encodeJsonStringListElems (x :: tail) ++ (93 :: r)) := by
      simp [encodeJsonStringList]
    rw [hhead]
    have hfirst : (encodeJsonStringListElems (x :: tail) ++ (93 :: r)).head? = some 34 := by
      cases tail <;> simp [encodeJsonStringListElems, encodeJsonString]
    cases hlist : encodeJsonStringListElems (x :: tail) ++ (93 :: r) with
    | nil => rw [hlist] at hfirst; cases hfirst
    | cons c cs =>
      have hc34 : c = 34 := by rw [hlist] at hfirst; injection hfirst
      have hne : (c == 93) = false := by rw [hc34]; decide
      rw [decodeJsonStringListPrefix]
      simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true]
      rw [← hlist]
      refine decodeJsonStringListTail_encode _ x tail r ?_
      have hlen := length_le_encodeJsonStringListElems (x :: tail)
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega

/-- Encode comma-separated `"key":"val"` pairs of a JSON object (without outer `{` `}`). -/
def encodeJsonAssocElems : List (Bytes × Bytes) → Bytes
  | [] => []
  | [(k, v)] => encodeJsonString k ++ [58] ++ encodeJsonString v
  | (k, v) :: p :: rest =>
      encodeJsonString k ++ [58] ++ encodeJsonString v ++ [44] ++
        encodeJsonAssocElems (p :: rest)

/-- Encode an association list `(Bytes × Bytes)` as an RFC 8259 JSON object. -/
def encodeJsonAssoc (es : List (Bytes × Bytes)) : Bytes :=
  [123] ++ encodeJsonAssocElems es ++ [125]

private lemma encodeJsonAssoc_length_bounds (es : List (Bytes × Bytes)) :
    (es.map fun p ↦ p.1.length + p.2.length).sum ≤ (encodeJsonAssoc es).length ∧
      (encodeJsonAssoc es).length ≤
        6 * es.length + 6 * (es.map fun p ↦ p.1.length + p.2.length).sum + 2 := by
  have hElems : ∀ l : List (Bytes × Bytes),
      (l.map fun p ↦ p.1.length + p.2.length).sum ≤ (encodeJsonAssocElems l).length ∧
        (encodeJsonAssocElems l).length ≤
          6 * l.length + 6 * (l.map fun p ↦ p.1.length + p.2.length).sum := by
    intro l
    induction l with
    | nil => simp [encodeJsonAssocElems]
    | cons p rest ih =>
      rcases p with ⟨k, v⟩
      cases rest with
      | nil =>
        have hk := encodeJsonString_length_bounds k
        have hv := encodeJsonString_length_bounds v
        simp only [encodeJsonAssocElems, List.length_append, List.length_singleton,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      | cons q tail =>
        have hk := encodeJsonString_length_bounds k
        have hv := encodeJsonString_length_bounds v
        simp only [encodeJsonAssocElems, List.length_append, List.length_cons,
          List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
        omega
  have h := hElems es
  simp only [encodeJsonAssoc, List.length_append, List.length_singleton]
  omega

private lemma length_le_encodeJsonAssocElems :
    ∀ l : List (Bytes × Bytes), l.length ≤ (encodeJsonAssocElems l).length
  | [] => by simp [encodeJsonAssocElems]
  | [(k, v)] => by
      have hk := encodeJsonString_length_bounds k
      simp only [encodeJsonAssocElems, List.length_append, List.length_singleton]
      omega
  | (k, v) :: q :: tail => by
      have hk := encodeJsonString_length_bounds k
      have iht := length_le_encodeJsonAssocElems (q :: tail)
      simp only [encodeJsonAssocElems, List.length_append, List.length_cons,
        List.length_nil] at iht ⊢
      omega

/-- Parse a non-empty comma-separated tail of a JSON `"key":"val"` object up to `}` (`125`). -/
def decodeJsonAssocTail : ℕ → Bytes → Option (List (Bytes × Bytes) × Bytes)
  | 0, _ => none
  | fuel + 1, buf =>
      match decodeJsonStringPrefix buf with
      | none => none
      | some (k, 58 :: afterColon) =>
          match decodeJsonStringPrefix afterColon with
          | none => none
          | some (v, 125 :: rest) => some ([(k, v)], rest)
          | some (v, 44 :: rest) => do
              let (tail, rem) ← decodeJsonAssocTail fuel rest
              some ((k, v) :: tail, rem)
          | some (_, _) => none
      | some (_, _) => none

private lemma decodeJsonAssocTail_encode :
    ∀ (fuel : ℕ) (k v : Bytes) (tail : List (Bytes × Bytes)) (r : Bytes),
      ((k, v) :: tail).length ≤ fuel →
      decodeJsonAssocTail fuel
        (encodeJsonAssocElems ((k, v) :: tail) ++ (125 :: r)) = some ((k, v) :: tail, r)
  | 0, _, _, _, _, h => by simp at h
  | fuel + 1, k, v, [], r, _ => by
      simp only [decodeJsonAssocTail, encodeJsonAssocElems, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [decodeJsonStringPrefix_encodeJsonString]
      simp [decodeJsonStringPrefix_encodeJsonString]
  | fuel + 1, k, v, (k', v') :: ys, r, h => by
      have ih := decodeJsonAssocTail_encode fuel k' v' ys r (by simp at h; omega)
      simp only [decodeJsonAssocTail, encodeJsonAssocElems, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [decodeJsonStringPrefix_encodeJsonString]
      simp [decodeJsonStringPrefix_encodeJsonString, ih]

/-- Parse an RFC 8259 JSON `"key":"val"` object prefix from a byte stream. -/
def decodeJsonAssocPrefix : Bytes → Option (List (Bytes × Bytes) × Bytes)
  | [] => none
  | b :: rest =>
      if b == 123 then
        match rest with
        | [] => none
        | c :: cs =>
            if c == 125 then some ([], cs) else decodeJsonAssocTail (c :: cs).length (c :: cs)
      else none

private lemma decodeJsonAssocPrefix_encodeJsonAssoc (es : List (Bytes × Bytes)) (r : Bytes) :
    decodeJsonAssocPrefix (encodeJsonAssoc es ++ r) = some (es, r) := by
  cases es with
  | nil => simp [encodeJsonAssoc, encodeJsonAssocElems, decodeJsonAssocPrefix]
  | cons p tail =>
    rcases p with ⟨k, v⟩
    have hhead : encodeJsonAssoc ((k, v) :: tail) ++ r =
        123 :: (encodeJsonAssocElems ((k, v) :: tail) ++ (125 :: r)) := by
      simp [encodeJsonAssoc]
    rw [hhead]
    have hfirst : (encodeJsonAssocElems ((k, v) :: tail) ++ (125 :: r)).head? = some 34 := by
      cases tail <;> simp [encodeJsonAssocElems, encodeJsonString]
    cases hlist : encodeJsonAssocElems ((k, v) :: tail) ++ (125 :: r) with
    | nil => rw [hlist] at hfirst; cases hfirst
    | cons c cs =>
      have hc34 : c = 34 := by rw [hlist] at hfirst; injection hfirst
      have hne : (c == 125) = false := by rw [hc34]; decide
      rw [decodeJsonAssocPrefix]
      simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true]
      rw [← hlist]
      refine decodeJsonAssocTail_encode _ k v tail r ?_
      have hlen := length_le_encodeJsonAssocElems ((k, v) :: tail)
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega

private def stripPrefix : Bytes → Bytes → Option Bytes
  | [], buf => some buf
  | p :: ps, b :: bs => if p == b then stripPrefix ps bs else none
  | _ :: _, [] => none

private lemma stripPrefix_append (pfx rest : Bytes) :
    stripPrefix pfx (pfx ++ rest) = some rest := by
  induction pfx with
  | nil => rfl
  | cons p ps ih => simp [stripPrefix, ih]

private lemma stripPrefix_eq_isPrefixOf (pfx buf : Bytes) :
    stripPrefix pfx buf =
      if pfx.isPrefixOf buf then some (buf.drop pfx.length) else none := by
  induction pfx generalizing buf with
  | nil => simp [stripPrefix]
  | cons p ps ih =>
    cases buf with
    | nil => simp [stripPrefix]
    | cons b bs =>
      simp only [stripPrefix, List.isPrefixOf_cons_cons, List.length_cons, List.drop_succ_cons]
      by_cases h : (p == b) = true
      · simp [h, ih]
      · simp [h]

/-- Constant JSON prefix `"{\"bodies\":"` (10 bytes). -/
private def jsonPrefixBodies : Bytes :=
  [123, 34, 98, 111, 100, 105, 101, 115, 34, 58]

/-- Constant JSON separator `",\"framework\":"` (13 bytes). -/
private def jsonMidFramework : Bytes :=
  [44, 34, 102, 114, 97, 109, 101, 119, 111, 114, 107, 34, 58]

/-- Constant JSON separator `",\"header\":"` (10 bytes). -/
private def jsonMidHeader : Bytes :=
  [44, 34, 104, 101, 97, 100, 101, 114, 34, 58]

/-- Constant JSON separator `",\"nodes\":"` (9 bytes). -/
private def jsonMidNodes : Bytes :=
  [44, 34, 110, 111, 100, 101, 115, 34, 58]

/-- Constant JSON closing brace `"}"` (1 byte). -/
private def jsonSuffixClose : Bytes :=
  [125]

/-- Serialize a `CanonicalRecord` as compact RFC 8259 canonical JSON with sorted top-level keys
`"bodies"`, `"framework"`, `"header"`, and `"nodes"`. -/
def encodeCanonicalJson (D : CanonicalRecord) : Bytes :=
  jsonPrefixBodies ++ encodeJsonAssoc D.entries ++
    jsonMidFramework ++ encodeJsonString D.framework ++
    jsonMidHeader ++ encodeJsonString D.header ++
    jsonMidNodes ++ encodeJsonStringList (D.entries.map Prod.fst) ++
    jsonSuffixClose

/-- Definitional unfolding of `encodeCanonicalJson`. -/
theorem encodeCanonicalJson_def (D : CanonicalRecord) :
    encodeCanonicalJson D =
      [123, 34, 98, 111, 100, 105, 101, 115, 34, 58] ++ encodeJsonAssoc D.entries ++
        [44, 34, 102, 114, 97, 109, 101, 119, 111, 114, 107, 34, 58] ++
        encodeJsonString D.framework ++
        [44, 34, 104, 101, 97, 100, 101, 114, 34, 58] ++ encodeJsonString D.header ++
        [44, 34, 110, 111, 100, 101, 115, 34, 58] ++
        encodeJsonStringList (D.entries.map Prod.fst) ++ [125] := by
  have hD : D = { header := D.header, framework := D.framework, entries := D.entries } := by
    cases D; rfl
  rw [hD]
  rfl

/-- Decode a compact RFC 8259 canonical JSON record back into a `CanonicalRecord`. -/
def decodeCanonicalJson (raw : Bytes) : Option CanonicalRecord := do
  let r1 ← stripPrefix jsonPrefixBodies raw
  let (es, r2) ← decodeJsonAssocPrefix r1
  let r3 ← stripPrefix jsonMidFramework r2
  let (fw, r4) ← decodeJsonStringPrefix r3
  let r5 ← stripPrefix jsonMidHeader r4
  let (hdr, r6) ← decodeJsonStringPrefix r5
  let r7 ← stripPrefix jsonMidNodes r6
  let (nodes, r8) ← decodeJsonStringListPrefix r7
  let r9 ← stripPrefix jsonSuffixClose r8
  if r9.isEmpty && nodes == es.map Prod.fst then
    some { header := hdr, framework := fw, entries := es }
  else
    none

/-- Definitional unfolding of `decodeCanonicalJson`. -/
theorem decodeCanonicalJson_def (raw : Bytes) :
    decodeCanonicalJson raw = (do
      let p1 : Bytes := [123, 34, 98, 111, 100, 105, 101, 115, 34, 58]
      let r1 ← (if p1.isPrefixOf raw then some (raw.drop p1.length) else none)
      let (es, r2) ← decodeJsonAssocPrefix r1
      let p2 : Bytes := [44, 34, 102, 114, 97, 109, 101, 119, 111, 114, 107, 34, 58]
      let r3 ← (if p2.isPrefixOf r2 then some (r2.drop p2.length) else none)
      let (fw, r4) ← decodeJsonStringPrefix r3
      let p3 : Bytes := [44, 34, 104, 101, 97, 100, 101, 114, 34, 58]
      let r5 ← (if p3.isPrefixOf r4 then some (r4.drop p3.length) else none)
      let (hdr, r6) ← decodeJsonStringPrefix r5
      let p4 : Bytes := [44, 34, 110, 111, 100, 101, 115, 34, 58]
      let r7 ← (if p4.isPrefixOf r6 then some (r6.drop p4.length) else none)
      let (nodes, r8) ← decodeJsonStringListPrefix r7
      let p5 : Bytes := [125]
      let r9 ← (if p5.isPrefixOf r8 then some (r8.drop p5.length) else none)
      if r9.isEmpty && nodes == es.map Prod.fst then
        some { header := hdr, framework := fw, entries := es }
      else
        none) := by
  simp only [decodeCanonicalJson, jsonPrefixBodies, jsonMidFramework, jsonMidHeader,
    jsonMidNodes, jsonSuffixClose, stripPrefix_eq_isPrefixOf]

/-- Exact round-trip decoding for `encodeCanonicalJson` / `decodeCanonicalJson`. -/
@[simp]
theorem decodeCanonicalJson_encodeCanonicalJson (D : CanonicalRecord) :
    decodeCanonicalJson (encodeCanonicalJson D) = some D := by
  have hsuf : stripPrefix jsonSuffixClose jsonSuffixClose = some [] := by decide
  rw [encodeCanonicalJson, decodeCanonicalJson]
  simp only [List.append_assoc, stripPrefix_append, decodeJsonAssocPrefix_encodeJsonAssoc,
    decodeJsonStringPrefix_encodeJsonString,
    decodeJsonStringListPrefix_encodeJsonStringList (D.entries.map Prod.fst),
    hsuf, Bind.bind, Option.bind]
  cases D
  simp

/-- Canonical Base64-encoded JSON serialization $d$ of a `CanonicalRecord`. -/
def encodeRecord (D : CanonicalRecord) : Bytes :=
  encodeBase64 (encodeCanonicalJson D)

/-- Definitional unfolding of `encodeRecord`. -/
theorem encodeRecord_def (D : CanonicalRecord) :
    encodeRecord D = encodeBase64 (encodeCanonicalJson D) := by
  have hD : D = { header := D.header, framework := D.framework, entries := D.entries } := by
    cases D; rfl
  rw [hD]
  rfl

/-- Decode a `CanonicalRecord` from its Base64-encoded canonical JSON serialization $d$. -/
def decodeRecord (d : Bytes) : Option CanonicalRecord := do
  let raw ← decodeBase64 d
  decodeCanonicalJson raw

/-- Definitional unfolding of `decodeRecord`. -/
theorem decodeRecord_def (d : Bytes) :
    decodeRecord d = (do
      let raw ← decodeBase64 d
      decodeCanonicalJson raw) := by
  rfl

/-- **Exact Round-Trip Decoding** for Base64-encoded canonical JSON records. -/
@[simp]
theorem decodeRecord_encodeRecord (D : CanonicalRecord) :
    decodeRecord (encodeRecord D) = some D := by
  rw [encodeRecord, decodeRecord]
  have hdec := decodeCanonicalJson_encodeCanonicalJson
    ({ header := D.header, framework := D.framework, entries := D.entries } : CanonicalRecord)
  cases D
  simp only [decodeBase64_encodeBase64, Bind.bind, Option.bind]
  exact hdec

/-- Explicit linear lower and upper bounds on `|(encodeRecord D)|` in terms of the header,
framework, entry count, and entry byte lengths. -/
theorem encodeRecord_length_bounds (D : CanonicalRecord) :
    (D.entries.map fun p ↦ p.1.length + p.2.length).sum ≤ (encodeRecord D).length ∧
      (encodeRecord D).length ≤
        8 * D.header.length + 8 * D.framework.length + 12 * D.entries.length +
          16 * (D.entries.map fun p ↦ p.1.length + p.2.length).sum + 68 := by
  rw [encodeRecord, encodeBase64_length, encodeCanonicalJson]
  simp only [List.length_append]
  have hp1 : jsonPrefixBodies.length = 10 := rfl
  have hp2 : jsonMidFramework.length = 13 := rfl
  have hp3 : jsonMidHeader.length = 10 := rfl
  have hp4 : jsonMidNodes.length = 9 := rfl
  have hp5 : jsonSuffixClose.length = 1 := rfl
  have hh := encodeJsonString_length_bounds D.header
  have hf := encodeJsonString_length_bounds D.framework
  have he := encodeJsonAssoc_length_bounds D.entries
  have hn := encodeJsonStringList_length_bounds (D.entries.map Prod.fst)
  have hnodes_sum :
      ((D.entries.map Prod.fst).map List.length).sum ≤
        (D.entries.map fun p ↦ p.1.length + p.2.length).sum := by
    induction D.entries with
    | nil => simp
    | cons p tail ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega
  have hnodes_len : (D.entries.map Prod.fst).length = D.entries.length := List.length_map ..
  rw [hp1, hp2, hp3, hp4, hp5]
  rw [hnodes_len] at hn
  omega

/-- Every byte in `encodeRecord D` is distinct from the ASCII single quote `39` (`'`). -/
theorem encodeRecord_ne_quote (D : CanonicalRecord) (c : UInt8) (hc : c ∈ encodeRecord D) :
    c ≠ 39 := by
  have hc' : c ∈ encodeBase64 (encodeCanonicalJson
      { header := D.header, framework := D.framework, entries := D.entries }) := by
    cases D; exact hc
  exact encodeBase64_ne_quote _ c hc'

/-- Any serialized canonical record is strictly nonempty (`≥ 1` byte). -/
theorem encodeRecord_length_pos (D : CanonicalRecord) : 0 < (encodeRecord D).length := by
  rw [encodeRecord, encodeBase64_length]
  have hne : encodeCanonicalJson D ≠ [] := by
    simp [encodeCanonicalJson, jsonPrefixBodies]
  have hpos : 0 < (encodeCanonicalJson D).length := List.length_pos_iff.mpr hne
  omega

end Papers.arxiv_2608_20671

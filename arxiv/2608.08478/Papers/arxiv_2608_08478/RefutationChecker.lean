module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Pure-Kernel LRAT and Stabilizer Certificate Checker

This module provides a pure-`Nat` binary-trie LRAT (RUP) refutation checker together with
bit-level matrix, rank-`2` minor, `GL(2, 2)` plane-stabilizer, and clause-provenance verifiers
for the four surviving field-class kernel orbits of Proposition 5.

Static lookup tables (`masks`, `planes`, `initClauses`) are stored directly as balanced binary
tries of depth at most `10`, and derived RUP clauses are partitioned into chunks of `32` clauses,
giving `O(log n)` lookup with small WHNF depth under standard Lean axioms only (`rfl`).

## Main declarations

* `Papers.arxiv_2608_08478.BitTrie`: binary trie keyed by `Nat` with `O(log n)` lookup and update.
* `Papers.arxiv_2608_08478.PlaneCert`, `Papers.arxiv_2608_08478.StabCert`,
  `Papers.arxiv_2608_08478.InitClauseSpec`, `Papers.arxiv_2608_08478.OrbitCert`:
  certificate records for a field-class kernel orbit refutation.
* `Papers.arxiv_2608_08478.checkOrbitCert`: top-level kernel-reducible certificate verifier.

## Source correspondence

* Supports Proposition 5 (`prop:exhaust`) in `main.tex`
  (`arXiv:2608.08478v2`), Section 5 (lines 294--335).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-! ### 1. Binary Trie for `O(log n)` Kernel Lookup and Update -/

/-- A binary trie keyed by `Nat` via least-significant bits. -/
inductive BitTrie (α : Type) where
  | empty : BitTrie α
  | node (val : Option α) (l r : BitTrie α) : BitTrie α

namespace BitTrie

/-- Look up key `k` in a `BitTrie`. -/
@[expose] def get {α : Type} : BitTrie α → Nat → Option α
  | .empty, _ => none
  | .node v l r, k =>
    if k == 0 then v
    else if k % 2 == 0 then l.get (k / 2)
    else r.get (k / 2)

/-- Update key `k` to `a` in a `BitTrie` up to bit-depth `d`. -/
@[expose] def set {α : Type} : Nat → BitTrie α → Nat → α → BitTrie α
  | 0, .empty, k, a =>
    if k == 0 then .node (some a) .empty .empty else .empty
  | 0, .node v l r, k, a =>
    if k == 0 then .node (some a) l r else .node v l r
  | d + 1, t, k, a =>
    match t with
    | .empty =>
      if k == 0 then .node (some a) .empty .empty
      else if k % 2 == 0 then .node none (set d .empty (k / 2) a) .empty
      else .node none .empty (set d .empty (k / 2) a)
    | .node v l r =>
      if k == 0 then .node (some a) l r
      else if k % 2 == 0 then .node v (set d l (k / 2) a) r
      else .node v l (set d r (k / 2) a)

/-- Check that every stored value in a `BitTrie` satisfies predicate `p`. -/
@[expose] def all {α : Type} (p : α → Bool) : BitTrie α → Bool
  | .empty => true
  | .node v l r =>
    (match v with | none => true | some a => p a) && all p l && all p r

end BitTrie

/-! ### 2. Pure-`Nat` Binary `4 × 4` Matrix and Mask Operations -/

/-- Bit `k` (`0` or `1`) of a natural number `a`. -/
@[expose] def bitAt (a k : Nat) : Nat := (a >>> k) &&& 1

/-- Parity of the low 4 bits of `x`. -/
@[expose] def parity4 (x : Nat) : Bool :=
  xor (xor ((x % 2) == 1) (((x / 2) % 2) == 1))
      (xor (((x / 4) % 2) == 1) (((x / 8) % 2) == 1))

/-- Parity of the low 16 bits of `x`. -/
@[expose] def parity16 (x : Nat) : Bool :=
  xor (xor (parity4 x) (parity4 (x / 16)))
      (xor (parity4 (x / 256)) (parity4 (x / 4096)))

/-- Binary `4 × 4` matrix-vector product `M *ᵥ v` on 16-bit matrix `w` and 4-bit vector `v`. -/
@[expose] def mulVecNat (w v : Nat) : Nat :=
  (if parity4 ((w % 16) &&& v) then 1 else 0) +
  (if parity4 (((w / 16) % 16) &&& v) then 2 else 0) +
  (if parity4 (((w / 256) % 16) &&& v) then 4 else 0) +
  (if parity4 (((w / 4096) % 16) &&& v) then 8 else 0)

/-- Product of a 4-bit row vector `r` with a 16-bit `4 × 4` binary matrix `b`. -/
@[expose] def mulRowNat (r b : Nat) : Nat :=
  let b0 := b % 16
  let b1 := (b / 16) % 16
  let b2 := (b / 256) % 16
  let b3 := (b / 4096) % 16
  let x0 := if (r % 2) == 1 then b0 else 0
  let x1 := if ((r / 2) % 2) == 1 then b1 else 0
  let x2 := if ((r / 4) % 2) == 1 then b2 else 0
  let x3 := if ((r / 8) % 2) == 1 then b3 else 0
  x0 ^^^ x1 ^^^ x2 ^^^ x3

/-- Binary `4 × 4` matrix multiplication `a * b` on 16-bit encodings. -/
@[expose] def mulMatNat (a b : Nat) : Nat :=
  mulRowNat (a % 16) b +
  mulRowNat ((a / 16) % 16) b * 16 +
  mulRowNat ((a / 256) % 16) b * 256 +
  mulRowNat ((a / 4096) % 16) b * 4096

/-- Binary `4 × 4` matrix transpose `aᵀ` on 16-bit encodings. -/
@[expose] def transMatNat (a : Nat) : Nat :=
  bitAt a 0 + bitAt a 4 * 2 + bitAt a 8 * 4 + bitAt a 12 * 8 +
  (bitAt a 1 + bitAt a 5 * 2 + bitAt a 9 * 4 + bitAt a 13 * 8) * 16 +
  (bitAt a 2 + bitAt a 6 * 2 + bitAt a 10 * 4 + bitAt a 14 * 8) * 256 +
  (bitAt a 3 + bitAt a 7 * 2 + bitAt a 11 * 4 + bitAt a 15 * 8) * 4096

/-- XOR linear combination of a list of bit-packed matrices selected by bits of `c`. -/
@[expose] def xorCombList : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, c =>
    let tail := xorCombList bs (c / 2)
    if c % 2 == 1 then b ^^^ tail else tail

/-- Helper building the `4*k`-bit linear-functional mask for `c` (basis coords) and `n` (vector). -/
@[expose] def maskOfCoordsAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, c, n =>
    let tail := maskOfCoordsAux k (c / 2) n
    tail * 16 + (if c % 2 == 1 then n % 16 else 0)

/-- The 40-bit linear-functional mask of `R(M) ⬝ᵥ n` for basis coordinates `c` and 4-bit `n`. -/
@[expose] def maskOfCoords (c n : Nat) : Nat := maskOfCoordsAux 10 c n

/-- Verify that rows `(r1, r2)` and columns `(c1, c2)` of `w` form an invertible `2 × 2` minor. -/
@[expose] def hasMinor2 (w r1 r2 c1 c2 : Nat) : Bool :=
  r1 < 4 && r2 < 4 && c1 < 4 && c2 < 4 &&
  let a := bitAt w (4 * r1 + c1)
  let b := bitAt w (4 * r1 + c2)
  let c := bitAt w (4 * r2 + c1)
  let d := bitAt w (4 * r2 + c2)
  ((a * d + b * c) % 2) == 1

/-- Multiply two 4-bit packed `2 × 2` binary matrices
(`bit0 = (0,0), bit1 = (0,1), bit2 = (1,0), bit3 = (1,1)`). -/
@[expose] def mul2Nat (x y : Nat) : Nat :=
  let x00 := bitAt x 0; let x01 := bitAt x 1
  let x10 := bitAt x 2; let x11 := bitAt x 3
  let y00 := bitAt y 0; let y01 := bitAt y 1
  let y10 := bitAt y 2; let y11 := bitAt y 3
  let z00 := (x00 * y00 + x01 * y10) % 2
  let z01 := (x00 * y01 + x01 * y11) % 2
  let z10 := (x10 * y00 + x11 * y10) % 2
  let z11 := (x10 * y01 + x11 * y11) % 2
  z00 + z01 * 2 + z10 * 4 + z11 * 8

/-- Select `x` (`k = 1`), `y` (`k = 2`), or `x ^^^ y` (`k = 3`). -/
@[expose] def pickNonzero2 (x y k : Nat) : Nat :=
  if k == 1 then x else if k == 2 then y else x ^^^ y

/-! ### 3. Certificate Data Structures -/

/-- Witness data for one 2-dimensional nullspace plane `N = span{n1, n2}` and its 2-dimensional
rank-`2` slice `W_N = span{M1, M2} ⊆ K`. -/
structure PlaneCert where
  /-- 10-bit basis coordinates of `M1 ∈ W_N`. -/
  c1 : Nat
  /-- 10-bit basis coordinates of `M2 ∈ W_N`. -/
  c2 : Nat
  /-- First 4-bit basis vector `n1 ∈ N`. -/
  n1 : Nat
  /-- Second 4-bit basis vector `n2 ∈ N`. -/
  n2 : Nat
  /-- Invertible `2 × 2` minor indices `(r1, r2, c1, c2)` witnessing `rank M1 ≥ 2`. -/
  m1 : Nat × Nat × Nat × Nat
  /-- Invertible `2 × 2` minor indices witnessing `rank M2 ≥ 2`. -/
  m2 : Nat × Nat × Nat × Nat
  /-- Invertible `2 × 2` minor indices witnessing `rank (M1 + M2) ≥ 2`. -/
  m3 : Nat × Nat × Nat × Nat

/-- Witness data for one `GL(2, 2)` stabilizer element `(A, B) ∈ Stab_N(K)` normalizing a given
`2 × 2` matrix `X ∈ GL(2, 2)` to `I₂`. -/
structure StabCert where
  /-- 4-bit code of `X ∈ GL(2, 2)`. -/
  gl2 : Nat
  /-- 16-bit encoding of `A ∈ GL(4, 2)`. -/
  matA : Nat
  /-- 16-bit encoding of `A⁻¹`. -/
  matAinv : Nat
  /-- 16-bit encoding of `B ∈ GL(4, 2)`. -/
  matB : Nat
  /-- 16-bit encoding of `B⁻¹`. -/
  matBinv : Nat
  /-- 6-bit annihilator span coefficients proving `Aᵀ * s_i * Bᵀ ∈ Ann(K)`. -/
  annCoefs : List Nat
  /-- Action code (`1`, `2`, or `3`) of `A * M1 * B` in `{M1, M2, M1 + M2}`. -/
  cm1 : Nat
  /-- Action code (`1`, `2`, or `3`) of `A * M2 * B` in `{M1, M2, M1 + M2}`. -/
  cm2 : Nat
  /-- Action code (`1`, `2`, or `3`) of `B⁻¹ *ᵥ n1` in `{n1, n2, n1 + n2}`. -/
  cn1 : Nat
  /-- Action code (`1`, `2`, or `3`) of `B⁻¹ *ᵥ n2` in `{n1, n2, n1 + n2}`. -/
  cn2 : Nat

/-- Provenance tag for an active initial clause of the trimmed LRAT refutation. -/
inductive InitClauseSpec where
  /-- Unit clause from one of the 8 gauge/stabilizer normalization equations (`ui < 8`). -/
  | unit (lit ui : Nat)
  /-- XOR Tseitin 3-clause `(±v0 ∨ ±v1 ∨ ±v2)` with `mask[v0] ^^^ mask[v1] = mask[v2]`. -/
  | xor3 (l0 l1 l2 : Nat)
  /-- Plane 2-clause `(+v0 ∨ +v1)` from plane `pi` and clause index `pk < 18`. -/
  | plane (l0 l1 pi pk : Nat)

/-- Complete refutation certificate for one field-class kernel orbit representative `(a, b)`. -/
structure OrbitCert where
  /-- First 16-bit annihilator generator `a`. -/
  a : Nat
  /-- Second 16-bit annihilator generator `b`. -/
  b : Nat
  /-- Ten 16-bit matrices `B_0, ..., B_9 ∈ fieldKernel a b`. -/
  basis : List Nat
  /-- 10-bit basis coordinates of an invertible matrix `M0 ∈ fieldKernel a b`. -/
  cM0 : Nat
  /-- 16-bit inverse of `M0`. -/
  m0Inv : Nat
  /-- Index of the plane normalized by the `GL(2, 2)` stabilizer. -/
  bestPlane : Nat
  /-- Six stabilizer elements covering all of `GL(2, 2)` on `bestPlane`. -/
  stab : List StabCert
  /-- Balanced binary trie of witness records for the 35 nullspace planes. -/
  planes : BitTrie PlaneCert
  /-- Balanced binary trie of 40-bit linear-functional masks for active SAT variables. -/
  masks : BitTrie Nat
  /-- Balanced binary trie of active initial clauses keyed by clause ID `1 .. ninit`. -/
  initClauses : BitTrie InitClauseSpec
  /-- Starting chunk index `q0` (so derived clause IDs start at `32 * q0 > ninit`). -/
  startChunk : Nat
  /-- Trimmed RUP derivation steps `(lits, hints)` partitioned into chunks of `32`. -/
  steps : List (List (List Nat × List Nat))

/-! ### 4. Checker Functions -/

/-- The four 16-bit basis matrices of `spreadField`. -/
@[expose] def spreadFieldBasisNat : List Nat := [0x829f, 0x41de, 0x29f7, 0x1dea]

/-- Check that every basis matrix `B_k` is `< 65536` and orthogonal to all 6 annihilator
generators. -/
@[expose] def checkBasis (gens basis : List Nat) : Bool :=
  basis.length == 10 &&
  basis.all fun w ↦ w < 65536 && gens.all fun g ↦ !(parity16 (w &&& g))

/-- Check one nullspace plane witness. -/
@[expose] def checkPlane (basis : List Nat) (p : PlaneCert) : Bool :=
  p.n1 > 0 && p.n1 < 16 && p.n2 > 0 && p.n2 < 16 && p.n1 != p.n2 &&
  p.c1 < 1024 && p.c2 < 1024 &&
  let w1 := xorCombList basis p.c1
  let w2 := xorCombList basis p.c2
  let w3 := w1 ^^^ w2
  mulVecNat w1 p.n1 == 0 && mulVecNat w1 p.n2 == 0 &&
  mulVecNat w2 p.n1 == 0 && mulVecNat w2 p.n2 == 0 &&
  hasMinor2 w1 p.m1.1 p.m1.2.1 p.m1.2.2.1 p.m1.2.2.2 &&
  hasMinor2 w2 p.m2.1 p.m2.2.1 p.m2.2.2.1 p.m2.2.2.2 &&
  hasMinor2 w3 p.m3.1 p.m3.2.1 p.m3.2.2.1 p.m3.2.2.2

/-- Check that `Aᵀ * g * Bᵀ` lies in the span of `gens` using the witness coefficient list. -/
@[expose] def checkAnnPreserved (gens : List Nat) (matAt matBt : Nat) :
    List Nat → List Nat → Bool
  | [], [] => true
  | g :: gs, c :: cs =>
    c < 64 && mulMatNat (mulMatNat matAt g) matBt == xorCombList gens c &&
      checkAnnPreserved gens matAt matBt gs cs
  | _, _ => false

/-- Check one `GL(2, 2)` stabilizer element against `gens` and the distinguished plane
`(w1, w2, n1, n2)`. -/
@[expose] def checkStab (gens : List Nat) (w1 w2 n1 n2 : Nat) (s : StabCert) : Bool :=
  s.matA < 65536 && s.matAinv < 65536 && s.matB < 65536 && s.matBinv < 65536 &&
  mulMatNat s.matA s.matAinv == 0x8421 &&
  mulMatNat s.matB s.matBinv == 0x8421 &&
  checkAnnPreserved gens (transMatNat s.matA) (transMatNat s.matB) gens s.annCoefs &&
  1 ≤ s.cm1 && s.cm1 ≤ 3 && 1 ≤ s.cm2 && s.cm2 ≤ 3 &&
  1 ≤ s.cn1 && s.cn1 ≤ 3 && 1 ≤ s.cn2 && s.cn2 ≤ 3 &&
  mulMatNat (mulMatNat s.matA w1) s.matB == pickNonzero2 w1 w2 s.cm1 &&
  mulMatNat (mulMatNat s.matA w2) s.matB == pickNonzero2 w1 w2 s.cm2 &&
  mulVecNat s.matBinv n1 == pickNonzero2 n1 n2 s.cn1 &&
  mulVecNat s.matBinv n2 == pickNonzero2 n1 n2 s.cn2 &&
  let matC := bitAt s.cm1 0 + bitAt s.cm1 1 * 2 + bitAt s.cm2 0 * 4 + bitAt s.cm2 1 * 8
  let matD := bitAt s.cn1 0 + bitAt s.cn2 0 * 2 + bitAt s.cn1 1 * 4 + bitAt s.cn2 1 * 8
  mul2Nat (mul2Nat matC s.gl2) matD == 9

/-- Expected 40-bit mask and polarity (`true` = `1`, `false` = `0`) of unit equation `ui < 8`. -/
@[expose] def unitEqSpec (cM0 : Nat) (bp : PlaneCert) (ui : Nat) : Nat × Bool :=
  match ui with
  | 0 => (maskOfCoords cM0 1, false)
  | 1 => (maskOfCoords cM0 2, false)
  | 2 => (maskOfCoords cM0 4, false)
  | 3 => (maskOfCoords cM0 8, false)
  | 4 => (maskOfCoords bp.c1 bp.n1, true)
  | 5 => (maskOfCoords bp.c1 bp.n2, false)
  | 6 => (maskOfCoords bp.c2 bp.n1, false)
  | _ => (maskOfCoords bp.c2 bp.n2, true)

/-- Expected pair of 40-bit masks for plane clause `pk < 18` of plane `p`. -/
@[expose] def planeClauseMasks (p : PlaneCert) (pk : Nat) : Nat × Nat :=
  let c3 := p.c1 ^^^ p.c2
  let n3 := p.n1 ^^^ p.n2
  match pk with
  | 0  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c1 p.n2)
  | 1  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c1 n3)
  | 2  => (maskOfCoords p.c1 p.n2, maskOfCoords p.c1 n3)
  | 3  => (maskOfCoords p.c2 p.n1, maskOfCoords p.c2 p.n2)
  | 4  => (maskOfCoords p.c2 p.n1, maskOfCoords p.c2 n3)
  | 5  => (maskOfCoords p.c2 p.n2, maskOfCoords p.c2 n3)
  | 6  => (maskOfCoords c3 p.n1, maskOfCoords c3 p.n2)
  | 7  => (maskOfCoords c3 p.n1, maskOfCoords c3 n3)
  | 8  => (maskOfCoords c3 p.n2, maskOfCoords c3 n3)
  | 9  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c2 p.n1)
  | 10 => (maskOfCoords p.c1 p.n1, maskOfCoords c3 p.n1)
  | 11 => (maskOfCoords p.c2 p.n1, maskOfCoords c3 p.n1)
  | 12 => (maskOfCoords p.c1 p.n2, maskOfCoords p.c2 p.n2)
  | 13 => (maskOfCoords p.c1 p.n2, maskOfCoords c3 p.n2)
  | 14 => (maskOfCoords p.c2 p.n2, maskOfCoords c3 p.n2)
  | 15 => (maskOfCoords p.c1 n3, maskOfCoords p.c2 n3)
  | 16 => (maskOfCoords p.c1 n3, maskOfCoords c3 n3)
  | _  => (maskOfCoords p.c2 n3, maskOfCoords c3 n3)

/-- Extract the literal list of an initial clause specification. -/
@[expose] def initSpecClause : InitClauseSpec → List Nat
  | .unit lit _ => [lit]
  | .xor3 l0 l1 l2 => [l0, l1, l2]
  | .plane l0 l1 _ _ => [l0, l1]

/-- Validate one initial clause specification against the mask trie, unit equations, and plane
trie. -/
@[expose] def checkInitSpec (cM0 : Nat) (bp : PlaneCert) (maskTrie : BitTrie Nat)
    (planeTrie : BitTrie PlaneCert) : InitClauseSpec → Bool
  | .unit lit ui =>
    ui < 8 &&
    match maskTrie.get (lit / 2) with
    | some m =>
      let (em, es) := unitEqSpec cM0 bp ui
      m == em && (lit % 2 == 0) == es
    | none => false
  | .xor3 l0 l1 l2 =>
    match maskTrie.get (l0 / 2), maskTrie.get (l1 / 2), maskTrie.get (l2 / 2) with
    | some m0, some m1, some m2 =>
      (m0 ^^^ m1) == m2 && ((l0 % 2) + (l1 % 2) + (l2 % 2)) % 2 == 1
    | _, _, _ => false
  | .plane l0 l1 pi pk =>
    l0 % 2 == 0 && l1 % 2 == 0 && pk < 18 &&
    match planeTrie.get pi, maskTrie.get (l0 / 2), maskTrie.get (l1 / 2) with
    | some p, some m0, some m1 =>
      let (em0, em1) := planeClauseMasks p pk
      m0 == em0 && m1 == em1
    | _, _, _ => false

/-- Outcome of evaluating a hint clause against a partial assignment `ρ`. -/
inductive ClauseStatus where
  | falsified : ClauseStatus
  | unit (lit : Nat) : ClauseStatus
  | other : ClauseStatus

/-- Evaluate a clause `lits` under partial assignment `ρ`, tracking at most one unset literal. -/
@[expose] def evalClauseStatus (ρ : BitTrie Bool) : List Nat → Option Nat → ClauseStatus
  | [], none => .falsified
  | [], some u => .unit u
  | l :: ls, unset =>
    let v := l / 2
    let s := (l % 2 == 0)
    match ρ.get v with
    | some b =>
      if b == s then .other
      else evalClauseStatus ρ ls unset
    | none =>
      match unset with
      | none => evalClauseStatus ρ ls (some l)
      | some _ => .other

/-- Negate all literals of clause `C` into a partial assignment `ρ`; returns `none` if `C` is
already tautological under `ρ`. -/
@[expose] def assumeNegClause (ρ : BitTrie Bool) : List Nat → Option (BitTrie Bool)
  | [] => some ρ
  | l :: ls =>
    let v := l / 2
    let s := (l % 2 == 0)
    match ρ.get v with
    | some b =>
      if b == s then none
      else assumeNegClause ρ ls
    | none => assumeNegClause (ρ.set 9 v (!s)) ls

/-- Look up clause `hid` in the static `initTrie`, the current derived chunk, or completed
chunks. -/
@[expose] def lookupClause (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId hid : Nat) : Option (List Nat) :=
  match initTrie.get hid with
  | some spec => some (initSpecClause spec)
  | none =>
    let q := hid / 32
    let r := hid % 32
    if q == curChunkId then curChunk.get r
    else
      match derivedDb.get q with
      | some ch => ch.get r
      | none => none

/-- Replay a list of RUP hint clause IDs until a conflict is reached. -/
@[expose] def checkHints (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId : Nat) (ρ : BitTrie Bool) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match lookupClause initTrie derivedDb curChunk curChunkId hid with
    | none => false
    | some cl =>
      match evalClauseStatus ρ cl none with
      | .falsified => true
      | .unit u =>
        checkHints initTrie derivedDb curChunk curChunkId (ρ.set 9 (u / 2) (u % 2 == 0)) rest
      | .other => false

/-- Verify that clause `lits` is RUP with respect to the current clause database using `hints`. -/
@[expose] def checkRup (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId : Nat) (lits hints : List Nat) : Bool :=
  match assumeNegClause .empty lits with
  | none => true
  | some ρ => checkHints initTrie derivedDb curChunk curChunkId ρ hints

/-- Result of replaying one chunk of up to `32` RUP derivation steps. -/
inductive StepResult where
  | refuted : StepResult
  | cont (chunkDb : BitTrie (List Nat)) : StepResult
  | fail : StepResult

/-- Replay one chunk of RUP steps at chunk ID `q` and local offset `r = 0, 1, ...`. -/
@[expose] def checkStepsChunk (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (q r : Nat) : List (List Nat × List Nat) → StepResult
  | [] => .cont curChunk
  | (lits, hints) :: rest =>
    if checkRup initTrie derivedDb curChunk q lits hints then
      if lits.isEmpty then .refuted
      else checkStepsChunk initTrie derivedDb (curChunk.set 5 r lits) q (r + 1) rest
    else .fail

/-- Replay chunked trimmed RUP steps and verify that the empty clause is derived. -/
@[expose] def checkStepsChunks (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (q : Nat) :
    List (List (List Nat × List Nat)) → Bool
  | [] => false
  | chunk :: chunks =>
    match checkStepsChunk initTrie derivedDb .empty q 0 chunk with
    | .refuted => true
    | .cont chDb => checkStepsChunks initTrie (derivedDb.set 6 q chDb) (q + 1) chunks
    | .fail => false

/-- Top-level kernel-reducible verifier for a complete field-class orbit refutation certificate. -/
@[expose] def checkOrbitCert (cert : OrbitCert) : Bool :=
  let gens := spreadFieldBasisNat ++ [cert.a, cert.b]
  cert.a < 65536 && cert.b < 65536 &&
  checkBasis gens cert.basis &&
  cert.cM0 < 1024 && cert.m0Inv < 65536 &&
  mulMatNat (xorCombList cert.basis cert.cM0) cert.m0Inv == 0x8421 &&
  cert.planes.all (checkPlane cert.basis) &&
  match cert.planes.get cert.bestPlane with
  | none => false
  | some bp =>
    let w1 := xorCombList cert.basis bp.c1
    let w2 := xorCombList cert.basis bp.c2
    cert.stab.map (·.gl2) == [9, 6, 11, 13, 7, 14] &&
    cert.stab.all (checkStab gens w1 w2 bp.n1 bp.n2) &&
    cert.initClauses.all (checkInitSpec cert.cM0 bp cert.masks cert.planes) &&
    checkStepsChunks cert.initClauses .empty cert.startChunk cert.steps

/-! ### 5. Public Unfolding and Equation Lemmas -/

namespace BitTrie

/-- Looking up any key in `BitTrie.empty` returns `none`. -/
theorem get_empty {α : Type} (k : Nat) : (BitTrie.empty : BitTrie α).get k = none := rfl

/-- Equation theorem for `BitTrie.get` at a node. -/
theorem get_node {α : Type} (v : Option α) (l r : BitTrie α) (k : Nat) :
    (BitTrie.node v l r).get k =
      if k == 0 then v else if k % 2 == 0 then l.get (k / 2) else r.get (k / 2) := rfl

/-- Equation theorem for `BitTrie.set` at depth `0` on `BitTrie.empty`. -/
theorem set_zero_empty {α : Type} (k : Nat) (a : α) :
    (BitTrie.empty : BitTrie α).set 0 k a =
      if k == 0 then .node (some a) .empty .empty else .empty := rfl

/-- Equation theorem for `BitTrie.set` at depth `0` on a node. -/
theorem set_zero_node {α : Type} (v : Option α) (l r : BitTrie α) (k : Nat) (a : α) :
    (BitTrie.node v l r).set 0 k a =
      if k == 0 then .node (some a) l r else .node v l r := rfl

/-- Equation theorem for `BitTrie.set` at depth `d + 1` on `BitTrie.empty`. -/
theorem set_succ_empty {α : Type} (d k : Nat) (a : α) :
    (BitTrie.empty : BitTrie α).set (d + 1) k a =
      if k == 0 then .node (some a) .empty .empty
      else if k % 2 == 0 then .node none (set d .empty (k / 2) a) .empty
      else .node none .empty (set d .empty (k / 2) a) := rfl

/-- Equation theorem for `BitTrie.set` at depth `d + 1` on a node. -/
theorem set_succ_node {α : Type} (d : Nat) (v : Option α) (l r : BitTrie α) (k : Nat) (a : α) :
    (BitTrie.node v l r).set (d + 1) k a =
      if k == 0 then .node (some a) l r
      else if k % 2 == 0 then .node v (set d l (k / 2) a) r
      else .node v l (set d r (k / 2) a) := rfl

/-- Equation theorem for `BitTrie.all` on `BitTrie.empty`. -/
theorem all_empty {α : Type} (p : α → Bool) : (BitTrie.empty : BitTrie α).all p = true := rfl

/-- Equation theorem for `BitTrie.all` on a node. -/
theorem all_node {α : Type} (p : α → Bool) (v : Option α) (l r : BitTrie α) :
    (BitTrie.node v l r).all p =
      ((match v with | none => true | some a => p a) && all p l && all p r) := rfl

end BitTrie

/-- Unfolding theorem for `bitAt`. -/
theorem bitAt_def (a k : Nat) : bitAt a k = ((a >>> k) &&& 1) := rfl

/-- Unfolding theorem for `parity4`. -/
theorem parity4_def (x : Nat) :
    parity4 x =
      xor (xor ((x % 2) == 1) (((x / 2) % 2) == 1))
          (xor (((x / 4) % 2) == 1) (((x / 8) % 2) == 1)) := rfl

/-- Unfolding theorem for `parity16`. -/
theorem parity16_def (x : Nat) :
    parity16 x =
      xor (xor (parity4 x) (parity4 (x / 16)))
          (xor (parity4 (x / 256)) (parity4 (x / 4096))) := rfl

/-- Unfolding theorem for `mulVecNat`. -/
theorem mulVecNat_def (w v : Nat) :
    mulVecNat w v =
      (if parity4 ((w % 16) &&& v) then 1 else 0) +
      (if parity4 (((w / 16) % 16) &&& v) then 2 else 0) +
      (if parity4 (((w / 256) % 16) &&& v) then 4 else 0) +
      (if parity4 (((w / 4096) % 16) &&& v) then 8 else 0) := rfl

/-- Unfolding theorem for `mulRowNat`. -/
theorem mulRowNat_def (r b : Nat) :
    mulRowNat r b =
      (if (r % 2) == 1 then b % 16 else 0) ^^^
      (if ((r / 2) % 2) == 1 then (b / 16) % 16 else 0) ^^^
      (if ((r / 4) % 2) == 1 then (b / 256) % 16 else 0) ^^^
      (if ((r / 8) % 2) == 1 then (b / 4096) % 16 else 0) := rfl

/-- Unfolding theorem for `mulMatNat`. -/
theorem mulMatNat_def (a b : Nat) :
    mulMatNat a b =
      mulRowNat (a % 16) b +
      mulRowNat ((a / 16) % 16) b * 16 +
      mulRowNat ((a / 256) % 16) b * 256 +
      mulRowNat ((a / 4096) % 16) b * 4096 := rfl

/-- Unfolding theorem for `transMatNat`. -/
theorem transMatNat_def (a : Nat) :
    transMatNat a =
      bitAt a 0 + bitAt a 4 * 2 + bitAt a 8 * 4 + bitAt a 12 * 8 +
      (bitAt a 1 + bitAt a 5 * 2 + bitAt a 9 * 4 + bitAt a 13 * 8) * 16 +
      (bitAt a 2 + bitAt a 6 * 2 + bitAt a 10 * 4 + bitAt a 14 * 8) * 256 +
      (bitAt a 3 + bitAt a 7 * 2 + bitAt a 11 * 4 + bitAt a 15 * 8) * 4096 := rfl

/-- Equation theorem for `xorCombList` on `[]`. -/
theorem xorCombList_nil (c : Nat) : xorCombList [] c = 0 := rfl

/-- Equation theorem for `xorCombList` on `b :: bs`. -/
theorem xorCombList_cons (b : Nat) (bs : List Nat) (c : Nat) :
    xorCombList (b :: bs) c =
      if c % 2 == 1 then b ^^^ xorCombList bs (c / 2) else xorCombList bs (c / 2) := rfl

/-- Equation theorem for `maskOfCoordsAux` at `0`. -/
theorem maskOfCoordsAux_zero (c n : Nat) : maskOfCoordsAux 0 c n = 0 := rfl

/-- Equation theorem for `maskOfCoordsAux` at `k + 1`. -/
theorem maskOfCoordsAux_succ (k c n : Nat) :
    maskOfCoordsAux (k + 1) c n =
      maskOfCoordsAux k (c / 2) n * 16 + (if c % 2 == 1 then n % 16 else 0) := rfl

/-- Unfolding theorem for `hasMinor2`. -/
theorem hasMinor2_def (w r1 r2 c1 c2 : Nat) :
    hasMinor2 w r1 r2 c1 c2 =
      (r1 < 4 && r2 < 4 && c1 < 4 && c2 < 4 &&
        ((bitAt w (4 * r1 + c1) * bitAt w (4 * r2 + c2) +
          bitAt w (4 * r1 + c2) * bitAt w (4 * r2 + c1)) % 2) == 1) := rfl

/-- Unfolding theorem for `spreadFieldBasisNat`. -/
theorem spreadFieldBasisNat_def :
    spreadFieldBasisNat = [0x829f, 0x41de, 0x29f7, 0x1dea] := rfl

/-- Unfolding theorem for `checkBasis`. -/
theorem checkBasis_def (gens basis : List Nat) :
    checkBasis gens basis =
      (basis.length == 10 &&
        basis.all fun w ↦ w < 65536 && gens.all fun g ↦ !(parity16 (w &&& g))) := rfl

/-- Unfolding theorem for `checkPlane`. -/
theorem checkPlane_def (basis : List Nat) (p : PlaneCert) :
    checkPlane basis p =
      (p.n1 > 0 && p.n1 < 16 && p.n2 > 0 && p.n2 < 16 && p.n1 != p.n2 &&
       p.c1 < 1024 && p.c2 < 1024 &&
       let w1 := xorCombList basis p.c1
       let w2 := xorCombList basis p.c2
       let w3 := w1 ^^^ w2
       mulVecNat w1 p.n1 == 0 && mulVecNat w1 p.n2 == 0 &&
       mulVecNat w2 p.n1 == 0 && mulVecNat w2 p.n2 == 0 &&
       hasMinor2 w1 p.m1.1 p.m1.2.1 p.m1.2.2.1 p.m1.2.2.2 &&
       hasMinor2 w2 p.m2.1 p.m2.2.1 p.m2.2.2.1 p.m2.2.2.2 &&
       hasMinor2 w3 p.m3.1 p.m3.2.1 p.m3.2.2.1 p.m3.2.2.2) := rfl

/-- Equation theorem for `checkAnnPreserved` on `[], c :: cs`. -/
theorem checkAnnPreserved_nil_cons (gens : List Nat) (matAt matBt c : Nat) (cs : List Nat) :
    checkAnnPreserved gens matAt matBt [] (c :: cs) = false := rfl

/-- Equation theorem for `checkAnnPreserved` on `g :: gs, []`. -/
theorem checkAnnPreserved_cons_nil (gens : List Nat) (matAt matBt g : Nat) (gs : List Nat) :
    checkAnnPreserved gens matAt matBt (g :: gs) [] = false := rfl

/-- Equation theorem for `checkAnnPreserved` on `g :: gs, c :: cs`. -/
theorem checkAnnPreserved_cons_cons (gens : List Nat) (matAt matBt g c : Nat) (gs cs : List Nat) :
    checkAnnPreserved gens matAt matBt (g :: gs) (c :: cs) =
      (c < 64 && mulMatNat (mulMatNat matAt g) matBt == xorCombList gens c &&
        checkAnnPreserved gens matAt matBt gs cs) := rfl

/-- Unfolding theorem for `checkStab`. -/
theorem checkStab_def (gens : List Nat) (w1 w2 n1 n2 : Nat) (s : StabCert) :
    checkStab gens w1 w2 n1 n2 s =
      (s.matA < 65536 && s.matAinv < 65536 && s.matB < 65536 && s.matBinv < 65536 &&
       mulMatNat s.matA s.matAinv == 0x8421 &&
       mulMatNat s.matB s.matBinv == 0x8421 &&
       checkAnnPreserved gens (transMatNat s.matA) (transMatNat s.matB) gens s.annCoefs &&
       1 ≤ s.cm1 && s.cm1 ≤ 3 && 1 ≤ s.cm2 && s.cm2 ≤ 3 &&
       1 ≤ s.cn1 && s.cn1 ≤ 3 && 1 ≤ s.cn2 && s.cn2 ≤ 3 &&
       mulMatNat (mulMatNat s.matA w1) s.matB == pickNonzero2 w1 w2 s.cm1 &&
       mulMatNat (mulMatNat s.matA w2) s.matB == pickNonzero2 w1 w2 s.cm2 &&
       mulVecNat s.matBinv n1 == pickNonzero2 n1 n2 s.cn1 &&
       mulVecNat s.matBinv n2 == pickNonzero2 n1 n2 s.cn2 &&
       let matC := bitAt s.cm1 0 + bitAt s.cm1 1 * 2 + bitAt s.cm2 0 * 4 + bitAt s.cm2 1 * 8
       let matD := bitAt s.cn1 0 + bitAt s.cn2 0 * 2 + bitAt s.cn1 1 * 4 + bitAt s.cn2 1 * 8
       mul2Nat (mul2Nat matC s.gl2) matD == 9) := rfl

/-- Unfolding theorem for `unitEqSpec`. -/
theorem unitEqSpec_def (cM0 : Nat) (bp : PlaneCert) (ui : Nat) :
    unitEqSpec cM0 bp ui =
      match ui with
      | 0 => (maskOfCoords cM0 1, false)
      | 1 => (maskOfCoords cM0 2, false)
      | 2 => (maskOfCoords cM0 4, false)
      | 3 => (maskOfCoords cM0 8, false)
      | 4 => (maskOfCoords bp.c1 bp.n1, true)
      | 5 => (maskOfCoords bp.c1 bp.n2, false)
      | 6 => (maskOfCoords bp.c2 bp.n1, false)
      | _ => (maskOfCoords bp.c2 bp.n2, true) := rfl

/-- Unfolding theorem for `planeClauseMasks`. -/
theorem planeClauseMasks_def (p : PlaneCert) (pk : Nat) :
    planeClauseMasks p pk =
      let c3 := p.c1 ^^^ p.c2
      let n3 := p.n1 ^^^ p.n2
      match pk with
      | 0  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c1 p.n2)
      | 1  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c1 n3)
      | 2  => (maskOfCoords p.c1 p.n2, maskOfCoords p.c1 n3)
      | 3  => (maskOfCoords p.c2 p.n1, maskOfCoords p.c2 p.n2)
      | 4  => (maskOfCoords p.c2 p.n1, maskOfCoords p.c2 n3)
      | 5  => (maskOfCoords p.c2 p.n2, maskOfCoords p.c2 n3)
      | 6  => (maskOfCoords c3 p.n1, maskOfCoords c3 p.n2)
      | 7  => (maskOfCoords c3 p.n1, maskOfCoords c3 n3)
      | 8  => (maskOfCoords c3 p.n2, maskOfCoords c3 n3)
      | 9  => (maskOfCoords p.c1 p.n1, maskOfCoords p.c2 p.n1)
      | 10 => (maskOfCoords p.c1 p.n1, maskOfCoords c3 p.n1)
      | 11 => (maskOfCoords p.c2 p.n1, maskOfCoords c3 p.n1)
      | 12 => (maskOfCoords p.c1 p.n2, maskOfCoords p.c2 p.n2)
      | 13 => (maskOfCoords p.c1 p.n2, maskOfCoords c3 p.n2)
      | 14 => (maskOfCoords p.c2 p.n2, maskOfCoords c3 p.n2)
      | 15 => (maskOfCoords p.c1 n3, maskOfCoords p.c2 n3)
      | 16 => (maskOfCoords p.c1 n3, maskOfCoords c3 n3)
      | _  => (maskOfCoords p.c2 n3, maskOfCoords c3 n3) := rfl

/-- Equation theorem for `initSpecClause` on `.unit`. -/
theorem initSpecClause_unit (lit ui : Nat) :
    initSpecClause (.unit lit ui) = [lit] := rfl

/-- Equation theorem for `initSpecClause` on `.xor3`. -/
theorem initSpecClause_xor3 (l0 l1 l2 : Nat) :
    initSpecClause (.xor3 l0 l1 l2) = [l0, l1, l2] := rfl

/-- Equation theorem for `initSpecClause` on `.plane`. -/
theorem initSpecClause_plane (l0 l1 pi pk : Nat) :
    initSpecClause (.plane l0 l1 pi pk) = [l0, l1] := rfl

/-- Equation theorem for `checkInitSpec` on `.unit`. -/
theorem checkInitSpec_unit (cM0 : Nat) (bp : PlaneCert) (maskTrie : BitTrie Nat)
    (planeTrie : BitTrie PlaneCert) (lit ui : Nat) :
    checkInitSpec cM0 bp maskTrie planeTrie (.unit lit ui) =
      (ui < 8 &&
        match maskTrie.get (lit / 2) with
        | some m =>
          let (em, es) := unitEqSpec cM0 bp ui
          m == em && (lit % 2 == 0) == es
        | none => false) := rfl

/-- Equation theorem for `checkInitSpec` on `.xor3`. -/
theorem checkInitSpec_xor3 (cM0 : Nat) (bp : PlaneCert) (maskTrie : BitTrie Nat)
    (planeTrie : BitTrie PlaneCert) (l0 l1 l2 : Nat) :
    checkInitSpec cM0 bp maskTrie planeTrie (.xor3 l0 l1 l2) =
      match maskTrie.get (l0 / 2), maskTrie.get (l1 / 2), maskTrie.get (l2 / 2) with
      | some m0, some m1, some m2 =>
        (m0 ^^^ m1) == m2 && ((l0 % 2) + (l1 % 2) + (l2 % 2)) % 2 == 1
      | _, _, _ => false := rfl

/-- Equation theorem for `checkInitSpec` on `.plane`. -/
theorem checkInitSpec_plane (cM0 : Nat) (bp : PlaneCert) (maskTrie : BitTrie Nat)
    (planeTrie : BitTrie PlaneCert) (l0 l1 pi pk : Nat) :
    checkInitSpec cM0 bp maskTrie planeTrie (.plane l0 l1 pi pk) =
      (l0 % 2 == 0 && l1 % 2 == 0 && pk < 18 &&
        match planeTrie.get pi, maskTrie.get (l0 / 2), maskTrie.get (l1 / 2) with
        | some p, some m0, some m1 =>
          let (em0, em1) := planeClauseMasks p pk
          m0 == em0 && m1 == em1
        | _, _, _ => false) := rfl

/-- Equation theorem for `evalClauseStatus` on `[]` and `some u`. -/
theorem evalClauseStatus_nil_some (ρ : BitTrie Bool) (u : Nat) :
    evalClauseStatus ρ [] (some u) = .unit u := rfl

/-- Equation theorem for `evalClauseStatus` on `l :: ls`. -/
theorem evalClauseStatus_cons (ρ : BitTrie Bool) (l : Nat) (ls : List Nat) (unset : Option Nat) :
    evalClauseStatus ρ (l :: ls) unset =
      match ρ.get (l / 2) with
      | some b =>
        if b == (l % 2 == 0) then .other
        else evalClauseStatus ρ ls unset
      | none =>
        match unset with
        | none => evalClauseStatus ρ ls (some l)
        | some _ => .other := rfl

/-- Equation theorem for `assumeNegClause` on `l :: ls`. -/
theorem assumeNegClause_cons (ρ : BitTrie Bool) (l : Nat) (ls : List Nat) :
    assumeNegClause ρ (l :: ls) =
      match ρ.get (l / 2) with
      | some b =>
        if b == (l % 2 == 0) then none
        else assumeNegClause ρ ls
      | none => assumeNegClause (ρ.set 9 (l / 2) (!(l % 2 == 0))) ls := rfl

/-- Unfolding theorem for `lookupClause`. -/
theorem lookupClause_def (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId hid : Nat) :
    lookupClause initTrie derivedDb curChunk curChunkId hid =
      match initTrie.get hid with
      | some spec => some (initSpecClause spec)
      | none =>
        if hid / 32 == curChunkId then curChunk.get (hid % 32)
        else
          match derivedDb.get (hid / 32) with
          | some ch => ch.get (hid % 32)
          | none => none := rfl

/-- Equation theorem for `checkHints` on `[]`. -/
theorem checkHints_nil (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId : Nat) (ρ : BitTrie Bool) :
    checkHints initTrie derivedDb curChunk curChunkId ρ [] = false := rfl

/-- Equation theorem for `checkHints` on `hid :: rest`. -/
theorem checkHints_cons (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId : Nat) (ρ : BitTrie Bool) (hid : Nat) (rest : List Nat) :
    checkHints initTrie derivedDb curChunk curChunkId ρ (hid :: rest) =
      match lookupClause initTrie derivedDb curChunk curChunkId hid with
      | none => false
      | some cl =>
        match evalClauseStatus ρ cl none with
        | .falsified => true
        | .unit u =>
          checkHints initTrie derivedDb curChunk curChunkId (ρ.set 9 (u / 2) (u % 2 == 0)) rest
        | .other => false := rfl

/-- Unfolding theorem for `checkRup`. -/
theorem checkRup_def (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (curChunkId : Nat) (lits hints : List Nat) :
    checkRup initTrie derivedDb curChunk curChunkId lits hints =
      match assumeNegClause .empty lits with
      | none => true
      | some ρ => checkHints initTrie derivedDb curChunk curChunkId ρ hints := rfl

/-- Equation theorem for `checkStepsChunk` on `[]`. -/
theorem checkStepsChunk_nil (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (q r : Nat) :
    checkStepsChunk initTrie derivedDb curChunk q r [] = .cont curChunk := rfl

/-- Equation theorem for `checkStepsChunk` on `(lits, hints) :: rest`. -/
theorem checkStepsChunk_cons (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (curChunk : BitTrie (List Nat))
    (q r : Nat) (lits hints : List Nat) (rest : List (List Nat × List Nat)) :
    checkStepsChunk initTrie derivedDb curChunk q r ((lits, hints) :: rest) =
      if checkRup initTrie derivedDb curChunk q lits hints then
        if lits.isEmpty then .refuted
        else checkStepsChunk initTrie derivedDb (curChunk.set 5 r lits) q (r + 1) rest
      else .fail := rfl

/-- Equation theorem for `checkStepsChunks` on `[]`. -/
theorem checkStepsChunks_nil (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (q : Nat) :
    checkStepsChunks initTrie derivedDb q [] = false := rfl

/-- Equation theorem for `checkStepsChunks` on `chunk :: chunks`. -/
theorem checkStepsChunks_cons (initTrie : BitTrie InitClauseSpec)
    (derivedDb : BitTrie (BitTrie (List Nat))) (q : Nat)
    (chunk : List (List Nat × List Nat)) (chunks : List (List (List Nat × List Nat))) :
    checkStepsChunks initTrie derivedDb q (chunk :: chunks) =
      match checkStepsChunk initTrie derivedDb .empty q 0 chunk with
      | .refuted => true
      | .cont chDb => checkStepsChunks initTrie (derivedDb.set 6 q chDb) (q + 1) chunks
      | .fail => false := rfl

/-- Unfolding theorem for `checkOrbitCert`. -/
theorem checkOrbitCert_def (cert : OrbitCert) :
    checkOrbitCert cert =
      (let gens := spreadFieldBasisNat ++ [cert.a, cert.b]
       cert.a < 65536 && cert.b < 65536 &&
       checkBasis gens cert.basis &&
       cert.cM0 < 1024 && cert.m0Inv < 65536 &&
       mulMatNat (xorCombList cert.basis cert.cM0) cert.m0Inv == 0x8421 &&
       cert.planes.all (checkPlane cert.basis) &&
       match cert.planes.get cert.bestPlane with
       | none => false
       | some bp =>
         let w1 := xorCombList cert.basis bp.c1
         let w2 := xorCombList cert.basis bp.c2
         cert.stab.map (·.gl2) == [9, 6, 11, 13, 7, 14] &&
         cert.stab.all (checkStab gens w1 w2 bp.n1 bp.n2) &&
         cert.initClauses.all (checkInitSpec cert.cM0 bp cert.masks cert.planes) &&
         checkStepsChunks cert.initClauses .empty cert.startChunk cert.steps) := rfl

end Papers.arxiv_2608_08478

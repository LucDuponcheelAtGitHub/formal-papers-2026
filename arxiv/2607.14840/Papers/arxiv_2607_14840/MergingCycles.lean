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

public import PaperLib.InformationTheory.Coding.CoveringSequence

/-!
# Covering Sequences, Covering-Sequences Codes, and Construction MC

Formalization of Sections 1 and 2 of Tuvi Etzion, *Covering Sequences and Covering-Sequences
Codes* (`arXiv:2607.14840v2`):

1. **Covering codes, covering sequences, and covering-sequences codes**
   (Section 1, `CoverCyclic.tex:244-307`):
   bridges `IsCoveringCode`, `InformationTheory.IsCoveringSequence`,
   `InformationTheory.IsCoveringSequenceCode`, `InformationTheory.sphere_covering_bound_real`,
   and the cyclic-code and singleton CSC equivalences.
2. **Construction MC (`CycleMergeChain`)** (Section 2, `CoverCyclic.tex:335-358`): circular chains
   of extended words `c'_i = Y_i ++ X_i = X_{i-1 mod M} ++ Z_i`, merged sequences `mergedSequence`
   (`S = [Y_0, …, Y_{M-1}]`) and `omittedLeftSequence` (`S' = [Z_0, …, Z_{M-1}]`), exact length
   conservation, canonical trivial chains, and a non-trivial overlapping witness over `ZMod 2`.
3. **Cyclic equivalence of merged sequences** (Lemma 1, `CoverCyclic.tex:360-374`): proves
   `S ++ X_{M-1} = X_{M-1} ++ S'` and deduces `List.IsRotated S S'`.
4. **Covering-sequence property and length bound** (Theorem 1, `CoverCyclic.tex:376-387`): proves
   that every contiguous `n`-tuple of every `c'_i` appears in `cyclicTuples S n`, hence `S` is an
   `(n, R)`-covering sequence whenever the extended words cover an `(n, m, R)`-CSC, with
   `|S| ≤ M * (m + n - 1) - ∑ i, |X_i|`.

## Main declarations

* `Papers.arxiv_2607_14840.IsCoveringCode`, `Papers.arxiv_2607_14840.isCoveringCode_iff`,
  `Papers.arxiv_2607_14840.sphere_covering_bound_of_isCoveringCode`,
  `Papers.arxiv_2607_14840.isCoveringSequence_iff_isCoveringSequenceCode_singleton`,
  `Papers.arxiv_2607_14840.isCoveringSequenceCode_of_cyclic_isCoveringCode`,
  `Papers.arxiv_2607_14840.isCoveringSequenceCode_of_cyclic_isCoveringCode_orbits`.
* `Papers.arxiv_2607_14840.prevMod`, `Papers.arxiv_2607_14840.CycleMergeChain`,
  `Papers.arxiv_2607_14840.mergedSequence`, `Papers.arxiv_2607_14840.omittedLeftSequence`,
  `Papers.arxiv_2607_14840.trivialMergeChain`,
  `Papers.arxiv_2607_14840.length_mergedSequence_add_sum_overlap`,
  `Papers.arxiv_2607_14840.witnessChainTwo`.
* `Papers.arxiv_2607_14840.isRotated_of_append_eq_append`,
  `Papers.arxiv_2607_14840.mergedSequence_append_overlap_last`,
  `Papers.arxiv_2607_14840.mergedSequence_isRotated_omittedLeftSequence`.
* `Papers.arxiv_2607_14840.contiguousTuples_extWord_subset_cyclicTuples_mergedSequence`,
  `Papers.arxiv_2607_14840.mergedSequence_isCoveringSequence`,
  `Papers.arxiv_2607_14840.length_mergedSequence_le`,
  `Papers.arxiv_2607_14840.length_mergedSequence_le_of_extendedWord`.

## Source correspondence

* `CoverCyclic.tex`:
  * Section 1 (lines 244–307): `IsCoveringCode`, `isCoveringCode_iff`,
    `isCoveringSequence_iff_isCoveringCode`, `isCoveringSequenceCode_iff_isCoveringCode`,
    `sphere_covering_bound_of_isCoveringCode`,
    `isCoveringSequence_iff_isCoveringSequenceCode_singleton`,
    `isCoveringSequenceCode_of_cyclic_isCoveringCode`,
    `isCoveringSequenceCode_of_cyclic_isCoveringCode_orbits`.
  * Section 2 (lines 335–390): Construction MC (`prevMod`,
    `CycleMergeChain`, `mergedSequence`, `omittedLeftSequence`, `trivialMergeChain`,
    `length_mergedSequence_add_sum_overlap`, `witnessChainTwo`), Lemma 1 (lines 360–374,
    `isRotated_of_append_eq_append`, `mergedSequence_append_overlap_last`,
    `mergedSequence_isRotated_omittedLeftSequence`), Theorem 1 (lines 376–390,
    `contiguousTuples_extWord_subset_cyclicTuples_mergedSequence`,
    `mergedSequence_isCoveringSequence`, `length_mergedSequence_le`,
    `length_mergedSequence_le_of_extendedWord`).

-/

public section

open Finset Function List Set TauCeti InformationTheory

namespace Papers.arxiv_2607_14840

/-! ### Section 1: Covering codes, covering sequences, and covering-sequences codes -/

section CoveringCodeBridges

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A subset `C : Set (Fin n → α)` is an `(n, R)_q`-covering code over a finite alphabet `α` of
size `q` if `C` is nonempty and its covering radius is at most `R`. -/
def IsCoveringCode {n : ℕ} (C : Set (Fin n → α)) (R : ℕ) : Prop :=
  C.Nonempty ∧ coveringRadius C ≤ R

/-- Definitional expansion of `IsCoveringCode`. -/
theorem isCoveringCode_def {n : ℕ} (C : Set (Fin n → α)) (R : ℕ) :
    IsCoveringCode C R ↔ C.Nonempty ∧ coveringRadius C ≤ R :=
  Iff.rfl

/-- Hamming-ball characterization of `IsCoveringCode`: every `x : Fin n → α` lies within Hamming
distance `R` of at least one codeword `c ∈ C`. -/
theorem isCoveringCode_iff {n : ℕ} {C : Set (Fin n → α)} {R : ℕ} :
    IsCoveringCode C R ↔ C.Nonempty ∧ ∀ x : Fin n → α, ∃ c ∈ C, hammingDist x c ≤ R := by
  rw [isCoveringCode_def]
  refine and_congr_right fun hC ↦ ?_
  rw [coveringRadius_le_iff hC]
  simp only [mem_hammingBall, hammingDist_comm]

/-- Increasing the radius preserves the `(n, R)_q`-covering code property. -/
theorem isCoveringCode_mono_radius {n R₁ R₂ : ℕ} {C : Set (Fin n → α)}
    (hC : IsCoveringCode C R₁) (hR : R₁ ≤ R₂) : IsCoveringCode C R₂ :=
  ⟨hC.1, hC.2.trans hR⟩

/-- Enlarging a covering code preserves the `(n, R)_q`-covering code property. -/
theorem isCoveringCode_superset {n R : ℕ} {C₁ C₂ : Set (Fin n → α)}
    (hC₁ : IsCoveringCode C₁ R) (hsub : C₁ ⊆ C₂) : IsCoveringCode C₂ R := by
  rw [isCoveringCode_iff] at hC₁ ⊢
  exact ⟨hC₁.1.mono hsub, fun x ↦ let ⟨c, hc, hd⟩ := hC₁.2 x; ⟨c, hsub hc, hd⟩⟩

/-- A sequence `S` is an `(n, R)_q`-covering sequence iff `S ≠ []` and its cyclic `n`-tuples
form an `(n, R)_q`-covering code. -/
theorem isCoveringSequence_iff_isCoveringCode {S : List α} {n R : ℕ} :
    IsCoveringSequence S n R ↔ S ≠ [] ∧ IsCoveringCode (cyclicTuples S n) R := by
  rw [isCoveringSequence_def, isCoveringCode_def]
  exact ⟨fun ⟨hS, hr⟩ ↦ ⟨hS, cyclicTuples_nonempty_iff.mpr hS, hr⟩,
    fun ⟨hS, _, hr⟩ ↦ ⟨hS, hr⟩⟩

/-- For `0 < m`, a set `C` of length-`m` words is an `(n, m, R)_q`-CSC iff `C` is nonempty and
the union of cyclic `n`-tuples of its codewords forms an `(n, R)_q`-covering code. -/
theorem isCoveringSequenceCode_iff_isCoveringCode {C : Set (List α)} {n m R : ℕ} (hm : 0 < m) :
    IsCoveringSequenceCode C n m R ↔
      C.Nonempty ∧ (∀ c ∈ C, c.length = m) ∧ IsCoveringCode (⋃ c ∈ C, cyclicTuples c n) R := by
  rw [isCoveringSequenceCode_def, isCoveringCode_def]
  refine ⟨fun ⟨hne, hlen, hr⟩ ↦ ⟨hne, hlen, ?_, hr⟩, fun ⟨hne, hlen, _, hr⟩ ↦ ⟨hne, hlen, hr⟩⟩
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨w, hw⟩ := cyclicTuples_nonempty_iff.mpr
    (List.ne_nil_of_length_pos (hlen c₀ hc₀ ▸ hm))
  exact ⟨w, Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hw⟩⟩

/-- Sphere-covering lower bound `|C| ≥ q^n / V_q(n, R)` for any `(n, R)_q`-covering code `C`. -/
theorem sphere_covering_bound_of_isCoveringCode {n R : ℕ} {C : Set (Fin n → α)}
    (hC : IsCoveringCode C R) :
    (Fintype.card α : ℝ) ^ n / (hammingBallVolume (Fintype.card α) n R : ℝ) ≤
      (Nat.card C : ℝ) :=
  sphere_covering_bound_real hC.1 hC.2 (hammingBallVolume_pos (Fintype.card α) n R)

/-- An `(n, R)_q`-covering sequence of positive length `ℓ` is equivalent to a singleton
`(n, ℓ, R)_q`-covering-sequences code. -/
theorem isCoveringSequence_iff_isCoveringSequenceCode_singleton
    {S : List α} {n ℓ R : ℕ} (hℓ : 0 < ℓ) :
    (IsCoveringSequence S n R ∧ S.length = ℓ) ↔
      IsCoveringSequenceCode ({S} : Set (List α)) n ℓ R := by
  rw [isCoveringSequenceCode_singleton_iff hℓ, and_comm]

/-- Any cyclic linear `(n, R)_q`-covering code (`n ≠ 0`) yields an `(n, n, R)_q`-CSC consisting
of all its codewords as lists. -/
theorem isCoveringSequenceCode_of_cyclic_isCoveringCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n R : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C)
    (hcov : IsCoveringCode (C : Set (Fin n → F)) R) :
    IsCoveringSequenceCode (List.ofFn '' (C : Set (Fin n → F))) n n R :=
  isCoveringSequenceCode_of_isCyclicCode hcyc hcov.2

/-- Any cyclic-shift orbit transversal `T` of a cyclic linear `(n, R)_q`-covering code (`n ≠ 0`)
forms an `(n, n, R)_q`-CSC. -/
theorem isCoveringSequenceCode_of_cyclic_isCoveringCode_orbits {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n R : ℕ} [NeZero n] {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C)
    (hcov : IsCoveringCode (C : Set (Fin n → F)) R)
    {T : Set (List F)} (hTsub : T ⊆ List.ofFn '' (C : Set (Fin n → F)))
    (hTorb : ∀ v ∈ C, ∃ s ∈ T, List.IsRotated s (List.ofFn v)) :
    IsCoveringSequenceCode T n n R :=
  isCoveringSequenceCode_of_isCyclicCode_orbits hcyc hcov.2 hTsub hTorb

end CoveringCodeBridges

/-! ### Section 2: Construction MC — Circular Merge Chains -/

section CycleMergeChainDefs

/-- Circular predecessor `(i - 1) mod M` on `Fin M` for `M ≠ 0`. -/
@[expose] def prevMod (M : ℕ) [NeZero M] (i : Fin M) : Fin M :=
  ⟨(i.1 + M - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩

/-- Definitional expansion of `prevMod`. -/
theorem prevMod_def (M : ℕ) [NeZero M] (i : Fin M) :
    prevMod M i = ⟨(i.1 + M - 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩ :=
  rfl

/-- Underlying natural number value of `prevMod M i`. -/
@[simp]
theorem prevMod_apply_val (M : ℕ) [NeZero M] (i : Fin M) :
    (prevMod M i : ℕ) = (i.1 + M - 1) % M :=
  rfl

/-- Circular predecessor of `0` in `Fin M` is `M - 1`. -/
@[simp]
theorem prevMod_zero (M : ℕ) [NeZero M] :
    prevMod M 0 = ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ := by
  ext; simp only [prevMod_apply_val, Fin.val_zero, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos M) Nat.one_pos)

/-- Circular predecessor of `k + 1` in `Fin M` is `k`. -/
@[simp]
theorem prevMod_succ (M : ℕ) [NeZero M] (k : ℕ) (hk : k + 1 < M) :
    prevMod M ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
  ext; simp only [prevMod_apply_val]
  have heq : k + 1 + M - 1 = k + M := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- A circular chain of `M` extended words `extWord i` (`c'_i`) with shared overlaps
`overlap i` (`X_i`), prefix remainders `leftPart i` (`Y_i`), and suffix remainders
`rightPart i` (`Z_i`) satisfying `c'_i = Y_i ++ X_i = X_{i-1 mod M} ++ Z_i` for every `i : Fin M`.
-/
structure CycleMergeChain (α : Type*) (M : ℕ) [NeZero M] where
  /-- The `i`-th extended word `c'_i`. -/
  extWord : Fin M → List α
  /-- The shared overlap `X_i` that is a suffix of `c'_i` and a prefix of `c'_{i+1 mod M}`. -/
  overlap : Fin M → List α
  /-- The prefix remainder `Y_i` of `c'_i = Y_i ++ X_i`. -/
  leftPart : Fin M → List α
  /-- The suffix remainder `Z_i` of `c'_i = X_{i-1 mod M} ++ Z_i`. -/
  rightPart : Fin M → List α
  /-- Decomposition `c'_i = Y_i ++ X_i`. -/
  extWord_eq_leftPart_append : ∀ i : Fin M, extWord i = leftPart i ++ overlap i
  /-- Decomposition `c'_i = X_{i-1 mod M} ++ Z_i`. -/
  extWord_eq_overlap_append : ∀ i : Fin M, extWord i = overlap (prevMod M i) ++ rightPart i

/-- The merged cyclic sequence `S = Y_0 ++ Y_1 ++ ⋯ ++ Y_{M-1}` obtained by concatenating
`c'_0, …, c'_{M-1}` while omitting the shared suffixes `X_0, …, X_{M-1}`. -/
@[expose] def mergedSequence {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) :
    List α :=
  (List.ofFn chain.leftPart).flatten

/-- Definitional expansion of `mergedSequence`. -/
theorem mergedSequence_def {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) :
    mergedSequence chain = (List.ofFn chain.leftPart).flatten :=
  rfl

/-- The alternative merged cyclic sequence `S' = Z_0 ++ Z_1 ++ ⋯ ++ Z_{M-1}` obtained by
concatenating `c'_0, …, c'_{M-1}` while omitting the shared prefixes `X_{M-1}, X_0, …, X_{M-2}`.
-/
@[expose] def omittedLeftSequence {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) :
    List α :=
  (List.ofFn chain.rightPart).flatten

/-- Definitional expansion of `omittedLeftSequence`. -/
theorem omittedLeftSequence_def {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) :
    omittedLeftSequence chain = (List.ofFn chain.rightPart).flatten :=
  rfl

/-- Canonical trivial merge chain with empty overlaps (`X_i = []`) on any family of extended
words `ext : Fin M → List α`. -/
@[expose] def trivialMergeChain {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    CycleMergeChain α M where
  extWord := ext
  overlap _ := []
  leftPart := ext
  rightPart := ext
  extWord_eq_leftPart_append i := by simp
  extWord_eq_overlap_append i := by simp

@[simp]
theorem trivialMergeChain_extWord {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    (trivialMergeChain ext).extWord = ext := rfl

@[simp]
theorem trivialMergeChain_overlap {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    (trivialMergeChain ext).overlap = fun _ ↦ [] := rfl

@[simp]
theorem trivialMergeChain_leftPart {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    (trivialMergeChain ext).leftPart = ext := rfl

@[simp]
theorem trivialMergeChain_rightPart {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    (trivialMergeChain ext).rightPart = ext := rfl

/-- The merged sequence of `trivialMergeChain ext` is `(List.ofFn ext).flatten`. -/
theorem mergedSequence_trivialMergeChain {α : Type*} {M : ℕ} [NeZero M] (ext : Fin M → List α) :
    mergedSequence (trivialMergeChain ext) = (List.ofFn ext).flatten := rfl

private lemma length_flatten_ofFn {α : Type*} {M : ℕ} (f : Fin M → List α) :
    (List.ofFn f).flatten.length = ∑ i : Fin M, (f i).length := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, Fin.sum_univ_succ, ih]

/-- Length of `mergedSequence chain` as `∑ i, |Y_i|`. -/
theorem length_mergedSequence_eq_sum {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) :
    (mergedSequence chain).length = ∑ i : Fin M, (chain.leftPart i).length :=
  length_flatten_ofFn chain.leftPart

/-- Length of `omittedLeftSequence chain` as `∑ i, |Z_i|`. -/
theorem length_omittedLeftSequence_eq_sum {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) :
    (omittedLeftSequence chain).length = ∑ i : Fin M, (chain.rightPart i).length :=
  length_flatten_ofFn chain.rightPart

/-- Exact Construction MC length conservation law: `|S| + ∑ i, |X_i| = ∑ i, |c'_i|`. -/
theorem length_mergedSequence_add_sum_overlap {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) :
    (mergedSequence chain).length + ∑ i : Fin M, (chain.overlap i).length =
      ∑ i : Fin M, (chain.extWord i).length := by
  rw [length_mergedSequence_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chain.extWord_eq_leftPart_append i, List.length_append]

/-- If at least one overlap `X_i` is strictly shorter than `c'_i`, then `mergedSequence chain` is
nonempty. -/
theorem mergedSequence_ne_nil_of_exists_length_lt {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M)
    (h : ∃ i : Fin M, (chain.overlap i).length < (chain.extWord i).length) :
    mergedSequence chain ≠ [] := by
  obtain ⟨i, hi⟩ := h
  have hlen_i :
      (chain.extWord i).length = (chain.leftPart i).length + (chain.overlap i).length := by
    rw [chain.extWord_eq_leftPart_append i, List.length_append]
  have hpos_i : 0 < (chain.leftPart i).length := by omega
  have hle_sum : (chain.leftPart i).length ≤ ∑ j : Fin M, (chain.leftPart j).length :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (chain.leftPart j).length) (Finset.mem_univ i)
  refine List.ne_nil_of_length_pos ?_
  rw [length_mergedSequence_eq_sum]
  omega

/-- If some `chain.extWord i` is `extendedWord c ℓ n` (`0 < ℓ`, `0 < n`) and its overlap has
length at most `n - 1`, then `mergedSequence chain` is nonempty. -/
theorem mergedSequence_ne_nil_of_extendedWord {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) {n : ℕ} (hn : 0 < n)
    (h : ∃ (i : Fin M) (c : List α) (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓc : ℓ ≤ c.length),
      chain.extWord i = extendedWord c ℓ n hℓ hℓc ∧ (chain.overlap i).length ≤ n - 1) :
    mergedSequence chain ≠ [] := by
  obtain ⟨i, c, ℓ, hℓ, hℓc, hext, hov⟩ := h
  refine mergedSequence_ne_nil_of_exists_length_lt chain ⟨i, ?_⟩
  rw [hext, length_extendedWord]
  exact Nat.lt_of_le_of_lt hov (by omega)

/-- Concrete non-trivial two-cycle merge witness over `ZMod 2` with `c'_0 = [0, 1, 0]`,
`c'_1 = [1, 0, 0]`, nonempty overlaps `X_0 = [1, 0]` and `X_1 = [0]`, `S = [0, 1, 0]`, and
`S' = [1, 0, 0]`. -/
@[expose] def witnessChainTwo : CycleMergeChain (ZMod 2) 2 where
  extWord i := if i.1 = 0 then [0, 1, 0] else [1, 0, 0]
  overlap i := if i.1 = 0 then [1, 0] else [0]
  leftPart i := if i.1 = 0 then [0] else [1, 0]
  rightPart i := if i.1 = 0 then [1, 0] else [0]
  extWord_eq_leftPart_append i := by fin_cases i <;> rfl
  extWord_eq_overlap_append i := by fin_cases i <;> rfl

theorem witnessChainTwo_mergedSequence : mergedSequence witnessChainTwo = [0, 1, 0] := by decide

theorem witnessChainTwo_omittedLeftSequence :
    omittedLeftSequence witnessChainTwo = [1, 0, 0] := by decide

theorem witnessChainTwo_non_trivial :
    witnessChainTwo.overlap 0 ≠ [] ∧ witnessChainTwo.overlap 1 ≠ [] ∧
      mergedSequence witnessChainTwo ≠ omittedLeftSequence witnessChainTwo := by decide

end CycleMergeChainDefs

/-! ### Section 3: Cyclic equivalence of merged sequences (Lemma 1) -/

section LemmaOne

private lemma isPrefix_left_of_isPrefix_append {α : Type*} {w u v : List α}
    (hpref : w <+: u ++ v) (hlen : w.length ≤ u.length) : w <+: u := by
  obtain ⟨t, ht⟩ := hpref
  refine ⟨u.drop w.length, ?_⟩
  have htake := congrArg (List.take w.length) ht
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  conv_lhs => rw [htake]
  rw [List.length_take_of_le hlen]
  exact List.take_append_drop w.length u

/-- Free-monoid conjugacy implies cyclic equivalence: if `S ++ A = A ++ S'` for finite lists
`S, S', A`, then `List.IsRotated S S'`. -/
theorem isRotated_of_append_eq_append {α : Type*} {S S' A : List α} (h : S ++ A = A ++ S') :
    List.IsRotated S S' := by
  induction hlen : A.length using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    subst hlen
    rcases eq_or_ne S [] with rfl | hSne
    · have hlenS' : S'.length = 0 := by
        have hlen := congrArg List.length h
        simp only [List.nil_append, List.length_append] at hlen
        omega
      rw [List.length_eq_zero_iff.mp hlenS']
    · have hSpos : 0 < S.length := List.length_pos_of_ne_nil hSne
      by_cases hle : A.length ≤ S.length
      · obtain ⟨B, rfl⟩ := isPrefix_left_of_isPrefix_append (⟨S', h.symm⟩ : A <+: S ++ A) hle
        rw [List.append_assoc] at h
        have h' := List.append_cancel_left h
        subst h'
        exact List.isRotated_append
      · have hlt : S.length < A.length := Nat.lt_of_not_ge hle
        obtain ⟨A₁, rfl⟩ :=
          isPrefix_left_of_isPrefix_append (⟨A, h⟩ : S <+: A ++ S') (Nat.le_of_lt hlt)
        rw [List.append_assoc S A₁ S'] at h
        refine ih A₁.length ?_ (List.append_cancel_left h) rfl
        rw [List.length_append]
        omega

private def prefixLeft {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) (k : ℕ)
    (hk : k ≤ M) : List α :=
  (List.ofFn fun j : Fin k ↦ chain.leftPart ⟨j.1, by omega⟩).flatten

private def prefixRight {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M) (k : ℕ)
    (hk : k ≤ M) : List α :=
  (List.ofFn fun j : Fin k ↦ chain.rightPart ⟨j.1, by omega⟩).flatten

private lemma prefixLeft_succ {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    (k : ℕ) (hk : k + 1 ≤ M) :
    prefixLeft chain (k + 1) hk = prefixLeft chain k (by omega) ++ chain.leftPart ⟨k, hk⟩ := by
  rw [prefixLeft, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]
  rfl

private lemma prefixRight_succ {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    (k : ℕ) (hk : k + 1 ≤ M) :
    prefixRight chain (k + 1) hk =
      prefixRight chain k (by omega) ++ chain.rightPart ⟨k, hk⟩ := by
  rw [prefixRight, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]
  rfl

private lemma prefixLeft_append_overlap_eq {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    prefixLeft chain k hkM ++ chain.overlap ⟨k - 1, by omega⟩ =
      chain.overlap ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ++ prefixRight chain k hkM := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hleft : prefixLeft chain 1 hkM = chain.leftPart ⟨0, NeZero.pos M⟩ := by
        simp [prefixLeft]
      have hright : prefixRight chain 1 hkM = chain.rightPart ⟨0, NeZero.pos M⟩ := by
        simp [prefixRight]
      rw [hleft, hright, ← chain.extWord_eq_leftPart_append ⟨0, NeZero.pos M⟩,
        chain.extWord_eq_overlap_append ⟨0, NeZero.pos M⟩, Fin.mk_zero', prevMod_zero]
    · have ihk := ih hkpos (by omega)
      have hksub : (⟨k + 1 - 1, by omega⟩ : Fin M) = ⟨k, hkM⟩ := by ext; simp
      rw [prefixLeft_succ, prefixRight_succ, hksub]
      have hprev : prevMod M ⟨k, hkM⟩ = ⟨k - 1, by omega⟩ := by
        have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hkpos
        simpa [hk'] using prevMod_succ M (k - 1) (hk'.symm ▸ hkM)
      have hstep : chain.overlap ⟨k - 1, by omega⟩ ++ chain.rightPart ⟨k, hkM⟩ =
          chain.leftPart ⟨k, hkM⟩ ++ chain.overlap ⟨k, hkM⟩ := by
        rw [← hprev, ← chain.extWord_eq_overlap_append, chain.extWord_eq_leftPart_append]
      calc
        (prefixLeft chain k (by omega) ++ chain.leftPart ⟨k, hkM⟩) ++ chain.overlap ⟨k, hkM⟩
          = prefixLeft chain k (by omega) ++
              (chain.leftPart ⟨k, hkM⟩ ++ chain.overlap ⟨k, hkM⟩) := List.append_assoc _ _ _
        _ = prefixLeft chain k (by omega) ++
              (chain.overlap ⟨k - 1, by omega⟩ ++ chain.rightPart ⟨k, hkM⟩) := by rw [hstep]
        _ = (prefixLeft chain k (by omega) ++ chain.overlap ⟨k - 1, by omega⟩) ++
              chain.rightPart ⟨k, hkM⟩ := (List.append_assoc _ _ _).symm
        _ = (chain.overlap ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ++
              prefixRight chain k (by omega)) ++ chain.rightPart ⟨k, hkM⟩ := by rw [ihk]
        _ = chain.overlap ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ++
              (prefixRight chain k (by omega) ++ chain.rightPart ⟨k, hkM⟩) :=
            List.append_assoc _ _ _

/-- Free-monoid conjugacy identity for Construction MC (`CoverCyclic.tex:367-368`):
`S ++ X_{M-1} = X_{M-1} ++ S'`. -/
theorem mergedSequence_append_overlap_last {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) :
    mergedSequence chain ++ chain.overlap ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ =
      chain.overlap ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ ++
        omittedLeftSequence chain :=
  prefixLeft_append_overlap_eq chain M (NeZero.pos M) le_rfl

/-- **Lemma 1** (`CoverCyclic.tex:360-374`): the merged sequence
`S = [Y_0, …, Y_{M-1}]` and the left-omitted sequence `S' = [Z_0, …, Z_{M-1}]` are cyclically
equivalent (`List.IsRotated S S'`). -/
theorem mergedSequence_isRotated_omittedLeftSequence {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) :
    List.IsRotated (mergedSequence chain) (omittedLeftSequence chain) :=
  isRotated_of_append_eq_append (mergedSequence_append_overlap_last chain)

/-- The two alternative merged sequences `S` and `S'` have identical length. -/
theorem length_omittedLeftSequence_eq_length_mergedSequence {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) :
    (omittedLeftSequence chain).length = (mergedSequence chain).length := by
  obtain ⟨k, hk⟩ := mergedSequence_isRotated_omittedLeftSequence chain
  rw [← hk, List.length_rotate]

/-- `S` and `S'` have identical sets of cyclic `n`-tuples for every `n`. -/
theorem cyclicTuples_omittedLeftSequence_eq {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) (n : ℕ) :
    cyclicTuples (omittedLeftSequence chain) n = cyclicTuples (mergedSequence chain) n :=
  cyclicTuples_eq_of_isRotated (mergedSequence_isRotated_omittedLeftSequence chain).symm n

end LemmaOne

/-! ### Section 4: Covering-sequence property and length bound (Theorem 1) -/

section TheoremOne

private def addMod (M : ℕ) [NeZero M] (i : Fin M) (s : ℕ) : Fin M :=
  ⟨(i.1 + s) % M, Nat.mod_lt _ (NeZero.pos M)⟩

private lemma prevMod_addMod_succ (M : ℕ) [NeZero M] (i : Fin M) (s : ℕ) :
    prevMod M (addMod M i (s + 1)) = addMod M i s := by
  ext; simp only [prevMod_apply_val, addMod]
  have hmod : (i.1 + (s + 1)) % M = ((i.1 + s) % M + 1) % M := by
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  rw [hmod]
  set r := (i.1 + s) % M
  have hr : r < M := Nat.mod_lt _ (NeZero.pos M)
  by_cases hrm : r + 1 < M
  · rw [Nat.mod_eq_of_lt hrm, show r + 1 + M - 1 = r + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]
  · rw [show r + 1 = M by omega, Nat.mod_self, zero_add, show M - 1 = r by omega,
      Nat.mod_eq_of_lt hr]

private def rotatedLeftSeq {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    (i : Fin M) : List α :=
  (List.ofFn fun j : Fin M ↦ chain.leftPart (addMod M i j.1)).flatten

private lemma isRotated_mergedSequence_rotatedLeftSeq {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) (i : Fin M) :
    List.IsRotated (mergedSequence chain) (rotatedLeftSeq chain i) := by
  let u : List α := (List.ofFn fun j : Fin i.1 ↦ chain.leftPart ⟨j.1, by omega⟩).flatten
  let v : List α :=
    (List.ofFn fun j : Fin (M - i.1) ↦ chain.leftPart ⟨i.1 + j.1, by omega⟩).flatten
  have h1 : mergedSequence chain = u ++ v := by
    dsimp only [mergedSequence, u, v]
    have hM : i.1 + (M - i.1) = M := Nat.add_sub_of_le (Nat.le_of_lt i.2)
    have hsplit : (List.ofFn fun j : Fin (i.1 + (M - i.1)) ↦
        chain.leftPart ⟨j.1, by omega⟩).flatten = u ++ v := by
      rw [List.ofFn_add, List.flatten_append]; rfl
    simpa [hM] using hsplit
  have h2 : rotatedLeftSeq chain i = v ++ u := by
    dsimp only [rotatedLeftSeq, u, v]
    have hM : (M - i.1) + i.1 = M := Nat.sub_add_cancel (Nat.le_of_lt i.2)
    have hv : (List.ofFn fun j : Fin (M - i.1) ↦
        chain.leftPart (addMod M i (Fin.castLE (Nat.le_add_right (M - i.1) i.1) j).1)) =
        List.ofFn fun j : Fin (M - i.1) ↦ chain.leftPart ⟨i.1 + j.1, by omega⟩ := by
      refine congrArg List.ofFn (funext fun j ↦ ?_)
      congr 1; ext; simp [addMod, Nat.mod_eq_of_lt (by omega : i.1 + j.1 < M)]
    have hu : (List.ofFn fun j : Fin i.1 ↦
        chain.leftPart (addMod M i (Fin.natAdd (M - i.1) j).1)) =
        List.ofFn fun j : Fin i.1 ↦ chain.leftPart ⟨j.1, by omega⟩ := by
      refine congrArg List.ofFn (funext fun j ↦ ?_)
      congr 1; ext; simp only [Fin.val_natAdd, addMod]
      rw [show i.1 + (M - i.1 + j.1) = j.1 + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.lt_trans j.2 i.2)]
    have hsplit : (List.ofFn fun j : Fin ((M - i.1) + i.1) ↦
        chain.leftPart (addMod M i j.1)).flatten = v ++ u := by
      rw [List.ofFn_add, List.flatten_append, hv, hu]
    simpa [hM] using hsplit
  rw [h1, h2]
  exact List.isRotated_append

private lemma flatten_ofFn_addMod_mul {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    (i : Fin M) (k : ℕ) :
    (List.ofFn fun s : Fin (k * M) ↦ chain.leftPart (addMod M i s.1)).flatten =
      (List.replicate k (rotatedLeftSeq chain i)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htail : (List.ofFn fun j : Fin M ↦
        chain.leftPart (addMod M i (Fin.natAdd (k * M) j).1)) =
        List.ofFn fun j : Fin M ↦ chain.leftPart (addMod M i j.1) := by
      refine congrArg List.ofFn (funext fun j ↦ ?_)
      congr 1; ext; simp only [Fin.val_natAdd, addMod]
      rw [show i.1 + (k * M + j.1) = (i.1 + j.1) + M * k by ring, Nat.add_mul_mod_self_left]
    rw [Nat.succ_mul, List.ofFn_add, List.flatten_append, htail]
    simp only [Fin.val_castLE]
    rw [ih, List.replicate_succ', List.flatten_concat]
    rfl

private lemma extWord_isPrefix_unroll {α : Type*} {M : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    (i : Fin M) (r : ℕ) :
    chain.extWord i <+:
      (List.ofFn fun s : Fin (r + 1) ↦ chain.leftPart (addMod M i s.1)).flatten ++
        chain.overlap (addMod M i r) := by
  induction r with
  | zero =>
    have h0 : addMod M i 0 = i := by ext; simp [addMod, Nat.mod_eq_of_lt i.2]
    simp [h0, chain.extWord_eq_leftPart_append i]
  | succ r ih =>
    obtain ⟨t, ht⟩ : chain.overlap (addMod M i r) <+:
        chain.leftPart (addMod M i (r + 1)) ++ chain.overlap (addMod M i (r + 1)) := by
      refine ⟨chain.rightPart (addMod M i (r + 1)), ?_⟩
      rw [← chain.extWord_eq_leftPart_append, chain.extWord_eq_overlap_append,
        prevMod_addMod_succ]
    refine ih.trans ⟨t, ?_⟩
    conv_rhs =>
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        Fin.val_last, List.append_assoc, ← ht]
    rw [List.append_assoc]
    rfl

/-- Every contiguous `n`-tuple of every extended word `chain.extWord i` in a Construction MC
chain belongs to `cyclicTuples (mergedSequence chain) n`, provided `mergedSequence chain ≠ []`. -/
theorem contiguousTuples_extWord_subset_cyclicTuples_mergedSequence {α : Type*} {M : ℕ} [NeZero M]
    (chain : CycleMergeChain α M) (hS : mergedSequence chain ≠ []) (i : Fin M) (n : ℕ) :
    contiguousTuples (chain.extWord i) n ⊆ cyclicTuples (mergedSequence chain) n := by
  have hrot := isRotated_mergedSequence_rotatedLeftSeq chain i
  have hSrot_ne : rotatedLeftSeq chain i ≠ [] := by
    obtain ⟨m, hm⟩ := hrot
    intro hnil
    apply hS
    rw [← List.length_eq_zero_iff, ← List.length_rotate (l := mergedSequence chain) (n := m),
      hm, hnil, List.length_nil]
  let k : ℕ := (chain.extWord i).length + 1
  have hunroll := extWord_isPrefix_unroll chain i (k * M - 1)
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos M)),
    flatten_ofFn_addMod_mul] at hunroll
  have hlen_le : (chain.extWord i).length ≤
      (List.replicate k (rotatedLeftSeq chain i)).flatten.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have : k ≤ k * (rotatedLeftSeq chain i).length :=
      Nat.le_mul_of_pos_right k (List.length_pos_of_ne_nil hSrot_ne)
    omega
  rw [cyclicTuples_eq_of_isRotated hrot n]
  exact contiguousTuples_subset_cyclicTuples_of_isPrefix_replicate hSrot_ne k
    (isPrefix_left_of_isPrefix_append hunroll hlen_le) n

/-- **Theorem 1** (`CoverCyclic.tex:376-378`): given an `(n, m, R)_q`-covering-sequences code `C`
over a finite alphabet `α` (`1 ≤ n`), if every codeword `c ∈ C` is realized by some extended word
`chain.extWord i = extendedWord c ℓ_i n ...` of period `ℓ_i` in a Construction MC chain with
`mergedSequence chain ≠ []`, then `mergedSequence chain` is an `(n, R)_q`-covering sequence. -/
theorem mergedSequence_isCoveringSequence {α : Type*} [Fintype α] [DecidableEq α]
    {M n m R : ℕ} [NeZero M] (chain : CycleMergeChain α M)
    {C : Set (List α)} (hC : IsCoveringSequenceCode C n m R) (hn : 0 < n)
    (hS : mergedSequence chain ≠ [])
    (hcov : ∀ c ∈ C, ∃ (i : Fin M) (ℓ : ℕ) (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length),
      chain.extWord i = extendedWord c ℓ n hper.1 hℓc) :
    IsCoveringSequence (mergedSequence chain) n R := by
  refine ⟨hS, ?_⟩
  rw [coveringRadius_le_iff (cyclicTuples_nonempty_iff.mpr hS)]
  intro y
  obtain ⟨c₀, hc₀⟩ := hC.1
  obtain ⟨i₀, ℓ₀, hper₀, hℓ₀c, _⟩ := hcov c₀ hc₀
  obtain ⟨w₀, hw₀⟩ := cyclicTuples_nonempty_iff (n := n).mpr
    (List.ne_nil_of_length_pos (lt_of_lt_of_le hper₀.1 hℓ₀c))
  obtain ⟨w, hw_mem, hw_ball⟩ :=
    (coveringRadius_le_iff ⟨w₀, Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hw₀⟩⟩).mp hC.2.2 y
  rw [Set.mem_iUnion₂] at hw_mem
  obtain ⟨c, hc, hwc⟩ := hw_mem
  obtain ⟨i, ℓ, hper, hℓc, hext⟩ := hcov c hc
  exact ⟨w, contiguousTuples_extWord_subset_cyclicTuples_mergedSequence chain hS i n
    (hext ▸ cyclicTuples_subset_contiguousTuples_extendedWord hper hℓc hn hwc), hw_ball⟩

/-- Construction MC length upper bound: if every extended word `chain.extWord i` has length at
most `m + n - 1`, then
`(mergedSequence chain).length ≤ M * (m + n - 1) - ∑ i : Fin M, (chain.overlap i).length`. -/
theorem length_mergedSequence_le {α : Type*} {M m n : ℕ} [NeZero M]
    (chain : CycleMergeChain α M)
    (hlen : ∀ i : Fin M, (chain.extWord i).length ≤ m + n - 1) :
    (mergedSequence chain).length ≤
      M * (m + n - 1) - ∑ i : Fin M, (chain.overlap i).length := by
  have hcons := length_mergedSequence_add_sum_overlap chain
  have hsum : ∑ i : Fin M, (chain.extWord i).length ≤ M * (m + n - 1) := by
    calc ∑ i : Fin M, (chain.extWord i).length
        ≤ ∑ _ : Fin M, (m + n - 1) := Finset.sum_le_sum fun i _ ↦ hlen i
      _ = M * (m + n - 1) := by simp
  omega

/-- Construction MC length upper bound when every `chain.extWord i` is `extendedWord c ℓ n` for
a word `c` of length `m`. -/
theorem length_mergedSequence_le_of_extendedWord {α : Type*} {M m n : ℕ} [NeZero M]
    (chain : CycleMergeChain α M)
    (hext : ∀ i : Fin M, ∃ (c : List α) (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓc : ℓ ≤ c.length),
      c.length = m ∧ chain.extWord i = extendedWord c ℓ n hℓ hℓc) :
    (mergedSequence chain).length ≤
      M * (m + n - 1) - ∑ i : Fin M, (chain.overlap i).length := by
  refine length_mergedSequence_le chain fun i ↦ ?_
  obtain ⟨c, ℓ, hℓ, hℓc, hcm, heq⟩ := hext i
  rw [heq, length_extendedWord]; omega

/-- Concrete verification that `mergedSequence witnessChainTwo = [0, 1, 0]` is a `(2, 1)`-covering
sequence over `ZMod 2`. -/
theorem isCoveringSequence_mergedSequence_witnessChainTwo :
    IsCoveringSequence (mergedSequence witnessChainTwo) 2 1 := by
  rw [isCoveringSequence_iff]
  refine ⟨by decide, fun y ↦ ?_⟩
  fin_cases y
  · exact ⟨cyclicTuple (mergedSequence witnessChainTwo) 2 ⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, rfl⟩, by decide⟩
  · exact ⟨cyclicTuple (mergedSequence witnessChainTwo) 2 ⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, rfl⟩, by decide⟩
  · exact ⟨cyclicTuple (mergedSequence witnessChainTwo) 2 ⟨1, by decide⟩,
      ⟨⟨1, by decide⟩, rfl⟩, by decide⟩
  · exact ⟨cyclicTuple (mergedSequence witnessChainTwo) 2 ⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, rfl⟩, by decide⟩

end TheoremOne

end Papers.arxiv_2607_14840

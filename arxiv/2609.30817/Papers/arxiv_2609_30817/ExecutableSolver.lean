module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.QuadraticBound
public import Papers.arxiv_2609_30817.CachedLinearAlgebra
public import Papers.arxiv_2609_30817.CachedDescent
public import Papers.arxiv_2609_30817.CachedCodeData

/-!
# Executable Quotient Solver for Finite Codes (`arXiv:2609.30817v2`)

Total, proof-carrying decision-and-witness solver `CodeAutomaton.solve` over the cached suffix
automaton quotient: decides whether a finite nonempty uniquely decipherable code is factor-complete
or returns a certified uncompletable word of length at most `4 * k ^ 2 - 3 * k`, verified under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CodeAutomaton.certifiedCycle`,
  `Papers.arxiv_2609_30817.CodeAutomaton.certifiedCycle_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.certifiedCycle_val`
* `Papers.arxiv_2609_30817.CodeAutomaton.CertifiedResult`,
  `Papers.arxiv_2609_30817.CodeAutomaton.CertifiedResult_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.solveCycle`,
  `Papers.arxiv_2609_30817.CodeAutomaton.solveCycle_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.solve`,
  `Papers.arxiv_2609_30817.CodeAutomaton.solve_def`
* `Papers.arxiv_2609_30817.CodeAutomaton.resultWord`,
  `Papers.arxiv_2609_30817.CodeAutomaton.resultWord_def`,
  `Papers.arxiv_2609_30817.CodeAutomaton.resultWord_inl`,
  `Papers.arxiv_2609_30817.CodeAutomaton.resultWord_inr`
* `Papers.arxiv_2609_30817.CodeAutomaton.solve_correct`

## Source correspondence

* `code-bounds-proof.tex` (,
  , and ).
* `anc/proof/Proof/ExecutableSolver.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CodeAutomaton

open scoped BigOperators
open Target

section ResultType

/-- Proof-carrying solver output: either a completeness proof or a certified uncompletable word
satisfying the quadratic length bound. -/
def CertifiedResult {α : Type*} (C : Finset (List α)) (k : ℕ) : Type _ :=
  Sum (PLift (∀ w, Completable C w))
    {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w}

/-- Definitional unfolding of `CertifiedResult`. -/
theorem CertifiedResult_def {α : Type*} (C : Finset (List α)) (k : ℕ) :
    CertifiedResult C k =
      Sum (PLift (∀ w, Completable C w))
        {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w} := rfl

/-- Extract the optional witness word from a `CertifiedResult` (`none` when complete). -/
def resultWord {α : Type*} {C : Finset (List α)} {k : ℕ} :
    CertifiedResult C k → Option (List α)
  | .inl _ => none
  | .inr w => some w.val

/-- Definitional unfolding of `resultWord`. -/
theorem resultWord_def {α : Type*} {C : Finset (List α)} {k : ℕ} (r : CertifiedResult C k) :
    resultWord r =
      match r with
      | .inl _ => none
      | .inr w => some w.val := by
  cases r <;> rfl

/-- `resultWord` returns `none` on a completeness certificate. -/
@[simp] theorem resultWord_inl {α : Type*} {C : Finset (List α)} {k : ℕ}
    (h : PLift (∀ w, Completable C w)) :
    resultWord (C := C) (k := k) (.inl h) = none := rfl

/-- `resultWord` returns `some w.val` on an uncompletable witness certificate. -/
@[simp] theorem resultWord_inr {α : Type*} {C : Finset (List α)} {k : ℕ}
    (w : {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w}) :
    resultWord (C := C) (k := k) (.inr w) = some w.val := rfl

end ResultType

section Solver

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Cached cycle-branch witness constructor: extracts a short deficient word via
`extractCachedRange`, computes a zero rotation sequence via `CachedDescent.rotations`, and returns
the padded uncompletable word together with its length and uncompletability proof. -/
def certifiedCycle
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w} :=
  let B := letterTransition C
  let x := cachedRow C a k r hpow
  let y := cachedColumn C a k r hpow
  have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
      (r + 1) * Fintype.card α ^ n := by
    simpa [x, y, B] using hagg
  let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
  have hvlen : v.length ≤ 2 * k - 1 := by
    have hvl := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').1
    have hvlt : v.length < 2 * k := by simpa [v] using hvl
    omega
  have hvscalar : PrefixExtraction.scalar (PrefixExtraction.run B x v) y < r + 1 :=
    (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
  let p := k - 1
  let T := cachedCompressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
  have hR : ∑ i, R i = allOnes := by
    simpa [R] using compressed_rotations_sum C hcode a k r hpow p
  have hT : mass T < Fintype.card (Fin (r + 1)) := by
    rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
    simp only [T, cachedCompressed_eq]
    rw [compressed_mass_eq_scalar]
    simpa [T, v, B, x, y] using hvscalar
  let is := CachedDescent.rotations T R hR hT T
  have his : is.length < Fintype.card (Fin (r + 1)) :=
    CachedDescent.rotations_length_lt_card T R hR hT
  have hkill : T * (is.map (fun i => R i * T)).prod = 0 :=
    CachedDescent.rotations_product_zero T R hR hT
  have hzero : transition C (paddedWord a p v is) = 0 := by
    rw [paddedWord_transition]
    apply padded_product_zero (cycleLeft C a k r hpow) (cycleRight C a k r hpow)
      (compressed C a k r hpow (List.replicate p a)) (transition C v)
      (transition C (List.replicate p a))
      (fun i : Fin (r + 1) => transition C (List.replicate (p + i.val) a)) R
      (fun x y => compressed_padding C hcode a k r p hk hpow hbound le_rfl x y)
      (fun i x y => by
        have hpad := compressed_padding C hcode a k r (p + i.val) hk hpow hbound (by omega) x y
        simpa [R] using hpad) is
    simpa only [T, cachedCompressed_eq, compressed_def] using hkill
  have hlen : (paddedWord a p v is).length ≤ 4 * k ^ 2 - 3 * k := by
    have hrk : r + 1 ≤ k := by simpa using hbound _ hpow
    have hq : is.length + 1 ≤ r + 1 := by
      have hlt : is.length < r + 1 := by simpa using his
      omega
    have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
      simpa using rotation_sum_le r is
    rw [paddedWord_length]
    exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
      (is.map Fin.val).sum hq hvlen hrot).trans (universal_length_bound k (r + 1) hk hrk)
  ⟨paddedWord a p v is, hlen, (transition_zero_iff C hpos _).mp hzero⟩

/-- Definitional unfolding of `certifiedCycle`. -/
theorem certifiedCycle_def
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    certifiedCycle C hcode a k r hk hpow hpos hbound hagg =
      let B := letterTransition C
      let x := cachedRow C a k r hpow
      let y := cachedColumn C a k r hpow
      have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
          (r + 1) * Fintype.card α ^ n := by
        simpa [x, y, B] using hagg
      let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
      let p := k - 1
      let T := cachedCompressed C a k r hpow v
      let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
        cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
      have hR : ∑ i, R i = allOnes := by
        simpa [R] using compressed_rotations_sum C hcode a k r hpow p
      have hT : mass T < Fintype.card (Fin (r + 1)) := by
        rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
        simp only [T, cachedCompressed_eq]
        rw [compressed_mass_eq_scalar]
        have hvscalar := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
        simpa [T, v, B, x, y] using hvscalar
      let is := CachedDescent.rotations T R hR hT T
      ⟨paddedWord a p v is,
        (certifiedCycle C hcode a k r hk hpow hpos hbound hagg).property⟩ := rfl

/-- Underlying witness word returned by `certifiedCycle`. -/
theorem certifiedCycle_val
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    (certifiedCycle C hcode a k r hk hpow hpos hbound hagg).val =
      let B := letterTransition C
      let x := cachedRow C a k r hpow
      let y := cachedColumn C a k r hpow
      have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
          (r + 1) * Fintype.card α ^ n := by
        simpa [x, y, B] using hagg
      let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
      let p := k - 1
      let T := cachedCompressed C a k r hpow v
      let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
        cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
      have hR : ∑ i, R i = allOnes := by
        simpa [R] using compressed_rotations_sum C hcode a k r hpow p
      have hT : mass T < Fintype.card (Fin (r + 1)) := by
        rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
        simp only [T, cachedCompressed_eq]
        rw [compressed_mass_eq_scalar]
        have hvscalar := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
        simpa [T, v, B, x, y] using hvscalar
      let is := CachedDescent.rotations T R hR hT T
      paddedWord a p v is := rfl

/-- Executable cycle-branch decision and witness construction using the cached suffix table. -/
def solveCycle
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    CertifiedResult C k :=
  let table := PrefixExtraction.futureTable (letterTransition C)
    (cachedColumn C a k r hpow) (2 * k)
  let good := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
    PrefixExtraction.scalar (cachedRow C a k r hpow)
      (table n) < (r + 1) * Fintype.card α ^ n.val)
  if hscan : good.Nonempty then
    .inr (certifiedCycle C hcode a k r hk hpow hpos hbound (by
      obtain ⟨n, hn⟩ := hscan
      have hn' := (Finset.mem_filter.mp hn).2
      exact ⟨n.val, hn'.1, by simpa [table] using hn'.2⟩))
  else
    .inl ⟨complete_of_no_deficient_length C hcode a k r hk hpow hpos hbound (by
      intro n hn
      apply Nat.le_of_not_gt
      intro hd
      refine hscan ⟨⟨n, by omega⟩, ?_⟩
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hn, by simpa [table] using hd⟩)⟩

/-- Definitional unfolding of `solveCycle`. -/
theorem solveCycle_def
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    solveCycle C hcode a k r hk hpow hpos hbound =
      let table := PrefixExtraction.futureTable (letterTransition C)
        (cachedColumn C a k r hpow) (2 * k)
      let good := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
        PrefixExtraction.scalar (cachedRow C a k r hpow)
          (table n) < (r + 1) * Fintype.card α ^ n.val)
      if hscan : good.Nonempty then
        .inr (certifiedCycle C hcode a k r hk hpow hpos hbound (by
          obtain ⟨n, hn⟩ := hscan
          have hn' := (Finset.mem_filter.mp hn).2
          exact ⟨n.val, hn'.1, by simpa [table] using hn'.2⟩))
      else
        .inl ⟨complete_of_no_deficient_length C hcode a k r hk hpow hpos hbound (by
          intro n hn
          apply Nat.le_of_not_gt
          intro hd
          refine hscan ⟨⟨n, by omega⟩, ?_⟩
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hn, by simpa [table] using hd⟩)⟩ := rfl

/-- Total proof-carrying solver returning a completeness proof or a certified uncompletable word
of length at most `4 * k ^ 2 - 3 * k`. -/
def solve (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) : CertifiedResult C k :=
  have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
  have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
  match C.min' hne, Finset.min'_mem C hne with
  | [], hc => (hpos [] hc rfl).elim
  | a :: _, _ =>
    let _ : Nonempty α := ⟨a⟩
    let pure := (Finset.range k).filter (fun s => List.replicate (s + 1) a ∈ C)
    if hp : pure.Nonempty then
      let s := pure.min' hp
      have hsmem : s ∈ pure := Finset.min'_mem pure hp
      have hpow : List.replicate (s + 1) a ∈ C := (Finset.mem_filter.mp hsmem).2
      solveCycle C hcode a k s hk hpow hpos hbound
    else
      .inr ⟨List.replicate (2 * k - 1) a,
        by
          have hh := universal_length_bound k 1 hk hk
          have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
          rw [List.length_replicate]
          exact Nat.le_trans (by omega) hb,
        by
          apply missing_pure_power C a k hk hpos hbound
          intro r hr hmem
          obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
          have hsk : s < k := by
            have hlen := hbound _ hmem
            simp only [List.length_replicate] at hlen
            omega
          exact hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hmem⟩⟩⟩

/-- Definitional unfolding of `solve`. -/
theorem solve_def (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    solve C k hk hne hwords hcode =
      have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
      have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
      match C.min' hne, Finset.min'_mem C hne with
      | [], hc => (hpos [] hc rfl).elim
      | a :: _, _ =>
        let _ : Nonempty α := ⟨a⟩
        let pure := (Finset.range k).filter (fun s => List.replicate (s + 1) a ∈ C)
        if hp : pure.Nonempty then
          let s := pure.min' hp
          have hsmem : s ∈ pure := Finset.min'_mem pure hp
          have hpow : List.replicate (s + 1) a ∈ C := (Finset.mem_filter.mp hsmem).2
          solveCycle C hcode a k s hk hpow hpos hbound
        else
          .inr ⟨List.replicate (2 * k - 1) a,
            by
              have hh := universal_length_bound k 1 hk hk
              have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
              rw [List.length_replicate]
              exact Nat.le_trans (by omega) hb,
            by
              apply missing_pure_power C a k hk hpos hbound
              intro r hr hmem
              obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
              have hsk : s < k := by
                have hlen := hbound _ hmem
                simp only [List.length_replicate] at hlen
                omega
              exact hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hmem⟩⟩⟩ := rfl

/-- Correctness specification for `resultWord (solve C k hk hne hwords hcode)`: `none` certifies
completeness and `some w` certifies an uncompletable word of length at most `4 * k ^ 2 - 3 * k`.
-/
theorem solve_correct (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    match resultWord (solve C k hk hne hwords hcode) with
    | none => ∀ w, Completable C w
    | some w => w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := by
  cases solve C k hk hne hwords hcode with
  | inl h =>
    simp only [resultWord_inl]
    exact h.down
  | inr w =>
    simp only [resultWord_inr]
    exact w.property

end Solver

end CodeAutomaton

end Papers.arxiv_2609_30817

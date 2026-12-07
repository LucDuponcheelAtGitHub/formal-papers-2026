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

public import Papers.arxiv_2607_14840.MergingCycles
public import Papers.arxiv_2607_14840.BinaryConstructions
public import Papers.arxiv_2607_14840.DoubleBinaryHamming
public import Papers.arxiv_2607_14840.NonBinaryHamming

/-!
# Interleaving of Parity-Check Matrices and Covering-Sequences Code Examples

Formalization of Section 5 (`CoverCyclic.tex:575-720`, "Interleaving of parity-Check matrices")
of Tuvi Etzion, *Covering Sequences and Covering-Sequences Codes* (`arXiv:2607.14840v2`):

1. **Two-fold interleaving of parity-check matrices (Lemma 4, `CoverCyclic.tex:583-624`)**:
   `doubleParityCheck` and `doubleInterleaveCode`, proving parity-check preservation, dimension
   doubling, covering-radius doubling, and preservation of cyclicity, constacyclicity, and
   negacyclicity.
2. **Double binary Hamming codes (Example 1, `CoverCyclic.tex:651-677`)**:
   `doubleBinaryHammingCode r α` of length `2 ^ (r + 1) - 2`, dimension `2 ^ (r + 1) - 2 * r - 2`,
   and covering radius `2`, yielding `((2 ^ r - 1) * 2, (2 ^ r - 1) * 2, 2)_2`-CSCs, Construction MC
   `((2 ^ r - 1) * 2, 2)_2`-CSs, and the orbit-count and extended-word length bounds.
3. **Multi-fold interleaved Hamming codes (Examples 2 and 3)**:
   `R`-fold interleaving of `binaryCyclicHammingCode r α`, `nonBinaryHammingCode F r (α ^ (q - 1))`
   when `Nat.Coprime r (q - 1)`, and `nonBinaryHammingCode F r α`.
4. **Prime-length cyclic code orbit count and Golay code examples (Examples 4 and 5)**:
   the prime-length orbit-count identity `q + (|C| - q) / p`, `cyclicBinaryGolayCode`
   (`[23, 12]_2`, `180` cyclic orbits, `(23 * k, 23 * k, 3 * k)_2`-CSCs), and
   `cyclicTernaryGolayCode` (`[11, 6]_3`, `69` cyclic orbits, `(11 * k, 11 * k, 2 * k)_3`-CSCs).
5. **Ternary constacyclic quasi-perfect codes and interleaving (Example 6)**:
   `((3 ^ r - 1) / 2, 3 ^ r - 1, 3)_3`-CSCs and
   `(((3 ^ r - 1) / 2) * k, (3 ^ r - 1) * k, 3 * k)_3`-CSCs from `(-1)`-constacyclic ternary
   codes of covering radius `≤ 3`, with a concrete `r = 2` witness.

## Source correspondence

* `CoverCyclic.tex`, Section 5 (lines 575–720): Lemma 4 (lines 583–624), Example 1
  (lines 651–677), Examples 2–3 (lines 686–699), Examples 4–5 (lines 701–712), and Example 6
  (lines 714–719).

-/

public section

open Finset Function InformationTheory Polynomial Set TauCeti

namespace Papers.arxiv_2607_14840

/-! ### Section 5.1: Two-fold interleaving of parity-check matrices (Lemma 4) -/

section LemmaFour

variable {F ρ : Type*} [Field F]

/-- The two-fold column-interleaved parity-check matrix `H' = [h_0 0 h_1 0 ... ; 0 h_0 0 h_1 ...]`
of `H : Matrix ρ (Fin n) F` (`CoverCyclic.tex:586-594`). -/
@[expose] def doubleParityCheck {n : ℕ} (H : Matrix ρ (Fin n) F) :
    Matrix (ρ × Fin 2) (Fin (n * 2)) F :=
  interleaveParityCheck 2 H

/-- Definitional expansion of `doubleParityCheck`. -/
theorem doubleParityCheck_def {n : ℕ} (H : Matrix ρ (Fin n) F) :
    doubleParityCheck H = interleaveParityCheck 2 H :=
  rfl

/-- Pointwise evaluation of `doubleParityCheck H` at `(i, t)` and `finProdFinEquiv (j, s)`. -/
@[simp, grind =]
theorem doubleParityCheck_apply {n : ℕ} (H : Matrix ρ (Fin n) F)
    (i : ρ) (t : Fin 2) (j : Fin n) (s : Fin 2) :
    doubleParityCheck H (i, t) (finProdFinEquiv (j, s)) = if t = s then H i j else 0 :=
  interleaveParityCheck_apply 2 H i t j s

/-- The two-fold interleaved linear code `C' ≤ Fin (n * 2) → F` whose even and odd de-interleaved
slices both lie in `C`. -/
@[expose] def doubleInterleaveCode {n : ℕ} (C : LinearCode F (Fin n)) :
    LinearCode F (Fin (n * 2)) :=
  interleaveCode 2 C

/-- Definitional expansion of `doubleInterleaveCode`. -/
theorem doubleInterleaveCode_def {n : ℕ} (C : LinearCode F (Fin n)) :
    doubleInterleaveCode C = interleaveCode 2 C :=
  rfl

/-- Membership characterization for `doubleInterleaveCode C`. -/
@[simp, grind =]
theorem mem_doubleInterleaveCode_iff {n : ℕ} {C : LinearCode F (Fin n)} {x : Fin (n * 2) → F} :
    x ∈ doubleInterleaveCode C ↔ ∀ t : Fin 2, deinterleaveSlice 2 x t ∈ C :=
  Iff.rfl

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 1)**: if `H` is a parity-check matrix of `C`, then
`doubleParityCheck H` is a parity-check matrix of `doubleInterleaveCode C`. -/
theorem isParityCheckMatrix_doubleParityCheck {n : ℕ}
    {C : LinearCode F (Fin n)} {H : Matrix ρ (Fin n) F} (hH : C.IsParityCheckMatrix H) :
    (doubleInterleaveCode C).IsParityCheckMatrix (doubleParityCheck H) :=
  isParityCheckMatrix_interleaveParityCheck 2 hH

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 2)**: `doubleInterleaveCode C` has dimension `2 * k`
whenever `C` has dimension `k`. -/
@[simp]
theorem finrank_doubleInterleaveCode {n : ℕ} (C : LinearCode F (Fin n)) :
    Module.finrank F (doubleInterleaveCode C) = 2 * Module.finrank F C :=
  finrank_interleaveCode 2 C

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 3a)**: over a finite field `F`, the covering radius
of `doubleInterleaveCode C` is `2 * coveringRadius C`. -/
@[simp]
theorem coveringRadius_doubleInterleaveCode [Fintype F] [DecidableEq F]
    {n : ℕ} (C : LinearCode F (Fin n)) :
    coveringRadius (doubleInterleaveCode C : Set (Fin (n * 2) → F)) =
      2 * coveringRadius (C : Set (Fin n → F)) :=
  coveringRadius_interleaveCode C

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 3b)**: if `C` is an `(n, R)_q`-covering code, then
`doubleInterleaveCode C` is a `(2 * n, 2 * R)_q`-covering code. -/
theorem coveringRadius_doubleInterleaveCode_le [Fintype F] [DecidableEq F]
    {n R : ℕ} {C : LinearCode F (Fin n)} (hR : coveringRadius (C : Set (Fin n → F)) ≤ R) :
    coveringRadius (doubleInterleaveCode C : Set (Fin (n * 2) → F)) ≤ 2 * R := by
  rw [coveringRadius_doubleInterleaveCode]
  exact Nat.mul_le_mul_left 2 hR

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 4a)**: two-fold interleaving preserves cyclicity. -/
theorem isCyclicCode_doubleInterleaveCode {n : ℕ}
    {C : LinearCode F (Fin n)} (hcyc : IsCyclicCode C) :
    IsCyclicCode (doubleInterleaveCode C) :=
  isCyclicCode_interleaveCode hcyc

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 4b)**: two-fold interleaving preserves
`γ`-constacyclicity for every unit `γ : Fˣ`. -/
theorem isConstacyclicCode_doubleInterleaveCode {n : ℕ} {γ : Fˣ}
    {C : LinearCode F (Fin n)} (hconst : IsConstacyclicCode γ C) :
    IsConstacyclicCode γ (doubleInterleaveCode C) :=
  isConstacyclicCode_interleaveCode hconst

/-- **Lemma 4 (`CoverCyclic.tex:583-624`, part 4c)**: two-fold interleaving preserves
negacyclicity. -/
theorem isNegacyclicCode_doubleInterleaveCode {n : ℕ}
    {C : LinearCode F (Fin n)} (hneg : IsNegacyclicCode C) :
    IsNegacyclicCode (doubleInterleaveCode C) := by
  rw [isNegacyclicCode_iff_isConstacyclicCode_neg_one] at hneg ⊢
  exact isConstacyclicCode_doubleInterleaveCode hneg

end LemmaFour

/-! ### Shared full-period orbit injectivity helper -/

section FullPeriodShiftHelper

private lemma cyclicShiftPerm_pow_val_helper {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    (((cyclicShiftPerm N) ^ k) j : ℕ) = ((j : ℕ) + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftEquiv_pow_val_helper {F : Type*} [Field F] (N k : ℕ)
    (v : Fin N → F) (j : Fin N) :
    ((cyclicShiftEquiv F N ^ k) v) j = v (((cyclicShiftPerm N) ^ k).symm j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]; rfl

private lemma shift_pow_injective_of_fullPeriod {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {v : Fin N → F} (hfull : IsFullPeriod (List.ofFn v)) :
    Function.Injective fun k : Fin N ↦ ((cyclicShiftEquiv F N) ^ (k : ℕ)) v := by
  have hN : 0 < N := NeZero.pos N
  intro k₁ k₂ heq
  by_contra hne
  have hval_ne : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
  let d := (k₂.1 + (N - k₁.1)) % N
  have hd_def : d = (k₂.1 + (N - k₁.1)) % N := rfl
  have hd0 : 0 < d := by
    rw [hd_def]
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · rw [show k₂.1 + (N - k₁.1) = (k₂.1 - k₁.1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd_lt : d < N := Nat.mod_lt _ hN
  have hshift_d : ((cyclicShiftEquiv F N) ^ d) v = v := by
    have h1 : ((cyclicShiftEquiv F N) ^ (k₁.1 + d)) v = ((cyclicShiftEquiv F N) ^ k₂.1) v := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hd_eq : d = k₂.1 - k₁.1 := by
          rw [hd_def, show k₂.1 + (N - k₁.1) = (k₂.1 - k₁.1) + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show k₁.1 + d = k₂.1 by omega]
      · have hd_eq : d = k₂.1 + (N - k₁.1) := by rw [hd_def, Nat.mod_eq_of_lt (by omega)]
        rw [show k₁.1 + d = k₂.1 + N by omega, pow_add, mul_apply_eq_comp,
          cyclicShiftEquiv_pow_self]; simp
    rw [pow_add, mul_apply_eq_comp] at h1
    exact ((cyclicShiftEquiv F N) ^ k₁.1).injective (h1.trans heq.symm)
  have hstep_d : ∀ j : Fin N, v ⟨(j.1 + d) % N, Nat.mod_lt _ hN⟩ = v j := fun j ↦ by
    have hj := congrFun hshift_d ⟨(j.1 + d) % N, Nat.mod_lt _ hN⟩
    rw [cyclicShiftEquiv_pow_val_helper] at hj
    have hperm : ((cyclicShiftPerm N) ^ d).symm ⟨(j.1 + d) % N, Nat.mod_lt _ hN⟩ = j :=
      ((cyclicShiftPerm N) ^ d).injective
        (by rw [Equiv.apply_symm_apply]; ext; simp only [cyclicShiftPerm_pow_val_helper])
    rwa [hperm, eq_comm] at hj
  have hiter_d : ∀ (m : ℕ) (j : Fin N), v ⟨(j.1 + m * d) % N, Nat.mod_lt _ hN⟩ = v j := by
    intro m; induction m with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.2]
    | succ m ih =>
      intro j
      have hidx : (⟨(j.1 + (m + 1) * d) % N, Nat.mod_lt _ hN⟩ : Fin N) =
          ⟨(((j.1 + m * d) % N) + d) % N, Nat.mod_lt _ hN⟩ := by
        ext; simp [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
      rw [hidx, hstep_d ⟨(j.1 + m * d) % N, Nat.mod_lt _ hN⟩, ih]
  set g := Nat.gcd d N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  have hg_dvd : g ∣ N := Nat.gcd_dvd_right d N
  have hg_lt : g < N := lt_of_le_of_lt (Nat.gcd_le_left _ hd0) hd_lt
  have hbez := Nat.gcd_eq_gcd_ab d N
  let q : ℕ := (Nat.gcdA d N).natAbs + (Nat.gcdB d N).natAbs + 1
  have ha_nonneg : 0 ≤ Nat.gcdA d N + (q : ℤ) * (N : ℤ) := by
    have : -((Nat.gcdA d N).natAbs : ℤ) ≤ Nat.gcdA d N := by omega
    have h1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    nlinarith [show (q : ℤ) = ((Nat.gcdA d N).natAbs : ℤ) +
      ((Nat.gcdB d N).natAbs : ℤ) + 1 by simp [q]]
  set a : ℕ := (Nat.gcdA d N + (q : ℤ) * (N : ℤ)).toNat
  have ha_cast : (a : ℤ) = Nat.gcdA d N + (q : ℤ) * (N : ℤ) := Int.toNat_of_nonneg ha_nonneg
  have hmod_eq : (a * d) % N = g % N := by
    have hz : ((a * d : ℕ) : ℤ) % (N : ℤ) = (g : ℤ) % (N : ℤ) := by
      have hid : ((a * d : ℕ) : ℤ) = (g : ℤ) + ((q : ℤ) * (d : ℤ) - Nat.gcdB d N) * (N : ℤ) := by
        push_cast [ha_cast]; linarith
      rw [hid, Int.add_mul_emod_self_right]
    exact_mod_cast hz
  have hstep_g : ∀ j : Fin N, v ⟨(j.1 + g) % N, Nat.mod_lt _ hN⟩ = v j := fun j ↦ by
    have hidx : (⟨(j.1 + g) % N, Nat.mod_lt _ hN⟩ : Fin N) =
        ⟨(j.1 + a * d) % N, Nat.mod_lt _ hN⟩ := by
      ext; dsimp only; rw [Nat.add_mod j.1 g N, ← hmod_eq, ← Nat.add_mod]
    rw [hidx, hiter_d]
  have hper_g : HasPeriod (List.ofFn v) g := by
    rw [hasPeriod_iff_forall_getElem (by rw [← List.length_pos_iff, List.length_ofFn]; exact hN)]
    refine ⟨hg_pos, by simpa using hg_dvd, fun i hi ↦ ?_⟩
    rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    have hdiv : i % g + (i / g) * g = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i g
    have hmult : ∀ (t r₀ : ℕ) (hr₀ : r₀ < g) (hlt : r₀ + t * g < N),
        v ⟨r₀ + t * g, hlt⟩ = v ⟨r₀, lt_trans hr₀ hg_lt⟩ := by
      intro t; induction t with
      | zero => intro r₀ hr₀ hlt; simp
      | succ t ih =>
        intro r₀ hr₀ hlt
        have hprev : r₀ + t * g < N := by
          have : (t + 1) * g = t * g + g := by ring
          omega
        have hidx : (⟨((r₀ + t * g) + g) % N, Nat.mod_lt _ hN⟩ : Fin N) =
            ⟨r₀ + (t + 1) * g, hlt⟩ := by
          have heq : r₀ + (t + 1) * g = r₀ + t * g + g := by ring
          ext; dsimp only; rw [heq, Nat.mod_eq_of_lt (by omega)]
        rw [← hidx, hstep_g ⟨r₀ + t * g, hprev⟩, ih r₀ hr₀ hprev]
    have hcongr : (⟨i, hi⟩ : Fin N) = ⟨i % g + (i / g) * g, by rw [hdiv]; exact hi⟩ := by
      ext; exact hdiv.symm
    rw [hcongr, hmult (i / g) (i % g) (Nat.mod_lt i hg_pos) (by rw [hdiv]; exact hi)]
  exact hfull.2 ⟨g, by rw [List.length_ofFn]; exact hg_lt, hper_g⟩

private lemma list_ofFn_shift_isRotated {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (v : Fin N → F) (k : ℕ) :
    List.IsRotated (List.ofFn (((cyclicShiftEquiv F N) ^ k) v)) (List.ofFn v) := by
  have hmem : ((cyclicShiftEquiv F N) ^ k) v ∈ cyclicTuples (List.ofFn v) N := by
    rw [cyclicTuples_ofFn]; exact ⟨k, rfl⟩
  obtain ⟨idx, hidx⟩ := hmem
  have hlist : List.ofFn (((cyclicShiftEquiv F N) ^ k) v) = (List.ofFn v).rotate idx.1 := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    have hj' : j < N := by simpa using hj₁
    have hc := congrFun hidx ⟨j, hj'⟩
    simp only [List.getElem_ofFn, cyclicTuple_apply, List.getElem_rotate,
      List.length_ofFn] at hc ⊢
    simpa [Nat.add_comm] using hc
  rw [hlist]
  have hlen : (List.ofFn v).length = N := List.length_ofFn
  have hmod_lt : idx.1 % (List.ofFn v).length < (List.ofFn v).length :=
    Nat.mod_lt _ (by rw [hlen]; exact NeZero.pos N)
  refine ⟨(List.ofFn v).length - idx.1 % (List.ofFn v).length, ?_⟩
  rw [← List.rotate_mod (List.ofFn v) idx.1, List.rotate_rotate,
    Nat.add_sub_of_le (Nat.le_of_lt hmod_lt), List.rotate_length]

end FullPeriodShiftHelper

/-! ### Section 5.2: Double binary Hamming codes (Example 1) -/

section ExampleOne

/-- The two-fold interleaved binary cyclic Hamming code `doubleInterleaveCode` of
`binaryCyclicHammingCode r α` (Section 5, Example 1, `CoverCyclic.tex:651-677`). -/
@[expose] def doubleBinaryHammingCode {K : Type*} [Field K] [CharP K 2]
    (r : ℕ) (α : Kˣ) : LinearCode (ZMod 2) (Fin ((2 ^ r - 1) * 2)) :=
  doubleInterleaveCode (binaryCyclicHammingCode r α)

/-- Definitional expansion of `doubleBinaryHammingCode`. -/
theorem doubleBinaryHammingCode_def {K : Type*} [Field K] [CharP K 2]
    (r : ℕ) (α : Kˣ) :
    doubleBinaryHammingCode r α = doubleInterleaveCode (binaryCyclicHammingCode r α) :=
  rfl

/-- Membership characterization for `doubleBinaryHammingCode r α`. -/
@[simp, grind =]
theorem mem_doubleBinaryHammingCode_iff {K : Type*} [Field K] [CharP K 2]
    {r : ℕ} {α : Kˣ} {x : Fin ((2 ^ r - 1) * 2) → ZMod 2} :
    x ∈ doubleBinaryHammingCode r α ↔
      ∀ t : Fin 2, deinterleaveSlice 2 x t ∈ binaryCyclicHammingCode r α :=
  Iff.rfl

/-- For `1 ≤ r`, the length `(2 ^ r - 1) * 2` equals `2 ^ (r + 1) - 2`. -/
theorem length_doubleBinaryHammingCode {r : ℕ} (hr : 1 ≤ r) :
    (2 ^ r - 1) * 2 = 2 ^ (r + 1) - 2 := by
  have h2r : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  rw [pow_succ]; omega

/-- For `1 ≤ r`, `doubleBinaryHammingCode r α` has dimension `2 ^ (r + 1) - 2 * r - 2`. -/
theorem finrank_doubleBinaryHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr : 1 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1) :
    Module.finrank (ZMod 2) (doubleBinaryHammingCode r α) = 2 ^ (r + 1) - 2 * r - 2 := by
  rw [doubleBinaryHammingCode_def, finrank_doubleInterleaveCode,
    finrank_binaryCyclicHammingCode hcard hα]
  have h2r : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hpow : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  rw [pow_succ]; omega

/-- For `2 ≤ r`, `doubleBinaryHammingCode r α` has exact covering radius `2`. -/
theorem coveringRadius_doubleBinaryHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1) :
    coveringRadius (doubleBinaryHammingCode r α : Set (Fin ((2 ^ r - 1) * 2) → ZMod 2)) = 2 := by
  rw [doubleBinaryHammingCode_def, coveringRadius_doubleInterleaveCode,
    coveringRadius_binaryCyclicHammingCode hr2 hcard hα]

/-- `doubleBinaryHammingCode r α` is a cyclic linear code whenever `α ^ (2 ^ r - 1) = 1`. -/
theorem isCyclicCode_doubleBinaryHammingCode {K : Type*} [Field K] [CharP K 2]
    {r : ℕ} {α : Kˣ} (hαn : α ^ (2 ^ r - 1) = 1) :
    IsCyclicCode (doubleBinaryHammingCode r α) :=
  isCyclicCode_doubleInterleaveCode (binaryCyclicHammingCode_isCyclicCode hαn)

/-- **Example 1 (`CoverCyclic.tex:651-677`, all-codewords CSC)**: for `2 ≤ r`, the codewords of
`doubleBinaryHammingCode r α` form a `(2 * (2 ^ r - 1), 2 * (2 ^ r - 1), 2)_2`-CSC. -/
theorem isCoveringSequenceCode_doubleBinaryHammingCode {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1) :
    IsCoveringSequenceCode
      (List.ofFn '' (doubleBinaryHammingCode r α : Set (Fin ((2 ^ r - 1) * 2) → ZMod 2)))
      ((2 ^ r - 1) * 2) ((2 ^ r - 1) * 2) 2 := by
  have : NeZero ((2 ^ r - 1) * 2) := ⟨by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2; omega⟩
  exact isCoveringSequenceCode_of_isCyclicCode
    (isCyclicCode_doubleBinaryHammingCode (hα ▸ pow_orderOf_eq_one α))
    (le_of_eq (coveringRadius_doubleBinaryHammingCode hr2 hcard hα))

/-- **Example 1 (`CoverCyclic.tex:651-677`, orbit-transversal CSC)**: any cyclic-orbit transversal
`T` of `doubleBinaryHammingCode r α` (`2 ≤ r`) forms a
`(2 * (2 ^ r - 1), 2 * (2 ^ r - 1), 2)_2`-CSC. -/
theorem isCoveringSequenceCode_doubleBinaryHammingCode_orbits
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    {T : Set (List (ZMod 2))}
    (hTsub : T ⊆ List.ofFn ''
      (doubleBinaryHammingCode r α : Set (Fin ((2 ^ r - 1) * 2) → ZMod 2)))
    (hTorb : ∀ v ∈ doubleBinaryHammingCode r α, ∃ s ∈ T, List.IsRotated s (List.ofFn v)) :
    IsCoveringSequenceCode T ((2 ^ r - 1) * 2) ((2 ^ r - 1) * 2) 2 := by
  have : NeZero ((2 ^ r - 1) * 2) := ⟨by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2; omega⟩
  exact isCoveringSequenceCode_of_isCyclicCode_orbits
    (isCyclicCode_doubleBinaryHammingCode (hα ▸ pow_orderOf_eq_one α))
    (le_of_eq (coveringRadius_doubleBinaryHammingCode hr2 hcard hα))
    hTsub hTorb

/-- **Example 1 (`CoverCyclic.tex:651-677`, Construction MC covering sequence)**: merging a
cyclic-orbit transversal `T` of `doubleBinaryHammingCode r α` (`2 ≤ r`) via `CycleMergeChain`
produces a `(2 * (2 ^ r - 1), 2)_2`-covering sequence. -/
theorem mergedSequence_doubleBinaryHammingCode_isCoveringSequence
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {M r : ℕ} [NeZero M] (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (chain : CycleMergeChain (ZMod 2) M) (hS : mergedSequence chain ≠ [])
    {T : Set (List (ZMod 2))}
    (hTsub : T ⊆ List.ofFn ''
      (doubleBinaryHammingCode r α : Set (Fin ((2 ^ r - 1) * 2) → ZMod 2)))
    (hTorb : ∀ v ∈ doubleBinaryHammingCode r α, ∃ s ∈ T, List.IsRotated s (List.ofFn v))
    (hcov : ∀ c ∈ T, ∃ (i : Fin M) (ℓ : ℕ) (hper : HasPeriod c ℓ) (hℓc : ℓ ≤ c.length),
      chain.extWord i = extendedWord c ℓ ((2 ^ r - 1) * 2) hper.1 hℓc) :
    IsCoveringSequence (mergedSequence chain) ((2 ^ r - 1) * 2) 2 := by
  have hn_pos : 0 < (2 ^ r - 1) * 2 := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2; omega
  exact mergedSequence_isCoveringSequence chain
    (isCoveringSequenceCode_doubleBinaryHammingCode_orbits hr2 hcard hα hTsub hTorb)
    hn_pos hS hcov

private lemma card_fullPeriod_orbits_doubleBinaryHammingCode_mul_le
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2))) [DecidablePred (IsFullPeriod (α := ZMod 2))]
    (hTsub : ∀ c ∈ T, ∃ v ∈ doubleBinaryHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    (T.filter IsFullPeriod).card * (2 ^ (r + 1) - 2) ≤ 2 ^ (2 ^ (r + 1) - 2 * r - 2) := by
  have hN_pos : 0 < (2 ^ r - 1) * 2 := by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2; omega
  have : NeZero ((2 ^ r - 1) * 2) := ⟨hN_pos.ne'⟩
  have hcyc := isCyclicCode_doubleBinaryHammingCode (hα ▸ pow_orderOf_eq_one α)
  have hpow_mem : ∀ {v : Fin ((2 ^ r - 1) * 2) → ZMod 2}, v ∈ doubleBinaryHammingCode r α →
      ∀ k : ℕ, ((cyclicShiftEquiv (ZMod 2) ((2 ^ r - 1) * 2)) ^ k) v ∈
        doubleBinaryHammingCode r α := fun hv k ↦ by
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
  choose witness hwitness_mem hwitness_eq using fun c : T ↦ hTsub c.1 c.2
  let φ : (T.filter IsFullPeriod) × Fin ((2 ^ r - 1) * 2) → doubleBinaryHammingCode r α :=
    fun p ↦ ⟨((cyclicShiftEquiv (ZMod 2) ((2 ^ r - 1) * 2)) ^ (p.2 : ℕ))
      (witness ⟨p.1.1, (Finset.mem_filter.mp p.1.2).1⟩),
      hpow_mem (hwitness_mem ⟨p.1.1, (Finset.mem_filter.mp p.1.2).1⟩) p.2⟩
  have hφ_inj : Function.Injective φ := by
    intro ⟨⟨c₁, hc₁⟩, i₁⟩ ⟨⟨c₂, hc₂⟩, i₂⟩ heq
    have hc₁T : c₁ ∈ T := (Finset.mem_filter.mp hc₁).1
    have hc₂T : c₂ ∈ T := (Finset.mem_filter.mp hc₂).1
    have hvec : ((cyclicShiftEquiv (ZMod 2) ((2 ^ r - 1) * 2)) ^ i₁.1) (witness ⟨c₁, hc₁T⟩) =
        ((cyclicShiftEquiv (ZMod 2) ((2 ^ r - 1) * 2)) ^ i₂.1) (witness ⟨c₂, hc₂T⟩) :=
      congrArg Subtype.val heq
    have hcw₁ : c₁ = List.ofFn (witness ⟨c₁, hc₁T⟩) := hwitness_eq ⟨c₁, hc₁T⟩
    have hcw₂ : c₂ = List.ofFn (witness ⟨c₂, hc₂T⟩) := hwitness_eq ⟨c₂, hc₂T⟩
    have hrot₁ : List.IsRotated (List.ofFn (((cyclicShiftEquiv (ZMod 2)
        ((2 ^ r - 1) * 2)) ^ i₁.1) (witness ⟨c₁, hc₁T⟩))) c₁ := by
      conv_rhs => rw [hcw₁]
      exact list_ofFn_shift_isRotated _ _
    have hrot₂ : List.IsRotated (List.ofFn (((cyclicShiftEquiv (ZMod 2)
        ((2 ^ r - 1) * 2)) ^ i₂.1) (witness ⟨c₂, hc₂T⟩))) c₂ := by
      conv_rhs => rw [hcw₂]
      exact list_ofFn_shift_isRotated _ _
    have hc12 : c₁ = c₂ := hTinj c₁ hc₁T c₂ hc₂T (hrot₁.symm.trans (hvec ▸ hrot₂))
    subst hc12
    have hfull : IsFullPeriod (List.ofFn (witness ⟨c₁, hc₁T⟩)) := by
      rw [← hcw₁]; exact (Finset.mem_filter.mp hc₁).2
    have hi12 : i₁ = i₂ := shift_pow_injective_of_fullPeriod hfull hvec
    subst hi12; rfl
  let _ : Fintype (doubleBinaryHammingCode r α) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective φ hφ_inj
  have hcard_code : Fintype.card (doubleBinaryHammingCode r α) = 2 ^ (2 ^ (r + 1) - 2 * r - 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_doubleBinaryHammingCode (by omega) hcard hα]
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard_code,
    length_doubleBinaryHammingCode (by omega)] at hle
  exact hle

/-- **Example 1 (`CoverCyclic.tex:666-667`, repaired orbit-count bound)**:
for any finite set `T` of pairwise cyclically inequivalent codewords of
`doubleBinaryHammingCode r α` (`2 ≤ r`),
`T.card ≤ 2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) +`
`2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))` (using the repaired degenerated-orbit bound from
`card_degenerated_orbits_doubleBinaryHammingCode_le`; `CoverCyclic.tex:666-667` writes
`2 ^ (2 ^ r - 2 * r - 1) + 2 ^ (2 ^ (r - 1))`, which fails for `r ≥ 5` and omits even-period
degenerated orbits, see `ErrataCounterexamples.lean` and `README.md ## Formalization Notes`). -/
theorem doubleBinaryHammingCode_orbit_count_le
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ doubleBinaryHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    T.card ≤
      2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) +
        2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1)) := by
  classical
  have hN_pos : 0 < 2 ^ (r + 1) - 2 := by
    have h8 : 2 ^ 3 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hfull_div : (T.filter IsFullPeriod).card ≤
      2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) :=
    (Nat.le_div_iff_mul_le hN_pos).mpr
      (card_fullPeriod_orbits_doubleBinaryHammingCode_mul_le hr2 hcard hα T hTsub hTinj)
  have hDeg : (T.filter IsDegenerated).card ≤ 2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1)) :=
    card_degenerated_orbits_doubleBinaryHammingCode_le hr2 hcard hα T hTsub hTinj
  have hpart : (T.filter IsFullPeriod).card + (T.filter IsDegenerated).card = T.card := by
    have hneg : T.filter (fun c ↦ ¬ IsFullPeriod c) = T.filter IsDegenerated := by
      ext c; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hcT, hnf⟩ ↦ ⟨hcT, ?_⟩, fun ⟨hcT, hdeg⟩ ↦ ⟨hcT, fun hfull ↦ hfull.2 hdeg⟩⟩
      obtain ⟨v, _, rfl⟩ := hTsub c hcT
      have hcne : (List.ofFn v) ≠ [] := by
        rw [← List.length_pos_iff, List.length_ofFn, length_doubleBinaryHammingCode (by omega)]
        exact hN_pos
      have hne : InformationTheory.minimalPeriod (List.ofFn v) ≠ (List.ofFn v).length :=
        fun h ↦ hnf ((isFullPeriod_iff_minimalPeriod_eq hcne).mpr h)
      have hle : InformationTheory.minimalPeriod (List.ofFn v) ≤ (List.ofFn v).length :=
        minimalPeriod_le hcne
      exact (isDegenerated_iff_minimalPeriod_lt hcne).mpr (by omega)
    rw [← hneg]
    have hsum := Finset.sum_filter_add_sum_filter_not T IsFullPeriod (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum
  omega

/-- **Example 1 (`CoverCyclic.tex:668-671`, repaired total added extension bits)**: extending
each orbit representative in `T` by `(2 ^ (r + 1) - 2) - 1 = 2 ^ (r + 1) - 3` bits adds at most
`(2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) + 2 ^ (2 ^ r - 2 * r + 3) +`
`2 ^ (2 ^ (r - 1))) * (2 ^ (r + 1) - 3)` bits. -/
theorem doubleBinaryHammingCode_extension_bits_le
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ doubleBinaryHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    T.card * (2 ^ (r + 1) - 3) ≤
      (2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) +
        2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))) * (2 ^ (r + 1) - 3) :=
  Nat.mul_le_mul_right _ (doubleBinaryHammingCode_orbit_count_le hr2 hcard hα T hTsub hTinj)

/-- **Example 1 (`CoverCyclic.tex:668-671`, repaired extended-word total length)**: extending
each length-`(2 ^ (r + 1) - 2)` orbit representative by `2 ^ (r + 1) - 3` bits produces extended
words of length `2 ^ (r + 2) - 5`, with total length at most
`(2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) + 2 ^ (2 ^ r - 2 * r + 3) +`
`2 ^ (2 ^ (r - 1))) * (2 ^ (r + 2) - 5)` (see `README.md ## Formalization Notes`). -/
theorem doubleBinaryHammingCode_extended_length_le
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r : ℕ} (hr2 : 2 ≤ r) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1)
    (T : Finset (List (ZMod 2)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ doubleBinaryHammingCode r α, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂) :
    T.card * (2 ^ (r + 2) - 5) ≤
      (2 ^ (2 ^ (r + 1) - 2 * r - 2) / (2 ^ (r + 1) - 2) +
        2 ^ (2 ^ r - 2 * r + 3) + 2 ^ (2 ^ (r - 1))) * (2 ^ (r + 2) - 5) :=
  Nat.mul_le_mul_right _ (doubleBinaryHammingCode_orbit_count_le hr2 hcard hα T hTsub hTinj)

end ExampleOne

/-! ### Section 5.3: Multi-fold interleaved Hamming codes (Examples 2 and 3) -/

section ExamplesTwoAndThree

/-- **Example 2a (`CoverCyclic.tex:686-689`)**: interleaving `R` copies (`1 ≤ R`) of
`binaryCyclicHammingCode r α` (`2 ≤ r`) yields an `((2 ^ r - 1) * R, (2 ^ r - 1) * R, R)_2`-CSC. -/
theorem isCoveringSequenceCode_interleave_binaryCyclicHammingCode
    {K : Type*} [Field K] [CharP K 2] [Fintype K]
    {r R : ℕ} (hr2 : 2 ≤ r) (hR : 1 ≤ R) {α : Kˣ} (hcard : Fintype.card K = 2 ^ r)
    (hα : orderOf α = 2 ^ r - 1) :
    IsCoveringSequenceCode
      (List.ofFn ''
        (interleaveCode R (binaryCyclicHammingCode r α) : Set (Fin ((2 ^ r - 1) * R) → ZMod 2)))
      ((2 ^ r - 1) * R) ((2 ^ r - 1) * R) R := by
  have : NeZero R := ⟨by omega⟩
  have : NeZero ((2 ^ r - 1) * R) := ⟨by
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    exact Nat.mul_ne_zero (by omega) (by omega)⟩
  have hcyc := isCyclicCode_interleaveCode
    (p := R) (binaryCyclicHammingCode_isCyclicCode (hα ▸ pow_orderOf_eq_one α))
  have hcov : coveringRadius
      (interleaveCode R (binaryCyclicHammingCode r α) :
        Set (Fin ((2 ^ r - 1) * R) → ZMod 2)) ≤ R := by
    rw [coveringRadius_interleaveCode, coveringRadius_binaryCyclicHammingCode hr2 hcard hα, mul_one]
  exact isCoveringSequenceCode_of_isCyclicCode hcyc hcov

/-- **Example 2b (`CoverCyclic.tex:688-690`)**: when `Nat.Coprime r (|F| - 1)` and `2 ≤ r`,
interleaving `R` copies (`1 ≤ R`) of `nonBinaryHammingCode F r (α ^ (|F| - 1))` yields an
`(((q ^ r - 1) / (q - 1)) * R, ((q ^ r - 1) / (q - 1)) * R, R)_q`-CSC over `F`. -/
theorem isCoveringSequenceCode_interleave_nonBinaryHammingCode_pow
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Finite K]
    {r R : ℕ} (hr2 : 2 ≤ r) (hR : 1 ≤ R) (α : Kˣ)
    (hr : Module.finrank F K = r) (hα : orderOf α = Fintype.card F ^ r - 1)
    (hcop : Nat.Coprime r (Fintype.card F - 1)) :
    IsCoveringSequenceCode
      (List.ofFn ''
        (interleaveCode R (nonBinaryHammingCode F r (α ^ (Fintype.card F - 1))) :
          Set (Fin (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R) → F)))
      (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R)
      (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R) R := by
  let q := Fintype.card F; let n := (q ^ r - 1) / (q - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hn_pos : 0 < n := by
    have hpow : q ^ 2 ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr2
    have hsq : q * q ≤ q ^ r := by simpa [sq] using hpow
    have hq_le : q ≤ q * q := Nat.le_mul_self _
    exact Nat.div_pos (by omega) (by omega)
  let _ : NeZero R := ⟨by omega⟩; let _ : NeZero n := ⟨hn_pos.ne'⟩
  let _ : NeZero (n * R) := ⟨Nat.mul_ne_zero hn_pos.ne' (by omega)⟩
  have hbase_csc := isCoveringSequenceCode_nonBinaryHammingCode_pow hr2 α hr hα hcop
  have hbase_cov : coveringRadius
      (nonBinaryHammingCode F r (α ^ (q - 1)) : Set (Fin n → F)) ≤ 1 := by
    have hunion :
        (⋃ c ∈ List.ofFn '' (nonBinaryHammingCode F r (α ^ (q - 1)) : Set (Fin n → F)),
          cyclicTuples c n) =
        (nonBinaryHammingCode F r (α ^ (q - 1)) : Set (Fin n → F)) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop, exists_exists_and_eq_and,
        SetLike.mem_coe, cyclicTuples_ofFn, mem_ofPred_eq]
      refine ⟨?_, fun hw ↦ ⟨w, hw, 0, by simp⟩⟩
      rintro ⟨v, hv, k, rfl⟩
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]; exact isCyclicCode_nonBinaryHammingCode_pow α hα _ ih
    have hcr := hbase_csc.2.2; rwa [hunion] at hcr
  have hcov : coveringRadius
      (interleaveCode R (nonBinaryHammingCode F r (α ^ (q - 1))) : Set (Fin (n * R) → F)) ≤ R := by
    rw [coveringRadius_interleaveCode]
    calc R * coveringRadius (nonBinaryHammingCode F r (α ^ (q - 1)) : Set (Fin n → F))
        ≤ R * 1 := Nat.mul_le_mul_left R hbase_cov
      _ = R := mul_one R
  exact isCoveringSequenceCode_of_isCyclicCode
    (isCyclicCode_interleaveCode (p := R) (isCyclicCode_nonBinaryHammingCode_pow α hα)) hcov

private lemma nat_sub_one_dvd_pow_sub_one (q r : ℕ) (hq : 1 ≤ q) : q - 1 ∣ q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨c, hc⟩; refine ⟨q * c + 1, ?_⟩
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hstep : q ^ (m + 1) - 1 = q * (q ^ m - 1) + (q - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have hqm : q ≤ q * q ^ m := Nat.le_mul_of_pos_right q h1; omega
    rw [hstep, hc]; ring

/-- **Example 3 (`CoverCyclic.tex:693-699`)**: interleaving `R` copies (`1 ≤ R`) of
`nonBinaryHammingCode F r α` (`2 ≤ r`) yields an
`(((q ^ r - 1) / (q - 1)) * R, (q ^ r - 1) * R, R)_q`-CSC over `F`. -/
theorem isCoveringSequenceCode_interleave_nonBinaryHammingCode
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [Finite K]
    {r R : ℕ} (hr2 : 2 ≤ r) (hR : 1 ≤ R)
    [NeZero (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R)]
    (α : Kˣ) (hr : Module.finrank F K = r) (hα : orderOf α = Fintype.card F ^ r - 1) :
    IsCoveringSequenceCode
      (constacyclicCycle (nonBinaryHammingConstacyclicUnit F r α hr) ''
        (interleaveCode R (nonBinaryHammingCode F r α) :
          Set (Fin (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R) → F)))
      (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R)
      ((Fintype.card F ^ r - 1) * R) R := by
  let _ : NeZero R := ⟨by omega⟩
  have hcov : coveringRadius
      (interleaveCode R (nonBinaryHammingCode F r α) :
        Set (Fin (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R) → F)) ≤ R := by
    rw [coveringRadius_interleaveCode, coveringRadius_nonBinaryHammingCode hr2 α hr hα, mul_one]
  have hcsc := isCoveringSequenceCode_of_isConstacyclicCode
    (isConstacyclicCode_interleaveCode (p := R) (isConstacyclicCode_nonBinaryHammingCode α hr)) hcov
  have hlen : orderOf (nonBinaryHammingConstacyclicUnit F r α hr) *
      (((Fintype.card F ^ r - 1) / (Fintype.card F - 1)) * R) =
      (Fintype.card F ^ r - 1) * R := by
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    rw [orderOf_nonBinaryHammingConstacyclicUnit α hr hα, ← mul_assoc,
      mul_comm (Fintype.card F - 1),
      Nat.div_mul_cancel (nat_sub_one_dvd_pow_sub_one (Fintype.card F) r (by omega))]
  rwa [hlen] at hcsc

end ExamplesTwoAndThree

/-! ### Section 5.4: Prime-length cyclic orbit counts and Golay code examples (Examples 4 and 5) -/

section PrimeOrbitsAndGolay

private def cyclicShiftRel {F : Type*} [Field F] {p : ℕ} (C : LinearCode F (Fin p))
    (v w : C) : Prop :=
  ∃ k : ℕ, ((cyclicShiftEquiv F p) ^ k) v.1 = w.1

private lemma cyclicShiftRel_symm {F : Type*} [Field F] {p : ℕ} [NeZero p]
    (C : LinearCode F (Fin p)) {v w : C} (h : cyclicShiftRel C v w) :
    cyclicShiftRel C w v := by
  obtain ⟨k, hk⟩ := h
  have hp : 0 < p := NeZero.pos p
  refine ⟨p - k % p, ?_⟩
  rw [← hk, ← mul_apply_eq_comp, ← pow_add]
  have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
  have hrem : k % p < p := Nat.mod_lt k hp
  have hsum : (p - k % p) + k = (1 + k / p) * p := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm _ p]
    omega
  rw [hsum, mul_comm _ p, pow_mul, cyclicShiftEquiv_pow_self]
  simp

private def cyclicShiftSetoid {F : Type*} [Field F] {p : ℕ} [NeZero p]
    (C : LinearCode F (Fin p)) : Setoid C where
  r := cyclicShiftRel C
  iseqv :=
    ⟨fun _ ↦ ⟨0, by simp⟩,
     cyclicShiftRel_symm C,
     fun ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦ ⟨k₂ + k₁, by rw [pow_add, mul_apply_eq_comp, h1, h2]⟩⟩

private lemma cyclicShiftEquiv_pow_const {F : Type*} [Field F] {p : ℕ}
    (a : F) (k : ℕ) :
    ((cyclicShiftEquiv F p) ^ k) (fun _ : Fin p ↦ a) = fun _ : Fin p ↦ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext i; simp [cyclicShiftEquiv_apply]

private lemma fullPeriod_of_not_const_prime {F : Type*} {p : ℕ}
    (hp : Nat.Prime p) {v : Fin p → F} (hnc : ¬ ∃ a : F, v = fun _ ↦ a) :
    IsFullPeriod (List.ofFn v) := by
  refine isFullPeriod_of_prime_length (by simpa using hp) ?_
  rintro ⟨a, ha⟩
  apply hnc
  refine ⟨a, funext fun i ↦ ?_⟩
  have hi : i.1 < (List.ofFn v).length := by simp
  have hget := congrArg (fun l : List F ↦ l[i.1]?) ha
  simp only [List.getElem?_eq_getElem hi, List.getElem_ofFn,
    List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at hget
  exact hget

/-- **Prime-length cyclic code orbit count (`CoverCyclic.tex:701-712`)**: if `p` is prime,
`C : LinearCode F (Fin p)` over a finite field `F` is cyclic, and the all-ones vector
`fun _ ↦ (1 : F)` lies in `C`, then `p ∣ Nat.card C - Fintype.card F` and any cyclic-orbit
transversal `T` of `C` has cardinality `Fintype.card F + (Nat.card C - Fintype.card F) / p`. -/
theorem card_cyclicOrbits_prime_length {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : Nat.Prime p) {C : LinearCode F (Fin p)}
    (hcyc : IsCyclicCode C) (hone : (fun _ : Fin p ↦ (1 : F)) ∈ C)
    (T : Finset (List F))
    (hTsub : ∀ c ∈ T, ∃ v ∈ C, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂)
    (hTorb : ∀ v ∈ C, ∃ c ∈ T, List.IsRotated c (List.ofFn v)) :
    p ∣ Nat.card C - Fintype.card F ∧
      T.card = Fintype.card F + (Nat.card C - Fintype.card F) / p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype C := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hexC : ∀ c : T, ∃ v : C, c.1 = List.ofFn v.1 := fun c ↦
    let ⟨v, hv, heq⟩ := hTsub c.1 c.2; ⟨⟨v, hv⟩, heq⟩
  choose φC hφC using hexC
  let ψ : T → Quotient (cyclicShiftSetoid C) := fun c ↦ Quotient.mk (cyclicShiftSetoid C) (φC c)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨k, hk⟩ := Quotient.exact heq
      have hrot : List.IsRotated (List.ofFn (φC c₂).1) (List.ofFn (φC c₁).1) := by
        rw [← hk]; exact list_ofFn_shift_isRotated _ _
      rw [← hφC c₁, ← hφC c₂] at hrot
      exact Subtype.ext (hTinj c₁.1 c₁.2 c₂.1 c₂.2 hrot.symm)
    · obtain ⟨v⟩ := q
      obtain ⟨c, hcT, hrot⟩ := hTorb v.1 v.2
      refine ⟨⟨c, hcT⟩, Quotient.sound ?_⟩
      have hcw : c = List.ofFn (φC ⟨c, hcT⟩).1 := hφC ⟨c, hcT⟩
      rw [hcw] at hrot
      have hmem : v.1 ∈ cyclicTuples (List.ofFn (φC ⟨c, hcT⟩).1) p := by
        rw [cyclicTuples_eq_of_isRotated hrot p, cyclicTuples_ofFn]; exact ⟨0, by simp⟩
      rw [cyclicTuples_ofFn] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨k, hk.symm⟩
  have hT_card_quot : T.card = Fintype.card (Quotient (cyclicShiftSetoid C)) := by
    rw [← Fintype.card_coe T]; exact Fintype.card_congr (Equiv.ofBijective ψ hψ_bij)
  let isConstOrb : Quotient (cyclicShiftSetoid C) → Prop :=
    Quotient.lift (fun v : C ↦ ∃ a : F, v.1 = fun _ ↦ a) fun v w ⟨k, hk⟩ ↦ propext
      ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← hk, ha, cyclicShiftEquiv_pow_const]⟩,
       fun ⟨a, ha⟩ ↦ ⟨a, by
         obtain ⟨k', hk'⟩ := cyclicShiftRel_symm C ⟨k, hk⟩
         rw [← hk', ha, cyclicShiftEquiv_pow_const]⟩⟩
  have hconst_card : (Finset.univ.filter isConstOrb).card = Fintype.card F := by
    let emb : F → Quotient (cyclicShiftSetoid C) := fun a ↦ Quotient.mk (cyclicShiftSetoid C)
      ⟨fun _ : Fin p ↦ a, by convert C.smul_mem a hone using 1; ext _; simp⟩
    have hemb_inj : Function.Injective emb := fun a₁ a₂ heq ↦ by
      obtain ⟨k, hk⟩ := Quotient.exact heq
      rw [cyclicShiftEquiv_pow_const] at hk; exact congrFun hk ⟨0, hp.pos⟩
    have himg : Finset.univ.image emb = Finset.univ.filter isConstOrb := by
      ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ ⟨a, rfl⟩, fun hmem ↦ ?_⟩
      obtain ⟨v⟩ := q; obtain ⟨a, ha⟩ := hmem; exact ⟨a, Quotient.sound ⟨0, by simp [ha]⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
  have hfiber_const : ∀ q ∈ Finset.univ.filter isConstOrb,
      (Finset.univ.filter fun v : C ↦ Quotient.mk (cyclicShiftSetoid C) v = q).card = 1 := by
    refine Quotient.ind fun v₀ hq ↦ ?_
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hq).2
    have huniq : (Finset.univ.filter fun v : C ↦
        Quotient.mk (cyclicShiftSetoid C) v = Quotient.mk (cyclicShiftSetoid C) v₀) = {v₀} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
      obtain ⟨k, hk⟩ := cyclicShiftRel_symm C (Quotient.exact heq)
      apply Subtype.ext; rw [← hk, ha, cyclicShiftEquiv_pow_const]
    rw [huniq, Finset.card_singleton]
  have hfiber_nonconst : ∀ q ∈ Finset.univ.filter (fun q ↦ ¬ isConstOrb q),
      (Finset.univ.filter fun v : C ↦ Quotient.mk (cyclicShiftSetoid C) v = q).card = p := by
    refine Quotient.ind fun v₀ hq ↦ ?_
    have hnc : ¬ ∃ a : F, v₀.1 = fun _ ↦ a := (Finset.mem_filter.mp hq).2
    have hinj := shift_pow_injective_of_fullPeriod (fullPeriod_of_not_const_prime hp hnc)
    have hpow_mem : ∀ k : ℕ, ((cyclicShiftEquiv F p) ^ k) v₀.1 ∈ C := fun k ↦ by
      induction k with
      | zero => simp [v₀.2]
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
    let f : Fin p → C := fun k ↦ ⟨((cyclicShiftEquiv F p) ^ k.1) v₀.1, hpow_mem k.1⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ hinj (congrArg Subtype.val h)
    have himg : Finset.univ.image f = Finset.univ.filter (fun v : C ↦
        Quotient.mk (cyclicShiftSetoid C) v = Quotient.mk (cyclicShiftSetoid C) v₀) := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ Quotient.sound (cyclicShiftRel_symm C ⟨k.1, rfl⟩), fun heq ↦ ?_⟩
      obtain ⟨k', hk'⟩ := cyclicShiftRel_symm C (Quotient.exact heq)
      refine ⟨⟨k' % p, Nat.mod_lt k' hp.pos⟩, Subtype.ext ?_⟩
      dsimp [f]; have hdiv := Nat.div_add_mod k' p
      have hk'' :
          ((cyclicShiftEquiv F p) ^ (k' % p)) v₀.1 = ((cyclicShiftEquiv F p) ^ k') v₀.1 := by
        conv_rhs => rw [← hdiv, pow_add, mul_apply_eq_comp, pow_mul,
          cyclicShiftEquiv_pow_self, one_pow]
        rfl
      exact hk''.trans hk'
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsum_C : Fintype.card C = (Finset.univ.filter isConstOrb).card * 1 +
      (Finset.univ.filter (fun q ↦ ¬ isConstOrb q)).card * p := by
    have hfib : Fintype.card C = ∑ q : Quotient (cyclicShiftSetoid C),
        (Finset.univ.filter fun v : C ↦ Quotient.mk (cyclicShiftSetoid C) v = q).card := by
      rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ _
    rw [hfib, ← Finset.sum_filter_add_sum_filter_not Finset.univ isConstOrb,
      Finset.sum_congr rfl hfiber_const, Finset.sum_congr rfl hfiber_nonconst,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hquot_split : (Finset.univ.filter isConstOrb).card +
      (Finset.univ.filter (fun q ↦ ¬ isConstOrb q)).card =
      Fintype.card (Quotient (cyclicShiftSetoid C)) := by
    have hsum := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Quotient (cyclicShiftSetoid C))) isConstOrb (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum; exact hsum
  rw [hconst_card] at hsum_C hquot_split; rw [mul_one] at hsum_C
  have hnonneg : 0 ≤ (Finset.univ.filter (fun q ↦ ¬ isConstOrb q)).card * p := Nat.zero_le _
  have hge : Fintype.card F ≤ Fintype.card C := by linarith [hsum_C, hnonneg]
  have hsub_add : (Fintype.card C - Fintype.card F) + Fintype.card F = Fintype.card C :=
    Nat.sub_add_cancel hge
  refine ⟨⟨(Finset.univ.filter (fun q ↦ ¬ isConstOrb q)).card, by linarith [hsum_C, hsub_add]⟩, ?_⟩
  rw [hT_card_quot, ← hquot_split]
  have hdiv_eq : (Fintype.card C - Fintype.card F) / p =
      (Finset.univ.filter (fun q ↦ ¬ isConstOrb q)).card :=
    Nat.div_eq_of_eq_mul_left hp.pos (by linarith [hsum_C, hsub_add])
  linarith [hsum_C, hquot_split, hsub_add]

private lemma isPerfectCode_of_genPoly_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1) (hdeg : g.natDegree = n - k)
    (hk : k ≤ n) (hvol : Fintype.card F ^ k * hammingBallVolume (Fintype.card F) n t =
      Fintype.card F ^ n)
    (hmin : ∀ c ∈ cyclicCodeOfGenPoly n g, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c) :
    IsPerfectCode (cyclicCodeOfGenPoly n g : Set (Fin n → F)) t := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_, ?_⟩
  · rw [mem_hammingBall] at hy₁ hy₂
    have hd : 2 * t + 1 ≤ hammingDist c₁ c₂ := by
      rw [hammingDist_eq_hammingNorm_sub]
      exact hmin (c₁ - c₂) ((cyclicCodeOfGenPoly n g).sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist c₂ y := by
      simpa [hammingDist_comm y c₂] using hammingDist_triangle c₁ y c₂
    omega
  · let _ : Fintype (cyclicCodeOfGenPoly n g) := Fintype.ofFinite _
    have hcard : Nat.card (cyclicCodeOfGenPoly n g : Set (Fin n → F)) = Fintype.card F ^ k := by
      change Nat.card (cyclicCodeOfGenPoly n g) = Fintype.card F ^ k
      rw [Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := F), finrank_cyclicCodeOfGenPoly hg, hdeg]
      congr 1; omega
    rw [hcard, Fintype.card_fin]; exact hvol

private lemma natCast_two_poly_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, C_0]

private lemma natCast_three_poly_zmod3 : (3 : (ZMod 3)[X]) = 0 := by
  rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, C_0]

private lemma div_pow_mod_sum_base {b : ℕ} (hb : 2 ≤ b) :
    ∀ {n : ℕ} (f : Fin n → ℕ) (_ : ∀ i, f i < b) (i : Fin n),
      ((∑ k : Fin n, f k * b ^ k.1) / b ^ i.1) % b = f i
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, hf, i => by
    have hsplit : ∑ k : Fin (n + 1), f k * b ^ k.1 =
        f 0 + b * ∑ k : Fin n, f k.succ * b ^ k.1 := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    rw [hsplit]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hf 0), zero_add]
      exact div_pow_mod_sum_base hb (fun k ↦ f k.succ) (fun k ↦ hf k.succ) j

/-- Generator polynomial `g₂₃(X) = X^11 + X^9 + X^7 + X^6 + X^5 + X + 1` of the cyclic `[23, 12]_2`
binary Golay code over `ZMod 2`. -/
@[expose] noncomputable def binaryGolayGenPoly : (ZMod 2)[X] :=
  X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X + 1

/-- The cyclic `[23, 12]_2` binary Golay code `cyclicCodeOfGenPoly 23 binaryGolayGenPoly`. -/
@[expose] noncomputable def cyclicBinaryGolayCode : LinearCode (ZMod 2) (Fin 23) :=
  cyclicCodeOfGenPoly 23 binaryGolayGenPoly

private lemma binaryGolayGenPoly_dvd_X_pow_sub_one :
    binaryGolayGenPoly ∣ (X ^ 23 - 1 : (ZMod 2)[X]) := by
  refine ⟨(X + 1) * (X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1), ?_⟩
  dsimp [binaryGolayGenPoly]
  have h2 := natCast_two_poly_zmod2
  have h4 : (4 : (ZMod 2)[X]) = 0 := by rw [show (4 : (ZMod 2)[X]) = 2 * 2 by ring, h2, zero_mul]
  have h6 : (6 : (ZMod 2)[X]) = 0 := by rw [show (6 : (ZMod 2)[X]) = 2 * 3 by ring, h2, zero_mul]
  have h10 : (10 : (ZMod 2)[X]) = 0 := by
    rw [show (10 : (ZMod 2)[X]) = 2 * 5 by ring, h2, zero_mul]
  have hm1 : (-1 : (ZMod 2)[X]) = 1 := by
    rw [show (-1 : (ZMod 2)[X]) = -1 + 2 by rw [h2, add_zero]]; ring
  ring_nf
  simp only [h2, h4, h6, h10, hm1, mul_zero, add_zero]

private lemma binaryGolayGenPoly_natDegree : binaryGolayGenPoly.natDegree = 11 := by
  dsimp [binaryGolayGenPoly]; compute_degree!

/-- `cyclicBinaryGolayCode` is a cyclic linear code. -/
theorem isCyclicCode_cyclicBinaryGolayCode : IsCyclicCode cyclicBinaryGolayCode :=
  isCyclicCode_cyclicCodeOfGenPoly binaryGolayGenPoly_dvd_X_pow_sub_one

/-- `cyclicBinaryGolayCode` has dimension `12`. -/
theorem finrank_cyclicBinaryGolayCode :
    Module.finrank (ZMod 2) cyclicBinaryGolayCode = 12 := by
  rw [cyclicBinaryGolayCode, finrank_cyclicCodeOfGenPoly binaryGolayGenPoly_dvd_X_pow_sub_one,
    binaryGolayGenPoly_natDegree]

private def binaryGolayEncode (a : Fin 12 → ZMod 2) (j : Fin 23) : ZMod 2 :=
  match j.1 with
  | 0 => a 0 | 1 => a 0 + a 1 | 2 => a 1 + a 2 | 3 => a 2 + a 3 | 4 => a 3 + a 4
  | 5 => a 0 + a 4 + a 5 | 6 => a 0 + a 1 + a 5 + a 6 | 7 => a 0 + a 1 + a 2 + a 6 + a 7
  | 8 => a 1 + a 2 + a 3 + a 7 + a 8 | 9 => a 0 + a 2 + a 3 + a 4 + a 8 + a 9
  | 10 => a 1 + a 3 + a 4 + a 5 + a 9 + a 10
  | 11 => a 0 + a 2 + a 4 + a 5 + a 6 + a 10 + a 11
  | 12 => a 1 + a 3 + a 5 + a 6 + a 7 + a 11 | 13 => a 2 + a 4 + a 6 + a 7 + a 8
  | 14 => a 3 + a 5 + a 7 + a 8 + a 9 | 15 => a 4 + a 6 + a 8 + a 9 + a 10
  | 16 => a 5 + a 7 + a 9 + a 10 + a 11 | 17 => a 6 + a 8 + a 10 + a 11
  | 18 => a 7 + a 9 + a 11 | 19 => a 8 + a 10 | 20 => a 9 + a 11 | 21 => a 10 | 22 => a 11
  | _ => 0

private lemma hammingNorm_eq_countP_finRange {α : Type*} [Zero α] [DecidableEq α]
    {n : ℕ} (v : Fin n → α) :
    hammingNorm v = (List.finRange n).countP fun j ↦ decide (v j ≠ 0) := by
  rw [hammingNorm, List.countP_eq_length_filter]; rfl

private def binaryGolayBits (x : ℕ) : Fin 12 → ZMod 2 :=
  fun i ↦ ((x / 2 ^ i.1) % 2 : ℕ)

private def binaryGolayRowMaskNat : ℕ → ℕ
  | 0 => 0b000000000001 | 1 => 0b000000000011 | 2 => 0b000000000110 | 3 => 0b000000001100
  | 4 => 0b000000011000 | 5 => 0b000000110001 | 6 => 0b000001100011 | 7 => 0b000011000111
  | 8 => 0b000110001110 | 9 => 0b001100011101 | 10 => 0b011000111010 | 11 => 0b110001110101
  | 12 => 0b100011101010 | 13 => 0b000111010100 | 14 => 0b001110101000 | 15 => 0b011101010000
  | 16 => 0b111010100000 | 17 => 0b110101000000 | 18 => 0b101010000000 | 19 => 0b010100000000
  | 20 => 0b101000000000 | 21 => 0b010000000000 | 22 => 0b100000000000 | _ => 0

private def binaryGolayRowMask (j : Fin 23) : ℕ :=
  binaryGolayRowMaskNat j.1

private def natPopParity12 (y : ℕ) : ℕ :=
  ((y &&& 1) ^^^ ((y >>> 1) &&& 1) ^^^ ((y >>> 2) &&& 1) ^^^ ((y >>> 3) &&& 1) ^^^
   ((y >>> 4) &&& 1) ^^^ ((y >>> 5) &&& 1) ^^^ ((y >>> 6) &&& 1) ^^^ ((y >>> 7) &&& 1) ^^^
   ((y >>> 8) &&& 1) ^^^ ((y >>> 9) &&& 1) ^^^ ((y >>> 10) &&& 1) ^^^ ((y >>> 11) &&& 1))

private def binaryGolayWeightLoop (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    binaryGolayWeightLoop x j +
      if natPopParity12 (x &&& binaryGolayRowMaskNat j) == 1 then 1 else 0

private def binaryGolayWeightNat (x : ℕ) : ℕ :=
  binaryGolayWeightLoop x 23

private def allRangePow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | start, 0 => p start
  | start, k + 1 => allRangePow2 p start k && allRangePow2 p (start + 2 ^ k) k

private lemma allRangePow2_spec {p : ℕ → Bool} :
    ∀ {k start : ℕ}, allRangePow2 p start k = true → ∀ i < 2 ^ k, p (start + i) = true
  | 0, start, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; simpa [allRangePow2] using h
  | k + 1, start, h, i, hi => by
    simp only [allRangePow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ k
    · exact allRangePow2_spec h.1 i hlt
    · have hge : 2 ^ k ≤ i := Nat.le_of_not_lt hlt
      have hsub : i - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hi; omega
      have h2 := allRangePow2_spec h.2 (i - 2 ^ k) hsub
      rwa [show start + 2 ^ k + (i - 2 ^ k) = start + i by omega] at h2

private lemma golayWeight_block0 :
    allRangePow2 (fun x ↦ decide (x = 0 ∨ 7 ≤ binaryGolayWeightNat x)) 0 9 = true := by decide
private lemma golayWeight_block1 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 512 9 = true := by decide
private lemma golayWeight_block2 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 1024 9 = true := by decide
private lemma golayWeight_block3 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 1536 9 = true := by decide
private lemma golayWeight_block4 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 2048 9 = true := by decide
private lemma golayWeight_block5 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 2560 9 = true := by decide
private lemma golayWeight_block6 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 3072 9 = true := by decide
private lemma golayWeight_block7 :
    allRangePow2 (fun x ↦ decide (7 ≤ binaryGolayWeightNat x)) 3584 9 = true := by decide

private lemma seven_le_binaryGolayWeightNat :
    ∀ x : ℕ, 0 < x → x < 4096 → 7 ≤ binaryGolayWeightNat x := by
  intro x hx0 hxlt
  have hmod : x % 512 < 512 := Nat.mod_lt x (by decide)
  match hq : x / 512 with
  | 0 =>
    have h := allRangePow2_spec golayWeight_block0 (x % 512) hmod
    rw [Nat.zero_add, show x % 512 = x by omega] at h
    exact (of_decide_eq_true h).resolve_left (by omega)
  | 1 =>
    have h := allRangePow2_spec golayWeight_block1 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 512 + x % 512 = x by omega] at h)
  | 2 =>
    have h := allRangePow2_spec golayWeight_block2 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 1024 + x % 512 = x by omega] at h)
  | 3 =>
    have h := allRangePow2_spec golayWeight_block3 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 1536 + x % 512 = x by omega] at h)
  | 4 =>
    have h := allRangePow2_spec golayWeight_block4 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 2048 + x % 512 = x by omega] at h)
  | 5 =>
    have h := allRangePow2_spec golayWeight_block5 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 2560 + x % 512 = x by omega] at h)
  | 6 =>
    have h := allRangePow2_spec golayWeight_block6 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 3072 + x % 512 = x by omega] at h)
  | 7 =>
    have h := allRangePow2_spec golayWeight_block7 (x % 512) hmod
    exact of_decide_eq_true (by rwa [show 3584 + x % 512 = x by omega] at h)
  | n + 8 => omega

private lemma zmod2_val_add (u v : ZMod 2) : (u + v).val = u.val ^^^ v.val := by
  fin_cases u <;> fin_cases v <;> decide

private lemma zmod2_ne_zero_iff (u : ZMod 2) : u ≠ 0 ↔ u.val = 1 := by
  have hlt : u.val < 2 := ZMod.val_lt u
  refine ⟨fun hne ↦ ?_, fun h1 h0 ↦ by rw [h0, ZMod.val_zero] at h1; omega⟩
  have h0 : u.val ≠ 0 := fun hv ↦ hne ((ZMod.val_eq_zero u).mp hv)
  omega

private lemma zmod2_val_and_one (u : ZMod 2) : u.val &&& 1 = u.val := by
  fin_cases u <;> decide

private lemma binaryGolay_rhs_eq (a : Fin 12 → ZMod 2) (r : ℕ) :
    natPopParity12 ((∑ i : Fin 12, (a i).val * 2 ^ i.1) &&& r) =
      (((a 0).val &&& (r &&& 1)) ^^^ ((a 1).val &&& ((r >>> 1) &&& 1)) ^^^
       ((a 2).val &&& ((r >>> 2) &&& 1)) ^^^ ((a 3).val &&& ((r >>> 3) &&& 1)) ^^^
       ((a 4).val &&& ((r >>> 4) &&& 1)) ^^^ ((a 5).val &&& ((r >>> 5) &&& 1)) ^^^
       ((a 6).val &&& ((r >>> 6) &&& 1)) ^^^ ((a 7).val &&& ((r >>> 7) &&& 1)) ^^^
       ((a 8).val &&& ((r >>> 8) &&& 1)) ^^^ ((a 9).val &&& ((r >>> 9) &&& 1)) ^^^
       ((a 10).val &&& ((r >>> 10) &&& 1)) ^^^ ((a 11).val &&& ((r >>> 11) &&& 1))) := by
  let m := ∑ i : Fin 12, (a i).val * 2 ^ i.1
  have hbit : ∀ k : Fin 12, ((m >>> k.1) &&& 1) = (a k).val := fun k ↦ by
    have hdiv := div_pow_mod_sum_base (by decide) (fun i ↦ (a i).val) (fun i ↦ ZMod.val_lt (a i)) k
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hdiv]
  have hbit0 : (m &&& 1) = (a 0).val := by simpa using hbit 0
  have hbit1 : ((m >>> 1) &&& 1) = (a 1).val := by simpa using hbit 1
  have hbit2 : ((m >>> 2) &&& 1) = (a 2).val := by simpa using hbit 2
  have hbit3 : ((m >>> 3) &&& 1) = (a 3).val := by simpa using hbit 3
  have hbit4 : ((m >>> 4) &&& 1) = (a 4).val := by simpa using hbit 4
  have hbit5 : ((m >>> 5) &&& 1) = (a 5).val := by simpa using hbit 5
  have hbit6 : ((m >>> 6) &&& 1) = (a 6).val := by simpa using hbit 6
  have hbit7 : ((m >>> 7) &&& 1) = (a 7).val := by simpa using hbit 7
  have hbit8 : ((m >>> 8) &&& 1) = (a 8).val := by simpa using hbit 8
  have hbit9 : ((m >>> 9) &&& 1) = (a 9).val := by simpa using hbit 9
  have hbit10 : ((m >>> 10) &&& 1) = (a 10).val := by simpa using hbit 10
  have hbit11 : ((m >>> 11) &&& 1) = (a 11).val := by simpa using hbit 11
  have hand_zero : ∀ m r : ℕ, (m &&& r) &&& 1 = (m &&& 1) &&& (r &&& 1) := fun m r ↦
    Nat.eq_of_testBit_eq fun i ↦ by
      simp only [Nat.testBit_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_self]
  have hand_shift : ∀ m r k : ℕ,
      (((m &&& r) >>> k) &&& 1) = ((m >>> k) &&& 1) &&& ((r >>> k) &&& 1) :=
    fun m r k ↦ Nat.eq_of_testBit_eq fun i ↦ by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_assoc, Bool.and_left_comm,
        Bool.and_self]
  change natPopParity12 (m &&& r) = _
  simp only [natPopParity12, hand_zero, hand_shift, hbit0, hbit1, hbit2, hbit3, hbit4, hbit5,
    hbit6, hbit7, hbit8, hbit9, hbit10, hbit11]

private lemma binaryGolay_coord_iff_parity_lt12 (a : Fin 12 → ZMod 2) (j : ℕ) (hj : j < 12) :
    (binaryGolayEncode a ⟨j, by omega⟩ ≠ 0) ↔
      natPopParity12
        ((∑ i : Fin 12, (a i).val * 2 ^ i.1) &&& binaryGolayRowMask ⟨j, by omega⟩) = 1 := by
  rw [zmod2_ne_zero_iff, binaryGolay_rhs_eq]
  interval_cases j <;>
    dsimp only [binaryGolayEncode, binaryGolayRowMask, binaryGolayRowMaskNat] <;>
    simp only [Nat.reduceAnd, Nat.reduceShiftRight, Nat.and_zero, Nat.xor_zero,
      Nat.zero_xor, zmod2_val_and_one, zmod2_val_add]

private lemma binaryGolay_coord_iff_parity_ge12 (a : Fin 12 → ZMod 2) (j : ℕ)
    (hj1 : 12 ≤ j) (hj2 : j < 23) :
    (binaryGolayEncode a ⟨j, hj2⟩ ≠ 0) ↔
      natPopParity12
        ((∑ i : Fin 12, (a i).val * 2 ^ i.1) &&& binaryGolayRowMask ⟨j, hj2⟩) = 1 := by
  rw [zmod2_ne_zero_iff, binaryGolay_rhs_eq]
  interval_cases j <;>
    dsimp only [binaryGolayEncode, binaryGolayRowMask, binaryGolayRowMaskNat] <;>
    simp only [Nat.reduceAnd, Nat.reduceShiftRight, Nat.and_zero, Nat.xor_zero,
      Nat.zero_xor, zmod2_val_and_one, zmod2_val_add]

private lemma binaryGolay_coord_iff_parity (a : Fin 12 → ZMod 2) (j : Fin 23) :
    (binaryGolayEncode a j ≠ 0) ↔
      natPopParity12 ((∑ i : Fin 12, (a i).val * 2 ^ i.1) &&& binaryGolayRowMask j) = 1 := by
  rcases j with ⟨j, hj⟩
  by_cases hj12 : j < 12
  · exact binaryGolay_coord_iff_parity_lt12 a j hj12
  · exact binaryGolay_coord_iff_parity_ge12 a j (by omega) hj

private lemma binaryGolayWeightLoop_eq_countP_range (m : ℕ) :
    ∀ k : ℕ, binaryGolayWeightLoop m k =
      (List.range k).countP fun j ↦ (natPopParity12 (m &&& binaryGolayRowMaskNat j) == 1)
  | 0 => rfl
  | k + 1 => by
    rw [binaryGolayWeightLoop, List.range_succ, List.countP_append,
      binaryGolayWeightLoop_eq_countP_range m k]
    simp [List.countP, List.countP.go]

private lemma binaryGolayWeightNat_eq_countP_beq (m : ℕ) :
    binaryGolayWeightNat m =
      (List.finRange 23).countP fun j ↦ (natPopParity12 (m &&& binaryGolayRowMask j) == 1) := by
  have hmap : ((List.finRange 23).map Fin.val : List ℕ) = List.range 23 := rfl
  rw [binaryGolayWeightNat, binaryGolayWeightLoop_eq_countP_range, ← hmap, List.countP_map]; rfl

private lemma seven_le_hammingNorm_binaryGolayEncode :
    ∀ a : Fin 12 → ZMod 2, a ≠ 0 → 7 ≤ hammingNorm (binaryGolayEncode a) := by
  intro a ha
  let m : ℕ := ∑ i : Fin 12, (a i).val * 2 ^ i.1
  have hm_lt : m < 4096 := by
    have hsum : m ≤ ∑ i : Fin 12, 1 * 2 ^ i.1 := Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_right _ (by have := ZMod.val_lt (a i); omega)
    have hval : (∑ i : Fin 12, 1 * 2 ^ i.1) = 4095 := by decide
    omega
  have hbits : binaryGolayBits m = a := by
    ext i; simp only [binaryGolayBits, m]
    rw [div_pow_mod_sum_base (by decide) (fun k ↦ (a k).val) (fun k ↦ ZMod.val_lt (a k)) i,
      ZMod.natCast_zmod_val]
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0; apply ha; rw [← hbits, show m = 0 by omega]
    ext i; simp [binaryGolayBits]
  have hw := seven_le_binaryGolayWeightNat m hm_pos hm_lt
  rw [hammingNorm_eq_countP_finRange]
  have hcount : ((List.finRange 23).countP fun j ↦ decide (binaryGolayEncode a j ≠ 0)) =
      binaryGolayWeightNat m := by
    rw [binaryGolayWeightNat_eq_countP_beq]; congr 1; ext j
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]; exact binaryGolay_coord_iff_parity a j
  omega

private lemma polyToCodeword_binaryGolay_eq (a : Fin 12 → ZMod 2) :
    polyToCodeword 23 ((∑ i : Fin 12, C (a i) * X ^ i.1) * binaryGolayGenPoly) =
      binaryGolayEncode a := by
  have hsc : ∀ s : Finset (Fin 12), ∀ f : Fin 12 → (ZMod 2)[X], ∀ k : ℕ,
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k; induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]
  have hmul : (∑ i : Fin 12, C (a i) * X ^ i.1) * binaryGolayGenPoly =
      ∑ i : Fin 12, (C (a i) * X ^ (i.1 + 11) + C (a i) * X ^ (i.1 + 9) +
        C (a i) * X ^ (i.1 + 7) + C (a i) * X ^ (i.1 + 6) + C (a i) * X ^ (i.1 + 5) +
        C (a i) * X ^ (i.1 + 1) + C (a i) * X ^ i.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [binaryGolayGenPoly]
    simp only [mul_add, mul_one, mul_assoc, ← pow_add, ← pow_succ]
  ext j
  rw [polyToCodeword_apply, hmul, hsc]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    Nat.zero_add, Nat.reduceAdd, add_zero, coeff_add, coeff_C_mul, coeff_X_pow]
  fin_cases j <;> simp [binaryGolayEncode, add_assoc]

private lemma poly_eq_sum_monomials {F : Type*} [Semiring F] (n : ℕ) {q : F[X]}
    (hq : q.natDegree < n) : q = ∑ i : Fin n, C (q.coeff i.1) * X ^ i.1 := by
  ext k
  have hsc : ∀ s : Finset (Fin n),
      (∑ i ∈ s, C (q.coeff i.1) * X ^ i.1).coeff k =
        ∑ i ∈ s, (C (q.coeff i.1) * X ^ i.1).coeff k := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]
  rw [hsc]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne_i; simp [show k ≠ i.1 from fun h ↦ hne_i (Fin.ext h.symm)]
    · intro hk_mem; exact absurd (Finset.mem_univ _) hk_mem
  · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro i _; simp [show k ≠ i.1 by omega]

/-- `cyclicBinaryGolayCode` is a `3`-perfect `[23, 12, 7]_2` code. -/
theorem isPerfectCode_cyclicBinaryGolayCode :
    IsPerfectCode (cyclicBinaryGolayCode : Set (Fin 23 → ZMod 2)) 3 := by
  refine isPerfectCode_of_genPoly_bound (k := 12) binaryGolayGenPoly_dvd_X_pow_sub_one
    binaryGolayGenPoly_natDegree (by decide)
    (by rw [ZMod.card, hammingBallVolume_def]; decide) fun c hc hc0 ↦ ?_
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hc
  have hg0 : binaryGolayGenPoly ≠ 0 :=
    ne_zero_of_dvd_X_pow_sub_one binaryGolayGenPoly_dvd_X_pow_sub_one
  have hq0 : q ≠ 0 := fun hq0 ↦ hc0 (codewordToPoly_injective (by simp [hq, hq0]))
  have hq_deg : q.natDegree < 12 := by
    have hv := degree_codewordToPoly_lt c
    rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
      Polynomial.natDegree_mul hg0 hq0, binaryGolayGenPoly_natDegree, Nat.cast_lt] at hv; omega
  let a : Fin 12 → ZMod 2 := fun i ↦ q.coeff i.1
  have hq_sum : q = ∑ i : Fin 12, C (a i) * X ^ i.1 := poly_eq_sum_monomials 12 hq_deg
  have ha0 : a ≠ 0 := fun ha0 ↦ hq0 (by rw [hq_sum]; simp [ha0])
  rw [show c = binaryGolayEncode a by
    rw [← polyToCodeword_binaryGolay_eq, ← hq_sum, mul_comm, ← hq, polyToCodeword_codewordToPoly]]
  exact seven_le_hammingNorm_binaryGolayEncode a ha0

/-- `cyclicBinaryGolayCode` has exact covering radius `3`. -/
theorem coveringRadius_cyclicBinaryGolayCode :
    coveringRadius (cyclicBinaryGolayCode : Set (Fin 23 → ZMod 2)) = 3 := by
  let _ : Fintype cyclicBinaryGolayCode := Fintype.ofFinite _
  have hgt1 : 1 < Nat.card cyclicBinaryGolayCode := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_cyclicBinaryGolayCode]; decide
  exact isPerfectCode_cyclicBinaryGolayCode.coveringRadius_eq
    (Set.nontrivial_coe_sort.mp (Finite.one_lt_card_iff_nontrivial.mp hgt1)) (by decide)

/-- **Example 4a (`CoverCyclic.tex:701-702`)**: `cyclicBinaryGolayCode` has `180` cyclic-shift
orbits. -/
theorem card_cyclicOrbits_cyclicBinaryGolayCode (T : Finset (List (ZMod 2)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ cyclicBinaryGolayCode, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂)
    (hTorb : ∀ v ∈ cyclicBinaryGolayCode, ∃ c ∈ T, List.IsRotated c (List.ofFn v)) :
    T.card = 180 := by
  let _ : Fintype cyclicBinaryGolayCode := Fintype.ofFinite _
  have hone : (fun _ : Fin 23 ↦ (1 : ZMod 2)) ∈ cyclicBinaryGolayCode := by
    let a₁ : Fin 12 → ZMod 2 := ![1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]
    have heq : (fun _ : Fin 23 ↦ (1 : ZMod 2)) = binaryGolayEncode a₁ := by
      ext j; fin_cases j <;> decide
    rw [heq, ← polyToCodeword_binaryGolay_eq]
    have hdeg : ((∑ i : Fin 12, C (a₁ i) * X ^ i.1) * binaryGolayGenPoly).degree <
        (23 : WithBot ℕ) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
        Nat.zero_add, Nat.reduceAdd, pow_zero, pow_one, mul_one, add_zero, add_assoc]
      dsimp [a₁, binaryGolayGenPoly]; compute_degree!
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg (dvd_mul_left _ _)
  have hcard : Nat.card cyclicBinaryGolayCode = 2 ^ 12 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      finrank_cyclicBinaryGolayCode]
  have horb := (card_cyclicOrbits_prime_length (by decide : Nat.Prime 23)
    isCyclicCode_cyclicBinaryGolayCode hone T hTsub hTinj hTorb).2
  rw [horb, hcard, ZMod.card]; decide

/-- **Example 4b (`CoverCyclic.tex:702-703`)**: `interleaveCode k cyclicBinaryGolayCode`
(`1 ≤ k`) forms a `(23 * k, 23 * k, 3 * k)_2`-CSC. -/
theorem isCoveringSequenceCode_interleave_cyclicBinaryGolayCode {k : ℕ} (hk : 1 ≤ k) :
    IsCoveringSequenceCode
      (List.ofFn '' (interleaveCode k cyclicBinaryGolayCode : Set (Fin (23 * k) → ZMod 2)))
      (23 * k) (23 * k) (3 * k) := by
  have : NeZero k := ⟨by omega⟩; have : NeZero (23 * k) := ⟨by omega⟩
  exact isCoveringSequenceCode_of_isCyclicCode
    (isCyclicCode_interleaveCode isCyclicCode_cyclicBinaryGolayCode)
    (by rw [coveringRadius_interleaveCode, coveringRadius_cyclicBinaryGolayCode, mul_comm])

/-- Generator polynomial `g₁₁(X) = X^5 + X^4 - X^3 + X^2 - 1` of the cyclic `[11, 6]_3` ternary
Golay code over `ZMod 3`. -/
@[expose] noncomputable def ternaryGolayGenPoly : (ZMod 3)[X] :=
  X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - 1

/-- The cyclic `[11, 6]_3` ternary Golay code `cyclicCodeOfGenPoly 11 ternaryGolayGenPoly`. -/
@[expose] noncomputable def cyclicTernaryGolayCode : LinearCode (ZMod 3) (Fin 11) :=
  cyclicCodeOfGenPoly 11 ternaryGolayGenPoly

private lemma ternaryGolayGenPoly_dvd_X_pow_sub_one :
    ternaryGolayGenPoly ∣ (X ^ 11 - 1 : (ZMod 3)[X]) := by
  refine ⟨(X - 1) * (X ^ 5 - X ^ 3 + X ^ 2 - X - 1), ?_⟩
  dsimp [ternaryGolayGenPoly]
  have h3 := natCast_three_poly_zmod3
  have h6 : (6 : (ZMod 3)[X]) = 0 := by rw [show (6 : (ZMod 3)[X]) = 3 * 2 by ring, h3, zero_mul]
  ring_nf; simp only [h3, h6, mul_zero, add_zero, sub_zero]

private lemma ternaryGolayGenPoly_natDegree : ternaryGolayGenPoly.natDegree = 5 := by
  dsimp [ternaryGolayGenPoly]; compute_degree!

/-- `cyclicTernaryGolayCode` is a cyclic linear code. -/
theorem isCyclicCode_cyclicTernaryGolayCode : IsCyclicCode cyclicTernaryGolayCode :=
  isCyclicCode_cyclicCodeOfGenPoly ternaryGolayGenPoly_dvd_X_pow_sub_one

/-- `cyclicTernaryGolayCode` has dimension `6`. -/
theorem finrank_cyclicTernaryGolayCode :
    Module.finrank (ZMod 3) cyclicTernaryGolayCode = 6 := by
  rw [cyclicTernaryGolayCode, finrank_cyclicCodeOfGenPoly ternaryGolayGenPoly_dvd_X_pow_sub_one,
    ternaryGolayGenPoly_natDegree]

private def ternaryGolayEncode (a : Fin 6 → ZMod 3) : Fin 11 → ZMod 3 :=
  ![-a 0, -a 1, a 0 - a 2, -a 0 + a 1 - a 3, a 0 - a 1 + a 2 - a 4,
    a 0 + a 1 - a 2 + a 3 - a 5, a 1 + a 2 - a 3 + a 4,
    a 2 + a 3 - a 4 + a 5, a 3 + a 4 - a 5, a 4 + a 5, a 5]

private def ternaryGolayTrits (x : ℕ) : Fin 6 → ZMod 3 :=
  fun i ↦ ((x / 3 ^ i.1) % 3 : ℕ)

private def ternaryGolayWeight (x : ℕ) : ℕ :=
  (List.finRange 11).countP fun j ↦ decide (ternaryGolayEncode (ternaryGolayTrits x) j ≠ 0)

private lemma five_le_ternaryGolayWeight :
    ∀ x : ℕ, 0 < x → x < 729 → 5 ≤ ternaryGolayWeight x := by
  have hgrid : ∀ i : Fin 27, ∀ j : Fin 27,
      (27 * i.1 + j.1 = 0 ∨ 5 ≤ ternaryGolayWeight (27 * i.1 + j.1)) := by decide
  intro x hx0 hxlt
  have h := hgrid ⟨x / 27, by omega⟩ ⟨x % 27, Nat.mod_lt x (by decide)⟩
  rw [show 27 * (x / 27) + x % 27 = x from Nat.div_add_mod x 27] at h
  exact h.resolve_left (by omega)

private lemma five_le_hammingNorm_ternaryGolayEncode :
    ∀ a : Fin 6 → ZMod 3, a ≠ 0 → 5 ≤ hammingNorm (ternaryGolayEncode a) := by
  intro a ha
  let m : ℕ := ∑ i : Fin 6, (a i).val * 3 ^ i.1
  have hm_lt : m < 729 := by
    have hsum : m ≤ ∑ i : Fin 6, 2 * 3 ^ i.1 := Finset.sum_le_sum fun i _ ↦
      Nat.mul_le_mul_right _ (by have := ZMod.val_lt (a i); omega)
    have hval : (∑ i : Fin 6, 2 * 3 ^ i.1) = 728 := by decide
    omega
  have htrits : ternaryGolayTrits m = a := by
    ext i; simp only [ternaryGolayTrits, m]
    rw [div_pow_mod_sum_base (by decide) (fun k ↦ (a k).val) (fun k ↦ ZMod.val_lt (a k)) i,
      ZMod.natCast_zmod_val]
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0; apply ha; rw [← htrits, show m = 0 by omega]
    ext i; simp [ternaryGolayTrits]
  have hw := five_le_ternaryGolayWeight m hm_pos hm_lt
  dsimp [ternaryGolayWeight] at hw; rw [htrits] at hw; rw [hammingNorm_eq_countP_finRange]; exact hw

private lemma polyToCodeword_ternaryGolay_eq (a : Fin 6 → ZMod 3) :
    polyToCodeword 11 ((∑ i : Fin 6, C (a i) * X ^ i.1) * ternaryGolayGenPoly) =
      ternaryGolayEncode a := by
  have hsum : ∑ i : Fin 6, C (a i) * X ^ i.1 =
      C (a 0) + C (a 1) * X + C (a 2) * X ^ 2 + C (a 3) * X ^ 3 +
      C (a 4) * X ^ 4 + C (a 5) * X ^ 5 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
      Nat.zero_add, Nat.reduceAdd, pow_zero, pow_one, mul_one, add_zero, add_assoc]; rfl
  ext j; rw [polyToCodeword_apply, hsum, ternaryGolayGenPoly]; ring_nf
  fin_cases j <;> simp [ternaryGolayEncode, coeff_C_mul, coeff_X_pow, coeff_X]

/-- `cyclicTernaryGolayCode` is a `2`-perfect `[11, 6, 5]_3` code. -/
theorem isPerfectCode_cyclicTernaryGolayCode :
    IsPerfectCode (cyclicTernaryGolayCode : Set (Fin 11 → ZMod 3)) 2 := by
  refine isPerfectCode_of_genPoly_bound (k := 6) ternaryGolayGenPoly_dvd_X_pow_sub_one
    ternaryGolayGenPoly_natDegree (by decide)
    (by rw [ZMod.card, hammingBallVolume_def]; decide) fun c hc hc0 ↦ ?_
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hc
  have hg0 : ternaryGolayGenPoly ≠ 0 :=
    ne_zero_of_dvd_X_pow_sub_one ternaryGolayGenPoly_dvd_X_pow_sub_one
  have hq0 : q ≠ 0 := fun hq0 ↦ hc0 (codewordToPoly_injective (by simp [hq, hq0]))
  have hq_deg : q.natDegree < 6 := by
    have hv := degree_codewordToPoly_lt c
    rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
      Polynomial.natDegree_mul hg0 hq0, ternaryGolayGenPoly_natDegree, Nat.cast_lt] at hv; omega
  let a : Fin 6 → ZMod 3 := fun i ↦ q.coeff i.1
  have hq_sum : q = ∑ i : Fin 6, C (a i) * X ^ i.1 := poly_eq_sum_monomials 6 hq_deg
  have ha0 : a ≠ 0 := fun ha0 ↦ hq0 (by rw [hq_sum]; simp [ha0])
  rw [show c = ternaryGolayEncode a by
    rw [← polyToCodeword_ternaryGolay_eq, ← hq_sum, mul_comm, ← hq, polyToCodeword_codewordToPoly]]
  exact five_le_hammingNorm_ternaryGolayEncode a ha0

/-- `cyclicTernaryGolayCode` has exact covering radius `2`. -/
theorem coveringRadius_cyclicTernaryGolayCode :
    coveringRadius (cyclicTernaryGolayCode : Set (Fin 11 → ZMod 3)) = 2 := by
  let _ : Fintype cyclicTernaryGolayCode := Fintype.ofFinite _
  have hgt1 : 1 < Nat.card cyclicTernaryGolayCode := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      finrank_cyclicTernaryGolayCode]; decide
  exact isPerfectCode_cyclicTernaryGolayCode.coveringRadius_eq
    (Set.nontrivial_coe_sort.mp (Finite.one_lt_card_iff_nontrivial.mp hgt1)) (by decide)

/-- **Example 5a (`CoverCyclic.tex:707-708`)**: `cyclicTernaryGolayCode` has `69` cyclic-shift
orbits. -/
theorem card_cyclicOrbits_cyclicTernaryGolayCode (T : Finset (List (ZMod 3)))
    (hTsub : ∀ c ∈ T, ∃ v ∈ cyclicTernaryGolayCode, c = List.ofFn v)
    (hTinj : ∀ c₁ ∈ T, ∀ c₂ ∈ T, List.IsRotated c₁ c₂ → c₁ = c₂)
    (hTorb : ∀ v ∈ cyclicTernaryGolayCode, ∃ c ∈ T, List.IsRotated c (List.ofFn v)) :
    T.card = 69 := by
  let _ : Fintype cyclicTernaryGolayCode := Fintype.ofFinite _
  have hone : (fun _ : Fin 11 ↦ (1 : ZMod 3)) ∈ cyclicTernaryGolayCode := by
    let q : (ZMod 3)[X] := 2 + 2 * X + X ^ 2 + 2 * X ^ 3 + X ^ 5
    have hdeg : (q * ternaryGolayGenPoly).degree < (11 : WithBot ℕ) := by
      dsimp [q, ternaryGolayGenPoly]; compute_degree!
    have hvec : polyToCodeword 11 (q * ternaryGolayGenPoly) = fun _ : Fin 11 ↦ (1 : ZMod 3) := by
      ext j; rw [polyToCodeword_apply]; dsimp [q, ternaryGolayGenPoly]; ring_nf
      fin_cases j <;> simp only [coeff_add, coeff_sub, coeff_neg, coeff_mul_ofNat,
        coeff_ofNat_zero, coeff_ofNat_succ, coeff_X, coeff_X_pow] <;> decide
    rw [← hvec]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg (dvd_mul_left _ _)
  have hcard : Nat.card cyclicTernaryGolayCode = 3 ^ 6 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      finrank_cyclicTernaryGolayCode]
  have horb := (card_cyclicOrbits_prime_length (by decide : Nat.Prime 11)
    isCyclicCode_cyclicTernaryGolayCode hone T hTsub hTinj hTorb).2
  rw [horb, hcard, ZMod.card]; decide

/-- **Example 5b (`CoverCyclic.tex:708-709`)**: `interleaveCode k cyclicTernaryGolayCode`
(`1 ≤ k`) forms an `(11 * k, 11 * k, 2 * k)_3`-CSC. -/
theorem isCoveringSequenceCode_interleave_cyclicTernaryGolayCode {k : ℕ} (hk : 1 ≤ k) :
    IsCoveringSequenceCode
      (List.ofFn '' (interleaveCode k cyclicTernaryGolayCode : Set (Fin (11 * k) → ZMod 3)))
      (11 * k) (11 * k) (2 * k) := by
  have : NeZero k := ⟨by omega⟩; have : NeZero (11 * k) := ⟨by omega⟩
  exact isCoveringSequenceCode_of_isCyclicCode
    (isCyclicCode_interleaveCode isCyclicCode_cyclicTernaryGolayCode)
    (by rw [coveringRadius_interleaveCode, coveringRadius_cyclicTernaryGolayCode, mul_comm])

end PrimeOrbitsAndGolay

/-! ### Section 5.5: Ternary constacyclic quasi-perfect codes and interleaving (Example 6) -/

section ExampleSix

/-- **Example 6a (`CoverCyclic.tex:714-716`)**: for `2 ≤ r`, any `γ : (ZMod 3)ˣ` of multiplicative
order `2` and any `γ`-constacyclic ternary code `C` of length `(3 ^ r - 1) / 2` and covering
radius `≤ 3`, the constacyclic cycles of `C` form a `((3 ^ r - 1) / 2, 3 ^ r - 1, 3)_3`-CSC. -/
theorem isCoveringSequenceCode_ternaryConstacyclic
    {r : ℕ} (_hr2 : 2 ≤ r) [NeZero ((3 ^ r - 1) / 2)]
    {γ : (ZMod 3)ˣ} (hγ : orderOf γ = 2)
    {C : LinearCode (ZMod 3) (Fin ((3 ^ r - 1) / 2))}
    (hconst : IsConstacyclicCode γ C)
    (hcov : coveringRadius (C : Set (Fin ((3 ^ r - 1) / 2) → ZMod 3)) ≤ 3) :
    IsCoveringSequenceCode
      (constacyclicCycle γ '' (C : Set (Fin ((3 ^ r - 1) / 2) → ZMod 3)))
      ((3 ^ r - 1) / 2) (3 ^ r - 1) 3 := by
  have hlen : orderOf γ * ((3 ^ r - 1) / 2) = 3 ^ r - 1 := by
    rw [hγ]; exact Nat.mul_div_cancel' (nat_sub_one_dvd_pow_sub_one 3 r (by decide))
  have hcsc := isCoveringSequenceCode_of_isConstacyclicCode
    (n := (3 ^ r - 1) / 2) (R := 3) hconst hcov
  rwa [hlen] at hcsc

/-- **Example 6b (`CoverCyclic.tex:717`)**: interleaving `k` copies (`1 ≤ k`) of a `γ`-constacyclic
ternary code `C` of length `(3 ^ r - 1) / 2` (`2 ≤ r`, `orderOf γ = 2`) and covering radius `≤ 3`
yields an `(((3 ^ r - 1) / 2) * k, (3 ^ r - 1) * k, 3 * k)_3`-CSC. -/
theorem isCoveringSequenceCode_interleave_ternaryConstacyclic
    {r k : ℕ} (_hr2 : 2 ≤ r) (hk : 1 ≤ k)
    [NeZero (((3 ^ r - 1) / 2) * k)]
    {γ : (ZMod 3)ˣ} (hγ : orderOf γ = 2)
    {C : LinearCode (ZMod 3) (Fin ((3 ^ r - 1) / 2))}
    (hconst : IsConstacyclicCode γ C)
    (hcov : coveringRadius (C : Set (Fin ((3 ^ r - 1) / 2) → ZMod 3)) ≤ 3) :
    IsCoveringSequenceCode
      (constacyclicCycle γ ''
        (interleaveCode k C : Set (Fin (((3 ^ r - 1) / 2) * k) → ZMod 3)))
      (((3 ^ r - 1) / 2) * k) ((3 ^ r - 1) * k) (3 * k) := by
  let _ : NeZero k := ⟨by omega⟩
  have hcov_k : coveringRadius
      (interleaveCode k C : Set (Fin (((3 ^ r - 1) / 2) * k) → ZMod 3)) ≤ 3 * k := by
    rw [coveringRadius_interleaveCode, mul_comm]; exact Nat.mul_le_mul_right k hcov
  have hlen : orderOf γ * (((3 ^ r - 1) / 2) * k) = (3 ^ r - 1) * k := by
    rw [hγ, ← mul_assoc, Nat.mul_div_cancel' (nat_sub_one_dvd_pow_sub_one 3 r (by decide))]
  have hcsc := isCoveringSequenceCode_of_isConstacyclicCode
    (n := ((3 ^ r - 1) / 2) * k) (R := 3 * k)
    (isConstacyclicCode_interleaveCode (p := k) (n := (3 ^ r - 1) / 2) hconst) hcov_k
  rwa [hlen] at hcsc

/-- Concrete `r = 2` (`(3 ^ 2 - 1) / 2 = 4`) non-vacuity witness for Example 6:
`cyclicCodeOfGenPoly 4 (X ^ 2 + X + 2)` over `ZMod 3` is a `[4, 2]_3` negacyclic
(`(-1)`-constacyclic) code with covering radius `≤ 3`, yielding a `(4, 8, 3)_3`-CSC. -/
theorem ternaryNegacyclic_r_two_witness :
    ∃ (C : LinearCode (ZMod 3) (Fin 4)),
      orderOf (-1 : (ZMod 3)ˣ) = 2 ∧
      IsNegacyclicCode C ∧
      IsConstacyclicCode (-1 : (ZMod 3)ˣ) C ∧
      Module.finrank (ZMod 3) C = 2 ∧
      coveringRadius (C : Set (Fin 4 → ZMod 3)) ≤ 3 ∧
      IsCoveringSequenceCode
        (constacyclicCycle (-1 : (ZMod 3)ˣ) ''
          (C : Set (Fin 4 → ZMod 3))) 4 8 3 := by
  let g : (ZMod 3)[X] := X ^ 2 + X + 2
  have hdvd : g ∣ (X ^ 4 - Polynomial.C ((-1 : (ZMod 3)ˣ) : ZMod 3) : (ZMod 3)[X]) := by
    refine ⟨X ^ 2 + 2 * X + 2, ?_⟩
    dsimp [g]
    have h3 := natCast_three_poly_zmod3
    have h6 : (6 : (ZMod 3)[X]) = 0 := by rw [show (6 : (ZMod 3)[X]) = 3 * 2 by ring, h3, zero_mul]
    have h4 : (4 : (ZMod 3)[X]) = 1 := by rw [show (4 : (ZMod 3)[X]) = 1 + 3 by ring, h3, add_zero]
    have hm1 : (-Polynomial.C (-1 : ZMod 3) : (ZMod 3)[X]) = 1 := by rw [← map_neg]; simp
    rw [sub_eq_add_neg, hm1]; ring_nf; simp only [h3, h6, h4, mul_zero, add_zero]
  let C₄ : LinearCode (ZMod 3) (Fin 4) := cyclicCodeOfGenPoly 4 g
  have hconst : IsConstacyclicCode (-1 : (ZMod 3)ˣ) C₄ :=
    isConstacyclicCode_cyclicCodeOfGenPoly hdvd
  have hneg : IsNegacyclicCode C₄ := (isNegacyclicCode_iff_isConstacyclicCode_neg_one C₄).mpr hconst
  have hfin : Module.finrank (ZMod 3) C₄ = 2 := by
    rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hdvd]
    have hdeg : g.natDegree = 2 := by dsimp [g]; compute_degree!
    omega
  have hcov : coveringRadius (C₄ : Set (Fin 4 → ZMod 3)) ≤ 3 := by
    rw [coveringRadius_le_iff ⟨0, C₄.zero_mem⟩]
    have hex : ∀ y : Fin 4 → ZMod 3, ∃ a : Fin 2 → ZMod 3,
        hammingDist ![2 * a 0, a 0 + 2 * a 1, a 0 + a 1, a 1] y ≤ 3 := by decide
    intro y
    obtain ⟨a, ha⟩ := hex y
    refine ⟨![2 * a 0, a 0 + 2 * a 1, a 0 + a 1, a 1], ?_, mem_hammingBall.mpr ha⟩
    let p : (ZMod 3)[X] := (Polynomial.C (a 0) + Polynomial.C (a 1) * X) * g
    have hdeg : p.degree < (4 : WithBot ℕ) := by dsimp [p, g]; compute_degree!
    have hvec : polyToCodeword 4 p = ![2 * a 0, a 0 + 2 * a 1, a 0 + a 1, a 1] := by
      ext j; rw [polyToCodeword_apply]; dsimp [p, g]; ring_nf
      fin_cases j <;> simp [coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    rw [← hvec]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg (dvd_mul_left g _)
  have hord : orderOf (-1 : (ZMod 3)ˣ) = 2 := by
    rw [orderOf_eq_prime (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1) (by decide)]
  let _ : NeZero ((3 ^ 2 - 1) / 2) := ⟨by decide⟩
  exact ⟨C₄, hord, hneg, hconst, hfin, hcov,
    isCoveringSequenceCode_ternaryConstacyclic (r := 2) (by decide) hord hconst hcov⟩

end ExampleSix

end Papers.arxiv_2607_14840

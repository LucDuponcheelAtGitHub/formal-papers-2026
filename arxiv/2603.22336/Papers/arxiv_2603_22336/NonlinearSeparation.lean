module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.MDSDefect
public import Papers.arxiv_2603_22336.Defs

import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Papers.arxiv_2603_22336.SpectralCodes
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Additive Spectral Supports, Dimensional Separation, and Nonlinear Constructions

Formalization of Sections 4.1–4.3 of `arXiv:2603.22336v1` under standard Lean axioms:
1. **Additive (affine) spectral supports**: difference-set identity `S - S = U`
   (`affineSupport_sub_self`), exact cardinality `|S| = q^k` (`affineSupport_card`), uniform
   correction criterion `U ∩ E_{2t} = {0}` (`affineSupport_corrects_uniform_iff`), and equivalence
   between optimizing affine supports and `TauCeti.maxLinearCodeCard`
   (`maxLinearCodeCard_eq_sup_affine`).
2. **Strict dimensional separation**: for odd minimum distance `d = 2 * t + 1`, strict separation
   `TauCeti.maxLinearCodeCard F n (2 * t + 1) < TauCeti.maxHammingCodeCard (Fintype.card F) n
   (2 * t + 1)` (`B_q(n, 2 * t + 1) < A_q(n, 2 * t + 1)`) yields a nonempty Fourier-support quantum
   code correcting all `t`-local phase errors whose logical dimension strictly exceeds that of every
   affine Fourier-support code correcting `t`-local phase errors (`strict_dimensional_separation`).
3. **Explicit binary nonlinear separations**:
   * Length `8`, distance `3` (`t = 1`): `TauCeti.maxLinearCodeCard (ZMod 2) 8 3 = 16` via the
     `[8, 4, 4]_2` extended Hamming code and the sphere-packing bound, together with the 20-element
     nonlinear Julin code `julinCode8` achieving `20 ≤ A_2(8, 3)` and exact `t = 1` phase-error
     correction.
   * Length `16`, distance `6` (`t = 2`): `TauCeti.maxLinearCodeCard (ZMod 2) 16 6 = 128` via the
     `[16, 7, 6]_2` extended BCH code and Griesmer residual-code sphere-packing exclusion of
     `[16, 8, 6]_2`, together with the 256-element nonlinear Nordstrom–Robinson code
     `nordstromRobinson16` constructed as `8` quadratic-form cosets of `RM(1, 4)` achieving
     minimum distance `6`, `256 ≤ A_2(16, 6)`, and exact `t = 2` phase-error correction.

## Main declarations
* `affineSupport_sub_self`, `affineSupport_card`, `affineSupport_corrects_uniform_iff`
* `card_le_maxLinearCodeCard_of_isAffineSupport`, `maxLinearCodeCard_eq_sup_affine`
* `strict_dimensional_separation`
* `maxLinearCodeCard_zmod2_eight_three`, `julinCode8`, `julinCode8_card`,
  `julinCode8_pairwise_dist`, `twenty_le_maxHammingCodeCard_two_eight_three`,
  `julinCode8_corrects_phaseErrorFamily`
* `maxLinearCodeCard_zmod2_sixteen_six`, `nordstromRobinson16`, `nordstromRobinson16_card`,
  `nordstromRobinson16_pairwise_dist`, `two_five_six_le_maxHammingCodeCard_two_sixteen_six`,
  `nordstromRobinson16_corrects_phaseErrorFamily`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`):
  * Section 4.1: `affineSupport_sub_self`, `affineSupport_card`,
    `affineSupport_corrects_uniform_iff`, `card_le_maxLinearCodeCard_of_isAffineSupport`,
    `maxLinearCodeCard_eq_sup_affine`
  * Section 4.2 (Theorem 4.2):
    `strict_dimensional_separation`
  * Section 4.3: `maxLinearCodeCard_zmod2_eight_three`,
    `julinCode8`, `julinCode8_corrects_phaseErrorFamily`,
    `maxLinearCodeCard_zmod2_sixteen_six`, `nordstromRobinson16`,
    `nordstromRobinson16_corrects_phaseErrorFamily`

## Formalization notes
* In Theorem 4.2 (`arXiv:2603.22336v1`), the statement quantifies over general
  `(n, d)` with `t = ⌊(d - 1) / 2⌋`, whereas the proof uses `d = 2 * t + 1` (odd `d`); for even
  `d = 2 * t + 2`, `t`-error phase correction requires distance `2 * t + 1 = d - 1` rather than
  `d` (for instance at `(q, n, d) = (3, 12, 10)` with `t = 4`, `B_3(12, 10) = 3 < 4 ≤ A_3(12, 10)`,
  yet `A_3(12, 9) = B_3(12, 9) = 9`). We formalize the odd-distance theorem `d = 2 * t + 1`
  matching the proof argument.
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators Matrix Pointwise

/-! ### 1. Additive (affine) spectral supports -/

section AffineSupports

private lemma hammingDist_eq_norm_sub {α ι : Type*} [Fintype ι] [AddCommGroup α] [DecidableEq α]
    (x y : ι → α) : hammingDist x y = hammingNorm (x - y) := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]

private lemma linearCode_natCard_eq_pow_finrank {F : Type*} [Field F] [Fintype F] {ι : Type*}
    [Finite ι] (U : TauCeti.LinearCode F ι) :
    Nat.card U = Fintype.card F ^ Module.finrank F U := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := U)]

/-- For an affine support `S = v + U` over a linear code `U ≤ F^n`, its Minkowski difference set
`S - S` equals the underlying linear subspace `U`. -/
theorem affineSupport_sub_self {F : Type*} [Field F] {n : ℕ}
    {S : Finset (Fin n → F)} {v : Fin n → F} {U : TauCeti.LinearCode F (Fin n)}
    (hS : (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u}) :
    ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) = (U : Set (Fin n → F)) := by
  ext z
  rw [Set.mem_sub, hS]
  refine ⟨?_, fun hz ↦ ⟨v + z, ⟨z, hz, rfl⟩, v + 0, ⟨0, U.zero_mem, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
  rw [add_sub_add_left_eq_sub]
  exact U.sub_mem hu₁ hu₂

private lemma affineSupport_card_eq_natCard {F : Type*} [Field F] {n : ℕ}
    {S : Finset (Fin n → F)} {v : Fin n → F} {U : TauCeti.LinearCode F (Fin n)}
    (hS : (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u}) :
    S.card = Nat.card U := by
  have hmem : ∀ u : U, v + u.1 ∈ S := fun u ↦ by
    rw [← Finset.mem_coe, hS]; exact ⟨u.1, u.2, rfl⟩
  let φ : U → S := fun u ↦ ⟨v + u.1, hmem u⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun u₁ u₂ h ↦ Subtype.ext (add_left_cancel (Subtype.ext_iff.mp h)), fun x ↦ ?_⟩
    have hx : x.1 ∈ (S : Set (Fin n → F)) := x.2
    rw [hS] at hx
    rcases hx with ⟨u, hu, hxu⟩
    exact ⟨⟨u, hu⟩, Subtype.ext hxu.symm⟩
  simpa [Nat.card_eq_fintype_card] using (Nat.card_eq_of_bijective φ hbij).symm

/-- Every `k`-dimensional affine support `S = v + U` over a finite field `F` has exact cardinality
`|S| = |F|^k`, where `k = Module.finrank F U`. -/
theorem affineSupport_card {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S : Finset (Fin n → F)} {v : Fin n → F} {U : TauCeti.LinearCode F (Fin n)}
    (hS : (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u}) :
    S.card = Fintype.card F ^ Module.finrank F U := by
  rw [affineSupport_card_eq_natCard hS, linearCode_natCard_eq_pow_finrank]

/-- For an affine support `S = v + U`, exact correction of uniform `t`-local phase errors is
equivalent to the linear-code non-collision identity `U ∩ E_{2t} = {0}`. -/
theorem affineSupport_corrects_uniform_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)} {v : Fin n → F} {U : TauCeti.LinearCode F (Fin n)}
    (hS : (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = v + u}) :
    Corrects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      (U : Set (Fin n → F)) ∩
        (TauCeti.hammingBall (0 : Fin n → F) (2 * t) : Set (Fin n → F)) = {0} := by
  have hne : S.Nonempty := ⟨v + 0, by rw [← Finset.mem_coe, hS]; exact ⟨0, U.zero_mem, rfl⟩⟩
  rw [cor_correction_uniform hne, affineSupport_sub_self hS]

/-- Every affine spectral support `S` with pairwise Hamming distance at least `d` has cardinality
at most `TauCeti.maxLinearCodeCard F n d`. -/
theorem card_le_maxLinearCodeCard_of_isAffineSupport {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n d : ℕ} {S : Finset (Fin n → F)} (hAff : IsAffineSupport S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) :
    S.card ≤ TauCeti.maxLinearCodeCard F n d := by
  classical
  rcases (isAffineSupport_def S).mp hAff with ⟨v, U, hS⟩
  rw [affineSupport_card_eq_natCard hS]
  refine TauCeti.natCard_le_maxLinearCodeCard fun u₁ hu₁ u₂ hu₂ hne ↦ ?_
  have hx₁ : v + u₁ ∈ S := by rw [← Finset.mem_coe, hS]; exact ⟨u₁, hu₁, rfl⟩
  have hx₂ : v + u₂ ∈ S := by rw [← Finset.mem_coe, hS]; exact ⟨u₂, hu₂, rfl⟩
  have hdist : hammingDist (v + u₁) (v + u₂) = hammingDist u₁ u₂ := by
    rw [hammingDist_eq_norm_sub, hammingDist_eq_norm_sub, add_sub_add_left_eq_sub]
  rw [← hdist]
  exact hd (v + u₁) hx₁ (v + u₂) hx₂ fun h ↦ hne (add_left_cancel h)

/-- Optimizing the cardinality of an affine spectral support of minimum distance `d` coincides
with `TauCeti.maxLinearCodeCard F n d`, the maximal size of an `F`-linear code with distance at
least `d`. -/
theorem maxLinearCodeCard_eq_sup_affine (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ)
    [DecidablePred fun S : Finset (Fin n → F) ↦
      IsAffineSupport S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y] :
    TauCeti.maxLinearCodeCard F n d =
      (Finset.univ.filter fun S : Finset (Fin n → F) ↦
        IsAffineSupport S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y).sup Finset.card := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun S hS ↦ ?_)
  · obtain ⟨U, hU_dist, hU_card⟩ := TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard F n d
    let S : Finset (Fin n → F) := (U : Set (Fin n → F)).toFinset
    have hS_set : (S : Set (Fin n → F)) = {x | ∃ u ∈ U, x = 0 + u} := by ext x; simp [S]
    have hAff : IsAffineSupport S := (isAffineSupport_def S).mpr ⟨0, U, hS_set⟩
    have hS_dist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y := fun x hx y hy hne ↦
      hU_dist x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hne
    rw [← hU_card, ← affineSupport_card_eq_natCard hS_set]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hAff, hS_dist⟩)
  · obtain ⟨_, hAff, hd⟩ := Finset.mem_filter.mp hS
    exact card_le_maxLinearCodeCard_of_isAffineSupport hAff hd

end AffineSupports

/-! ### 2. Strict dimensional separation -/

section StrictSeparation

/-- Strict dimensional separation for odd distance `d = 2 * t + 1`: whenever classical nonlinear
packing strictly outperforms linear codes (`B_q(n, 2 * t + 1) < A_q(n, 2 * t + 1)`), there exists a
nonempty Fourier-support code correcting all `t`-local phase errors whose support cardinality
strictly exceeds that of every affine Fourier-support code correcting `t`-local phase errors. -/
theorem strict_dimensional_separation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ}
    (hsep : TauCeti.maxLinearCodeCard F n (2 * t + 1) <
      TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1)) :
    ∃ S : Finset (Fin n → F),
      S.Nonempty ∧
      Corrects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ∧
      ∀ S_aff : Finset (Fin n → F),
        IsAffineSupport S_aff →
        Corrects (fourierSupportCode S_aff)
          (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) →
        S_aff.card < S.card := by
  obtain ⟨C, hC, hcard⟩ :=
    TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard (Fintype.card F) n (2 * t + 1)
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let emb : (Fin n → Fin (Fintype.card F)) ↪ (Fin n → F) :=
    ⟨fun x i ↦ e (x i), fun x y hxy ↦ funext fun i ↦ e.injective (congrFun hxy i)⟩
  let S : Finset (Fin n → F) := C.map emb
  have hScard : S.card = TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) := by
    rw [Finset.card_map, hcard]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hScorr : Corrects (fourierSupportCode S)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) := by
    rw [corrects_uniform_iff_pairwise_dist]
    intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_map.mp hs₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hs₂ with ⟨y, hy, rfl⟩
    have hdist : hammingDist (emb x) (emb y) = hammingDist x y := by
      simp only [hammingDist]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change e (x i) ≠ e (y i) ↔ x i ≠ y i
      exact not_congr e.injective.eq_iff
    rw [hdist]
    exact hC x hx y hy fun h ↦ hne (congrArg emb h)
  refine ⟨S, hSne, hScorr, fun S_aff hAff hAff_corr ↦ ?_⟩
  have hle := card_le_maxLinearCodeCard_of_isAffineSupport hAff
    ((corrects_uniform_iff_pairwise_dist S_aff).mp hAff_corr)
  omega

end StrictSeparation

/-! ### 3. Binary bitmask and systematic linear code helpers -/

section BinaryHelpers

private def maskWord (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.val then 1 else 0

private def wordToFin : {k : ℕ} → (Fin k → ZMod 2) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, u =>
    ⟨(u 0).val + 2 * (wordToFin (Fin.tail u)).val, by
      have hu0 : (u 0).val < 2 := ZMod.val_lt (u 0)
      have htl : (wordToFin (Fin.tail u)).val < 2 ^ k := (wordToFin (Fin.tail u)).isLt
      rw [pow_succ']; omega⟩

private lemma zmod2_eq_ite_beq (x : ZMod 2) :
    (if (x.val == 1) = true then (1 : ZMod 2) else 0) = x := by
  fin_cases x <;> rfl

private lemma maskWord_wordToFin {k : ℕ} (u : Fin k → ZMod 2) :
    maskWord k (wordToFin u).val = u := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hu0 : (u 0).val < 2 := ZMod.val_lt (u 0)
      have hmod : ((u 0).val + 2 * (wordToFin (Fin.tail u)).val) % 2 = (u 0).val := by omega
      simp only [maskWord, Fin.val_zero, wordToFin, Nat.testBit_zero, hmod]
      exact zmod2_eq_ite_beq (u 0)
    · have hu0 : (u 0).val < 2 := ZMod.val_lt (u 0)
      have hdiv : ((u 0).val + 2 * (wordToFin (Fin.tail u)).val) / 2 =
          (wordToFin (Fin.tail u)).val := by omega
      simp only [maskWord, Fin.val_succ, wordToFin, Nat.testBit_succ, hdiv]
      exact congrFun (ih (Fin.tail u)) j

private lemma wordToFin_val_eq_zero_iff {k : ℕ} (u : Fin k → ZMod 2) :
    (wordToFin u).val = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ by rw [← maskWord_wordToFin u, h0]; ext i; simp [maskWord], ?_⟩
  rintro rfl
  by_contra hne
  have hlt : (wordToFin (0 : Fin k → ZMod 2)).val < 2 ^ k := (wordToFin 0).isLt
  rcases Nat.exists_testBit_of_ne_zero hne with ⟨j, hj⟩
  have hjlt : j < k := by
    by_contra hge
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2 ^ j ≤ (wordToFin (0 : Fin k → ZMod 2)).val := Nat.ge_two_pow_of_testBit hj
    omega
  have happ := congrFun (maskWord_wordToFin (0 : Fin k → ZMod 2)) ⟨j, hjlt⟩
  simp [maskWord, hj] at happ

private lemma systematic_generatedBy_card_and_dist {k n d : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hsys : ∀ r i : Fin k, G r (Fin.castLE hk i) = if r = i then 1 else 0)
    (hwt : ∀ m : Fin (2 ^ k), m.val ≠ 0 → d ≤ hammingNorm (maskWord k m.val ᵥ* G)) :
    Nat.card G.generatedBy = 2 ^ k ∧
      ∀ x ∈ G.generatedBy, ∀ y ∈ G.generatedBy, x ≠ y → d ≤ hammingDist x y := by
  have hinj : Function.Injective (fun u : Fin k → ZMod 2 ↦ u ᵥ* G) := by
    intro u₁ u₂ heq; ext i
    have happ := congrFun heq (Fin.castLE hk i)
    simp only [Matrix.vecMul, dotProduct, hsys, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
    exact happ
  have hcard : Nat.card G.generatedBy = 2 ^ k := by
    let φ : (Fin k → ZMod 2) → G.generatedBy := fun u ↦
      ⟨u ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩
    have hbij : Function.Bijective φ :=
      ⟨fun u₁ u₂ h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx; exact ⟨u, rfl⟩⟩
    rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  refine ⟨hcard, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  obtain ⟨u₂, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
  rw [hammingDist_eq_norm_sub, ← Matrix.sub_vecMul]
  have hu_ne : u₁ - u₂ ≠ 0 := fun h0 ↦ hne (by rw [sub_eq_zero.mp h0])
  rw [← maskWord_wordToFin (u₁ - u₂)]
  exact hwt (wordToFin (u₁ - u₂)) ((wordToFin_val_eq_zero_iff _).not.mpr hu_ne)

end BinaryHelpers

/-! ### 4. Example 1: Length 8, distance 3 (`B_2(8, 3) = 16` vs Julin `(8, 20, 3)`) -/

section Example1Julin

private def extHamming8Masks : Fin 4 → ℕ :=
  ![0b11100001, 0b11010010, 0b10110100, 0b01111000]

private def extHamming8Gen : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun r j ↦ maskWord 8 (extHamming8Masks r) j

private lemma extHamming8Gen_sys :
    ∀ r i : Fin 4, extHamming8Gen r (Fin.castLE (by decide : 4 ≤ 8) i) =
      if r = i then 1 else 0 := by decide

private lemma extHamming8Gen_wt :
    ∀ m : Fin 16, m.val ≠ 0 → 4 ≤ hammingNorm (maskWord 4 m.val ᵥ* extHamming8Gen) := by decide

/-- The maximal cardinality of a binary linear code of length `8` and minimum Hamming distance at
least `3` is `TauCeti.maxLinearCodeCard (ZMod 2) 8 3 = 16`. -/
theorem maxLinearCodeCard_zmod2_eight_three :
    TauCeti.maxLinearCodeCard (ZMod 2) 8 3 = 16 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU_dist, hU_card⟩ :=
      TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard (ZMod 2) 8 3
    rw [← hU_card]
    have hsp : (U : Set (Fin 8 → ZMod 2)).Subsingleton ∨
        2 * 1 + 1 ≤ (U : Set (Fin 8 → ZMod 2)).hammingMinDist := by
      rcases (U : Set (Fin 8 → ZMod 2)).subsingleton_or_nontrivial with hsub | hnt
      · exact Or.inl hsub
      · exact Or.inr ((Set.le_hammingMinDist_iff hnt).mpr hU_dist)
    have hbound := TauCeti.sphere_packing_bound hsp
    have hvol : TauCeti.hammingBallVolume 2 8 1 = 9 := by
      rw [TauCeti.hammingBallVolume_def]; decide
    simp only [SetLike.coe_sort_coe, ZMod.card 2, Fintype.card_fin, hvol] at hbound
    have hpow : Nat.card U = 2 ^ Module.finrank (ZMod 2) U := by
      simpa [ZMod.card 2] using linearCode_natCard_eq_pow_finrank U
    have hrk : Module.finrank (ZMod 2) U ≤ 4 := by
      by_contra hgt
      have h32 : 32 ≤ 2 ^ Module.finrank (ZMod 2) U :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 5 ≤ Module.finrank (ZMod 2) U)
      omega
    calc Nat.card U = 2 ^ Module.finrank (ZMod 2) U := hpow
      _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrk
      _ = 16 := rfl
  · obtain ⟨hcard, hdist⟩ := systematic_generatedBy_card_and_dist (by decide : 4 ≤ 8)
      extHamming8Gen extHamming8Gen_sys extHamming8Gen_wt
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← hcard]
    exact TauCeti.natCard_le_maxLinearCodeCard fun x hx y hy hne ↦
      (by decide : 3 ≤ 4).trans (hdist x hx y hy hne)

private def julinMasks : Fin 20 → ℕ :=
  ![0, 27, 28, 35, 45, 54, 69, 78, 82, 104, 113, 134, 137, 149, 170, 176, 195, 216, 228, 255]

private def julinWord (i : Fin 20) : Fin 8 → ZMod 2 := maskWord 8 (julinMasks i)

private lemma julinWord_dist_lt (i : Fin 20) :
    ∀ j : Fin 20, i < j → 3 ≤ hammingDist (julinWord i) (julinWord j) := by
  fin_cases i <;> decide

private lemma julinWord_dist_ne {i j : Fin 20} (hne : i ≠ j) :
    3 ≤ hammingDist (julinWord i) (julinWord j) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact julinWord_dist_lt i j hlt
  · rw [hammingDist_comm]; exact julinWord_dist_lt j i hgt

private lemma julinWord_injective : Function.Injective julinWord := by
  intro i j heq; by_contra hne
  have hd := julinWord_dist_ne hne; rw [heq, hammingDist_self] at hd; omega

/-- Explicit 20-element binary nonlinear Julin code of block length `8` and minimum Hamming
distance `3`. -/
def julinCode8 : Finset (Fin 8 → ZMod 2) :=
  Finset.univ.image julinWord

/-- The nonlinear Julin code `julinCode8` contains exactly `20` codewords. -/
@[simp]
theorem julinCode8_card : julinCode8.card = 20 := by
  unfold julinCode8
  rw [Finset.card_image_of_injective _ julinWord_injective, Finset.card_fin]

/-- Distinct codewords of `julinCode8` have pairwise Hamming distance at least `3`. -/
theorem julinCode8_pairwise_dist :
    ∀ x ∈ julinCode8, ∀ y ∈ julinCode8, x ≠ y → 3 ≤ hammingDist x y := by
  intro x hx y hy hne
  unfold julinCode8 at hx hy
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact julinWord_dist_ne fun hij ↦ hne (congrArg julinWord hij)

/-- Lower bound `20 ≤ A_2(8, 3)` witnessed by `julinCode8`. -/
theorem twenty_le_maxHammingCodeCard_two_eight_three :
    20 ≤ TauCeti.maxHammingCodeCard 2 8 3 := by
  have hle := TauCeti.card_le_maxHammingCodeCard julinCode8_pairwise_dist
    (Fintype.card_fin 8) (ZMod.card 2)
  rwa [julinCode8_card] at hle

/-- The Fourier-support quantum code `fourierSupportCode julinCode8` of logical dimension `20`
exactly corrects all single-qubit phase errors (`t = 1`). -/
theorem julinCode8_corrects_phaseErrorFamily :
    Corrects (fourierSupportCode julinCode8)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)) :=
  (corrects_uniform_iff_pairwise_dist julinCode8).mpr julinCode8_pairwise_dist

end Example1Julin

/-! ### 5. Example 2: Nordstrom–Robinson `(16, 256, 6)` vs `B_2(16, 6) = 128` -/

section Example2NordstromRobinson

private def extBCH16Masks : Fin 7 → ℕ :=
  ![0xe881, 0x3982, 0x7304, 0x8e88, 0x9d10, 0xba20, 0xf440]

private def extBCH16Gen : Matrix (Fin 7) (Fin 16) (ZMod 2) :=
  Matrix.of fun r j ↦ maskWord 16 (extBCH16Masks r) j

private lemma extBCH16Gen_sys :
    ∀ r i : Fin 7, extBCH16Gen r (Fin.castLE (by decide : 7 ≤ 16) i) =
      if r = i then 1 else 0 := by decide

private lemma extBCH16Gen_wt_block (b : Fin 8) :
    ∀ a : Fin 16, a.val + 16 * b.val ≠ 0 →
      6 ≤ hammingNorm (maskWord 7 (a.val + 16 * b.val) ᵥ* extBCH16Gen) := by
  fin_cases b <;> decide

private lemma extBCH16Gen_wt :
    ∀ m : Fin 128, m.val ≠ 0 → 6 ≤ hammingNorm (maskWord 7 m.val ᵥ* extBCH16Gen) := by
  intro m hm
  let a : Fin 16 := ⟨m.val % 16, Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨m.val / 16, by omega⟩
  have heq : a.val + 16 * b.val = m.val := Nat.mod_add_div m.val 16
  rw [← heq] at hm ⊢
  exact extBCH16Gen_wt_block b a hm

/-- The maximal cardinality of a binary linear code of length `16` and minimum Hamming distance at
least `6` is `TauCeti.maxLinearCodeCard (ZMod 2) 16 6 = 128`. -/
theorem maxLinearCodeCard_zmod2_sixteen_six :
    TauCeti.maxLinearCodeCard (ZMod 2) 16 6 = 128 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_dist, hC_card⟩ :=
      TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard (ZMod 2) 16 6
    rw [← hC_card]
    have hpow : Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
      simpa [ZMod.card 2] using linearCode_natCard_eq_pow_finrank C
    have hrk : Module.finrank (ZMod 2) C ≤ 7 := by
      by_contra hgt
      have hk8 : 8 ≤ Module.finrank (ZMod 2) C := by omega
      have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk8; omega
      obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hnt : (C : Set (Fin 16 → ZMod 2)).Nontrivial := ⟨0, C.zero_mem, x₀, hx₀, hx₀0.symm⟩
      have hd6 : 6 ≤ (C : Set (Fin 16 → ZMod 2)).hammingMinDist :=
        (Set.le_hammingMinDist_iff hnt).mpr hC_dist
      have hgr := TauCeti.griesmerBound_le_card hne_bot
      simp only [ZMod.card 2, Fintype.card_fin] at hgr
      have hk_eq : Module.finrank (ZMod 2) C = 8 := by
        by_contra hne8
        have hk9 : 9 ≤ Module.finrank (ZMod 2) C := by omega
        have hgr96 : 17 ≤ TauCeti.griesmerBound 2 9 6 := by
          rw [TauCeti.griesmerBound_def]; decide
        have h17 : 17 ≤ TauCeti.griesmerBound 2 (Module.finrank (ZMod 2) C)
            (C : Set (Fin 16 → ZMod 2)).hammingMinDist :=
          hgr96.trans ((TauCeti.griesmerBound_mono_middle hk9 2 6).trans
            (TauCeti.griesmerBound_mono_right hd6 2 _))
        omega
      have hd_eq : (C : Set (Fin 16 → ZMod 2)).hammingMinDist = 6 := by
        by_contra hne6
        have hd7 : 7 ≤ (C : Set (Fin 16 → ZMod 2)).hammingMinDist := by omega
        have hgr87 : 18 ≤ TauCeti.griesmerBound 2 8 7 := by
          rw [TauCeti.griesmerBound_def]; decide
        have h18 : 18 ≤ TauCeti.griesmerBound 2 8 (C : Set (Fin 16 → ZMod 2)).hammingMinDist :=
          hgr87.trans (TauCeti.griesmerBound_mono_right hd7 2 8)
        rw [hk_eq] at hgr; omega
      have hadd_ne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ hx₀0 (AddSubgroup.mem_bot.mp (hbot ▸ hx₀))
      obtain ⟨c, hc, hc0, hcw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd_ne
      have hcC : c ∈ C := hc
      have hcwC : hammingNorm c = (C : Set (Fin 16 → ZMod 2)).hammingMinDist := hcw
      let R := TauCeti.residualCode C c
      have hR_dim : Module.finrank (ZMod 2) R = 7 := by
        rw [TauCeti.finrank_residualCode hcC hc0 hcwC, hk_eq]
      have hZ_card : Fintype.card ↥(TauCeti.zeroCoords c) = 10 := by
        rw [TauCeti.card_zeroCoords_of_hammingNorm_eq hcwC, Fintype.card_fin, hd_eq]
      have hR_dist : 2 * 1 + 1 ≤ (R : Set (↥(TauCeti.zeroCoords c) → ZMod 2)).hammingMinDist := by
        have hge := TauCeti.ceilDiv_hammingMinDist_le_hammingMinDist_residualCode hcC hc0 hcwC
          (by omega : 2 ≤ Module.finrank (ZMod 2) C)
        simpa [ZMod.card 2, hd_eq] using hge
      have hR_card : Nat.card R = 128 := by
        have hpowR := linearCode_natCard_eq_pow_finrank R
        rw [ZMod.card 2, hR_dim] at hpowR; exact hpowR
      have hsp := TauCeti.sphere_packing_bound
        (C := (R : Set (↥(TauCeti.zeroCoords c) → ZMod 2))) (t := 1) (Or.inr hR_dist)
      have hvol10 : TauCeti.hammingBallVolume 2 10 1 = 11 := by
        rw [TauCeti.hammingBallVolume_def]; decide
      simp only [SetLike.coe_sort_coe, ZMod.card 2, hZ_card, hR_card, hvol10] at hsp
      omega
    calc Nat.card C = 2 ^ Module.finrank (ZMod 2) C := hpow
      _ ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrk
      _ = 128 := rfl
  · obtain ⟨hcard, hdist⟩ := systematic_generatedBy_card_and_dist (by decide : 7 ≤ 16)
      extBCH16Gen extBCH16Gen_sys extBCH16Gen_wt
    rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← hcard]
    exact TauCeti.natCard_le_maxLinearCodeCard hdist

/-- Multiplication in `𝔽_8 = 𝔽_2[t] / (t^3 + t + 1)` encoded on `0..7`. -/
private def gf8Mul (a b : ℕ) : ℕ :=
  let p0 := (if b.testBit 0 then a else 0) ^^^
            (if b.testBit 1 then a <<< 1 else 0) ^^^
            (if b.testBit 2 then a <<< 2 else 0)
  let p1 := if p0.testBit 4 then p0 ^^^ (0b1011 <<< 1) else p0
  let p2 := if p1.testBit 3 then p1 ^^^ 0b1011 else p1
  p2 &&& 7

/-- Field trace `Tr_{𝔽_8 / 𝔽_2}(a) = a + a^2 + a^4` in `ZMod 2`. -/
private def gf8Trace (a : ℕ) : ZMod 2 :=
  let a2 := gf8Mul a a
  let a4 := gf8Mul a2 a2
  if (a ^^^ a2 ^^^ a4).testBit 0 then 1 else 0

/-- Kerdock quadratic-form coset leader `Q_η(x, y) = Tr((η x)^3) + y Tr(η x)` on
`𝔽_8 × 𝔽_2 ≃ Fin 16`. -/
private def nrLeader (η : Fin 8) (k : Fin 16) : ZMod 2 :=
  let x := k.val &&& 7
  let y : ZMod 2 := if k.val.testBit 3 then 1 else 0
  let z := gf8Mul η.val x
  let z3 := gf8Mul (gf8Mul z z) z
  gf8Trace z3 + y * gf8Trace z

/-- First-order Reed–Muller codeword `RM(1, 4)` indexed by `u : Fin 32`. -/
private def rm14Word (u : Fin 32) (k : Fin 16) : ZMod 2 :=
  (if u.val.testBit 0 && k.val.testBit 0 then 1 else 0) +
  (if u.val.testBit 1 && k.val.testBit 1 then 1 else 0) +
  (if u.val.testBit 2 && k.val.testBit 2 then 1 else 0) +
  (if u.val.testBit 3 && k.val.testBit 3 then 1 else 0) +
  (if u.val.testBit 4 then 1 else 0)

private def xorFin32 (u v : Fin 32) : Fin 32 :=
  ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow (n := 5) u.isLt v.isLt⟩

private lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n ↦ n.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private lemma zmod2_ite_and_sub (a b i : ℕ) (c : Bool) :
    (if a.testBit i && c then (1 : ZMod 2) else 0) -
      (if b.testBit i && c then (1 : ZMod 2) else 0) =
      if (a ^^^ b).testBit i && c then 1 else 0 := by
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c <;> decide

private lemma rm14Word_sub (u v : Fin 32) :
    rm14Word u - rm14Word v = rm14Word (xorFin32 u v) := by
  ext k
  have h4 := zmod2_ite_and_sub u.val v.val 4 true
  simp only [Bool.and_true] at h4
  calc rm14Word u k - rm14Word v k
      = ((if u.val.testBit 0 && k.val.testBit 0 then 1 else 0) -
          (if v.val.testBit 0 && k.val.testBit 0 then 1 else 0)) +
        ((if u.val.testBit 1 && k.val.testBit 1 then 1 else 0) -
          (if v.val.testBit 1 && k.val.testBit 1 then 1 else 0)) +
        ((if u.val.testBit 2 && k.val.testBit 2 then 1 else 0) -
          (if v.val.testBit 2 && k.val.testBit 2 then 1 else 0)) +
        ((if u.val.testBit 3 && k.val.testBit 3 then 1 else 0) -
          (if v.val.testBit 3 && k.val.testBit 3 then 1 else 0)) +
        ((if u.val.testBit 4 then 1 else 0) -
          (if v.val.testBit 4 then 1 else 0)) := by unfold rm14Word; ring
    _ = rm14Word (xorFin32 u v) k := by
        rw [zmod2_ite_and_sub, zmod2_ite_and_sub, zmod2_ite_and_sub, zmod2_ite_and_sub, h4]
        rfl

private lemma rm14Word_wt :
    ∀ w : Fin 32, w.val ≠ 0 → 8 ≤ hammingNorm (rm14Word w) := by decide

private lemma nr_inter_coset_wt (e₁ e₂ : Fin 8) (hlt : e₁ < e₂) :
    ∀ w : Fin 32, 6 ≤ hammingNorm (nrLeader e₁ - nrLeader e₂ + rm14Word w) := by
  fin_cases e₁ <;> fin_cases e₂ <;> first | omega | decide

private def nrWord (p : Fin 8 × Fin 32) : Fin 16 → ZMod 2 := nrLeader p.1 + rm14Word p.2

private lemma nrWord_dist_ne {p q : Fin 8 × Fin 32} (hne : p ≠ q) :
    6 ≤ hammingDist (nrWord p) (nrWord q) := by
  rcases p with ⟨e₁, u⟩
  rcases q with ⟨e₂, v⟩
  by_cases he : e₁ = e₂
  · subst he
    have huv : u ≠ v := fun h ↦ hne (congrArg (Prod.mk e₁) h)
    have hxor_ne : (xorFin32 u v).val ≠ 0 :=
      fun h0 ↦ huv (Fin.ext (nat_eq_of_xor_eq_zero h0))
    have hsub : nrWord (e₁, u) - nrWord (e₁, v) = rm14Word (xorFin32 u v) :=
      (add_sub_add_left_eq_sub _ _ _).trans (rm14Word_sub u v)
    rw [hammingDist_eq_norm_sub, hsub]
    exact (by decide : 6 ≤ 8).trans (rm14Word_wt (xorFin32 u v) hxor_ne)
  · rcases lt_or_gt_of_ne he with hlt | hgt
    · have hsub : nrWord (e₁, u) - nrWord (e₂, v) =
          nrLeader e₁ - nrLeader e₂ + rm14Word (xorFin32 u v) := by
        rw [nrWord, nrWord, add_sub_add_comm, rm14Word_sub]
      rw [hammingDist_eq_norm_sub, hsub]
      exact nr_inter_coset_wt e₁ e₂ hlt (xorFin32 u v)
    · rw [hammingDist_comm]
      have hsub : nrWord (e₂, v) - nrWord (e₁, u) =
          nrLeader e₂ - nrLeader e₁ + rm14Word (xorFin32 v u) := by
        rw [nrWord, nrWord, add_sub_add_comm, rm14Word_sub]
      rw [hammingDist_eq_norm_sub, hsub]
      exact nr_inter_coset_wt e₂ e₁ hgt (xorFin32 v u)

private lemma nrWord_injective : Function.Injective nrWord := by
  intro p q heq; by_contra hne
  have hd := nrWord_dist_ne hne; rw [heq, hammingDist_self] at hd; omega

/-- Explicit 256-element binary nonlinear Nordstrom–Robinson `(16, 256, 6)` code, constructed as
the union of `8` Kerdock quadratic-form cosets of `RM(1, 4)` inside `Fin 16 → ZMod 2`. -/
def nordstromRobinson16 : Finset (Fin 16 → ZMod 2) :=
  Finset.univ.image nrWord

/-- The Nordstrom–Robinson code `nordstromRobinson16` has exact cardinality `256`. -/
@[simp]
theorem nordstromRobinson16_card : nordstromRobinson16.card = 256 := by
  unfold nordstromRobinson16
  rw [Finset.card_image_of_injective _ nrWord_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Distinct codewords of `nordstromRobinson16` have pairwise Hamming distance at least `6`. -/
theorem nordstromRobinson16_pairwise_dist :
    ∀ x ∈ nordstromRobinson16, ∀ y ∈ nordstromRobinson16, x ≠ y → 6 ≤ hammingDist x y := by
  intro x hx y hy hne
  unfold nordstromRobinson16 at hx hy
  rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
  exact nrWord_dist_ne fun hpq ↦ hne (congrArg nrWord hpq)

/-- Distinct codewords of `nordstromRobinson16` have pairwise Hamming distance at least `5 = 2*2+1`
(required for `t = 2` phase-error correction). -/
theorem nordstromRobinson16_pairwise_dist_five :
    ∀ x ∈ nordstromRobinson16, ∀ y ∈ nordstromRobinson16, x ≠ y → 5 ≤ hammingDist x y :=
  fun x hx y hy hne ↦ (by decide : 5 ≤ 6).trans (nordstromRobinson16_pairwise_dist x hx y hy hne)

/-- Lower bound `256 ≤ A_2(16, 6)` witnessed by `nordstromRobinson16`. -/
theorem two_five_six_le_maxHammingCodeCard_two_sixteen_six :
    256 ≤ TauCeti.maxHammingCodeCard 2 16 6 := by
  have hle := TauCeti.card_le_maxHammingCodeCard nordstromRobinson16_pairwise_dist
    (Fintype.card_fin 16) (ZMod.card 2)
  rwa [nordstromRobinson16_card] at hle

/-- The Fourier-support quantum code `fourierSupportCode nordstromRobinson16` of logical dimension
`256` exactly corrects all two-qubit phase errors (`t = 2`). -/
theorem nordstromRobinson16_corrects_phaseErrorFamily :
    Corrects (fourierSupportCode nordstromRobinson16)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 16 → ZMod 2) 2)) :=
  (corrects_uniform_iff_pairwise_dist nordstromRobinson16).mpr
    nordstromRobinson16_pairwise_dist_five

end Example2NordstromRobinson

end Papers.arxiv_2603_22336

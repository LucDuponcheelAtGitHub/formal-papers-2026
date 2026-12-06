module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.CompactGroup

/-!
# Arıkan's Polar Butterfly, Bit-Reversal Permutation, and Measurable Automorphism

This module formalizes the binary index equivalences, bit-reversal permutation `B_N`,
Arıkan's recursive butterfly polar transform `polarTransform` (Equation (7)) on an
additive abelian group `Y`, its measurable automorphism realization `polarTransformEquiv` on
compact-like topological Borel groups, and the MSB-first binary indexing `bitsOfFin`.

## Main declarations

- `Papers.arxiv_2610_32760.splitEquiv`, `Papers.arxiv_2610_32760.pairEquiv`,
  `Papers.arxiv_2610_32760.halfSumEquiv`, `Papers.arxiv_2610_32760.bitRevPerm`:
  binary-power index equivalences and the bit-reversal permutation `B_N` on `Fin (2 ^ n)`.
- `Papers.arxiv_2610_32760.polarTransform`: recursive butterfly transform on `Fin (2 ^ n) → Y`.
- `Papers.arxiv_2610_32760.sumPairEquiv`, `Papers.arxiv_2610_32760.pairPiMeasurableEquiv`,
  `Papers.arxiv_2610_32760.polarTransformEquiv`: measurable group automorphism of
  `Fin (2 ^ n) → Y` induced by Arıkan's polar transform.
- `Papers.arxiv_2610_32760.bitsOfFin`: MSB-first binary indexing `Fin (2 ^ n) ≃ (Fin n → Bool)`
  matching the binary channel tree order.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Sections III–V:
- Recursive butterfly transform (Equation (7)):
  `Papers.arxiv_2610_32760.polarTransform`, `Papers.arxiv_2610_32760.polarTransformEquiv`.
- MSB-first subchannel indexing `i ↔ b^n`: `Papers.arxiv_2610_32760.bitsOfFin`.
-/

public section

open MeasureTheory InformationTheory

namespace Papers.arxiv_2610_32760

universe v

section BitReversalAndButterfly

/-- Equivalence splitting `Fin (2 ^ (n + 1))` into high bit `Fin 2` and low `n`-bit index
`Fin (2 ^ n)` via `(q, r) ↦ q * 2^n + r`. -/
@[expose, nolint defsWithUnderscore]
def splitEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨p.1.1 * 2 ^ n + p.2.1, by
    have hq : p.1.1 ≤ 1 := Nat.lt_succ_iff.mp p.1.2
    have hmul : p.1.1 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hq
    rw [one_mul] at hmul
    have hr : p.2.1 < 2 ^ n := p.2.2
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega⟩
  invFun k := (⟨k.1 / 2 ^ n, by
    have hk : k.1 < 2 ^ (n + 1) := k.2
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    exact Nat.div_lt_of_lt_mul (hpow ▸ hk)⟩,
    ⟨k.1 % 2 ^ n, Nat.mod_lt k.1 (Nat.two_pow_pos n)⟩)
  left_inv p := by
    dsimp only
    ext
    · dsimp only
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    dsimp only
    ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.1 (2 ^ n)

@[simp]
theorem splitEquiv_apply (n : ℕ) (p : Fin 2 × Fin (2 ^ n)) :
    (splitEquiv n p).1 = p.1.1 * 2 ^ n + p.2.1 := rfl

/-- Equivalence pairing `Fin (2 ^ n) × Fin 2` into adjacent elements `2 * j + q` of
`Fin (2 ^ (n + 1))`. -/
@[expose, nolint defsWithUnderscore]
def pairEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by
    have hj : p.1.1 < 2 ^ n := p.1.2
    have hq : p.2.1 < 2 := p.2.2
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega⟩
  invFun k := (⟨k.1 / 2, by
    have hk : k.1 < 2 ^ (n + 1) := k.2
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega⟩, ⟨k.1 % 2, Nat.mod_lt k.1 (by norm_num)⟩)
  left_inv p := by
    dsimp only
    ext
    · dsimp only
      omega
    · dsimp only
      omega
  right_inv k := by
    dsimp only
    ext
    dsimp only
    omega

@[simp]
theorem pairEquiv_apply (n : ℕ) (p : Fin (2 ^ n) × Fin 2) :
    (pairEquiv n p).1 = 2 * p.1.1 + p.2.1 := rfl

/-- Equivalence splitting `Fin (2 ^ n) ⊕ Fin (2 ^ n)` into the lower and upper halves of
`Fin (2 ^ (n + 1))`. -/
@[expose, nolint defsWithUnderscore]
def halfSumEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun
    | .inl r => ⟨r.1, by
        have hr : r.1 < 2 ^ n := r.2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega⟩
    | .inr r => ⟨2 ^ n + r.1, by
        have hr : r.1 < 2 ^ n := r.2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega⟩
  invFun i :=
    if h : i.1 < 2 ^ n then .inl ⟨i.1, h⟩
    else .inr ⟨i.1 - 2 ^ n, by
      have hi : i.1 < 2 ^ (n + 1) := i.2
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega⟩
  left_inv x := by
    cases x with
    | inl r =>
      simp only [r.2, ↓reduceDIte]
    | inr r =>
      have hnot : ¬(2 ^ n + r.1 < 2 ^ n) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp only
      omega
  right_inv i := by
    by_cases h : i.1 < 2 ^ n
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

@[simp]
theorem halfSumEquiv_inl (n : ℕ) (r : Fin (2 ^ n)) :
    (halfSumEquiv n (.inl r)).1 = r.1 := rfl

@[simp]
theorem halfSumEquiv_inr (n : ℕ) (r : Fin (2 ^ n)) :
    (halfSumEquiv n (.inr r)).1 = 2 ^ n + r.1 := rfl

/-- The bit-reversal permutation `B_N` on `Fin (2 ^ n)` (`N = 2^n`). -/
@[expose, nolint defsWithUnderscore]
def bitRevPerm : (n : ℕ) → Equiv.Perm (Fin (2 ^ n))
  | 0 => Equiv.refl _
  | n + 1 =>
      (splitEquiv n).symm.trans
        ((Equiv.prodComm _ _).trans
          ((Equiv.prodCongr (bitRevPerm n) (Equiv.refl _)).trans (pairEquiv n)))

theorem bitRevPerm_zero (i : Fin (2 ^ 0)) : bitRevPerm 0 i = i := rfl

theorem bitRevPerm_splitEquiv (n : ℕ) (q : Fin 2) (r : Fin (2 ^ n)) :
    bitRevPerm (n + 1) (splitEquiv n (q, r)) = pairEquiv n (bitRevPerm n r, q) := by
  simp [bitRevPerm]

/-- Arıkan's recursive polar transform `U^N = Y^N B_N [[1, 0], [1, 1]]^{\otimes n}`
(Equation (7)) on an additive abelian group `Y`. -/
@[expose, nolint defsWithUnderscore]
def polarTransform {Y : Type*} [AddCommGroup Y] :
    (n : ℕ) → (Fin (2 ^ n) → Y) → (Fin (2 ^ n) → Y)
  | 0, y => y
  | n + 1, y => fun i ↦
      if h : i.1 < 2 ^ n then
        polarTransform n (fun j ↦ y (pairEquiv n (j, 0)) + y (pairEquiv n (j, 1))) ⟨i.1, h⟩
      else
        polarTransform n (fun j ↦ y (pairEquiv n (j, 1))) ⟨i.1 - 2 ^ n, by
          have hi : i.1 < 2 ^ (n + 1) := i.2
          have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega⟩

theorem polarTransform_zero {Y : Type*} [AddCommGroup Y] (y : Fin (2 ^ 0) → Y) :
    polarTransform 0 y = y := rfl

theorem polarTransform_succ_left {Y : Type*} [AddCommGroup Y] {n : ℕ}
    (y : Fin (2 ^ (n + 1)) → Y) (r : Fin (2 ^ n)) :
    polarTransform (n + 1) y (halfSumEquiv n (.inl r)) =
      polarTransform n (fun j ↦ y (pairEquiv n (j, 0)) + y (pairEquiv n (j, 1))) r := by
  simp [polarTransform, halfSumEquiv, r.2]

theorem polarTransform_succ_right {Y : Type*} [AddCommGroup Y] {n : ℕ}
    (y : Fin (2 ^ (n + 1)) → Y) (r : Fin (2 ^ n)) :
    polarTransform (n + 1) y (halfSumEquiv n (.inr r)) =
      polarTransform n (fun j ↦ y (pairEquiv n (j, 1))) r := by
  have hnot : ¬(2 ^ n + r.1 < 2 ^ n) := by omega
  simp only [polarTransform.eq_2, halfSumEquiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hr : (⟨2 ^ n + r.1 - 2 ^ n, by
      have hi : 2 ^ n + r.1 < 2 ^ (n + 1) := by
        have hr2 : r.1 < 2 ^ n := r.2
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega⟩ : Fin (2 ^ n)) = r := by
    apply Fin.ext
    change 2 ^ n + r.1 - 2 ^ n = r.1
    omega
  rw [hr]

end BitReversalAndButterfly

section PolarMeasurableEquiv

/-- Equivalence splitting `Fin (2 ^ n) ⊕ Fin (2 ^ n)` into even (`2j`) and odd (`2j + 1`) indices
of `Fin (2 ^ (n + 1))`. -/
@[expose, nolint defsWithUnderscore]
def sumPairEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun
    | .inl j => pairEquiv n (j, 0)
    | .inr j => pairEquiv n (j, 1)
  invFun k :=
    let p := (pairEquiv n).symm k
    if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv x := by
    cases x with
    | inl j => simp
    | inr j => simp
  right_inv k := by
    dsimp only
    split_ifs with h
    · have hp : (pairEquiv n).symm k = (((pairEquiv n).symm k).1, 0) := by
        ext <;> simp [h]
      conv_rhs => rw [← (pairEquiv n).apply_symm_apply k, hp]
    · have h1 : ((pairEquiv n).symm k).2 = 1 := by
        have hlt := ((pairEquiv n).symm k).2.2
        ext
        simp only [Fin.val_one]
        have hne : ((pairEquiv n).symm k).2.1 ≠ 0 := fun h0 ↦ h (Fin.ext h0)
        omega
      have hp : (pairEquiv n).symm k = (((pairEquiv n).symm k).1, 1) := by
        ext <;> simp [h1]
      conv_rhs => rw [← (pairEquiv n).apply_symm_apply k, hp]

@[simp]
theorem sumPairEquiv_inl (n : ℕ) (j : Fin (2 ^ n)) :
    sumPairEquiv n (.inl j) = pairEquiv n (j, 0) := rfl

@[simp]
theorem sumPairEquiv_inr (n : ℕ) (j : Fin (2 ^ n)) :
    sumPairEquiv n (.inr j) = pairEquiv n (j, 1) := rfl

/-- Measurable equivalence splitting `Fin (2 ^ (n + 1)) → α` into adjacent pairs
`j ↦ (f (2j), f (2j + 1))`. -/
@[expose, nolint defsWithUnderscore]
def pairPiMeasurableEquiv (α : Type*) [MeasurableSpace α] (n : ℕ) :
    (Fin (2 ^ (n + 1)) → α) ≃ᵐ (Fin (2 ^ n) → α × α) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ (n + 1)) ↦ α) (sumPairEquiv n)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ α)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow α α (Fin (2 ^ n))).symm))

@[simp]
theorem pairPiMeasurableEquiv_apply {α : Type*} [MeasurableSpace α] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → α) (j : Fin (2 ^ n)) :
    pairPiMeasurableEquiv α n f j = (f (pairEquiv n (j, 0)), f (pairEquiv n (j, 1))) := rfl

theorem measurePreserving_pairPiMeasurableEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (pairPiMeasurableEquiv α n)
      (Measure.pi (fun _ : Fin (2 ^ (n + 1)) ↦ μ))
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ μ.prod μ)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ (n + 1)) ↦ α) (sumPairEquiv n)).symm
      (Measure.pi (fun _ : Fin (2 ^ (n + 1)) ↦ μ))
      (Measure.pi (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ μ)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (2 ^ (n + 1)) ↦ μ) (sumPairEquiv n)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ α))
      (Measure.pi (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ μ))
      ((Measure.pi (fun _ : Fin (2 ^ n) ↦ μ)).prod (Measure.pi (fun _ : Fin (2 ^ n) ↦ μ))) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ μ)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow α α (Fin (2 ^ n))).symm
      ((Measure.pi (fun _ : Fin (2 ^ n) ↦ μ)).prod (Measure.pi (fun _ : Fin (2 ^ n) ↦ μ)))
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ μ.prod μ)) :=
    (measurePreserving_arrowProdEquivProdArrow α α (Fin (2 ^ n))
      (fun _ ↦ μ) (fun _ ↦ μ)).symm
  exact h3.comp (h2.comp h1)

/-- Measurable group automorphism of `Fin (2 ^ n) → Y` induced by Arıkan's polar transform. -/
@[expose, nolint defsWithUnderscore]
def polarTransformEquiv (Y : Type v) [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :
    (n : ℕ) → (Fin (2 ^ n) → Y) ≃ᵐ (Fin (2 ^ n) → Y)
  | 0 => MeasurableEquiv.refl _
  | n + 1 =>
      (pairPiMeasurableEquiv Y n).trans
        ((MeasurableEquiv.piCongrRight (fun _ : Fin (2 ^ n) ↦ addShearMeasurableEquiv Y)).trans
          ((MeasurableEquiv.arrowProdEquivProdArrow Y Y (Fin (2 ^ n))).trans
            (((polarTransformEquiv Y n).prodCongr (polarTransformEquiv Y n)).trans
              ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ Y)).symm.trans
                (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 ^ (n + 1)) ↦ Y)
                  (halfSumEquiv n))))))

theorem polarTransformEquiv_apply {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :
    ∀ (n : ℕ) (y : Fin (2 ^ n) → Y), polarTransformEquiv Y n y = polarTransform n y
  | 0, y => rfl
  | n + 1, y => by
    ext i
    rw [← (halfSumEquiv n).apply_symm_apply i]
    cases h : (halfSumEquiv n).symm i with
    | inl r =>
      rw [polarTransform_succ_left]
      simp only [polarTransformEquiv, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.symm_apply_apply,
        eq_rec_constant, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      exact congrFun
        (polarTransformEquiv_apply n (fun j ↦ y (pairEquiv n (j, 0)) + y (pairEquiv n (j, 1)))) r
    | inr r =>
      rw [polarTransform_succ_right]
      simp only [polarTransformEquiv, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.symm_apply_apply,
        eq_rec_constant, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      exact congrFun
        (polarTransformEquiv_apply n (fun j ↦ y (pairEquiv n (j, 1)))) r

end PolarMeasurableEquiv

section BinaryIndexing

private lemma two_pow_succ_eq_add (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring

private def bitsOfFinTo : (n : ℕ) → Fin (2 ^ n) → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, i =>
      if h : i.1 < 2 ^ n then
        Fin.cons false (bitsOfFinTo n ⟨i.1, h⟩)
      else
        Fin.cons true (bitsOfFinTo n ⟨i.1 - 2 ^ n, by
          have := i.2
          have := two_pow_succ_eq_add n
          omega⟩)

private def bitsOfFinInv : (n : ℕ) → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => 0
  | n + 1, b =>
      if b 0 then
        ⟨2 ^ n + (bitsOfFinInv n (Fin.tail b)).1, by
          have := (bitsOfFinInv n (Fin.tail b)).2
          have := two_pow_succ_eq_add n
          omega⟩
      else
        ⟨(bitsOfFinInv n (Fin.tail b)).1, by
          have := (bitsOfFinInv n (Fin.tail b)).2
          have := two_pow_succ_eq_add n
          omega⟩

private theorem bitsOfFinInv_to : ∀ (n : ℕ) (i : Fin (2 ^ n)),
    bitsOfFinInv n (bitsOfFinTo n i) = i
  | 0, i => (Fin.eq_zero i).symm
  | n + 1, i => by
    by_cases h : i.1 < 2 ^ n
    · simp only [bitsOfFinTo, h, ↓reduceDIte, bitsOfFinInv, Fin.cons_zero, Bool.false_eq_true,
        ↓reduceIte, Fin.tail_cons, bitsOfFinInv_to]
    · simp only [bitsOfFinTo, h, ↓reduceDIte, bitsOfFinInv, Fin.cons_zero, ↓reduceIte,
        Fin.tail_cons, bitsOfFinInv_to]
      ext
      dsimp only
      omega

private theorem bitsOfFinTo_inv : ∀ (n : ℕ) (b : Fin n → Bool),
    bitsOfFinTo n (bitsOfFinInv n b) = b
  | 0, b => by ext i; exact Fin.elim0 i
  | n + 1, b => by
    cases hb : b 0
    · simp only [bitsOfFinInv, hb, Bool.false_eq_true, ↓reduceIte, bitsOfFinTo,
        (bitsOfFinInv n (Fin.tail b)).2, ↓reduceDIte, bitsOfFinTo_inv]
      ext j
      refine Fin.cases ?_ (fun r ↦ ?_) j
      · simp [hb]
      · simp [Fin.tail]
    · have hnot : ¬(2 ^ n + (bitsOfFinInv n (Fin.tail b)).1 < 2 ^ n) := by omega
      simp only [bitsOfFinInv, hb, ↓reduceIte, bitsOfFinTo, hnot, ↓reduceDIte]
      have hfin : (⟨2 ^ n + (bitsOfFinInv n (Fin.tail b)).1 - 2 ^ n, by
          have := (bitsOfFinInv n (Fin.tail b)).2
          have := two_pow_succ_eq_add n
          omega⟩ : Fin (2 ^ n)) = bitsOfFinInv n (Fin.tail b) := by
        ext
        dsimp only
        omega
      rw [hfin, bitsOfFinTo_inv]
      ext j
      refine Fin.cases ?_ (fun r ↦ ?_) j
      · simp [hb]
      · simp [Fin.tail]

/-- MSB-first binary expansion `Fin (2 ^ n) ≃ (Fin n → Bool)` matching the recursive tree order:
bit `0` is `false` on `0 ≤ i < 2^{n-1}` and `true` on `2^{n-1} ≤ i < 2^n`. -/
@[nolint defsWithUnderscore]
def bitsOfFin (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun := bitsOfFinTo n
  invFun := bitsOfFinInv n
  left_inv := bitsOfFinInv_to n
  right_inv := bitsOfFinTo_inv n

theorem bitsOfFin_succ_of_lt {n : ℕ} (i : Fin (2 ^ (n + 1))) (h : i.1 < 2 ^ n) :
    bitsOfFin (n + 1) i = Fin.cons false (bitsOfFin n ⟨i.1, h⟩) := by
  simp only [bitsOfFin, Equiv.coe_fn_mk, bitsOfFinTo, h, ↓reduceDIte]

theorem bitsOfFin_succ_of_ge {n : ℕ} (i : Fin (2 ^ (n + 1))) (h : ¬(i.1 < 2 ^ n)) :
    bitsOfFin (n + 1) i = Fin.cons true (bitsOfFin n ⟨i.1 - 2 ^ n, by
      have := i.2
      have := two_pow_succ_eq_add n
      omega⟩) := by
  simp only [bitsOfFin, Equiv.coe_fn_mk, bitsOfFinTo, h, ↓reduceDIte]

end BinaryIndexing

end Papers.arxiv_2610_32760

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v1),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2610_28627.PrimalSeparate
public import Papers.arxiv_2610_28627.Operations
import Batteries.Tactic.Lint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Constructions: Primal Packing, Word Counting, and Same-Left Amplification

Formalizes Sections 3.1–3.2 (`sec:constructions`, `MM-rewritten-updated.tex:953–1177`) of Rafael
Pass, *"Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of
$\omega \le 9/4$"* (`arXiv:2610.28627v1`), under standard Lean axioms, proving the Section 3.1
primal telescoping-sum packing inline via `Papers.arxiv_2610_28627.PrimalSeparate` (building only on
tensor-rank / polynomial foundations). (Section 3.3, Lemma 3.4 `sl_to_pp`, is formalized at the top
of `Conversion.lean`.)

## Main definitions

* `Papers.arxiv_2610_28627.SameLeftWitness.ofShapes`: Canonical `SameLeftWitness` for a family of
  shapes `(F i).withDims p q r` sharing common left monomial support `I`.
* `Papers.arxiv_2610_28627.primalTargetShape`, `primalTargetFamily`, `primalSourceFamily`: Target
  family (`c + 1` copies of `Full_{a,b}[p,q,r]` and one copy of `Mid_{a,b}[p,q,r]`) and source
  family (`c` copies of `Full_{a,b+t}[p,q,r]`) of Theorem 3.1 (`lem:primal`).
* `Papers.arxiv_2610_28627.generalPairedShape`, `pairedShape`: General paired shape
  `(P ⊗ P^{(23)})^{⊗ d}` and specialized paired shape
  `T^d_{a,b} = (Full_{a,b} ⊗ Mid_{a,b})^{⊗ d}` (`MM-rewritten-updated.tex:1072`, eq. (7)).
* `Papers.arxiv_2610_28627.balancedWords`: Words in `𝒫^d × 𝒟^d` with exactly `d` Full letters and
  `d` Mid letters (`MM-rewritten-updated.tex:1106`, Claim 3.3).

## Main results

* `Papers.arxiv_2610_28627.primal_packing`: **Theorem 3.1** (`lem:primal`) — primal SL-PP modulo
  `ε` for all `a, b, c, t, p, q, r ≥ 1` with `a + 2 b - 1 ≤ c t`.
* `Papers.arxiv_2610_28627.balanced_word_count_ge_nat`, `balanced_word_count_ge`: **Claim 3.3**
  (`lem:count-words`) — Cauchy–Schwarz lower bound `M_d ≥ m^{2d} / (d + 1)`.
* `Papers.arxiv_2610_28627.same_left_amplification_exact`, `same_left_amplification_modEps`:
  **Lemma 3.2** (`lem:sl`, eqs. (7)–(8)) — exact and modulo-`ε` same-left amplification retaining
  `w = ⌈m^{2d} / (d + 1)⌉` targets isomorphic to `T^d_{a,b}` using `u = n^{2d}` copies of
  `T^d_{a,b'}` with matrix dimensions `[(pq)^d, (pq)^d, r^{2d}]` (together with the general
  dual-shape versions `same_left_amplification_general_{exact,modEps}` used in Remark 4.5).
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

/-! ### Canonical Same-Left Witness for Shape Families -/

/-- Canonical `SameLeftWitness` for `(fun i ↦ (F i).withDims p q r)` when every `F i` has left
support `I`. -/
theorem SameLeftWitness.ofShapes {v m : ℕ} {I : Finset (Fin v → ℤ)} {F : Fin m → Shape v}
    (hI : ∀ i, (F i).leftSupp = I) (p q r : ℕ) :
    SameLeftWitness v I p q (fun i ↦ (F i).withDims p q r) where
  numVars_eq _ := rfl
  leftSupp_eq i := hI i
  p_eq _ := rfl
  q_eq _ := rfl

/-- Canonical `SameLeftWitness` for `n` copies of `S.withDims p q r`. -/
theorem SameLeftWitness.constShape {v : ℕ} (S : Shape v) (p q r n : ℕ) :
    SameLeftWitness v S.leftSupp p q (fun _ : Fin n ↦ S.withDims p q r) :=
  { numVars_eq := fun _ ↦ rfl
    leftSupp_eq := fun _ ↦ (rfl : S.leftSupp = S.leftSupp)
    p_eq := fun _ ↦ rfl
    q_eq := fun _ ↦ rfl }

/-- Shared-left tensor of a shape family `F : Fin m → Shape v` with common left support `I`. -/
def shapeSlTensor (R : Type*) [MulZeroOneClass R] {v m : ℕ} {I : Finset (Fin v → ℤ)}
    (F : Fin m → Shape v) :
    Cslib.Tensor R I (Σ i : Fin m, (F i).rightSupp) (Σ i : Fin m, (F i).outSupp) :=
  fun u ⟨i₂, y⟩ ⟨i₃, z⟩ ↦
    if i₂ = i₃ ∧ u.1 + y.1 = z.1 then 1 else 0

private def shapeSlRightMmEquiv {v m : ℕ} (F : Fin m → Shape v) (p q r : ℕ) :
    ((Σ i : Fin m, (F i).rightSupp) × (Fin q × Fin r)) ≃
      FamilyRightIdx (fun i ↦ (F i).withDims p q r) where
  toFun x := ⟨x.1.1, (x.1.2, x.2)⟩
  invFun s := (⟨s.1, s.2.1⟩, s.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

private def shapeSlOutMmEquiv {v m : ℕ} (F : Fin m → Shape v) (p q r : ℕ) :
    ((Σ i : Fin m, (F i).outSupp) × (Fin p × Fin r)) ≃
      FamilyOutIdx (fun i ↦ (F i).withDims p q r) where
  toFun x := ⟨x.1.1, (x.1.2, x.2)⟩
  invFun s := (⟨s.1, s.2.1⟩, s.2.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

private theorem reindex_shapeSlTensor_tprod_mm (R : Type*) [CommSemiring R] {v m : ℕ}
    {I : Finset (Fin v → ℤ)} {F : Fin m → Shape v} (hI : ∀ i, (F i).leftSupp = I) (p q r : ℕ) :
    Cslib.Tensor.reindex (Equiv.refl (I × (Fin p × Fin q))) (shapeSlRightMmEquiv F p q r)
      (shapeSlOutMmEquiv F p q r)
      ((shapeSlTensor R (I := I) F).tprod (Cslib.Tensor.mm p q r)) =
      (SameLeftWitness.ofShapes hI p q r).slTensor R := by
  funext x ⟨i₂, y, b⟩ ⟨i₃, z, c⟩
  change shapeSlTensor R (I := I) F x.1 ⟨i₂, y⟩ ⟨i₃, z⟩ * Cslib.Tensor.mm p q r x.2 b c =
    (SameLeftWitness.ofShapes hI p q r).slTensor R x ⟨i₂, y, b⟩ ⟨i₃, z, c⟩
  by_cases h : i₂ = i₃
  · subst h
    rw [(SameLeftWitness.ofShapes hI p q r).slTensor_apply_same R,
      (SameLeftWitness.ofShapes hI p q r).toTensor_leftIdxEquiv_symm R]
    dsimp only [shapeSlTensor]
    refine congrArg₂ (· * ·) (by simp only [true_and]; rfl) ?_
    refine (Cslib.Tensor.mm_apply p q r x.2 b c).trans
      (ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl))
    let b₀ : Fin q × Fin r := b; let c₀ : Fin p × Fin r := c
    change (x.2.1 = c₀.1 ∧ x.2.2 = b₀.1 ∧ b₀.2 = c₀.2) ↔
      (x.2.1.val = c₀.1.val ∧ x.2.2.val = b₀.1.val ∧ b₀.2.val = c₀.2.val)
    simp only [Fin.ext_iff]
  · rw [(SameLeftWitness.ofShapes hI p q r).slTensor_apply_of_ne R x h]
    simp [shapeSlTensor, h]

/-- Lifting a scalar shape shared-left degeneration to arbitrary matrix dimensions `[p, q, r]`. -/
theorem isSLDegen_ofShapes_of_shapeSlTensor {K : Type*} [CommRing K] {v m n h : ℕ}
    {I : Finset (Fin v → ℤ)} {F : Fin m → Shape v} {G : Fin n → Shape v}
    (hF : ∀ i, (F i).leftSupp = I) (hG : ∀ j, (G j).leftSupp = I)
    (hdeg : Cslib.Tensor.IsSLDegen id h (shapeSlTensor K (I := I) F)
      (shapeSlTensor K (I := I) G)) (p q r : ℕ) :
    Cslib.Tensor.IsSLDegen id h ((SameLeftWitness.ofShapes hF p q r).slTensor K)
      ((SameLeftWitness.ofShapes hG p q r).slTensor K) := by
  classical
  have hmm : Cslib.Tensor.IsSLDegen id 0 (Cslib.Tensor.mm p q r : Cslib.Tensor K _ _ _)
      (Cslib.Tensor.mm p q r) := by
    refine ⟨1, 1, 0, ?_⟩
    simp [Cslib.Tensor.incl_id, Cslib.Tensor.restrict_one]
  have hp := hdeg.tprod hmm
  have hid : Prod.map (id : I → I) (id : Fin p × Fin q → Fin p × Fin q) = id := by
    funext ⟨_, _⟩; rfl
  rw [hid, add_zero] at hp
  rw [← reindex_shapeSlTensor_tprod_mm K hF p q r, ← reindex_shapeSlTensor_tprod_mm K hG p q r]
  have h1 := (hp.reindex_target (Equiv.refl _) (shapeSlRightMmEquiv F p q r)
    (shapeSlOutMmEquiv F p q r)).reindex_source (Equiv.refl _) (shapeSlRightMmEquiv G p q r)
    (shapeSlOutMmEquiv G p q r)
  simpa using h1

/-! ### Section 3.1: The Primal Packing (Theorem 3.1, `lem:primal`) -/

/-- Shape of the `i`-th target in the primal packing (`MM-rewritten-updated.tex:970`, Theorem 3.1):
`fullShape a b` for `0 ≤ i ≤ c` (`c + 1` copies) and `midShape a b` for `i = c + 1` (`1` copy). -/
def primalTargetShape (a b c : ℕ) (i : Fin (c + 2)) : Shape 1 :=
  if i.val ≤ c then fullShape a b else midShape a b

/-- The first `c + 1` targets of `primalTargetShape a b c` are `fullShape a b`. -/
@[simp]
theorem primalTargetShape_of_le (a b c : ℕ) {i : Fin (c + 2)} (hi : i.val ≤ c) :
    primalTargetShape a b c i = fullShape a b := by
  simp [primalTargetShape, hi]

/-- The final `(c + 1)`-st target of `primalTargetShape a b c` is `midShape a b`. -/
@[simp]
theorem primalTargetShape_last (a b c : ℕ) :
    primalTargetShape a b c (Fin.last (c + 1)) = midShape a b := by
  simp [primalTargetShape, Fin.last]

/-- Every primal target shape has common left support `uniIntervalSupp 0 a`. -/
theorem primalTargetShape_leftSupp (a b c : ℕ) (i : Fin (c + 2)) :
    (primalTargetShape a b c i).leftSupp = uniIntervalSupp 0 a := by
  dsimp only [primalTargetShape]
  split_ifs
  · exact fullShape_leftSupp a b
  · rw [midShape_eq_dual, Shape.dual_leftSupp, fullShape_leftSupp]

/-- Target family of Theorem 3.1: `c + 1` copies of `Full_{a,b}[p,q,r]` and `1` copy of
`Mid_{a,b}[p,q,r]` (`MM-rewritten-updated.tex:972`). -/
@[expose]
def primalTargetFamily (a b c p q r : ℕ) : Fin (c + 2) → SelectedProd :=
  fun i ↦ (primalTargetShape a b c i).withDims p q r

/-- Source family of Theorem 3.1: `c` copies of `Full_{a,b+t}[p,q,r]`
(`MM-rewritten-updated.tex:974`). -/
@[expose]
def primalSourceFamily (a b c t p q r : ℕ) : Fin c → SelectedProd :=
  fun _ ↦ (fullShape a (b + t)).withDims p q r

/-- `primalTargetFamily` has `c + 1` full-product slots and `1` middle-product slot. -/
theorem primalTargetFamily_counts (a b c p q r : ℕ) :
    (univ.filter fun i : Fin (c + 2) ↦ i.val ≤ c).card = c + 1 ∧
      (∀ i : Fin (c + 2), i.val ≤ c →
        primalTargetFamily a b c p q r i = (fullShape a b).withDims p q r) ∧
      (univ.filter fun i : Fin (c + 2) ↦ ¬i.val ≤ c).card = 1 ∧
      primalTargetFamily a b c p q r (Fin.last (c + 1)) = (midShape a b).withDims p q r := by
  have hf1 : (univ.filter fun i : Fin (c + 2) ↦ i.val ≤ c) =
      (Finset.range (c + 1)).attachFin (fun k hk ↦ by rw [mem_range] at hk; omega) := by
    ext i; simp [mem_attachFin, mem_range]
  have hf2 : (univ.filter fun i : Fin (c + 2) ↦ ¬i.val ≤ c) = {Fin.last (c + 1)} := by
    ext i; simp [Fin.ext_iff, Fin.last]; omega
  refine ⟨by rw [hf1, card_attachFin, card_range],
    fun i hi ↦ by simp [primalTargetFamily, hi],
    by rw [hf2, card_singleton],
    by simp [primalTargetFamily]⟩

/-- Canonical `SameLeftWitness` for `primalTargetFamily a b c p q r`. -/
theorem primalTargetSameLeft (a b c p q r : ℕ) :
    SameLeftWitness 1 (uniIntervalSupp 0 a) p q (primalTargetFamily a b c p q r) :=
  SameLeftWitness.ofShapes (primalTargetShape_leftSupp a b c) p q r

/-- Canonical `SameLeftWitness` for `primalSourceFamily a b c t p q r`. -/
theorem primalSourceSameLeft (a b c t p q r : ℕ) :
    SameLeftWitness 1 (uniIntervalSupp 0 a) p q (primalSourceFamily a b c t p q r) :=
  SameLeftWitness.ofShapes (fun _ ↦ fullShape_leftSupp a (b + t)) p q r

/-- **Theorem 3.1: Primal packing** (`MM-rewritten-updated.tex:970`, `lem:primal`):
for all integers `a, b, c, t, p, q, r ≥ 1` with `c * t ≥ a + 2 * b - 1`, there exists a same-left
polynomial packing modulo `ε` of `c + 1` copies of `Full_{a,b}[p,q,r]` and one middle product
`Mid_{a,b}[p,q,r]` using `c` copies of `Full_{a,b+t}[p,q,r]`. -/
theorem primal_packing {K : Type*} [CommRing K] {a b c t p q r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c) (ht : 1 ≤ t)
    (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hr : 1 ≤ r) (hct : a + 2 * b - 1 ≤ c * t) :
    HasModEpsSLPP K (primalTargetSameLeft a b c p q r) (primalSourceSameLeft a b c t p q r) := by
  classical
  rw [hasModEpsSLPP_iff_exists_isSLDegen (by omega : 1 ≤ c + 2)]
  refine ⟨1, isSLDegen_ofShapes_of_shapeSlTensor (primalTargetShape_leftSupp a b c)
    (fun _ ↦ fullShape_leftSupp a (b + t)) ?_ p q r⟩
  rcases primal_isSLDegen (K := K) ha hb ht hct with ⟨β₀, γ₀, E₀, hE₀⟩
  let s := a + b - 1
  let s' := a + (b + t) - 1
  have hle : s ≤ s' := by omega
  let eL : uniIntervalSupp 0 a → Fin s := fun u ↦
    have hu := mem_uniIntervalSupp.mp u.2
    ⟨(u.1 0).toNat, by omega⟩
  let eTR : (Σ i : Fin (c + 2), (primalTargetShape a b c i).rightSupp) → Fin (c + 2) × Fin s :=
    fun ⟨i, v⟩ ↦
      if hi : i.val ≤ c then
        have hv : v.1 ∈ uniIntervalSupp 0 b := by simpa [primalTargetShape, hi] using v.2
        have hvb := mem_uniIntervalSupp.mp hv
        (i, ⟨(v.1 0).toNat, by omega⟩)
      else
        have hv : v.1 ∈ (midShape a b).rightSupp := by simpa [primalTargetShape, hi] using v.2
        have hvs := (midShape_mem_supports a b v.1).2.1.mp hv
        (i, ⟨(-v.1 0).toNat, by omega⟩)
  let eTO : (Σ i : Fin (c + 2), (primalTargetShape a b c i).outSupp) → Fin (c + 2) × Fin s :=
    fun ⟨i, w⟩ ↦
      if hi : i.val ≤ c then
        have hw : w.1 ∈ uniIntervalSupp 0 s := by simpa [primalTargetShape, hi, s] using w.2
        have hws := mem_uniIntervalSupp.mp hw
        (i, ⟨(w.1 0).toNat, by omega⟩)
      else
        have hw : w.1 ∈ (midShape a b).outSupp := by simpa [primalTargetShape, hi] using w.2
        have hwb := (midShape_mem_supports a b w.1).2.2.mp hw
        (i, ⟨(-w.1 0).toNat, by omega⟩)
  let αS : Matrix (uniIntervalSupp 0 a) (Fin s') K[X] :=
    Matrix.of fun u x' ↦ if u.1 0 = (x'.val : ℤ) then 1 else 0
  let βS : Matrix (Σ _ : Fin c, (fullShape a (b + t)).rightSupp) (Fin c × Fin s') K[X] :=
    Matrix.of fun ⟨j, v⟩ ⟨j', y'⟩ ↦ if j = j' ∧ v.1 0 = (y'.val : ℤ) then 1 else 0
  let γS : Matrix (Fin c × Fin s') (Σ _ : Fin c, (fullShape a (b + t)).outSupp) K[X] :=
    Matrix.of fun ⟨j', z'⟩ ⟨j, w⟩ ↦ if j = j' ∧ w.1 0 = (z'.val : ℤ) then 1 else 0
  have hsrc : Cslib.Tensor.restrict αS βS γS
      ((shapeSlTensor K (I := uniIntervalSupp 0 a) fun _ : Fin c ↦ fullShape a (b + t)).map
        Polynomial.C) =
      (Cslib.Tensor.slSum fun _ : Fin c ↦
        (Cslib.Tensor.full a (b + t) : Cslib.Tensor K _ _ _)).map Polynomial.C := by
    funext x' ⟨j₂, y'⟩ ⟨j₃, z'⟩
    simp only [Cslib.Tensor.restrict, αS, βS, γS, Matrix.of_apply, Cslib.Tensor.map_apply,
      shapeSlTensor, Cslib.Tensor.slSum_apply, Cslib.Tensor.full_apply, Fintype.sum_sigma]
    by_cases hx : x'.val < a
    · let u₀ : uniIntervalSupp 0 a := ⟨fun _ ↦ (x'.val : ℤ),
        mem_uniIntervalSupp.mpr ⟨by omega, by exact_mod_cast hx⟩⟩
      rw [Finset.sum_eq_single u₀
        (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            have hne : u.1 0 ≠ (x'.val : ℤ) := fun he ↦
              hu (Subtype.ext (funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; exact he))
            simp [hne]) (by simp)]
      have hu0 : u₀.1 0 = (x'.val : ℤ) := rfl
      simp only [hu0, ↓reduceIte, one_mul]
      by_cases hy : y'.val < b + t
      · let v₀ : (fullShape a (b + t)).rightSupp := ⟨fun _ ↦ (y'.val : ℤ), by
          rw [fullShape_rightSupp]; exact mem_uniIntervalSupp.mpr ⟨by omega, by exact_mod_cast hy⟩⟩
        rw [Finset.sum_eq_single j₂
          (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [hj]) (by simp)]
        rw [Finset.sum_eq_single v₀
          (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            have hne : v.1 0 ≠ (y'.val : ℤ) := fun he ↦
              hv (Subtype.ext (funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; exact he))
            simp [hne]) (by simp)]
        have hv0 : v₀.1 0 = (y'.val : ℤ) := rfl
        simp only [hv0, and_self, ↓reduceIte, one_mul]
        let w₀ : (fullShape a (b + t)).outSupp := ⟨fun _ ↦ (z'.val : ℤ), by
          rw [fullShape_outSupp]
          exact mem_uniIntervalSupp.mpr ⟨by omega, by exact_mod_cast z'.isLt⟩⟩
        rw [Finset.sum_eq_single j₃
          (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]) (by simp)]
        rw [Finset.sum_eq_single w₀
          (fun w _ hw ↦ by
            have hne : w.1 0 ≠ (z'.val : ℤ) := fun he ↦
              hw (Subtype.ext (funext fun k ↦ by rw [Fin.fin_one_eq_zero k]; exact he))
            simp [hne]) (by simp)]
        have hw0 : w₀.1 0 = (z'.val : ℤ) := rfl
        simp only [hw0, and_self, ↓reduceIte, one_mul, hx, hy, true_and]
        have hadd : (u₀.1 + v₀.1 = w₀.1) ↔ x'.val + y'.val = z'.val := by
          simp only [funext_iff, Pi.add_apply, Fin.forall_fin_one, hu0, hv0, hw0]
          omega
        by_cases hj : j₂ = j₃ <;> by_cases hz : x'.val + y'.val = z'.val <;>
          simp [hj, hz, hadd]
      · have hno : ∀ v : (fullShape a (b + t)).rightSupp, v.1 0 ≠ (y'.val : ℤ) :=
          fun ⟨v₁, hv2⟩ heq ↦ by
            dsimp only at heq
            rw [fullShape_rightSupp] at hv2
            have hmem := mem_uniIntervalSupp.mp hv2
            omega
        simp [hno, hy]
    · have hno : ∀ u : uniIntervalSupp 0 a, u.1 0 ≠ (x'.val : ℤ) := fun u hu ↦ by
        have hmem := mem_uniIntervalSupp.mp u.2
        omega
      simp [hno, hx]
  have htgt : Cslib.Tensor.restrict (Cslib.Tensor.incl eL : Matrix _ _ K[X])
      (Cslib.Tensor.incl eTR) (Cslib.Tensor.incl eTO)ᵀ
      ((Cslib.Tensor.slSum
        (primalTargetsTensor a b c : Fin (c + 2) → Cslib.Tensor K _ _ _)).map
        Polynomial.C) =
      (shapeSlTensor K (I := uniIntervalSupp 0 a) (primalTargetShape a b c)).map Polynomial.C := by
    funext u ⟨i₂, v⟩ ⟨i₃, w⟩
    rw [Cslib.Tensor.restrict_incl]
    simp only [Cslib.Tensor.map_apply, Cslib.Tensor.slSum_apply, shapeSlTensor]
    by_cases hij : i₂ = i₃
    · subst hij
      have hu := mem_uniIntervalSupp.mp u.2
      by_cases hi : i₂.val ≤ c
      · have hv := mem_uniIntervalSupp.mp
          (by simpa [primalTargetShape, hi] using v.2 : v.1 ∈ uniIntervalSupp 0 b)
        have hw := mem_uniIntervalSupp.mp
          (by simpa [primalTargetShape, hi, s] using w.2 : w.1 ∈ uniIntervalSupp 0 s)
        simp only [eL, eTR, eTO, hi, ↓reduceDIte, ↓reduceIte, true_and]
        rw [primalTargetsTensor_of_le hi]
        simp only [Cslib.Tensor.full_apply]
        have heq : ((u.1 0).toNat < a ∧ (v.1 0).toNat < b ∧
            (u.1 0).toNat + (v.1 0).toNat = (w.1 0).toNat) ↔ u.1 + v.1 = w.1 := by
          simp only [funext_iff, Pi.add_apply, Fin.forall_fin_one]
          omega
        exact congrArg Polynomial.C (if_congr heq rfl rfl)
      · have hv := (midShape_mem_supports a b v.1).2.1.mp
          (by simpa [primalTargetShape, hi] using v.2)
        have hw := (midShape_mem_supports a b w.1).2.2.mp
          (by simpa [primalTargetShape, hi] using w.2)
        simp only [eL, eTR, eTO, hi, ↓reduceDIte, ↓reduceIte, true_and]
        rw [primalTargetsTensor_of_gt hi]
        simp only [Cslib.Tensor.mid_apply]
        have heq : ((u.1 0).toNat < a ∧ (-w.1 0).toNat < b ∧
            (u.1 0).toNat + (-w.1 0).toNat = (-v.1 0).toNat) ↔ u.1 + v.1 = w.1 := by
          simp only [funext_iff, Pi.add_apply, Fin.forall_fin_one]
          omega
        exact congrArg Polynomial.C (if_congr heq rfl rfl)
    · have h1ne : (eTR ⟨i₂, v⟩).1 ≠ (eTO ⟨i₃, w⟩).1 := by
        have hL : (eTR ⟨i₂, v⟩).1 = i₂ := by dsimp only [eTR]; split_ifs <;> rfl
        have hR : (eTO ⟨i₃, w⟩).1 = i₃ := by dsimp only [eTO]; split_ifs <;> rfl
        rw [hL, hR]; exact hij
      simp [hij, h1ne]
  have hleft : αS * Cslib.Tensor.incl (Fin.castLE hle) * Cslib.Tensor.incl eL =
      (Cslib.Tensor.incl id : Matrix (uniIntervalSupp 0 a) (uniIntervalSupp 0 a) K[X]) := by
    ext u' u
    simp only [Matrix.mul_apply, αS, Matrix.of_apply, Cslib.Tensor.incl_apply, id_eq]
    rw [Finset.sum_eq_single (eL u)
      (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    rw [Finset.sum_eq_single (Fin.castLE hle (eL u))
      (fun x' _ hx' ↦ by simp [hx'.symm]) (by simp)]
    simp only [↓reduceIte, mul_one, Fin.val_castLE, eL]
    have hu := mem_uniIntervalSupp.mp u.2
    have heq : (u'.1 0 = ((u.1 0).toNat : ℤ)) ↔ u = u' := by
      rw [Subtype.ext_iff, funext_iff, Fin.forall_fin_one]
      omega
    by_cases hp : u = u'
    · rw [ite_eq_left (heq.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (mt heq.mp hp), ite_eq_right hp]
  refine ⟨βS * β₀ * Cslib.Tensor.incl eTR, (Cslib.Tensor.incl eTO)ᵀ * (γ₀ * γS),
    Cslib.Tensor.restrict (Cslib.Tensor.incl eL) (Cslib.Tensor.incl eTR)
      (Cslib.Tensor.incl eTO)ᵀ E₀, ?_⟩
  have hstep : Cslib.Tensor.restrict (Cslib.Tensor.incl eL) (Cslib.Tensor.incl eTR)
      (Cslib.Tensor.incl eTO)ᵀ
      (Cslib.Tensor.restrict (Cslib.Tensor.incl (Fin.castLE hle)) β₀ γ₀
        (Cslib.Tensor.restrict αS βS γS
          ((shapeSlTensor K (I := uniIntervalSupp 0 a) fun _ : Fin c ↦ fullShape a (b + t)).map
            Polynomial.C))) =
      (Polynomial.X ^ 1 : K[X]) •
        (shapeSlTensor K (I := uniIntervalSupp 0 a) (primalTargetShape a b c)).map Polynomial.C +
      (Polynomial.X ^ (1 + 1) : K[X]) •
        Cslib.Tensor.restrict (Cslib.Tensor.incl eL) (Cslib.Tensor.incl eTR)
          (Cslib.Tensor.incl eTO)ᵀ E₀ := by
    rw [hsrc, hE₀, Cslib.Tensor.restrict_add, Cslib.Tensor.restrict_smul,
      Cslib.Tensor.restrict_smul, htgt]
  simpa only [Cslib.Tensor.restrict_restrict, Matrix.mul_assoc,
    show αS * (Cslib.Tensor.incl (Fin.castLE hle) * Cslib.Tensor.incl eL) =
      Cslib.Tensor.incl id by rw [← Matrix.mul_assoc, hleft]] using hstep

/-! ### Section 3.2: Counting Words by Type (Claim 3.3, `lem:count-words`) -/

/-- The finite set of word pairs `(w₁, w₂) ∈ 𝒫^d × 𝒟^d` (where `𝒫 = Fin f ⊕ Fin g` with `inl` = Full
and `inr` = Mid, and `𝒟 = Fin g ⊕ Fin f` with `inl` = Full and `inr` = Mid) containing exactly `d`
Full letters and `d` Mid letters (`MM-rewritten-updated.tex:1106`, Claim 3.3). -/
def balancedWords (f g d : ℕ) :
    Finset ((Fin d → Fin f ⊕ Fin g) × (Fin d → Fin g ⊕ Fin f)) :=
  univ.filter fun w ↦
    (univ.filter fun i ↦ (w.1 i).isLeft).card + (univ.filter fun i ↦ (w.2 i).isLeft).card = d ∧
      (univ.filter fun i ↦ (w.1 i).isRight).card + (univ.filter fun i ↦ (w.2 i).isRight).card = d

/-- **Claim 3.3: Counting words by type (integer form)** (`MM-rewritten-updated.tex:1106`,
`lem:count-words`): `(f + g)^{2d} ≤ (d + 1) · M_d`. -/
theorem balanced_word_count_ge_nat (f g d : ℕ) :
    (f + g) ^ (2 * d) ≤ (d + 1) * (balancedWords f g d).card := by
  let P : ℕ → Finset (Fin d → Fin f ⊕ Fin g) := fun h ↦
    univ.filter fun w ↦ (univ.filter fun i ↦ (w i).isRight).card = h
  let D : ℕ → Finset (Fin d → Fin g ⊕ Fin f) := fun h ↦
    univ.filter fun w ↦ (univ.filter fun i ↦ (w i).isLeft).card = h
  have hPD : ∀ h, (D h).card = (P h).card := fun h ↦ by
    refine Finset.card_bij (fun w _ i ↦ (Equiv.sumComm (Fin g) (Fin f)) (w i)) ?_ ?_ ?_
    · intro w hw
      simp only [P, D, mem_filter, mem_univ, true_and] at hw ⊢
      rw [← hw]; congr 1; ext i; cases w i <;> simp
    · intro w₁ _ w₂ _ heq
      funext i
      exact (Equiv.sumComm (Fin g) (Fin f)).injective (congrFun heq i)
    · intro w hw
      refine ⟨fun i ↦ (Equiv.sumComm (Fin f) (Fin g)) (w i), ?_, funext fun i ↦ by simp⟩
      simp only [P, D, mem_filter, mem_univ, true_and] at hw ⊢
      rw [← hw]; congr 1; ext i; cases w i <;> simp
  have hLR : ∀ (a b : ℕ) (w : Fin d → Fin a ⊕ Fin b),
      (univ.filter fun i ↦ (w i).isLeft).card + (univ.filter fun i ↦ (w i).isRight).card = d := by
    intro a b w
    have hnot : (univ.filter fun i ↦ (w i).isRight) = (univ.filter fun i ↦ ¬(w i).isLeft) := by
      ext i; cases w i <;> simp
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hbal : balancedWords f g d =
      (Finset.range (d + 1)).biUnion fun h ↦ P h ×ˢ D h := by
    ext ⟨w₁, w₂⟩
    simp only [balancedWords, mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_product,
      P, D]
    have h1 := hLR f g w₁
    have h2 := hLR g f w₂
    constructor
    · rintro ⟨hF, _⟩
      exact ⟨(univ.filter fun i ↦ (w₁ i).isRight).card, by omega, rfl, by omega⟩
    · rintro ⟨h, _, rfl, hw₂⟩
      omega
  have hcard_bal : (balancedWords f g d).card = ∑ h ∈ range (d + 1), (P h).card ^ 2 := by
    rw [hbal, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [card_product, hPD h, sq]
    · intro h₁ _ h₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨w₁, _⟩ m₁ m₂ ↦ ?_
      simp only [mem_product, P, mem_filter, mem_univ, true_and] at m₁ m₂
      exact hne (m₁.1.symm.trans m₂.1)
  have hsumP : ∑ h ∈ range (d + 1), (P h).card = (f + g) ^ d := by
    have hpart : (univ : Finset (Fin d → Fin f ⊕ Fin g)) =
        (Finset.range (d + 1)).biUnion P := by
      ext w
      simp only [mem_univ, true_iff, mem_biUnion, mem_range, P, mem_filter, true_and]
      refine ⟨(univ.filter fun i ↦ (w i).isRight).card, ?_, rfl⟩
      have := hLR f g w; omega
    have hucard : (univ : Finset (Fin d → Fin f ⊕ Fin g)).card = (f + g) ^ d := by
      simp [Fintype.card_sum]
    rw [← hucard, hpart, Finset.card_biUnion]
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun w m₁ m₂ ↦ ?_
    simp only [P, mem_filter, mem_univ, true_and] at m₁ m₂
    exact hne (m₁.symm.trans m₂)
  let s := range (d + 1)
  let a : ℕ → ℤ := fun h ↦ ((P h).card : ℤ)
  have hcsZ : (∑ h ∈ s, a h) ^ 2 ≤ (s.card : ℤ) * ∑ h ∈ s, a h ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hexp : ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 =
        2 * ((s.card : ℤ) * ∑ x ∈ s, a x ^ 2 - (∑ x ∈ s, a x) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hcs : (∑ h ∈ s, (P h).card) ^ 2 ≤ s.card * ∑ h ∈ s, (P h).card ^ 2 := by
    dsimp only [a] at hcsZ
    exact_mod_cast hcsZ
  simpa only [s, card_range, hsumP, ← hcard_bal, ← pow_mul, mul_comm d 2] using hcs

/-- **Claim 3.3: Counting words by type** (`MM-rewritten-updated.tex:1106`, `lem:count-words`):
for all `f, g ≥ 0` and `d ≥ 1` with `m = f + g ≥ 1`, `M_d ≥ m^{2d} / (d + 1)`. -/
theorem balanced_word_count_ge {f g d : ℕ} (_hd : 1 ≤ d) (_hm : 1 ≤ f + g) :
    (((f + g : ℕ) : ℝ) ^ (2 * d)) / ((d : ℝ) + 1) ≤ ((balancedWords f g d).card : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm ((balancedWords f g d).card : ℝ)]
  have h := balanced_word_count_ge_nat f g d
  exact_mod_cast h

/-! ### Section 3.2: Paired Shape `T^d_{a,b}` and Same-Left Amplification (Lemma 3.2, `lem:sl`) -/

/-- General **paired shape** `(P ⊗ P^{(23)})^{⊗ d}` in `d * (v + v)` variables for an arbitrary
shape `P : Shape v` (`MM-rewritten-updated.tex:1072,1562`, eq. (7) and Remark 4.5). -/
def generalPairedShape (d : ℕ) {v : ℕ} (P : Shape v) : Shape (d * (v + v)) :=
  (P.tprod P.dual).tpow d

/-- Unfolding identity `generalPairedShape d P = (P.tprod P.dual).tpow d`. -/
theorem generalPairedShape_eq (d : ℕ) {v : ℕ} (P : Shape v) :
    generalPairedShape d P = (P.tprod P.dual).tpow d := by rfl

/-- Common left monomial support of `generalPairedShape d P` when `P.leftSupp = I`. -/
def generalPairedLeftSupp (d : ℕ) {v : ℕ} (I : Finset (Fin v → ℤ)) :
    Finset (Fin (d * (v + v)) → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦
    (I ×ˢ I).map (concatMonomialEmb v v)).map (powMonomialEmb d (v + v))

/-- `generalPairedShape d P` has left support `generalPairedLeftSupp d I` when `P.leftSupp = I`. -/
@[simp]
theorem generalPairedShape_leftSupp (d : ℕ) {v : ℕ} {P : Shape v} {I : Finset (Fin v → ℤ)}
    (hP : P.leftSupp = I) :
    (generalPairedShape d P).leftSupp = generalPairedLeftSupp d I := by
  simp only [generalPairedShape, Shape.tpow_leftSupp, Shape.tprod_leftSupp, Shape.dual_leftSupp,
    hP, generalPairedLeftSupp]

/-- Effort of `generalPairedShape d P` is `P.effort ^ (2 * d)`. -/
theorem effort_generalPairedShape (d : ℕ) {v : ℕ} (P : Shape v) :
    (generalPairedShape d P).effort = P.effort ^ (2 * d) := by
  rw [generalPairedShape, Shape.effort_tpow, Shape.effort_tprod P P.dual,
    Shape.effort_roleExchange, ← sq, ← pow_mul]

/-- The **paired shape** `T^d_{a,b} = (Full_{a,b} ⊗ Mid_{a,b})^{⊗ d}` in `d * 2` variables
(`MM-rewritten-updated.tex:1072`, eq. (7), `eq:paired-shape`). -/
abbrev pairedShape (d a b : ℕ) : Shape (d * (1 + 1)) :=
  generalPairedShape d (fullShape a b)

/-- Common left monomial support of `pairedShape d a b`, depending only on `d` and `a`. -/
abbrev pairedLeftSupp (d a : ℕ) : Finset (Fin (d * (1 + 1)) → ℤ) :=
  generalPairedLeftSupp d (uniIntervalSupp 0 a)

/-- `pairedShape d a b` equals `((fullShape a b).tprod (midShape a b)).tpow d`. -/
theorem pairedShape_eq (d a b : ℕ) :
    pairedShape d a b = ((fullShape a b).tprod (midShape a b)).tpow d := by
  rw [pairedShape, generalPairedShape, midShape_eq_dual]

/-- `pairedShape d a b` has left support `pairedLeftSupp d a` (independent of `b`). -/
theorem pairedShape_leftSupp (d a b : ℕ) : (pairedShape d a b).leftSupp = pairedLeftSupp d a :=
  generalPairedShape_leftSupp d (fullShape_leftSupp a b)

/-- Effort of `pairedShape d a b` is `(a + b - 1)^{2d}` for `a, b ≥ 1`. -/
theorem effort_pairedShape (d : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (pairedShape d a b).effort = (a + b - 1) ^ (2 * d) := by
  rw [effort_generalPairedShape, Shape.effort_fullShape ha hb]

/-- Choose `P.dual` on `true` and `P` on `false`. -/
private def pdShape {v : ℕ} (P : Shape v) : Bool → Shape v
  | false => P
  | true => P.dual

private theorem pdShape_leftSupp {v : ℕ} {P : Shape v} {I : Finset (Fin v → ℤ)}
    (hP : P.leftSupp = I) (fl : Bool) :
    (pdShape P fl).leftSupp = I := by
  cases fl
  · exact hP
  · dsimp only [pdShape]; rw [Shape.dual_leftSupp, hP]

private theorem pdShape_dual {v : ℕ} (P : Shape v) (fl : Bool) :
    (pdShape P fl).dual = pdShape P (!fl) := by
  cases fl
  · rfl
  · exact Shape.dual_dual P

/-- Shape of a primal-dual word pair `(w₁, w₂) : (Fin d → Fin m) × (Fin d → Fin m)` in
`d * (v + v)` variables. -/
private def wordPairShape (d : ℕ) {v m : ℕ} (P : Shape v) (isDual : Fin m → Bool)
    (w : (Fin d → Fin m) × (Fin d → Fin m)) : Shape (d * (v + v)) where
  leftSupp := generalPairedLeftSupp d P.leftSupp
  rightSupp := (Fintype.piFinset fun t : Fin d ↦
    ((pdShape P (isDual (w.1 t))).rightSupp ×ˢ (pdShape P (!isDual (w.2 t))).rightSupp).map
      (concatMonomialEmb v v)).map (powMonomialEmb d (v + v))
  outSupp := (Fintype.piFinset fun t : Fin d ↦
    ((pdShape P (isDual (w.1 t))).outSupp ×ˢ (pdShape P (!isDual (w.2 t))).outSupp).map
      (concatMonomialEmb v v)).map (powMonomialEmb d (v + v))

private def varIdxEquiv (d v : ℕ) : Fin (d * (v + v)) ≃ ((Fin d ⊕ Fin d) × Fin v) :=
  finProdFinEquiv.symm.trans
    { toFun := fun ⟨t, j⟩ ↦ Fin.addCases (fun i ↦ (Sum.inl t, i)) (fun i ↦ (Sum.inr t, i)) j
      invFun := fun ⟨s, i⟩ ↦
        Sum.elim (fun t ↦ (t, Fin.castAdd v i)) (fun t ↦ (t, Fin.natAdd v i)) s
      left_inv := fun ⟨t, j⟩ ↦
        Fin.addCases (fun i ↦ by dsimp only; rw [Fin.addCases_left]; rfl)
          (fun i ↦ by dsimp only; rw [Fin.addCases_right]; rfl) j
      right_inv := fun ⟨s, i⟩ ↦ by
        rcases s with t | t
        · exact Fin.addCases_left i
        · exact Fin.addCases_right i }

private theorem mem_pairPow_iff {d v : ℕ} (L R : Fin d → Finset (Fin v → ℤ))
    (u : Fin (d * (v + v)) → ℤ) :
    u ∈ (Fintype.piFinset fun t : Fin d ↦ (L t ×ˢ R t).map (concatMonomialEmb v v)).map
      (powMonomialEmb d (v + v)) ↔
      ∀ s : Fin d ⊕ Fin d,
        (fun i : Fin v ↦ u ((varIdxEquiv d v).symm (s, i))) ∈ Sum.elim L R s := by
  have hinl : ∀ (t : Fin d) (i : Fin v), (varIdxEquiv d v).symm (Sum.inl t, i) =
      finProdFinEquiv (t, Fin.castAdd v i) := fun _ _ ↦ rfl
  have hinr : ∀ (t : Fin d) (i : Fin v), (varIdxEquiv d v).symm (Sum.inr t, i) =
      finProdFinEquiv (t, Fin.natAdd v i) := fun _ _ ↦ rfl
  simp only [mem_map, Fintype.mem_piFinset, mem_product, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    hinl, hinr]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases hf t with ⟨⟨a, b⟩, ⟨ha, _⟩, hft⟩
      have ha' : (fun i : Fin v ↦ powMonomialEmb d (v + v) f
          (finProdFinEquiv (t, Fin.castAdd v i))) = a := by
        funext i; rw [powMonomialEmb_apply, ← hft, concatMonomialEmb_castAdd]
      rwa [ha']
    · rcases hf t with ⟨⟨a, b⟩, ⟨_, hb⟩, hft⟩
      have hb' : (fun i : Fin v ↦ powMonomialEmb d (v + v) f
          (finProdFinEquiv (t, Fin.natAdd v i))) = b := by
        funext i; rw [powMonomialEmb_apply, ← hft, concatMonomialEmb_natAdd]
      rwa [hb']
  · rintro ⟨hL, hR⟩
    let a : Fin d → Fin v → ℤ := fun t i ↦ u (finProdFinEquiv (t, Fin.castAdd v i))
    let b : Fin d → Fin v → ℤ := fun t i ↦ u (finProdFinEquiv (t, Fin.natAdd v i))
    refine ⟨fun t ↦ concatMonomialEmb v v (a t, b t),
      fun t ↦ ⟨(a t, b t), ⟨hL t, hR t⟩, rfl⟩, ?_⟩
    funext k
    rcases finProdFinEquiv.surjective k with ⟨⟨t, j⟩, rfl⟩
    rw [powMonomialEmb_apply]
    exact Fin.addCases (fun i ↦ concatMonomialEmb_castAdd _ _)
      (fun i ↦ concatMonomialEmb_natAdd _ _) j

private theorem pairPow_map_sigma {d v : ℕ} (σ : Fin d ⊕ Fin d ≃ Fin d ⊕ Fin d)
    (L₁ R₁ L₂ R₂ : Fin d → Finset (Fin v → ℤ))
    (hEq : ∀ s : Fin d ⊕ Fin d, Sum.elim L₁ R₁ (σ.symm s) = Sum.elim L₂ R₂ s) :
    ((Fintype.piFinset fun t : Fin d ↦ (L₁ t ×ˢ R₁ t).map (concatMonomialEmb v v)).map
      (powMonomialEmb d (v + v))).map
      (renameMonomialEmb
        ((varIdxEquiv d v).trans ((Equiv.prodCongr σ (Equiv.refl (Fin v))).trans
          (varIdxEquiv d v).symm))) =
    (Fintype.piFinset fun t : Fin d ↦ (L₂ t ×ˢ R₂ t).map (concatMonomialEmb v v)).map
      (powMonomialEmb d (v + v)) := by
  set e := (varIdxEquiv d v).trans ((Equiv.prodCongr σ (Equiv.refl (Fin v))).trans
    (varIdxEquiv d v).symm)
  ext u
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
    rw [mem_pairPow_iff] at hu₀ ⊢
    intro s
    have hs := hu₀ (σ.symm s)
    rw [hEq s] at hs
    have hfn : (fun i ↦ renameMonomialEmb e u₀ ((varIdxEquiv d v).symm (s, i))) =
        (fun i ↦ u₀ ((varIdxEquiv d v).symm (σ.symm s, i))) := by
      funext i; simp [e]
    rwa [hfn]
  · intro hu
    refine Finset.mem_map.mpr ⟨renameMonomialEmb e.symm u, ?_, by funext k; simp⟩
    rw [mem_pairPow_iff] at hu ⊢
    intro s
    have hs := hu (σ s)
    rw [← hEq (σ s), Equiv.symm_apply_apply] at hs
    have hfn : (fun i ↦ renameMonomialEmb e.symm u ((varIdxEquiv d v).symm (s, i))) =
        (fun i ↦ u ((varIdxEquiv d v).symm (σ s, i))) := by
      funext i; simp [e]
    rwa [hfn]

private theorem wordPairShape_iso_generalPairedShape (d : ℕ) {v m : ℕ} (P : Shape v)
    (isDual : Fin m → Bool) (w : (Fin d → Fin m) × (Fin d → Fin m))
    (hbal : (univ.filter fun t : Fin d ↦ isDual (w.1 t) = true).card =
      (univ.filter fun t : Fin d ↦ isDual (w.2 t) = true).card) :
    (wordPairShape d P isDual w).Iso (generalPairedShape d P) := by
  classical
  set h := (univ.filter fun t : Fin d ↦ isDual (w.1 t) = true).card
  have hle : h ≤ d := (Finset.card_filter_le _ _).trans (by simp)
  let flag : Fin d ⊕ Fin d → Bool := Sum.elim (fun t ↦ isDual (w.1 t)) (fun t ↦ !isDual (w.2 t))
  let S : Finset (Fin d ⊕ Fin d) :=
    (univ.filter fun t : Fin d ↦ isDual (w.1 t) = false).disjSum
      (univ.filter fun t : Fin d ↦ isDual (w.2 t) = true)
  have hS : ∀ s, s ∈ S ↔ flag s = false := by rintro (t | t) <;> simp [S, flag]
  have hneg : (univ.filter fun t : Fin d ↦ isDual (w.1 t) = false).card = d - h := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (p := fun t ↦ isDual (w.1 t) = true)
    have hfn : (univ.filter fun t : Fin d ↦ ¬isDual (w.1 t) = true) =
        (univ.filter fun t : Fin d ↦ isDual (w.1 t) = false) := by ext t; simp
    rw [hfn, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hcardS : Fintype.card {s // s ∈ S} = d := by
    rw [Fintype.card_coe, Finset.card_disjSum, hneg, ← hbal]; omega
  have hcardC : Fintype.card {s // s ∉ S} = d := by
    rw [Fintype.card_subtype_compl, hcardS, Fintype.card_sum, Fintype.card_fin]; omega
  let σ : Fin d ⊕ Fin d ≃ Fin d ⊕ Fin d :=
    ((Equiv.sumCompl (· ∈ S)).symm).trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hcardS) (Fintype.equivFinOfCardEq hcardC))
  have hflag_symm : ∀ s : Fin d ⊕ Fin d,
      pdShape P (flag (σ.symm s)) = Sum.elim (fun _ ↦ P) (fun _ ↦ P.dual) s := by
    rintro (t | t)
    · have hm : σ.symm (Sum.inl t) ∈ S := ((Fintype.equivFinOfCardEq hcardS).symm t).2
      rw [(hS _).mp hm]; rfl
    · have hm : σ.symm (Sum.inr t) ∉ S := ((Fintype.equivFinOfCardEq hcardC).symm t).2
      have hne := mt (hS _).mpr hm
      cases hfl : flag (σ.symm (Sum.inr t))
      · exact (hne hfl).elim
      · rfl
  refine Shape.iso_iff.mpr ⟨(varIdxEquiv d v).trans
    ((Equiv.prodCongr σ (Equiv.refl (Fin v))).trans (varIdxEquiv d v).symm),
    Shape.ext ?_ ?_ ?_⟩
  · simpa only [Shape.rename_leftSupp, wordPairShape, generalPairedShape_leftSupp d rfl,
      generalPairedLeftSupp] using
      (pairPow_map_sigma σ (fun _ ↦ P.leftSupp) (fun _ ↦ P.leftSupp)
        (fun _ ↦ P.leftSupp) (fun _ ↦ P.leftSupp)
        (fun s ↦ by cases σ.symm s <;> cases s <;> rfl)).symm
  · simpa only [Shape.rename_rightSupp, wordPairShape, generalPairedShape, Shape.tpow_rightSupp,
      Shape.tprod_rightSupp] using
      (pairPow_map_sigma σ (fun t ↦ (pdShape P (isDual (w.1 t))).rightSupp)
        (fun t ↦ (pdShape P (!isDual (w.2 t))).rightSupp)
        (fun _ ↦ P.rightSupp) (fun _ ↦ P.dual.rightSupp)
        (fun s ↦ by
          have hf := congrArg Shape.rightSupp (hflag_symm s)
          rcases hq : σ.symm s with q | q <;> cases s <;> simpa [flag, hq] using hf)).symm
  · simpa only [Shape.rename_outSupp, wordPairShape, generalPairedShape, Shape.tpow_outSupp,
      Shape.tprod_outSupp] using
      (pairPow_map_sigma σ (fun t ↦ (pdShape P (isDual (w.1 t))).outSupp)
        (fun t ↦ (pdShape P (!isDual (w.2 t))).outSupp)
        (fun _ ↦ P.outSupp) (fun _ ↦ P.dual.outSupp)
        (fun s ↦ by
          have hf := congrArg Shape.outSupp (hflag_symm s)
          rcases hq : σ.symm s with q | q <;> cases s <;> simpa [flag, hq] using hf)).symm

/-- Tensor-power equivalence on left leg `(Fin d → I₂ × (Fin a × Fin b)) ≃
I₂^{⊗ d} × (Fin (a^d) × Fin (b^d))`. -/
private def powLegEquiv {d v a b : ℕ} {S : Finset (Fin v → ℤ)}
    {Sd : Finset (Fin (d * v) → ℤ)}
    (hSd : Sd = (Fintype.piFinset fun _ : Fin d ↦ S).map (powMonomialEmb d v)) :
    (Fin d → S × (Fin a × Fin b)) ≃ (Sd × (Fin (a ^ d) × Fin (b ^ d))) :=
  (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ S) (fun _ ↦ Fin a × Fin b)).trans
    (Equiv.prodCongr
      ((tpowSuppEquiv d S).trans
        (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) hSd.symm)))
      ((Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ Fin a) (fun _ ↦ Fin b)).trans
        (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)))

private def powDepSuppEquiv {d v : ℕ} (S : Fin d → Finset (Fin v → ℤ)) :
    (∀ t : Fin d, S t) ≃ (Fintype.piFinset S).map (powMonomialEmb d v) where
  toFun f := ⟨powMonomialEmb d v (fun t ↦ (f t).1),
    mem_map.mpr ⟨fun t ↦ (f t).1, Fintype.mem_piFinset.mpr fun t ↦ (f t).2, rfl⟩⟩
  invFun w := fun t ↦ ⟨fun j ↦ w.1 (finProdFinEquiv (t, j)), by
    rcases mem_map.mp w.2 with ⟨g, hg, hgw⟩
    have hgt : (fun j ↦ w.1 (finProdFinEquiv (t, j))) = g t := funext fun j ↦ by
      rw [← hgw, powMonomialEmb_apply]
    rw [hgt]; exact Fintype.mem_piFinset.mp hg t⟩
  left_inv f := funext fun t ↦ Subtype.ext (funext fun j ↦ powMonomialEmb_apply d v _ t j)
  right_inv w := Subtype.ext (funext fun k ↦ by
    dsimp only
    have hk : k = finProdFinEquiv (finProdFinEquiv.symm k) :=
      (finProdFinEquiv.apply_symm_apply k).symm
    conv_lhs => rw [hk, powMonomialEmb_apply]
    exact congrArg w.1 hk.symm)

private def powFamilyEquiv {d v k a b : ℕ} (G : Fin k → Finset (Fin v → ℤ))
    {Sd : (Fin d → Fin k) → Finset (Fin (d * v) → ℤ)}
    (hSd : ∀ w, Sd w = (Fintype.piFinset fun t : Fin d ↦ G (w t)).map (powMonomialEmb d v)) :
    (Fin d → Σ i : Fin k, G i × (Fin a × Fin b)) ≃
      (Σ w : Fin d → Fin k, Sd w × (Fin (a ^ d) × Fin (b ^ d))) :=
  let step1 : (Fin d → Σ i : Fin k, G i × (Fin a × Fin b)) ≃
      (Σ w : Fin d → Fin k, ∀ t : Fin d, G (w t) × (Fin a × Fin b)) :=
    { toFun := fun f ↦ ⟨fun t ↦ (f t).1, fun t ↦ (f t).2⟩
      invFun := fun s t ↦ ⟨s.1 t, s.2 t⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  step1.trans (Equiv.sigmaCongrRight fun w ↦
    ({ toFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
       invFun := fun s t ↦ (s.1 t, s.2 t)
       left_inv := fun _ ↦ rfl
       right_inv := fun ⟨_, _⟩ ↦ rfl } :
      (∀ t : Fin d, G (w t) × (Fin a × Fin b)) ≃
        ((∀ t : Fin d, G (w t)) × (Fin d → Fin a × Fin b))).trans
      (Equiv.prodCongr
        ((powDepSuppEquiv fun t ↦ G (w t)).trans
          (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) (hSd w).symm)))
        ((Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ Fin a) (fun _ ↦ Fin b)).trans
          (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv))))

private theorem amplify_core {K : Type*} [CommRing K] {v d m n p q r h : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {I : Finset (Fin v → ℤ)} {Pt Ps : Shape v}
    (hPt : Pt.leftSupp = I) (hPs : Ps.leftSupp = I)
    {T : Fin m → SelectedProd}
    (hFM : ∀ i, T i = Pt.withDims p q r ∨ T i = Pt.dual.withDims p q r)
    (hT : SameLeftWitness v I p q T)
    (hdeg : Cslib.Tensor.IsSLDegen id h (hT.slTensor K)
      ((SameLeftWitness.ofShapes (fun _ : Fin n ↦ hPs) p q r).slTensor K)) :
    let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
    let u := n ^ (2 * d)
    ∃ (h' : ℕ) (U : Fin w → Shape (d * (v + v))),
      (h = 0 → h' = 0) ∧
      (∀ i, (U i).leftSupp = generalPairedLeftSupp d I) ∧
      (∀ i, (U i).Iso (generalPairedShape d Pt)) ∧
      ∃ hU : SameLeftWitness (d * (v + v)) (generalPairedLeftSupp d I) ((p * q) ^ d) ((p * q) ^ d)
          (fun i ↦ (U i).withDims ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))),
        Cslib.Tensor.IsSLDegen id h' (hU.slTensor K)
          ((SameLeftWitness.ofShapes (fun _ : Fin u ↦ generalPairedShape_leftSupp d hPs)
            ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))).slTensor K) := by
  classical
  intro w u
  -- Classify each target slot `i : Fin m` as `Pt` (`false`) or `Pt.dual` (`true`)
  let isMid : Fin m → Bool := fun i ↦ if T i = Pt.withDims p q r then false else true
  have hTi_eq : ∀ i, T i = (pdShape Pt (isMid i)).withDims p q r := fun i ↦ by
    dsimp only [isMid]
    split_ifs with hf
    · exact hf
    · rcases hFM i with h1 | h2
      · exact (hf h1).elim
      · exact h2
  -- Standardize target family to `T₀ i = (pdShape Pt (isMid i)).withDims p q r`
  let T₀ : Fin m → SelectedProd := fun i ↦ (pdShape Pt (isMid i)).withDims p q r
  let hT₀ : SameLeftWitness v I p q T₀ :=
    SameLeftWitness.ofShapes (fun i ↦ pdShape_leftSupp hPt (isMid i)) p q r
  let S₀ : Fin n → SelectedProd := fun _ ↦ Ps.withDims p q r
  let hS₀ : SameLeftWitness v I p q S₀ :=
    SameLeftWitness.ofShapes (fun _ ↦ hPs) p q r
  have hdeg₀ : Cslib.Tensor.IsSLDegen id h (hT₀.slTensor K) (hS₀.slTensor K) := by
    have hT_eq : T = T₀ := funext hTi_eq
    have hrel : ∀ (T' : Fin m → SelectedProd) (hT' : SameLeftWitness v I p q T'),
        T' = T₀ → Cslib.Tensor.IsSLDegen id h (hT'.slTensor K) (hS₀.slTensor K) →
          Cslib.Tensor.IsSLDegen id h (hT₀.slTensor K) (hS₀.slTensor K) := by
      rintro _ hT' rfl hd'; exact hd'
    exact hrel T hT hT_eq hdeg
  -- Step 1 & 2: Dualize via Lemma 2.8 (`dual`), pair with primal via Lemma 2.7 (`tprod`), and
  -- commute `q * p = p * q` on the shared second left dimension
  let I₂ := (I ×ˢ I).map (concatMonomialEmb v v)
  let pairSh : Fin (m * m) → Shape (v + v) := fun idx ↦
    (pdShape Pt (isMid (finProdFinEquiv.symm idx).1)).tprod
      (pdShape Pt (!isMid (finProdFinEquiv.symm idx).2))
  have hpairL : ∀ idx, (pairSh idx).leftSupp = I₂ := fun idx ↦ by
    simp [pairSh, I₂, pdShape_leftSupp hPt]
  let srcPair : Shape (v + v) := Ps.tprod Ps.dual
  have hsrcPairL : srcPair.leftSupp = I₂ := by
    rw [Shape.tprod_leftSupp, Shape.dual_leftSupp, hPs]
  let hTpair := SameLeftWitness.ofShapes hpairL (p * q) (p * q) (r * r)
  let hSpair := SameLeftWitness.ofShapes (fun _ : Fin (n * n) ↦ hsrcPairL) (p * q) (p * q) (r * r)
  have hTd_eq : (fun i ↦ (T₀ i).dual) = fun i ↦ (pdShape Pt (!isMid i)).withDims q p r :=
    funext fun i ↦ (SelectedProd.dual_withDims _ p q r).trans
      (congrArg (fun S ↦ S.withDims q p r) (pdShape_dual Pt (isMid i)))
  have hSd_eq : (fun j ↦ (S₀ j).dual) = fun _ : Fin n ↦ Ps.dual.withDims q p r :=
    funext fun _ ↦ SelectedProd.dual_withDims Ps p q r
  obtain ⟨h₂, hh₂0, hdeg_pair⟩ :
      ∃ h₂ : ℕ, (h = 0 → h₂ = 0) ∧
        Cslib.Tensor.IsSLDegen id h₂ (hTpair.slTensor K) (hSpair.slTensor K) := by
    have hqp : ∀ h₂ (Td' : Fin m → SelectedProd) (Sd' : Fin n → SelectedProd)
        (hTd' : SameLeftWitness v I q p Td') (hSd' : SameLeftWitness v I q p Sd'),
        Td' = (fun i ↦ (pdShape Pt (!isMid i)).withDims q p r) →
        Sd' = (fun _ : Fin n ↦ Ps.dual.withDims q p r) →
        Cslib.Tensor.IsSLDegen id h₂ ((hT₀.tprod hTd').slTensor K) ((hS₀.tprod hSd').slTensor K) →
          Cslib.Tensor.IsSLDegen id h₂ (hTpair.slTensor K) (hSpair.slTensor K) := by
      rintro h₂ _ _ hTd' hSd' rfl rfl hd₂
      change Cslib.Tensor.IsSLDegen id h₂
        ((SameLeftWitness.ofShapes hpairL (p * q) (q * p) (r * r)).slTensor K)
        ((SameLeftWitness.ofShapes (fun _ : Fin (n * n) ↦ hsrcPairL)
          (p * q) (q * p) (r * r)).slTensor K) at hd₂
      rwa [Nat.mul_comm q p] at hd₂
    by_cases hh0 : h = 0
    · subst hh0
      have hp1 := (hasExactSLPP_iff_isSLDegen_zero hm hT₀ hS₀).mpr hdeg₀
      have hp12 := (hasExactSLPP_iff_isSLDegen_zero (Nat.mul_le_mul hm hm) _ _).mp
        (hp1.tprod hm hm (hp1.dual hm))
      exact ⟨0, fun _ ↦ rfl, hqp 0 _ _ hT₀.dual hS₀.dual hTd_eq hSd_eq hp12⟩
    · have hp1 := (hasModEpsSLPP_iff_exists_isSLDegen hm hT₀ hS₀).mpr ⟨h, hdeg₀⟩
      rcases (hasModEpsSLPP_iff_exists_isSLDegen (Nat.mul_le_mul hm hm) _ _).mp
        (hp1.tprod hm hm (hp1.dual hm)) with ⟨h₂, hd₂⟩
      exact ⟨h₂, fun h0 ↦ (hh0 h0).elim, hqp h₂ _ _ hT₀.dual hS₀.dual hTd_eq hSd_eq hd₂⟩
  -- Step 3: Take `d`-th tensor power and select `w = ⌈m^{2d} / (d + 1)⌉₊` balanced targets
  let hpow := hdeg_pair.tpow d
  -- Count balanced word pairs using Claim 3.3
  let Fset := univ.filter fun i : Fin m ↦ isMid i = false
  let Mset := univ.filter fun i : Fin m ↦ isMid i = true
  let f := Fset.card
  let g := Mset.card
  have hfg : f + g = m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := fun i ↦ isMid i = false)
    have hnot : (univ.filter fun i : Fin m ↦ ¬isMid i = false) = Mset := by ext i; simp [Mset]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum
  let eAlph : Fin f ⊕ Fin g ≃ Fin m :=
    (Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm
      (Fintype.equivFinOfCardEq (Fintype.card_coe Mset)).symm).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : isMid i = false then
            Sum.inl ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
          else
            Sum.inr ⟨i, mem_filter.mpr ⟨mem_univ i, by simpa using hi⟩⟩
        left_inv := fun s ↦ by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · have hif : isMid i = false := (mem_filter.mp hi).2; simp [hif]
          · have hif : ¬isMid i = false := by simp [(mem_filter.mp hi).2]
            simp [hif]
        right_inv := fun i ↦ by by_cases hi : isMid i = false <;> simp [hi] }
  have heAlph_mid : ∀ s : Fin f ⊕ Fin g, isMid (eAlph s) = s.isRight := by
    rintro (x | x)
    · exact (mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm x).2).2
    · exact (mem_filter.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe Mset)).symm x).2).2
  let balSet : Finset ((Fin d → Fin m) × (Fin d → Fin m)) :=
    univ.filter fun pair ↦
      (univ.filter fun t ↦ isMid (pair.1 t) = true).card =
        (univ.filter fun t ↦ isMid (pair.2 t) = true).card
  have hbal_card : (balancedWords f g d).card ≤ balSet.card := by
    refine Finset.card_le_card_of_injOn
      (fun pair ↦ (fun t ↦ eAlph (pair.1 t), fun t ↦ eAlph ((Equiv.sumComm _ _) (pair.2 t))))
      ?_ ?_
    · intro ⟨w₁, w₂⟩ hw
      simp only [Finset.mem_coe, balancedWords, mem_filter, mem_univ, true_and] at hw
      simp only [Finset.mem_coe, balSet, mem_filter, mem_univ, true_and, heAlph_mid]
      have h1 : (univ.filter fun t ↦ (w₁ t).isRight = true).card +
          (univ.filter fun t ↦ (w₂ t).isRight = true).card = d := hw.2
      have h2 : (univ.filter fun t ↦ ((Equiv.sumComm _ _) (w₂ t)).isRight = true) =
          (univ.filter fun t ↦ (w₂ t).isLeft = true) := by ext t; cases w₂ t <;> simp
      have h3 : (univ.filter fun t ↦ (w₂ t).isLeft = true).card +
          (univ.filter fun t ↦ (w₂ t).isRight = true).card = d := by
        have hn : (univ.filter fun t ↦ (w₂ t).isRight = true) =
            (univ.filter fun t ↦ ¬(w₂ t).isLeft = true) := by ext t; cases w₂ t <;> simp
        rw [hn, Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
      rw [h2]; omega
    · intro ⟨w₁, w₂⟩ _ ⟨w₁', w₂'⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (funext fun t ↦ eAlph.injective (congrFun h1 t))
        (funext fun t ↦ (Equiv.sumComm _ _).injective (eAlph.injective (congrFun h2 t)))
  have hw_le : w ≤ balSet.card := by
    refine (Nat.ceil_le.mpr ?_).trans hbal_card
    have hc := balanced_word_count_ge hd (by omega : 1 ≤ f + g)
    rwa [hfg] at hc
  obtain ⟨embBal⟩ := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin, Fintype.card_coe] : Fintype.card (Fin w) ≤ Fintype.card balSet)
  let pickWord : Fin w → (Fin d → Fin (m * m)) := fun i t ↦
    finProdFinEquiv ((embBal i).1.1 t, (embBal i).1.2 t)
  have hpick_inj : Function.Injective pickWord := fun i₁ i₂ heq ↦ embBal.injective (Subtype.ext (by
    refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
    · exact (Prod.mk.inj (finProdFinEquiv.injective (congrFun heq t))).1
    · exact (Prod.mk.inj (finProdFinEquiv.injective (congrFun heq t))).2))
  let U : Fin w → Shape (d * (v + v)) := fun i ↦ wordPairShape d Pt isMid (embBal i).1
  have hUL : ∀ i, (U i).leftSupp = generalPairedLeftSupp d I := fun _ ↦ by
    dsimp only [U, wordPairShape]; rw [hPt]
  have hUIso : ∀ i, (U i).Iso (generalPairedShape d Pt) := fun i ↦
    wordPairShape_iso_generalPairedShape d Pt isMid (embBal i).1 (mem_filter.mp (embBal i).2).2
  let hU := SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))
  let hSrc := SameLeftWitness.ofShapes (fun _ : Fin u ↦ generalPairedShape_leftSupp d hPs)
    ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))
  refine ⟨d * h₂, U, fun h0 ↦ by rw [hh₂0 h0, Nat.mul_zero], hUL, hUIso, hU, ?_⟩
  -- Reindex `hpow` directly to `allWords` SL-tensor, then restrict targets along `pickWord`
  have hrpow : (r * r) ^ d = r ^ (2 * d) := by rw [← sq, ← pow_mul]
  let eL : (Fin d → I₂ × (Fin (p * q) × Fin (p * q))) ≃
      (generalPairedLeftSupp d I × (Fin ((p * q) ^ d) × Fin ((p * q) ^ d))) :=
    powLegEquiv rfl
  let eRcol : Fin ((r * r) ^ d) ≃ Fin (r ^ (2 * d)) := finCongr hrpow
  have hUR_eq : ∀ i, (U i).rightSupp =
      (Fintype.piFinset fun t : Fin d ↦ (pairSh (pickWord i t)).rightSupp).map
        (powMonomialEmb d (v + v)) := fun i ↦ by
    simp only [U, wordPairShape, pairSh, pickWord, Equiv.symm_apply_apply, Shape.tprod_rightSupp]
  have hUO_eq : ∀ i, (U i).outSupp =
      (Fintype.piFinset fun t : Fin d ↦ (pairSh (pickWord i t)).outSupp).map
        (powMonomialEmb d (v + v)) := fun i ↦ by
    simp only [U, wordPairShape, pairSh, pickWord, Equiv.symm_apply_apply, Shape.tprod_outSupp]
  let eTR_all := powFamilyEquiv (d := d) (a := p * q) (b := r * r)
    (fun idx ↦ (pairSh idx).rightSupp) (fun _ ↦ rfl)
  let eTO_all := powFamilyEquiv (d := d) (a := p * q) (b := r * r)
    (fun idx ↦ (pairSh idx).outSupp) (fun _ ↦ rfl)
  let fTR : FamilyRightIdx (fun i ↦ (U i).withDims ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) →
      (Fin d → FamilyRightIdx (fun idx ↦ (pairSh idx).withDims (p * q) (p * q) (r * r))) :=
    fun ⟨i, y, b₀, c₀⟩ ↦ eTR_all.symm
      ⟨pickWord i, Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) (hUR_eq i)) y,
        (b₀, eRcol.symm c₀)⟩
  let fTO : FamilyOutIdx (fun i ↦ (U i).withDims ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) →
      (Fin d → FamilyOutIdx (fun idx ↦ (pairSh idx).withDims (p * q) (p * q) (r * r))) :=
    fun ⟨i, z, a₀, c₀⟩ ↦ eTO_all.symm
      ⟨pickWord i, Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type _)) (hUO_eq i)) z,
        (a₀, eRcol.symm c₀)⟩
  let eWordSrc : (Fin d → Fin (n * n)) ≃ Fin u :=
    Fintype.equivFinOfCardEq (by simp [u, ← sq, ← pow_mul])
  have hSR : (generalPairedShape d Ps).rightSupp =
      (Fintype.piFinset fun _ : Fin d ↦ srcPair.rightSupp).map (powMonomialEmb d (v + v)) :=
    Shape.tpow_rightSupp d srcPair
  have hSO : (generalPairedShape d Ps).outSupp =
      (Fintype.piFinset fun _ : Fin d ↦ srcPair.outSupp).map (powMonomialEmb d (v + v)) :=
    Shape.tpow_outSupp d srcPair
  let eSR : (Fin d → FamilyRightIdx (fun _ : Fin (n * n) ↦
      srcPair.withDims (p * q) (p * q) (r * r))) ≃
      FamilyRightIdx (fun _ : Fin u ↦
        (generalPairedShape d Ps).withDims ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) :=
    (powFamilyEquiv (d := d) (a := p * q) (b := r * r)
      (fun _ : Fin (n * n) ↦ srcPair.rightSupp) (fun _ ↦ hSR)).trans
      { toFun := fun ⟨w₀, y₀, b₀, c₀⟩ ↦ ⟨eWordSrc w₀, y₀, (b₀, eRcol c₀)⟩
        invFun := fun ⟨j₀, y₀, b₀, c₀⟩ ↦ ⟨eWordSrc.symm j₀, y₀, (b₀, eRcol.symm c₀)⟩
        left_inv := fun ⟨w₀, _, _, c₀⟩ ↦
          Sigma.ext (eWordSrc.symm_apply_apply w₀)
            (heq_of_eq (Prod.ext rfl (Prod.ext rfl (eRcol.symm_apply_apply c₀))))
        right_inv := fun ⟨j₀, _, _, c₀⟩ ↦
          Sigma.ext (eWordSrc.apply_symm_apply j₀)
            (heq_of_eq (Prod.ext rfl (Prod.ext rfl (eRcol.apply_symm_apply c₀)))) }
  let eSO : (Fin d → FamilyOutIdx (fun _ : Fin (n * n) ↦
      srcPair.withDims (p * q) (p * q) (r * r))) ≃
      FamilyOutIdx (fun _ : Fin u ↦
        (generalPairedShape d Ps).withDims ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) :=
    (powFamilyEquiv (d := d) (a := p * q) (b := r * r)
      (fun _ : Fin (n * n) ↦ srcPair.outSupp) (fun _ ↦ hSO)).trans
      { toFun := fun ⟨w₀, z₀, a₀, c₀⟩ ↦ ⟨eWordSrc w₀, z₀, (a₀, eRcol c₀)⟩
        invFun := fun ⟨j₀, z₀, a₀, c₀⟩ ↦ ⟨eWordSrc.symm j₀, z₀, (a₀, eRcol.symm c₀)⟩
        left_inv := fun ⟨w₀, _, _, c₀⟩ ↦
          Sigma.ext (eWordSrc.symm_apply_apply w₀)
            (heq_of_eq (Prod.ext rfl (Prod.ext rfl (eRcol.symm_apply_apply c₀))))
        right_inv := fun ⟨j₀, _, _, c₀⟩ ↦
          Sigma.ext (eWordSrc.apply_symm_apply j₀)
            (heq_of_eq (Prod.ext rfl (Prod.ext rfl (eRcol.apply_symm_apply c₀)))) }
  have hite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : K) else 0) = if Q then 1 else 0 := by
    intro P Q _ _ h
    by_cases hp : P
    · exact (ite_eq_left hp).trans (ite_eq_left (h.mp hp)).symm
    · exact (ite_eq_right hp).trans (ite_eq_right (mt h.mpr hp)).symm
  have hfin : ∀ {s : ℕ} (u₁ u₂ : Fin (s ^ d)),
      (∀ t, (finFunctionFinEquiv.symm u₁ t).val = (finFunctionFinEquiv.symm u₂ t).val) ↔
        u₁.val = u₂.val := fun u₁ u₂ ↦ by
    simp only [← Fin.ext_iff, ← funext_iff, EmbeddingLike.apply_eq_iff_eq]
  have hcast_apply : ∀ {A B : Finset (Fin (d * (v + v)) → ℤ)} (he : A = B) (x : A),
      (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) he) x).1 = x.1 := by
    intro A B he x; subst he; rfl
  have hcast_symm : ∀ {A B : Finset (Fin (d * (v + v)) → ℤ)} (he : A = B) (x : B),
      ((Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) he)).symm x).1 = x.1 := by
    intro A B he x; subst he; rfl
  have hpullT : Cslib.Tensor.restrict (Cslib.Tensor.incl eL.symm : Matrix _ _ K[X])
      (Cslib.Tensor.incl fTR) (Cslib.Tensor.incl fTO)ᵀ
      ((Cslib.Tensor.tpow d (hTpair.slTensor K)).map Polynomial.C) =
      (hU.slTensor K).map Polynomial.C := by
    funext x ⟨i₂, y, b₀, c₂⟩ ⟨i₃, z, a₀, c₃⟩
    rw [Cslib.Tensor.restrict_incl]
    simp only [Cslib.Tensor.map_apply, Cslib.Tensor.tpow_apply]
    by_cases hij : i₂ = i₃
    · subst hij
      rw [hU.slTensor_apply_same K, hU.toTensor_leftIdxEquiv_symm K]
      congr 1
      have hterm : ∀ t : Fin d, hTpair.slTensor K (eL.symm x t) (fTR ⟨i₂, y, b₀, c₂⟩ t)
          (fTO ⟨i₂, z, a₀, c₃⟩ t) =
          (if (fun k ↦ x.1.1 (finProdFinEquiv (t, k))) +
              (fun k ↦ y.1 (finProdFinEquiv (t, k))) =
              (fun k ↦ z.1 (finProdFinEquiv (t, k))) then (1 : K) else 0) *
          (if (finFunctionFinEquiv.symm x.2.1 t).val = (finFunctionFinEquiv.symm a₀ t).val ∧
              (finFunctionFinEquiv.symm x.2.2 t).val = (finFunctionFinEquiv.symm b₀ t).val ∧
              (finFunctionFinEquiv.symm (eRcol.symm c₂) t).val =
                (finFunctionFinEquiv.symm (eRcol.symm c₃) t).val then 1 else 0) := fun t ↦ by
        let y' := (powDepSuppEquiv fun s ↦ (pairSh (pickWord i₂ s)).rightSupp).symm
          (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) (hUR_eq i₂)) y) t
        let z' := (powDepSuppEquiv fun s ↦ (pairSh (pickWord i₂ s)).outSupp).symm
          (Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) (hUO_eq i₂)) z) t
        let x' := (tpowSuppEquiv d I₂).symm x.1 t
        change hTpair.slTensor K
          (x', (finFunctionFinEquiv.symm x.2.1 t, finFunctionFinEquiv.symm x.2.2 t))
          ⟨pickWord i₂ t, y',
            (finFunctionFinEquiv.symm b₀ t, finFunctionFinEquiv.symm (eRcol.symm c₂) t)⟩
          ⟨pickWord i₂ t, z',
            (finFunctionFinEquiv.symm a₀ t, finFunctionFinEquiv.symm (eRcol.symm c₃) t)⟩ = _
        rw [hTpair.slTensor_apply_same K, hTpair.toTensor_leftIdxEquiv_symm K]
        have hx' : x'.1 = fun k ↦ x.1.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ (powMonomialEmb_apply d (v + v)
            (fun s ↦ ((tpowSuppEquiv d I₂).symm x.1 s).1) t k).symm.trans
            (congrFun ((tpowSuppEquiv_apply_val d I₂ _).symm.trans
              (congrArg Subtype.val ((tpowSuppEquiv d I₂).apply_symm_apply x.1)))
              (finProdFinEquiv (t, k)))
        have hy' : y'.1 = fun k ↦ y.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ congrFun (hcast_apply (hUR_eq i₂) y) (finProdFinEquiv (t, k))
        have hz' : z'.1 = fun k ↦ z.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ congrFun (hcast_apply (hUO_eq i₂) z) (finProdFinEquiv (t, k))
        refine congrArg₂ (· * ·) (hite (iff_of_eq (congrArg₂ (· = ·)
          (congrArg₂ (fun a b : Fin (v + v) → ℤ ↦ a + b) hx' hy') hz'))) rfl
      simp only [hterm, Finset.prod_mul_distrib, Fintype.prod_ite_zero, Finset.prod_const_one]
      have hmon : (∀ t : Fin d, (fun k ↦ x.1.1 (finProdFinEquiv (t, k))) +
            (fun k ↦ y.1 (finProdFinEquiv (t, k))) =
            (fun k ↦ z.1 (finProdFinEquiv (t, k)))) ↔
          (fun k ↦ x.1.1 (Fin.cast (hU.numVars_eq i₂) k)) + y.1 = z.1 :=
        ⟨fun hm ↦ funext fun k ↦ by
          rcases finProdFinEquiv.surjective k with ⟨⟨t, j⟩, rfl⟩
          exact congrFun (hm t) j,
         fun hm t ↦ funext fun j ↦ congrFun hm (finProdFinEquiv (t, j))⟩
      refine congrArg₂ (· * ·) (hite hmon) (hite ?_)
      simp only [forall_and]
      exact and_congr (hfin x.2.1 a₀) (and_congr (hfin x.2.2 b₀)
        (hfin (eRcol.symm c₂) (eRcol.symm c₃)))
    · rw [hU.slTensor_apply_of_ne K x hij]
      have hne_w : pickWord i₂ ≠ pickWord i₃ := fun h ↦ hij (hpick_inj h)
      obtain ⟨t₀, ht₀⟩ : ∃ t, pickWord i₂ t ≠ pickWord i₃ t := Function.ne_iff.mp hne_w
      refine congrArg Polynomial.C (Finset.prod_eq_zero (mem_univ t₀) ?_)
      exact hTpair.slTensor_apply_of_ne K (eL.symm x t₀) ht₀ _ _
  have hreS : Cslib.Tensor.reindex eL eSR eSO (Cslib.Tensor.tpow d (hSpair.slTensor K)) =
      hSrc.slTensor K := by
    funext x ⟨j₂, y, b₀, c₂⟩ ⟨j₃, z, a₀, c₃⟩
    rw [Cslib.Tensor.reindex_apply, Cslib.Tensor.tpow_apply]
    by_cases hjj : j₂ = j₃
    · subst hjj
      rw [hSrc.slTensor_apply_same K, hSrc.toTensor_leftIdxEquiv_symm K]
      have hterm : ∀ t : Fin d, hSpair.slTensor K (eL.symm x t)
          (eSR.symm ⟨j₂, y, b₀, c₂⟩ t) (eSO.symm ⟨j₂, z, a₀, c₃⟩ t) =
          (if (fun k ↦ x.1.1 (finProdFinEquiv (t, k))) +
              (fun k ↦ y.1 (finProdFinEquiv (t, k))) =
              (fun k ↦ z.1 (finProdFinEquiv (t, k))) then (1 : K) else 0) *
          (if (finFunctionFinEquiv.symm x.2.1 t).val = (finFunctionFinEquiv.symm a₀ t).val ∧
              (finFunctionFinEquiv.symm x.2.2 t).val = (finFunctionFinEquiv.symm b₀ t).val ∧
              (finFunctionFinEquiv.symm (eRcol.symm c₂) t).val =
                (finFunctionFinEquiv.symm (eRcol.symm c₃) t).val then 1 else 0) := fun t ↦ by
        let y' := (powDepSuppEquiv fun _ : Fin d ↦ srcPair.rightSupp).symm
          ((Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) hSR.symm)).symm y) t
        let z' := (powDepSuppEquiv fun _ : Fin d ↦ srcPair.outSupp).symm
          ((Equiv.cast (congrArg (fun X : Finset _ ↦ (X : Type)) hSO.symm)).symm z) t
        let x' := (tpowSuppEquiv d I₂).symm x.1 t
        have hSR_eq : eSR.symm ⟨j₂, y, b₀, c₂⟩ t =
          ⟨eWordSrc.symm j₂ t, y',
            (finFunctionFinEquiv.symm b₀ t, finFunctionFinEquiv.symm (eRcol.symm c₂) t)⟩ := rfl
        have hSO_eq : eSO.symm ⟨j₂, z, a₀, c₃⟩ t =
          ⟨eWordSrc.symm j₂ t, z',
            (finFunctionFinEquiv.symm a₀ t, finFunctionFinEquiv.symm (eRcol.symm c₃) t)⟩ := rfl
        rw [hSR_eq, hSO_eq, hSpair.slTensor_apply_same K, hSpair.toTensor_leftIdxEquiv_symm K]
        have hx' : x'.1 = fun k ↦ x.1.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ (powMonomialEmb_apply d (v + v)
            (fun s ↦ ((tpowSuppEquiv d I₂).symm x.1 s).1) t k).symm.trans
            (congrFun ((tpowSuppEquiv_apply_val d I₂ _).symm.trans
              (congrArg Subtype.val ((tpowSuppEquiv d I₂).apply_symm_apply x.1)))
              (finProdFinEquiv (t, k)))
        have hy' : y'.1 = fun k ↦ y.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ congrFun (hcast_symm hSR.symm y) (finProdFinEquiv (t, k))
        have hz' : z'.1 = fun k ↦ z.1 (finProdFinEquiv (t, k)) :=
          funext fun k ↦ congrFun (hcast_symm hSO.symm z) (finProdFinEquiv (t, k))
        refine congrArg₂ (· * ·) (hite (iff_of_eq (congrArg₂ (· = ·)
          (congrArg₂ (fun a b : Fin (v + v) → ℤ ↦ a + b) hx' hy') hz'))) rfl
      simp only [hterm, Finset.prod_mul_distrib, Fintype.prod_ite_zero, Finset.prod_const_one]
      have hmon : (∀ t : Fin d, (fun k ↦ x.1.1 (finProdFinEquiv (t, k))) +
            (fun k ↦ y.1 (finProdFinEquiv (t, k))) =
            (fun k ↦ z.1 (finProdFinEquiv (t, k)))) ↔
          (fun k ↦ x.1.1 (Fin.cast (hSrc.numVars_eq j₂) k)) + y.1 = z.1 :=
        ⟨fun hm ↦ funext fun k ↦ by
          rcases finProdFinEquiv.surjective k with ⟨⟨t, j⟩, rfl⟩
          exact congrFun (hm t) j,
         fun hm t ↦ funext fun j ↦ congrFun hm (finProdFinEquiv (t, j))⟩
      refine congrArg₂ (· * ·) (hite hmon) (hite ?_)
      simp only [forall_and]
      exact and_congr (hfin x.2.1 a₀) (and_congr (hfin x.2.2 b₀)
        (hfin (eRcol.symm c₂) (eRcol.symm c₃)))
    · rw [hSrc.slTensor_apply_of_ne K x hjj]
      have hne_w : eWordSrc.symm j₂ ≠ eWordSrc.symm j₃ := eWordSrc.symm.injective.ne hjj
      obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne_w
      refine Finset.prod_eq_zero (mem_univ t₀) ?_
      exact hSpair.slTensor_apply_of_ne K (eL.symm x t₀) ht₀ _ _
  have hSincl : Cslib.Tensor.restrict (Cslib.Tensor.incl eL : Matrix _ _ K[X])
      (Cslib.Tensor.incl eSR) (Cslib.Tensor.incl eSO)ᵀ ((hSrc.slTensor K).map Polynomial.C) =
      (Cslib.Tensor.tpow d (hSpair.slTensor K)).map Polynomial.C := by
    rw [Cslib.Tensor.restrict_incl]
    funext x y z
    have hS := congrArg Polynomial.C (congrFun (congrFun (congrFun hreS (eL x)) (eSR y)) (eSO z))
    simpa [Cslib.Tensor.reindex_apply] using hS.symm
  have hid_pow : (fun (x : Fin d → I₂ × (Fin (p * q) × Fin (p * q))) (i : Fin d) ↦ id (x i)) =
      id := rfl
  rw [hid_pow] at hpow
  rcases hpow with ⟨βp, γp, Ep, hEp⟩
  have hincl_equiv : ∀ {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (e : A ≃ B),
      (Cslib.Tensor.incl e : Matrix B A K[X]) * Cslib.Tensor.incl e.symm =
        Cslib.Tensor.incl id := by
    intro A B _ _ _ e
    ext b₁ b₂
    simp only [Matrix.mul_apply, Cslib.Tensor.incl_apply, id_eq]
    rw [Finset.sum_eq_single (e.symm b₂)
      (fun a _ ha ↦ by rw [ite_eq_right ha.symm, mul_zero]) (by simp)]
    rw [ite_eq_left rfl, mul_one, Equiv.apply_symm_apply]
  have hleft : Cslib.Tensor.incl eL *
      (Cslib.Tensor.incl (id : (Fin d → I₂ × (Fin (p * q) × Fin (p * q))) → _) *
        Cslib.Tensor.incl eL.symm) = (Cslib.Tensor.incl id : Matrix _ _ K[X]) := by
    rw [Cslib.Tensor.incl_id, Matrix.one_mul]
    exact hincl_equiv eL
  refine ⟨Cslib.Tensor.incl eSR * (βp * Cslib.Tensor.incl fTR),
    (Cslib.Tensor.incl fTO)ᵀ * γp * (Cslib.Tensor.incl eSO)ᵀ,
    Cslib.Tensor.restrict (Cslib.Tensor.incl eL.symm) (Cslib.Tensor.incl fTR)
      (Cslib.Tensor.incl fTO)ᵀ Ep, ?_⟩
  rw [← hleft, ← Cslib.Tensor.restrict_restrict,
    show Cslib.Tensor.restrict (Cslib.Tensor.incl id * Cslib.Tensor.incl eL.symm)
      (βp * Cslib.Tensor.incl fTR) ((Cslib.Tensor.incl fTO)ᵀ * γp) _ = _ from
      (Cslib.Tensor.restrict_restrict _ _ _ _ _ _ _).symm,
    hSincl, hEp, Cslib.Tensor.restrict_add, Cslib.Tensor.restrict_smul,
    Cslib.Tensor.restrict_smul, hpullT]

/-- **General same-left amplification (exact form)** (`MM-rewritten-updated.tex:1084,1562`,
Lemma 3.2 and Remark 4.5): for any shapes `Pt, Ps : Shape v` sharing common left support `I`, an
exact SL-PP packing `m` targets (each `Pt[p,q,r]` or `Pt^{(23)}[p,q,r]`) using `n` copies of
`Ps[p,q,r]` yields `w = ⌈m^{2d} / (d + 1)⌉` shapes `U_i` with left support
`generalPairedLeftSupp d I`, each isomorphic to `generalPairedShape d Pt`, and an exact SL-PP
packing `(U_i[(pq)^d, (pq)^d, r^{2d}])_{i=1}^w` using `u = n^{2d}` copies of
`(generalPairedShape d Ps)[(pq)^d, (pq)^d, r^{2d}]`. -/
theorem same_left_amplification_general_exact {K : Type*} [CommRing K] {v d m n p q r : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (_hn : 1 ≤ n) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hr : 1 ≤ r)
    {I : Finset (Fin v → ℤ)} {Pt Ps : Shape v} (hPt : Pt.leftSupp = I) (hPs : Ps.leftSupp = I)
    {T : Fin m → SelectedProd}
    (hPD : ∀ i, T i = Pt.withDims p q r ∨ T i = Pt.dual.withDims p q r)
    (hT : SameLeftWitness v I p q T)
    (hpack : HasExactSLPP K hT (SameLeftWitness.ofShapes (fun _ : Fin n ↦ hPs) p q r)) :
    let u := n ^ (2 * d)
    let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
    ∃ (U : Fin w → Shape (d * (v + v)))
      (hUL : ∀ i, (U i).leftSupp = generalPairedLeftSupp d I),
      (∀ i, (U i).Iso (generalPairedShape d Pt)) ∧
        HasExactSLPP K
          (SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)))
          (SameLeftWitness.ofShapes (fun _ : Fin u ↦ generalPairedShape_leftSupp d hPs)
            ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) := by
  intro u w
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  rw [hasExactSLPP_iff_isSLDegen_zero hm] at hpack
  obtain ⟨h', U, hh'0, hUL, hUIso, hU, hdeg⟩ := amplify_core hd hm hPt hPs hPD hT hpack
  rw [hh'0 rfl] at hdeg
  have hw_eq : hU = SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)) :=
    Subsingleton.elim _ _
  rw [hw_eq] at hdeg
  exact ⟨U, hUL, hUIso, (hasExactSLPP_iff_isSLDegen_zero hw1 _ _).mpr hdeg⟩

/-- **General same-left amplification (modulo-`ε` form)** (`MM-rewritten-updated.tex:1084,1562`,
Lemma 3.2 and Remark 4.5). -/
theorem same_left_amplification_general_modEps {K : Type*} [CommRing K] {v d m n p q r : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (_hn : 1 ≤ n) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hr : 1 ≤ r)
    {I : Finset (Fin v → ℤ)} {Pt Ps : Shape v} (hPt : Pt.leftSupp = I) (hPs : Ps.leftSupp = I)
    {T : Fin m → SelectedProd}
    (hPD : ∀ i, T i = Pt.withDims p q r ∨ T i = Pt.dual.withDims p q r)
    (hT : SameLeftWitness v I p q T)
    (hpack : HasModEpsSLPP K hT (SameLeftWitness.ofShapes (fun _ : Fin n ↦ hPs) p q r)) :
    let u := n ^ (2 * d)
    let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
    ∃ (U : Fin w → Shape (d * (v + v)))
      (hUL : ∀ i, (U i).leftSupp = generalPairedLeftSupp d I),
      (∀ i, (U i).Iso (generalPairedShape d Pt)) ∧
        HasModEpsSLPP K
          (SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)))
          (SameLeftWitness.ofShapes (fun _ : Fin u ↦ generalPairedShape_leftSupp d hPs)
            ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) := by
  intro u w
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  rw [hasModEpsSLPP_iff_exists_isSLDegen hm] at hpack
  rcases hpack with ⟨h, hpack⟩
  obtain ⟨_, U, _, hUL, hUIso, hU, hdeg⟩ := amplify_core hd hm hPt hPs hPD hT hpack
  have hw_eq : hU = SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)) :=
    Subsingleton.elim _ _
  rw [hw_eq] at hdeg
  exact ⟨U, hUL, hUIso, (hasModEpsSLPP_iff_exists_isSLDegen hw1 _ _).mpr ⟨_, hdeg⟩⟩

/-- **Lemma 3.2: Same-left amplification (exact form)** (`MM-rewritten-updated.tex:1084`, `lem:sl`,
eqs. (7)–(8)): an exact SL-PP packing `m` targets (each `Full_{a,b}[p,q,r]` or `Mid_{a,b}[p,q,r]`)
using `n` copies of `Full_{a,b'}[p,q,r]` yields shapes `U_i ≅ T^d_{a,b}` (sharing common left
support `pairedLeftSupp d a`) and an exact SL-PP packing `w = ⌈m^{2d} / (d + 1)⌉` targets
`U_i[(pq)^d, (pq)^d, r^{2d}]` using `u = n^{2d}` copies of `T^d_{a,b'}[(pq)^d, (pq)^d, r^{2d}]`. -/
theorem same_left_amplification_exact {K : Type*} [CommRing K] {d m n a b b' p q r : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hb' : 1 ≤ b')
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {T : Fin m → SelectedProd}
    (hFM : ∀ i, T i = (fullShape a b).withDims p q r ∨ T i = (midShape a b).withDims p q r)
    (hT : SameLeftWitness 1 (uniIntervalSupp 0 a) p q T)
    (hpack : HasExactSLPP K hT
      (SameLeftWitness.ofShapes (fun _ : Fin n ↦ fullShape_leftSupp a b') p q r)) :
    let u := n ^ (2 * d)
    let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
    ∃ (U : Fin w → Shape (d * (1 + 1)))
      (hUL : ∀ i, (U i).leftSupp = pairedLeftSupp d a),
      (∀ i, (U i).Iso (pairedShape d a b)) ∧
        HasExactSLPP K
          (SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)))
          (SameLeftWitness.ofShapes (fun _ : Fin u ↦ pairedShape_leftSupp d a b')
            ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) :=
  same_left_amplification_general_exact hd hm hn hp hq hr (fullShape_leftSupp a b)
    (fullShape_leftSupp a b') (fun i ↦ by simpa only [midShape_eq_dual] using hFM i) hT hpack

/-- **Lemma 3.2: Same-left amplification (modulo-`ε` form)** (`MM-rewritten-updated.tex:1084`,
`lem:sl`, eqs. (7)–(8)): a modulo-`ε` SL-PP packing `m` targets (each `Full_{a,b}[p,q,r]` or
`Mid_{a,b}[p,q,r]`) using `n` copies of `Full_{a,b'}[p,q,r]` yields shapes `U_i ≅ T^d_{a,b}`
(sharing common left support `pairedLeftSupp d a`) and a modulo-`ε` SL-PP packing
`w = ⌈m^{2d} / (d + 1)⌉` targets `U_i[(pq)^d, (pq)^d, r^{2d}]` using `u = n^{2d}` copies of
`T^d_{a,b'}[(pq)^d, (pq)^d, r^{2d}]`. -/
theorem same_left_amplification_modEps {K : Type*} [CommRing K] {d m n a b b' p q r : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hb' : 1 ≤ b')
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {T : Fin m → SelectedProd}
    (hFM : ∀ i, T i = (fullShape a b).withDims p q r ∨ T i = (midShape a b).withDims p q r)
    (hT : SameLeftWitness 1 (uniIntervalSupp 0 a) p q T)
    (hpack : HasModEpsSLPP K hT
      (SameLeftWitness.ofShapes (fun _ : Fin n ↦ fullShape_leftSupp a b') p q r)) :
    let u := n ^ (2 * d)
    let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
    ∃ (U : Fin w → Shape (d * (1 + 1)))
      (hUL : ∀ i, (U i).leftSupp = pairedLeftSupp d a),
      (∀ i, (U i).Iso (pairedShape d a b)) ∧
        HasModEpsSLPP K
          (SameLeftWitness.ofShapes hUL ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d)))
          (SameLeftWitness.ofShapes (fun _ : Fin u ↦ pairedShape_leftSupp d a b')
            ((p * q) ^ d) ((p * q) ^ d) (r ^ (2 * d))) :=
  same_left_amplification_general_modEps hd hm hn hp hq hr (fullShape_leftSupp a b)
    (fullShape_leftSupp a b') (fun i ↦ by simpa only [midShape_eq_dual] using hFM i) hT hpack

attribute [nolint defsWithUnderscore]
  balancedWords generalPairedLeftSupp generalPairedShape pairedLeftSupp pairedShape
  primalSourceFamily primalTargetFamily primalTargetShape shapeSlTensor

end Papers.arxiv_2610_28627

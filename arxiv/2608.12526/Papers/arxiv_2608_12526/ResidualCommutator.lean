module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.PermutationBase.FixedPointRatio
public import Papers.arxiv_2608_12526.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Digit-Residual Coordinates, Controlled Commutator, and Fixed Point Ratio

This module formalizes Section 3 and Section 7 Lemma 7.1 of Benjamin Marsh, *Cyclic Shuffle Groups:
Universal Two-Transitivity and Complete Classification* (`arXiv:2608.12526`):

1. **Digit-residual and block-word coordinates**: `residualDepth`, `digitResidualEquiv`,
   `baseWordEquiv`, `wordResidualEquiv`.
2. **Shuffle conjugates and shift-register lemma**: `digitConj`,
   `digitConj_apply_wordResidual_of_lt`, `digitConj_depth_apply`.
3. **Controlled commutator and edge conjugates**: `controlledCommutator`,
   `controlledCommutator_apply`, `controlledCommutator_apply_cases`,
   `pileConjCommutator`, `edgeCommutator`, `edgeCommutator_apply_cases`.
4. **Order and fixed point ratio**:
   `orderOf_controlledCommutator`, `fixedPointRatio_controlledCommutator`,
   `orderOf_controlledCommutator_pow_div`, `fixedPointRatio_controlledCommutator_pow_div`.

## Source correspondence

- `main.tex` (`arXiv:2608.12526`), Section 3 and Section 7 Lemma 7.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

open PaperLib

/-! ### 1. Digit-residual and base-`k` block-word coordinates -/

/-- Digit depth $d = s + 1 = \mathrm{residualExp}(k, n) + 1$. -/
abbrev residualDepth (k n : ℕ) : ℕ :=
  residualExp k n + 1

/-- Exact deck factorization $k^{\mathrm{residualDepth}(k, n)} \cdot \mathrm{residualPart}(k, n) =
k \cdot n$. -/
@[simp, grind =]
theorem pow_residualDepth_mul_residualPart (k n : ℕ) :
    k ^ residualDepth k n * residualPart k n = k * n := by
  rw [pow_succ', Nat.mul_assoc, pow_residualExp_mul_residualPart]

private lemma residual_lt_n {k n B X : ℕ} (hB : B < k ^ residualExp k n)
    (hX : X < residualPart k n) : B * residualPart k n + X < n := by
  calc
    B * residualPart k n + X < (B + 1) * residualPart k n := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left hX _
    _ ≤ k ^ residualExp k n * residualPart k n :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hB)
    _ = n := pow_residualExp_mul_residualPart k n

private lemma digitResidual_lt_deck {k n a B X : ℕ} (ha : a < k) (hB : B < k ^ residualExp k n)
    (hX : X < residualPart k n) :
    (a * k ^ residualExp k n + B) * residualPart k n + X < k * n := by
  have heq : (a * k ^ residualExp k n + B) * residualPart k n + X =
      a * n + (B * residualPart k n + X) := by
    rw [Nat.add_mul, Nat.mul_assoc, pow_residualExp_mul_residualPart, Nat.add_assoc]
  exact heq ▸ add_mul_lt_deck ha (residual_lt_n hB hX)

/-- Digit-residual coordinate bijection
$\mathrm{Fin}(k \cdot n) \simeq
\mathrm{Fin}(k) \times \mathrm{Fin}(k^{\mathrm{residualExp}(k, n)}) \times
\mathrm{Fin}(\mathrm{residualPart}(k, n))$. -/
def digitResidualEquiv (k n : ℕ) :
    Fin (k * n) ≃ Fin k × Fin (k ^ residualExp k n) × Fin (residualPart k n) where
  toFun x :=
    have hn : 0 < n := (pos_of_lt_deck x.isLt).2
    have hmul : residualPart k n * k ^ residualExp k n = n := by
      rw [Nat.mul_comm, pow_residualExp_mul_residualPart]
    (x.divNat,
      ⟨(x.val % n) / residualPart k n, Nat.div_lt_of_lt_mul (hmul.symm ▸ Nat.mod_lt x.val hn)⟩,
      ⟨x.val % residualPart k n, Nat.mod_lt x.val (residualPart_pos hn)⟩)
  invFun p :=
    ⟨(p.1.val * k ^ residualExp k n + p.2.1.val) * residualPart k n + p.2.2.val,
      digitResidual_lt_deck p.1.isLt p.2.1.isLt p.2.2.isLt⟩
  left_inv x := by
    have hdvd : residualPart k n ∣ n :=
      ⟨k ^ residualExp k n, by rw [Nat.mul_comm, pow_residualExp_mul_residualPart]⟩
    ext; dsimp only
    calc
      ((x.val / n * k ^ residualExp k n + x.val % n / residualPart k n) *
          residualPart k n + x.val % residualPart k n)
        = (x.val / n) * (k ^ residualExp k n * residualPart k n) +
            (residualPart k n * (x.val % n / residualPart k n) +
              (x.val % n) % residualPart k n) := by
          rw [Nat.mod_mod_of_dvd x.val hdvd]; ring
      _ = x.val := by rw [pow_residualExp_mul_residualPart, Nat.div_add_mod, Nat.div_add_mod']
  right_inv := fun ⟨a, B, X⟩ ↦ by
    have ht : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
    have hb : B.val * residualPart k n + X.val < n := residual_lt_n B.isLt X.isLt
    have hn : 0 < n := Nat.zero_lt_of_lt hb
    have hval : (a.val * k ^ residualExp k n + B.val) * residualPart k n + X.val =
        a.val * n + (B.val * residualPart k n + X.val) := by
      rw [Nat.add_mul, Nat.mul_assoc, pow_residualExp_mul_residualPart, Nat.add_assoc]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · change ((a.val * k ^ residualExp k n + B.val) * residualPart k n + X.val) / n = a.val
      rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    · dsimp only
      rw [hval, Nat.add_comm (a.val * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
        Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt X.isLt, Nat.zero_add]
    · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt X.isLt]

/-- Value of `(digitResidualEquiv k n).symm (a, B, X)` in deck coordinates. -/
@[simp, grind =]
theorem val_digitResidualEquiv_symm (k n : ℕ) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    ((digitResidualEquiv k n).symm (a, B, X)).val =
      (a.val * k ^ residualExp k n + B.val) * residualPart k n + X.val := by
  unfold digitResidualEquiv; rfl

/-- Pile-depth decomposition of `(digitResidualEquiv k n).symm (a, B, X)`. -/
theorem val_digitResidualEquiv_symm_eq_add_mul (k n : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    ((digitResidualEquiv k n).symm (a, B, X)).val =
      a.val * n + (B.val * residualPart k n + X.val) := by
  rw [val_digitResidualEquiv_symm, Nat.add_mul, Nat.mul_assoc,
    pow_residualExp_mul_residualPart, Nat.add_assoc]

/-- First projection of `digitResidualEquiv k n x` is `x.val / n`. -/
@[simp, grind =]
theorem val_fst_digitResidualEquiv (k n : ℕ) (x : Fin (k * n)) :
    (digitResidualEquiv k n x).1.val = x.val / n := by
  unfold digitResidualEquiv; rfl

/-- Third projection of `digitResidualEquiv k n x` is `x.val % residualPart k n`. -/
@[simp, grind =]
theorem val_snd_snd_digitResidualEquiv (k n : ℕ) (x : Fin (k * n)) :
    (digitResidualEquiv k n x).2.2.val = x.val % residualPart k n := by
  unfold digitResidualEquiv; rfl

/-- Card `0` corresponds to `(0, 0, 0)` in `digitResidualEquiv k n`. -/
theorem digitResidualEquiv_symm_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (digitResidualEquiv k n).symm
        (⟨0, hk⟩, ⟨0, Nat.pow_pos hk⟩, ⟨0, residualPart_pos hn⟩) =
      ⟨0, Nat.mul_pos hk hn⟩ := by
  ext; simp

private lemma mul_pow_add_lt {k m a b : ℕ} (ha : a < k) (hb : b < k ^ m) :
    a * k ^ m + b < k ^ (m + 1) := by
  calc
    a * k ^ m + b < (a + 1) * k ^ m := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hb _
    _ ≤ k * k ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)
    _ = k ^ (m + 1) := (pow_succ' k m).symm

/-- Most-significant-digit-first base-`k` expansion
$\mathrm{Fin}(k^m) \simeq (\mathrm{Fin}(m) \to \mathrm{Fin}(k))$. -/
def baseWordEquiv (k : ℕ) : ∀ m : ℕ, Fin (k ^ m) ≃ (Fin m → Fin k)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      left_inv := fun x ↦ Fin.ext (by
        have hx : x.val < 1 := x.isLt.trans_eq (Nat.pow_zero k)
        exact (Nat.lt_one_iff.mp hx).symm)
      right_inv := fun w ↦ funext fun i ↦ i.elim0 }
  | m + 1 =>
    { toFun := fun A ↦
        have hlt : A.val < k ^ m * k := pow_succ k m ▸ A.isLt
        have hpos : 0 < k ^ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.zero_mul] at hlt; omega
        Fin.cons ⟨A.val / k ^ m, Nat.div_lt_of_lt_mul hlt⟩
          (baseWordEquiv k m ⟨A.val % k ^ m, Nat.mod_lt A.val hpos⟩)
      invFun := fun w ↦
        ⟨(w 0).val * k ^ m + ((baseWordEquiv k m).symm (Fin.tail w)).val,
          mul_pow_add_lt (w 0).isLt ((baseWordEquiv k m).symm (Fin.tail w)).isLt⟩
      left_inv := fun A ↦ by
        ext; simp only [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        rw [Nat.mul_comm _ (k ^ m), Nat.div_add_mod]
      right_inv := fun w ↦ by
        let B := (baseWordEquiv k m).symm (Fin.tail w)
        have hpos : 0 < k ^ m := Nat.zero_lt_of_lt B.isLt
        have hdiv : ((w 0).val * k ^ m + B.val) / k ^ m = (w 0).val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt B.isLt, Nat.zero_add]
        have hmod : ((w 0).val * k ^ m + B.val) % k ^ m = B.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt B.isLt]
        dsimp only
        have hhead : (⟨((w 0).val * k ^ m + B.val) / k ^ m,
            Nat.div_lt_of_lt_mul (pow_succ k m ▸ mul_pow_add_lt (w 0).isLt B.isLt)⟩ :
            Fin k) = w 0 := Fin.ext hdiv
        have hrem : (⟨((w 0).val * k ^ m + B.val) % k ^ m, Nat.mod_lt _ hpos⟩ : Fin (k ^ m)) = B :=
          Fin.ext hmod
        rw [hhead, hrem]
        change Fin.cons (w 0) (baseWordEquiv k m ((baseWordEquiv k m).symm (Fin.tail w))) = w
        rw [Equiv.apply_symm_apply, Fin.cons_self_tail] }

/-- Left-split formula for `(baseWordEquiv k (m + 1)).symm (Fin.cons a w)`. -/
@[simp, grind =]
theorem val_baseWordEquiv_symm_cons (k m : ℕ) (a : Fin k) (w : Fin m → Fin k) :
    ((baseWordEquiv k (m + 1)).symm (Fin.cons a w)).val =
      a.val * k ^ m + ((baseWordEquiv k m).symm w).val := by
  let u : Fin (m + 1) → Fin k := Fin.cons a w
  change (u 0).val * k ^ m + ((baseWordEquiv k m).symm (Fin.tail u)).val = _
  simp [u]

/-- Right-split formula for `(baseWordEquiv k (m + 1)).symm (Fin.snoc w q)`. -/
@[simp, grind =]
theorem val_baseWordEquiv_symm_snoc (k m : ℕ) (w : Fin m → Fin k) (q : Fin k) :
    ((baseWordEquiv k (m + 1)).symm (Fin.snoc w q)).val =
      k * ((baseWordEquiv k m).symm w).val + q.val := by
  induction m with
  | zero =>
    let u : Fin 1 → Fin k := Fin.snoc (α := fun _ ↦ Fin k) w q
    have hu : u 0 = q := by simp [u, Fin.snoc]
    have h0 : ∀ v : Fin 0 → Fin k, ((baseWordEquiv k 0).symm v).val = 0 := fun v ↦ by
      have hv : ((baseWordEquiv k 0).symm v).val < 1 :=
        ((baseWordEquiv k 0).symm v).isLt.trans_eq (Nat.pow_zero k)
      exact Nat.lt_one_iff.mp hv
    change (u 0).val * k ^ 0 + ((baseWordEquiv k 0).symm (Fin.tail u)).val = _
    rw [hu, h0, h0]; ring
  | succ m ih =>
    have hcons : Fin.snoc (α := fun _ ↦ Fin k) w q =
        Fin.cons (w 0) (Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc]
      · simp only [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun r ↦ ?_) j
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [hcons, val_baseWordEquiv_symm_cons, ih]
    conv_rhs => rw [← Fin.cons_self_tail w, val_baseWordEquiv_symm_cons]
    rw [pow_succ']; ring

/-- Full word-residual coordinate bijection
$\mathrm{Fin}(k \cdot n) \simeq
(\mathrm{Fin}(\mathrm{residualDepth}(k, n)) \to \mathrm{Fin}(k)) \times
\mathrm{Fin}(\mathrm{residualPart}(k, n))$. -/
def wordResidualEquiv (k n : ℕ) :
    Fin (k * n) ≃ (Fin (residualDepth k n) → Fin k) × Fin (residualPart k n) :=
  (digitResidualEquiv k n).trans
    { toFun := fun ⟨a, B, X⟩ ↦ (Fin.cons a (baseWordEquiv k (residualExp k n) B), X)
      invFun := fun ⟨w, X⟩ ↦ (w 0, (baseWordEquiv k (residualExp k n)).symm (Fin.tail w), X)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

/-- Compatibility of `wordResidualEquiv` and `digitResidualEquiv` via `Fin.cons`. -/
theorem wordResidualEquiv_symm_cons (k n : ℕ) (a : Fin k)
    (w : Fin (residualExp k n) → Fin k) (X : Fin (residualPart k n)) :
    (wordResidualEquiv k n).symm (Fin.cons a w, X) =
      (digitResidualEquiv k n).symm (a, (baseWordEquiv k (residualExp k n)).symm w, X) := by
  unfold wordResidualEquiv; simp

/-- Compatibility of `digitResidualEquiv` and `wordResidualEquiv`. -/
theorem digitResidualEquiv_symm_eq_wordResidualEquiv_symm (k n : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (digitResidualEquiv k n).symm (a, B, X) =
      (wordResidualEquiv k n).symm
        (Fin.cons a (baseWordEquiv k (residualExp k n) B), X) := by
  rw [wordResidualEquiv_symm_cons, Equiv.symm_apply_apply]

/-- Deck value of `(wordResidualEquiv k n).symm (w, X)`. -/
@[simp, grind =]
theorem val_wordResidualEquiv_symm (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    ((wordResidualEquiv k n).symm (w, X)).val =
      ((baseWordEquiv k (residualDepth k n)).symm w).val * residualPart k n + X.val := by
  conv_lhs => rw [← Fin.cons_self_tail w]
  conv_rhs => rw [← Fin.cons_self_tail w]
  rw [wordResidualEquiv_symm_cons, val_digitResidualEquiv_symm, val_baseWordEquiv_symm_cons]

/-- Leading digit of `wordResidualEquiv k n x` equals `x.val / n`. -/
@[simp, grind =]
theorem val_wordResidualEquiv_zero (k n : ℕ) (x : Fin (k * n)) :
    ((wordResidualEquiv k n x).1 0).val = x.val / n := by
  unfold wordResidualEquiv; simp

/-! ### 2. Shuffle action, shuffle conjugates `u_i`, and shift-register lemma -/

private lemma mul_residual_add_lt {k t a X : ℕ} (ha : a < k) (hX : X < t) :
    k * X + a < t * k := by
  calc
    k * X + a < k * (X + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left ha _
    _ ≤ k * t := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hX)
    _ = t * k := Nat.mul_comm k t

/-- Action of `pileCyclePerm k n` in `digitResidualEquiv` coordinates. -/
@[simp, grind =]
theorem pileCyclePerm_digitResidual (k n : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    pileCyclePerm k n ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm (finRotate k a, B, X) := by
  have hb : B.val * residualPart k n + X.val < n := residual_lt_n B.isLt X.isLt
  have hx : (digitResidualEquiv k n).symm (a, B, X) =
      ⟨a.val * n + (B.val * residualPart k n + X.val), add_mul_lt_deck a.isLt hb⟩ :=
    Fin.ext (val_digitResidualEquiv_symm_eq_add_mul k n a B X)
  ext; rw [hx, pileCyclePerm_apply_add_mul a.isLt hb, val_digitResidualEquiv_symm_eq_add_mul,
    val_finRotate_apply]

/-- Action of `pileCyclePerm k n ^ m` in `digitResidualEquiv` coordinates. -/
@[simp, grind =]
theorem pileCyclePerm_pow_digitResidual (k n m : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (pileCyclePerm k n ^ m) ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm ((finRotate k ^ m) a, B, X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pileCyclePerm_digitResidual, pow_succ',
      Equiv.Perm.mul_apply]

/-- Action of `(pileCyclePerm k n)⁻¹` in `digitResidualEquiv` coordinates. -/
@[simp, grind =]
theorem pileCyclePerm_inv_digitResidual (k n : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (pileCyclePerm k n)⁻¹ ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm ((finRotate k)⁻¹ a, B, X) := by
  apply (pileCyclePerm k n).injective
  rw [show (pileCyclePerm k n)⁻¹ = (pileCyclePerm k n).symm from rfl, Equiv.apply_symm_apply,
    pileCyclePerm_digitResidual]
  congr 1; exact Prod.ext ((finRotate k).apply_symm_apply a).symm rfl

/-- Action of `pileCyclePerm k n` in `wordResidualEquiv` coordinates. -/
theorem pileCyclePerm_wordResidual (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    pileCyclePerm k n ((wordResidualEquiv k n).symm (w, X)) =
      (wordResidualEquiv k n).symm (Function.update w 0 (finRotate k (w 0)), X) := by
  have hupd : Function.update w 0 (finRotate k (w 0)) =
      Fin.cons (finRotate k (w 0)) (Fin.tail w) := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Fin.tail]
  rw [hupd]; conv_lhs => rw [← Fin.cons_self_tail w]
  rw [wordResidualEquiv_symm_cons, wordResidualEquiv_symm_cons, pileCyclePerm_digitResidual]

/-- Forward action of `shufflePerm k n` in `wordResidualEquiv` coordinates. -/
theorem shufflePerm_wordResidual (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    shufflePerm k n ((wordResidualEquiv k n).symm (w, X)) =
      (wordResidualEquiv k n).symm
        (Fin.snoc (Fin.tail w)
          ⟨(k * X.val + (w 0).val) / residualPart k n,
            Nat.div_lt_of_lt_mul (by
              have := mul_residual_add_lt (w 0).isLt X.isLt; exact this)⟩,
          ⟨(k * X.val + (w 0).val) % residualPart k n,
            Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  let B := (baseWordEquiv k (residualExp k n)).symm (Fin.tail w)
  have hb : B.val * residualPart k n + X.val < n := residual_lt_n B.isLt X.isLt
  have hx : (wordResidualEquiv k n).symm (w, X) =
      ⟨(w 0).val * n + (B.val * residualPart k n + X.val), add_mul_lt_deck (w 0).isLt hb⟩ := by
    ext; conv_lhs => rw [← Fin.cons_self_tail w]
    rw [wordResidualEquiv_symm_cons, val_digitResidualEquiv_symm_eq_add_mul]
  ext
  rw [hx, shufflePerm_apply_add_mul (w 0).isLt hb, val_wordResidualEquiv_symm,
    val_baseWordEquiv_symm_snoc]
  dsimp only
  have hdivmod := Nat.div_add_mod (k * X.val + (w 0).val) (residualPart k n)
  calc
    k * (B.val * residualPart k n + X.val) + (w 0).val
      = k * B.val * residualPart k n + (k * X.val + (w 0).val) := by ring
    _ = k * B.val * residualPart k n +
          (residualPart k n * ((k * X.val + (w 0).val) / residualPart k n) +
            (k * X.val + (w 0).val) % residualPart k n) := by rw [hdivmod]
    _ = (k * B.val + (k * X.val + (w 0).val) / residualPart k n) * residualPart k n +
          (k * X.val + (w 0).val) % residualPart k n := by ring

/-- Inverse action of `(shufflePerm k n)⁻¹` in `wordResidualEquiv` coordinates. -/
theorem shufflePerm_inv_wordResidual (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    (shufflePerm k n)⁻¹ ((wordResidualEquiv k n).symm (w, X)) =
      (wordResidualEquiv k n).symm
        (Fin.cons
          ⟨((w (Fin.last (residualExp k n))).val * residualPart k n + X.val) % k,
            Nat.mod_lt _ (Nat.zero_lt_of_lt (w (Fin.last (residualExp k n))).isLt)⟩
          (Fin.init w),
          ⟨((w (Fin.last (residualExp k n))).val * residualPart k n + X.val) / k,
            Nat.div_lt_of_lt_mul (by
              have hz := (w (Fin.last (residualExp k n))).isLt
              calc
                (w (Fin.last (residualExp k n))).val * residualPart k n + X.val
                  < ((w (Fin.last (residualExp k n))).val + 1) * residualPart k n := by
                    rw [Nat.succ_mul]; exact Nat.add_lt_add_left X.isLt _
                _ ≤ k * residualPart k n :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hz))⟩) := by
  let z := w (Fin.last (residualExp k n))
  have hlt : z.val * residualPart k n + X.val < residualPart k n * k := by
    calc
      z.val * residualPart k n + X.val
        < (z.val + 1) * residualPart k n := by
          rw [Nat.succ_mul]; exact Nat.add_lt_add_left X.isLt _
      _ ≤ k * residualPart k n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt z.isLt)
      _ = residualPart k n * k := Nat.mul_comm k _
  apply (shufflePerm k n).injective
  rw [show (shufflePerm k n)⁻¹ = (shufflePerm k n).symm from rfl, Equiv.apply_symm_apply,
    shufflePerm_wordResidual]
  congr 1
  have hsum : k * ((z.val * residualPart k n + X.val) / k) +
      (z.val * residualPart k n + X.val) % k = z.val * residualPart k n + X.val :=
    Nat.div_add_mod _ k
  have hdiv : (z.val * residualPart k n + X.val) / residualPart k n = z.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt X.isLt),
      Nat.div_eq_of_lt X.isLt, Nat.zero_add]
  have hmod : (z.val * residualPart k n + X.val) % residualPart k n = X.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt X.isLt]
  refine Prod.ext ?_ (Fin.ext ?_)
  · simp only [Fin.cons_zero, Fin.tail_cons]
    have hq : (⟨(k * ((z.val * residualPart k n + X.val) / k) +
        (z.val * residualPart k n + X.val) % k) / residualPart k n,
        Nat.div_lt_of_lt_mul (hsum.symm ▸ hlt)⟩ : Fin k) = z := by
      ext; dsimp only; rw [hsum, hdiv]
    rw [hq]; exact (Fin.snoc_init_self w).symm
  · simp only [Fin.cons_zero]; rw [hsum, hmod]

/-- Iterated forward shuffle digit tracking: after `m ≤ residualDepth k n` applications of
`shufflePerm k n` to `(w, X)`, digit `i` (`i + m < residualDepth k n`) equals `w (i + m)`. -/
theorem fst_wordResidualEquiv_shufflePerm_pow (k n : ℕ)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    ∀ {m : ℕ} (_hm : m ≤ residualDepth k n) (i : Fin (residualDepth k n))
      (hi : i.val + m < residualDepth k n),
      (wordResidualEquiv k n
        ((shufflePerm k n ^ m) ((wordResidualEquiv k n).symm (w, X)))).1 i =
        w ⟨i.val + m, hi⟩
  | 0, _, i, hi => by simp
  | m + 1, hm, i, hi => by
    let x := (shufflePerm k n ^ m) ((wordResidualEquiv k n).symm (w, X))
    have hstep : (shufflePerm k n ^ (m + 1)) ((wordResidualEquiv k n).symm (w, X)) =
        shufflePerm k n x := by rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨p, hx⟩ := (wordResidualEquiv k n).symm.surjective x
    let w' := p.1
    let X' := p.2
    have hxp : (wordResidualEquiv k n).symm (w', X') = x := hx
    rw [hstep, ← hxp, shufflePerm_wordResidual, Equiv.apply_symm_apply]
    have hi_s : i.val < residualExp k n := by
      have : i.val + (m + 1) < residualExp k n + 1 := hi; omega
    let j : Fin (residualExp k n) := ⟨i.val, hi_s⟩
    have hij : i = j.castSucc := rfl
    dsimp only
    conv_lhs => rw [hij, Fin.snoc_castSucc]
    rw [Fin.tail]
    have hw' : w' j.succ = (wordResidualEquiv k n x).1 j.succ := by
      rw [← hxp, Equiv.apply_symm_apply]
    rw [hw']
    have ih := fst_wordResidualEquiv_shufflePerm_pow k n w X (Nat.le_of_succ_le hm)
      j.succ (by
        have hlt : i.val + (m + 1) < residualExp k n + 1 := hi
        change j.val + 1 + m < residualExp k n + 1
        dsimp only [j]; omega)
    simpa [x, Nat.add_right_comm, Nat.add_assoc] using ih

/-- The $i$-th shuffle conjugate $u_i = \sigma^{-i} \rho \sigma^i$.
-/
def digitConj (k n i : ℕ) : Equiv.Perm (Fin (k * n)) :=
  (shufflePerm k n)⁻¹ ^ i * pileCyclePerm k n * shufflePerm k n ^ i

/-- Unfolding equality for `digitConj k n i`. -/
theorem digitConj_def (k n i : ℕ) :
    digitConj k n i = (shufflePerm k n)⁻¹ ^ i * pileCyclePerm k n * shufflePerm k n ^ i := by
  unfold digitConj; rfl

/-- At $i = 0$, `digitConj k n 0` is `pileCyclePerm k n`. -/
@[simp, grind =]
theorem digitConj_zero (k n : ℕ) : digitConj k n 0 = pileCyclePerm k n := by
  simp [digitConj_def]

/-- Inductive conjugation identity $u_{i + 1} = \sigma^{-1} u_i \sigma$. -/
theorem digitConj_succ (k n i : ℕ) :
    digitConj k n (i + 1) = (shufflePerm k n)⁻¹ * digitConj k n i * shufflePerm k n := by
  rw [digitConj_def, digitConj_def, pow_succ, pow_succ']; group

/-- Every shuffle conjugate `digitConj k n i` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem digitConj_mem_cyclicShuffleGroup (k n i : ℕ) :
    digitConj k n i ∈ cyclicShuffleGroup k n := by
  rw [digitConj_def]
  exact mul_mem
    (mul_mem (pow_mem (inv_mem (shufflePerm_mem_cyclicShuffleGroup k n)) i)
      (pileCyclePerm_mem_cyclicShuffleGroup k n))
    (pow_mem (shufflePerm_mem_cyclicShuffleGroup k n) i)

/-- For every $i < d$, $u_i$ increments digit $i$ modulo $k$ and fixes all other digits and $X$. -/
theorem digitConj_apply_wordResidual_of_lt (k n : ℕ) {i : ℕ} (hi : i < residualDepth k n)
    (w : Fin (residualDepth k n) → Fin k) (X : Fin (residualPart k n)) :
    digitConj k n i ((wordResidualEquiv k n).symm (w, X)) =
      (wordResidualEquiv k n).symm
        (Function.update w ⟨i, hi⟩ (finRotate k (w ⟨i, hi⟩)), X) := by
  induction i generalizing w X with
  | zero => rw [digitConj_zero]; exact pileCyclePerm_wordResidual k n w X
  | succ i ih =>
    have hi_s : i < residualExp k n := Nat.succ_lt_succ_iff.mp hi
    have hi_d : i < residualDepth k n := Nat.lt_of_succ_lt hi
    rw [digitConj_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shufflePerm_wordResidual,
      ih hi_d]
    let q : Fin k := ⟨(k * X.val + (w 0).val) / residualPart k n,
      Nat.div_lt_of_lt_mul (mul_residual_add_lt (w 0).isLt X.isLt)⟩
    let R : Fin (residualPart k n) :=
      ⟨(k * X.val + (w 0).val) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩
    let idx : Fin (residualExp k n) := ⟨i, hi_s⟩
    have hupd_snoc :
        Function.update (Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q) idx.castSucc
            (finRotate k (Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q idx.castSucc)) =
          Fin.snoc (α := fun _ ↦ Fin k)
            (Function.update (Fin.tail w) idx (finRotate k (w ⟨i + 1, hi⟩))) q := by
      have hsnoc_idx : Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q idx.castSucc =
          w ⟨i + 1, hi⟩ :=
        Fin.snoc_castSucc _ _ _
      rw [hsnoc_idx]
      ext j; refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last idx))]
      · by_cases hr : r = idx
        · subst hr; simp
        · simp [Function.update_of_ne (fun h ↦ hr (Fin.castSucc_inj.mp h)),
            Function.update_of_ne hr]
    change (shufflePerm k n)⁻¹
        ((wordResidualEquiv k n).symm
          (Function.update (Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q) idx.castSucc
            (finRotate k (Fin.snoc (α := fun _ ↦ Fin k) (Fin.tail w) q idx.castSucc)), R)) = _
    rw [hupd_snoc, shufflePerm_inv_wordResidual]
    simp only [Fin.snoc_last, Fin.init_snoc]
    have hqtR : q.val * residualPart k n + R.val = k * X.val + (w 0).val := by
      dsimp only [q, R]; rw [Nat.mul_comm _ (residualPart k n), Nat.div_add_mod]
    have hk : 0 < k := Nat.zero_lt_of_lt (w 0).isLt
    have hmod_k : (k * X.val + (w 0).val) % k = (w 0).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (w 0).isLt]
    have hdiv_k : (k * X.val + (w 0).val) / k = X.val := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (w 0).isLt, Nat.zero_add]
    congr 1; refine Prod.ext ?_ (Fin.ext ?_)
    · have hhead : (⟨(q.val * residualPart k n + R.val) % k,
          Nat.mod_lt _ (Nat.zero_lt_of_lt q.isLt)⟩ : Fin k) = w 0 := by
        ext; dsimp only; rw [hqtR, hmod_k]
      rw [hhead]; funext j; refine Fin.cases ?_ (fun r ↦ ?_) j
      · simp
      · by_cases hr : r = idx
        · subst hr
          have h1 : Fin.cons (w 0)
              (Function.update (Fin.tail w) idx (finRotate k (w ⟨idx.val + 1, hi⟩)))
              idx.succ = finRotate k (w ⟨idx.val + 1, hi⟩) := by simp
          have h2 : Function.update w ⟨idx.val + 1, hi⟩ (finRotate k (w ⟨idx.val + 1, hi⟩))
              idx.succ = finRotate k (w ⟨idx.val + 1, hi⟩) := by
            have hidx : (⟨idx.val + 1, hi⟩ : Fin (residualDepth k n)) = idx.succ := rfl
            rw [hidx, Function.update_self]
          exact h1.trans h2.symm
        · have hne : r.succ ≠ ⟨i + 1, hi⟩ := fun h ↦ hr (Fin.ext (Nat.succ.inj (Fin.ext_iff.mp h)))
          simp [Function.update_of_ne hr, Function.update_of_ne hne, Fin.tail]
    · dsimp only; rw [hqtR, hdiv_k]

/-- **Lemma 3.1**:
For $m = t / k$, $r = t \bmod k$, and $\varepsilon_a = \lfloor (a + r) / k \rfloor$,
$u_d(a, B, X) = ((a + r) \bmod k, B, (X + m + \varepsilon_a) \bmod t)$. -/
theorem digitConj_depth_apply (k n : ℕ) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    digitConj k n (residualDepth k n) ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm
        (⟨(a.val + residualPart k n % k) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩,
          B,
          ⟨(X.val + residualPart k n / k + (a.val + residualPart k n % k) / k) %
              residualPart k n,
            Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
  have ht : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
  let b := baseWordEquiv k (residualExp k n) B
  have hB : (baseWordEquiv k (residualExp k n)).symm b = B := Equiv.symm_apply_apply _ B
  have hs_lt : residualExp k n < residualDepth k n := Nat.lt_succ_self _
  rw [digitResidualEquiv_symm_eq_wordResidualEquiv_symm, digitConj_succ,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shufflePerm_wordResidual,
    digitConj_apply_wordResidual_of_lt k n hs_lt]
  let q : Fin k := ⟨(k * X.val + a.val) / residualPart k n,
    Nat.div_lt_of_lt_mul (mul_residual_add_lt a.isLt X.isLt)⟩
  let R : Fin (residualPart k n) := ⟨(k * X.val + a.val) % residualPart k n, Nat.mod_lt _ ht⟩
  have hupd_last :
      Function.update (Fin.snoc (α := fun _ ↦ Fin k) b q) (Fin.last (residualExp k n))
          (finRotate k (Fin.snoc (α := fun _ ↦ Fin k) b q (Fin.last (residualExp k n)))) =
        Fin.snoc (α := fun _ ↦ Fin k) b (finRotate k q) := by
    rw [Fin.snoc_last]; ext j; refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp
  change (shufflePerm k n)⁻¹
      ((wordResidualEquiv k n).symm
        (Function.update (Fin.snoc (α := fun _ ↦ Fin k) b q) (Fin.last (residualExp k n))
          (finRotate k (Fin.snoc (α := fun _ ↦ Fin k) b q (Fin.last (residualExp k n)))),
          R)) = _
  rw [hupd_last, shufflePerm_inv_wordResidual]
  simp only [Fin.snoc_last, Fin.init_snoc, wordResidualEquiv_symm_cons, hB]
  have hqtR : q.val * residualPart k n + R.val = k * X.val + a.val := by
    dsimp only [q, R]; rw [Nat.mul_comm _ (residualPart k n), Nat.div_add_mod]
  have hrot_val : (finRotate k q).val * residualPart k n + R.val =
      (k * X.val + a.val + residualPart k n) % (k * residualPart k n) := by
    rw [val_finRotate_apply]
    rcases Nat.lt_or_ge (q.val + 1) k with hqk | hqk
    · have hlt : (q.val + 1) * residualPart k n + R.val < k * residualPart k n := by
        calc
          (q.val + 1) * residualPart k n + R.val
            < (q.val + 1) * residualPart k n + residualPart k n := Nat.add_lt_add_left R.isLt _
          _ = (q.val + 2) * residualPart k n := (Nat.succ_mul _ _).symm
          _ ≤ k * residualPart k n := Nat.mul_le_mul_right _ hqk
      have heq : (q.val + 1) * residualPart k n + R.val = k * X.val + a.val + residualPart k n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, hqtR]
      rw [Nat.mod_eq_of_lt hqk, heq, Nat.mod_eq_of_lt (heq ▸ hlt)]
    · have hq_eq : q.val + 1 = k := by have := q.isLt; omega
      have heq : k * X.val + a.val + residualPart k n = R.val + k * residualPart k n := by
        calc k * X.val + a.val + residualPart k n
            = (q.val * residualPart k n + R.val) + residualPart k n := by rw [hqtR]
          _ = R.val + (q.val + 1) * residualPart k n := by ring
          _ = R.val + k * residualPart k n := by rw [hq_eq]
      rw [hq_eq, Nat.mod_self, Nat.zero_mul, Nat.zero_add, heq, Nat.add_mod_right,
        Nat.mod_eq_of_lt (lt_of_lt_of_le R.isLt (Nat.le_mul_of_pos_left _ hk))]
  let Y := X.val + residualPart k n / k + (a.val + residualPart k n % k) / k
  let u := (a.val + residualPart k n % k) % k
  have hu_lt : u < k := Nat.mod_lt _ hk
  have hsplit : k * X.val + a.val + residualPart k n = k * Y + u := by
    have ht_eq : k * (residualPart k n / k) + residualPart k n % k = residualPart k n :=
      Nat.div_add_mod _ k
    have ha_eq : k * ((a.val + residualPart k n % k) / k) + u = a.val + residualPart k n % k :=
      Nat.div_add_mod _ k
    dsimp only [Y]; linarith
  have hcomb : (finRotate k q).val * residualPart k n + R.val =
      k * (Y % residualPart k n) + u := by
    have hexp : k * Y + u =
        (k * (Y % residualPart k n) + u) + (Y / residualPart k n) * (k * residualPart k n) := by
      have hY : residualPart k n * (Y / residualPart k n) + Y % residualPart k n = Y :=
        Nat.div_add_mod Y _
      calc k * Y + u = k * (residualPart k n * (Y / residualPart k n) + Y % residualPart k n) + u :=
            by rw [hY]
        _ = (k * (Y % residualPart k n) + u) + (Y / residualPart k n) * (k * residualPart k n) :=
            by ring
    have hlt_kt : k * (Y % residualPart k n) + u < k * residualPart k n := by
      calc k * (Y % residualPart k n) + u < k * (Y % residualPart k n + 1) := by
            rw [Nat.mul_succ]; exact Nat.add_lt_add_left hu_lt _
        _ ≤ k * residualPart k n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt Y ht))
    rw [hrot_val, hsplit, hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_kt]
  congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
  · dsimp only; rw [hcomb, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
  · dsimp only
    rw [hcomb, Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hu_lt, Nat.zero_add]

/-! ### 3. Controlled commutator and circulant edge conjugates -/

/-- The controlled commutator $c = [\rho, u_d] = \rho^{-1} u_d^{-1} \rho u_d$. -/
def controlledCommutator (k n : ℕ) : Equiv.Perm (Fin (k * n)) :=
  (pileCyclePerm k n)⁻¹ * (digitConj k n (residualDepth k n))⁻¹ *
    pileCyclePerm k n * digitConj k n (residualDepth k n)

/-- Unfolding equality for `controlledCommutator k n`. -/
theorem controlledCommutator_def (k n : ℕ) :
    controlledCommutator k n =
      (pileCyclePerm k n)⁻¹ * (digitConj k n (residualDepth k n))⁻¹ *
        pileCyclePerm k n * digitConj k n (residualDepth k n) := by
  unfold controlledCommutator; rfl

/-- `controlledCommutator k n` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem controlledCommutator_mem_cyclicShuffleGroup (k n : ℕ) :
    controlledCommutator k n ∈ cyclicShuffleGroup k n := by
  rw [controlledCommutator_def]
  exact mul_mem
    (mul_mem
      (mul_mem (inv_mem (pileCyclePerm_mem_cyclicShuffleGroup k n))
        (inv_mem (digitConj_mem_cyclicShuffleGroup k n _)))
      (pileCyclePerm_mem_cyclicShuffleGroup k n))
    (digitConj_mem_cyclicShuffleGroup k n _)

/-- **Proposition 3.2**:
$c(a, B, X) = (a, B, (X + t + \varepsilon_a - \varepsilon_{(a + 1) \bmod k}) \bmod t)$. -/
theorem controlledCommutator_apply (k n : ℕ) (a : Fin k) (B : Fin (k ^ residualExp k n))
    (X : Fin (residualPart k n)) :
    controlledCommutator k n ((digitResidualEquiv k n).symm (a, B, X)) =
      (digitResidualEquiv k n).symm
        (a, B,
          ⟨(X.val + residualPart k n + (a.val + residualPart k n % k) / k -
              ((a.val + 1) % k + residualPart k n % k) / k) % residualPart k n,
            Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩) := by
  have hk : 0 < k := Nat.zero_lt_of_lt a.isLt
  have ht : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
  let a₁ : Fin k := finRotate k a
  have ha₁_val : a₁.val = (a.val + 1) % k := val_finRotate_apply k a
  have hε₁_le : ((a.val + 1) % k + residualPart k n % k) / k ≤ 1 := by
    have hr : residualPart k n % k < k := Nat.mod_lt _ hk
    have ha₁ : (a.val + 1) % k < k := Nat.mod_lt _ hk
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  let Z : Fin (residualPart k n) :=
    ⟨(X.val + residualPart k n + (a.val + residualPart k n % k) / k -
        ((a.val + 1) % k + residualPart k n % k) / k) % residualPart k n,
      Nat.mod_lt _ ht⟩
  have hud_Z :
      digitConj k n (residualDepth k n) ((digitResidualEquiv k n).symm (a₁, B, Z)) =
        pileCyclePerm k n
          (digitConj k n (residualDepth k n) ((digitResidualEquiv k n).symm (a, B, X))) := by
    rw [digitConj_depth_apply, digitConj_depth_apply, pileCyclePerm_digitResidual]
    congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
    · dsimp only
      rw [ha₁_val, val_finRotate_apply]
      simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_right_comm]
    · dsimp only [Z]
      rw [ha₁_val, Nat.add_assoc, Nat.mod_add_mod]
      have hcancel :
          (X.val + residualPart k n + (a.val + residualPart k n % k) / k -
            ((a.val + 1) % k + residualPart k n % k) / k) +
            (residualPart k n / k + ((a.val + 1) % k + residualPart k n % k) / k) =
          (X.val + residualPart k n / k + (a.val + residualPart k n % k) / k) +
            residualPart k n := by
        have hle_sub : ((a.val + 1) % k + residualPart k n % k) / k ≤
            X.val + residualPart k n + (a.val + residualPart k n % k) / k :=
          le_trans hε₁_le (le_trans ht (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        have h1 := Nat.sub_add_cancel hle_sub
        linarith
      rw [hcancel, Nat.add_mod_right]
  have hinv :
      (digitConj k n (residualDepth k n))⁻¹
        (pileCyclePerm k n
          (digitConj k n (residualDepth k n) ((digitResidualEquiv k n).symm (a, B, X)))) =
        (digitResidualEquiv k n).symm (a₁, B, Z) :=
    (digitConj k n (residualDepth k n)).symm_apply_eq.mpr hud_Z.symm
  rw [controlledCommutator_def]
  simp only [Equiv.Perm.mul_apply]
  rw [hinv, pileCyclePerm_inv_digitResidual]
  have ha₁_inv : (finRotate k)⁻¹ a₁ = a := (finRotate k).symm_apply_apply a
  rw [ha₁_inv]

/-- Explicit pilewise case decomposition of `controlledCommutator k n`. -/
theorem controlledCommutator_apply_cases {k n : ℕ} (hk : 2 ≤ k) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    controlledCommutator k n ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val = k - residualPart k n % k - 1 then
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + residualPart k n - 1) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else if a.val = k - 1 then
        (digitResidualEquiv k n).symm
          (a, B, ⟨(X.val + 1) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm (a, B, X) := by
  have ht : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
  have hX_lt : X.val < residualPart k n := X.isLt
  have hn : 1 ≤ n := by
    have := pow_residualExp_mul_residualPart k n
    exact Nat.succ_le_of_lt (this ▸ Nat.mul_pos (Nat.pow_pos (by omega)) ht)
  have hndvd : ¬ k ∣ residualPart k n := not_dvd_residualPart hk hn
  have hr_pos : 1 ≤ residualPart k n % k :=
    Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : residualPart k n % k < k := Nat.mod_lt _ (by omega)
  have ha_lt : a.val < k := a.isLt
  have hdiv_one : ∀ u : ℕ, k ≤ u → u < 2 * k → u / k = 1 := fun u hge hlt2 ↦ by
    have h := Nat.add_mul_div_left (u - k) 1 (by omega : 0 < k)
    rw [Nat.mul_one, Nat.sub_add_cancel hge, @Nat.div_eq_of_lt (u - k) k (by omega),
      Nat.zero_add] at h
    exact h
  rw [controlledCommutator_apply]
  split_ifs with h1 h2
  · have hε₀ : (a.val + residualPart k n % k) / k = 0 := Nat.div_eq_of_lt (by omega)
    have ha1 : (a.val + 1) % k = k - residualPart k n % k := by
      rw [show a.val + 1 = k - residualPart k n % k by omega, Nat.mod_eq_of_lt (by omega)]
    have hε₁ : ((a.val + 1) % k + residualPart k n % k) / k = 1 := by
      rw [ha1, Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
    rw [hε₀, hε₁, Nat.add_zero]
  · have hε₀ : (a.val + residualPart k n % k) / k = 1 := hdiv_one _ (by omega) (by omega)
    have ha1 : (a.val + 1) % k = 0 := by rw [show a.val + 1 = k by omega, Nat.mod_self]
    have hε₁ : ((a.val + 1) % k + residualPart k n % k) / k = 0 := by
      rw [ha1, Nat.zero_add, Nat.div_eq_of_lt hr_lt]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
    rw [hε₀, hε₁, Nat.sub_zero,
      show X.val + residualPart k n + 1 = (X.val + 1) + residualPart k n by omega,
      Nat.add_mod_right]
  · have ha1 : (a.val + 1) % k = a.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hε_eq : (a.val + residualPart k n % k) / k =
        ((a.val + 1) % k + residualPart k n % k) / k := by
      rw [ha1]
      rcases Nat.lt_or_ge (a.val + residualPart k n % k) k with hlt | hge
      · rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (by omega)]
      · rw [hdiv_one _ hge (by omega), hdiv_one _ (by omega) (by omega)]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
    rw [← hε_eq, Nat.add_sub_cancel, Nat.add_mod_right, Nat.mod_eq_of_lt hX_lt]

/-- Iterated power formula for `controlledCommutator k n ^ m` (`m : ℕ`). -/
theorem controlledCommutator_pow_apply_cases {k n : ℕ} (hk : 2 ≤ k) (m : ℕ) (a : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    (controlledCommutator k n ^ m) ((digitResidualEquiv k n).symm (a, B, X)) =
      if a.val = k - residualPart k n % k - 1 then
        (digitResidualEquiv k n).symm
          (a, B,
            ⟨(X.val + m * (residualPart k n - 1)) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else if a.val = k - 1 then
        (digitResidualEquiv k n).symm
          (a, B, ⟨(X.val + m) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm (a, B, X) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt X.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have ht : 1 ≤ residualPart k n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt X.isLt)
    split_ifs with h1 h2
    · rw [controlledCommutator_apply_cases hk]; simp only [h1, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.add_sub_assoc ht, Nat.mod_add_mod,
        show X.val + m * (residualPart k n - 1) + (residualPart k n - 1) =
          X.val + (m + 1) * (residualPart k n - 1) by ring]
    · rw [controlledCommutator_apply_cases hk]
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · rw [controlledCommutator_apply_cases hk]; simp only [h1, h2, ↓reduceIte]

/-- Pile-cycle conjugate $\rho^{-j} c \rho^j$. -/
def pileConjCommutator (k n j : ℕ) : Equiv.Perm (Fin (k * n)) :=
  (pileCyclePerm k n)⁻¹ ^ j * controlledCommutator k n * pileCyclePerm k n ^ j

/-- Unfolding equality for `pileConjCommutator k n j`. -/
theorem pileConjCommutator_def (k n j : ℕ) :
    pileConjCommutator k n j =
      (pileCyclePerm k n)⁻¹ ^ j * controlledCommutator k n * pileCyclePerm k n ^ j := by
  unfold pileConjCommutator; rfl

/-- `pileConjCommutator k n j` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem pileConjCommutator_mem_cyclicShuffleGroup (k n j : ℕ) :
    pileConjCommutator k n j ∈ cyclicShuffleGroup k n := by
  rw [pileConjCommutator_def]
  exact mul_mem
    (mul_mem (pow_mem (inv_mem (pileCyclePerm_mem_cyclicShuffleGroup k n)) j)
      (controlledCommutator_mem_cyclicShuffleGroup k n))
    (pow_mem (pileCyclePerm_mem_cyclicShuffleGroup k n) j)

/-- Circulant-edge conjugate of `controlledCommutator k n` supported on $\{a, (a + r) \bmod k\}$. -/
def edgeCommutator (k n : ℕ) (a : Fin k) : Equiv.Perm (Fin (k * n)) :=
  pileConjCommutator k n (2 * k - residualPart k n % k - 1 - a.val)

/-- Unfolding equality for `edgeCommutator k n a`. -/
theorem edgeCommutator_def (k n : ℕ) (a : Fin k) :
    edgeCommutator k n a = pileConjCommutator k n (2 * k - residualPart k n % k - 1 - a.val) := by
  unfold edgeCommutator; rfl

/-- `edgeCommutator k n a` belongs to `cyclicShuffleGroup k n`. -/
@[simp]
theorem edgeCommutator_mem_cyclicShuffleGroup (k n : ℕ) (a : Fin k) :
    edgeCommutator k n a ∈ cyclicShuffleGroup k n :=
  pileConjCommutator_mem_cyclicShuffleGroup k n _

/-- Action of `edgeCommutator k n a` on `(b, B, X)`: translates $X$ by $-1 \bmod t$ on pile $a$,
translates $X$ by $+1 \bmod t$ on pile $(a + r) \bmod k$, and fixes all other piles pointwise. -/
theorem edgeCommutator_apply_cases {k n : ℕ} (hk : 2 ≤ k) (a b : Fin k)
    (B : Fin (k ^ residualExp k n)) (X : Fin (residualPart k n)) :
    edgeCommutator k n a ((digitResidualEquiv k n).symm (b, B, X)) =
      if b.val = a.val then
        (digitResidualEquiv k n).symm
          (b, B,
            ⟨(X.val + residualPart k n - 1) % residualPart k n,
              Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else if b.val = (a.val + residualPart k n % k) % k then
        (digitResidualEquiv k n).symm
          (b, B, ⟨(X.val + 1) % residualPart k n, Nat.mod_lt _ (Nat.zero_lt_of_lt X.isLt)⟩)
      else
        (digitResidualEquiv k n).symm (b, B, X) := by
  have ht : 0 < residualPart k n := Nat.zero_lt_of_lt X.isLt
  have hn : 1 ≤ n := by
    have := pow_residualExp_mul_residualPart k n
    exact Nat.succ_le_of_lt (this ▸ Nat.mul_pos (Nat.pow_pos (by omega)) ht)
  have hndvd : ¬ k ∣ residualPart k n := not_dvd_residualPart hk hn
  have hr_pos : 1 ≤ residualPart k n % k :=
    Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : residualPart k n % k < k := Nat.mod_lt _ (by omega)
  let j := 2 * k - residualPart k n % k - 1 - a.val
  have ha_lt : a.val < k := a.isLt
  have haj : (a.val + j) % k = k - residualPart k n % k - 1 := by
    rw [show a.val + j = (k - residualPart k n % k - 1) + k by dsimp [j]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have harj : ((a.val + residualPart k n % k) % k + j) % k = k - 1 := by
    rw [Nat.mod_add_mod, show a.val + residualPart k n % k + j = (k - 1) + k by dsimp [j]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hiff1 : ((finRotate k ^ j) b).val = k - residualPart k n % k - 1 ↔ b.val = a.val := by
    rw [val_finRotate_pow_apply]
    refine ⟨fun h ↦ congrArg Fin.val ((finRotate k ^ j).injective (Fin.ext ?_)), fun h ↦ h ▸ haj⟩
    rw [val_finRotate_pow_apply, val_finRotate_pow_apply, h, haj]
  have hiff2 : ((finRotate k ^ j) b).val = k - 1 ↔
      b.val = (a.val + residualPart k n % k) % k := by
    rw [val_finRotate_pow_apply]
    let ar : Fin k := ⟨(a.val + residualPart k n % k) % k, Nat.mod_lt _ (by omega)⟩
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ harj⟩
    have heq : (finRotate k ^ j) b = (finRotate k ^ j) ar := by
      ext; rw [val_finRotate_pow_apply, val_finRotate_pow_apply, h]; exact harj.symm
    exact congrArg Fin.val ((finRotate k ^ j).injective heq)
  have hinv_pow : ∀ (c : Fin k) (Y : Fin (residualPart k n)),
      ((pileCyclePerm k n)⁻¹ ^ j) ((digitResidualEquiv k n).symm ((finRotate k ^ j) c, B, Y)) =
        (digitResidualEquiv k n).symm (c, B, Y) := fun c Y ↦ by
    rw [inv_pow]
    exact (pileCyclePerm k n ^ j).symm_apply_eq.mpr
      (pileCyclePerm_pow_digitResidual k n j c B Y).symm
  rw [edgeCommutator_def, show 2 * k - residualPart k n % k - 1 - a.val = j from rfl,
    pileConjCommutator_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    pileCyclePerm_pow_digitResidual, controlledCommutator_apply_cases hk]
  by_cases hba : b.val = a.val
  · have hg1 : ((finRotate k ^ j) b).val = k - residualPart k n % k - 1 := hiff1.mpr hba
    simp only [hg1, hba, ↓reduceIte]; exact hinv_pow b _
  · have hg1 : ((finRotate k ^ j) b).val ≠ k - residualPart k n % k - 1 := mt hiff1.mp hba
    simp only [hg1, hba, ↓reduceIte]
    by_cases hbar : b.val = (a.val + residualPart k n % k) % k
    · have hg2 : ((finRotate k ^ j) b).val = k - 1 := hiff2.mpr hbar
      simp only [hg2, hbar, ↓reduceIte]; exact hinv_pow b _
    · have hg2 : ((finRotate k ^ j) b).val ≠ k - 1 := mt hiff2.mp hbar
      simp only [hg2, hbar, ↓reduceIte]; exact hinv_pow b _

/-- Whenever `a.val ≠ 0` and `(a.val + r) % k ≠ 0`, `edgeCommutator k n a` fixes card `0`. -/
theorem edgeCommutator_zero {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (a : Fin k)
    (ha0 : a.val ≠ 0) (har0 : (a.val + residualPart k n % k) % k ≠ 0) :
    edgeCommutator k n a ⟨0, Nat.mul_pos (by omega) hn⟩ =
      ⟨0, Nat.mul_pos (by omega) hn⟩ := by
  rw [← digitResidualEquiv_symm_zero (by omega) hn, edgeCommutator_apply_cases hk]
  have h1 : (0 : ℕ) ≠ a.val := ha0.symm
  have h2 : (0 : ℕ) ≠ (a.val + residualPart k n % k) % k := har0.symm
  simp only [h1, h2, ↓reduceIte]

/-! ### 4. Section 7 Lemma 7.1: order and fixed point ratio of `c` and `c^{t / p}` -/

/-- **Lemma 7.1 (`\label{lem:section-seven-fpr}`, part 1)**:
For $k \ge 2$, $n \ge 1$, and $t = \mathrm{residualPart}(k, n) > 1$, $\mathrm{ord}(c) = t$. -/
theorem orderOf_controlledCommutator {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) :
    orderOf (controlledCommutator k n) = residualPart k n := by
  rw [orderOf_eq_iff (by omega : 0 < residualPart k n)]
  refine ⟨Equiv.ext fun x ↦ ?_, fun m hm_lt hm_pos hEq ↦ ?_⟩
  · obtain ⟨⟨a, B, X⟩, rfl⟩ := (digitResidualEquiv k n).symm.surjective x
    rw [controlledCommutator_pow_apply_cases hk, Equiv.Perm.one_apply]
    split_ifs
    · congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.mul_comm (residualPart k n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt X.isLt]
    · congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)); dsimp only
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt X.isLt]
    · rfl
  · let x₀ := (digitResidualEquiv k n).symm
      (⟨k - 1, by omega⟩, ⟨0, Nat.pow_pos (by omega)⟩, ⟨0, by omega⟩)
    have hx := Equiv.congr_fun hEq x₀
    rw [controlledCommutator_pow_apply_cases hk, Equiv.Perm.one_apply] at hx
    have hndvd : ¬ k ∣ residualPart k n := not_dvd_residualPart hk hn
    have hr_pos : 1 ≤ residualPart k n % k :=
      Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
    have hne : k - 1 ≠ k - residualPart k n % k - 1 := by omega
    simp only [hne, ↓reduceIte, Nat.zero_add] at hx
    have hZ := congrArg (fun p ↦ p.2.2.val) ((digitResidualEquiv k n).symm.injective hx)
    dsimp only at hZ; rw [Nat.mod_eq_of_lt hm_lt] at hZ; omega

private lemma mem_fixedBy_controlledCommutator_pow_iff {k n m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hm : ¬ residualPart k n ∣ m) (x : Fin (k * n)) :
    x ∈ MulAction.fixedBy (Fin (k * n)) (controlledCommutator k n ^ m) ↔
      (digitResidualEquiv k n x).1.val ≠ k - residualPart k n % k - 1 ∧
        (digitResidualEquiv k n x).1.val ≠ k - 1 := by
  have ht_pos : 0 < residualPart k n := residualPart_pos hn
  have : NeZero (residualPart k n) := ⟨by omega⟩
  obtain ⟨⟨a, B, X⟩, rfl⟩ := (digitResidualEquiv k n).symm.surjective x
  rw [Equiv.apply_symm_apply]
  change (controlledCommutator k n ^ m) ((digitResidualEquiv k n).symm (a, B, X)) =
    (digitResidualEquiv k n).symm (a, B, X) ↔
      a.val ≠ k - residualPart k n % k - 1 ∧ a.val ≠ k - 1
  rw [controlledCommutator_pow_apply_cases hk]
  split_ifs with h1 h2
  · refine ⟨fun hEq ↦ False.elim ?_, fun h ↦ (h.1 h1).elim⟩
    have hZ := congrArg (fun p ↦ p.2.2.val) ((digitResidualEquiv k n).symm.injective hEq)
    dsimp only at hZ
    have hcast : (((X.val + m * (residualPart k n - 1)) % residualPart k n : ℕ) :
        ZMod (residualPart k n)) = (X.val : ZMod (residualPart k n)) :=
      congrArg (Nat.cast : ℕ → ZMod (residualPart k n)) hZ
    rw [ZMod.natCast_mod] at hcast
    have ht1 : ((residualPart k n - 1 : ℕ) : ZMod (residualPart k n)) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      have hc : ((residualPart k n - 1 : ℕ) : ZMod (residualPart k n)) + 1 =
          ((residualPart k n - 1 + 1 : ℕ) : ZMod (residualPart k n)) := by push_cast; rfl
      rw [hc, Nat.sub_add_cancel ht_pos, ZMod.natCast_self]
    push_cast at hcast; rw [ht1] at hcast
    have hm0 : (m : ZMod (residualPart k n)) = 0 :=
      neg_eq_zero.mp (by linear_combination sub_eq_zero.mpr hcast)
    exact hm ((ZMod.natCast_eq_zero_iff m (residualPart k n)).mp hm0)
  · refine ⟨fun hEq ↦ False.elim ?_, fun h ↦ (h.2 h2).elim⟩
    have hZ := congrArg (fun p ↦ p.2.2.val) ((digitResidualEquiv k n).symm.injective hEq)
    dsimp only at hZ
    have hcast : (((X.val + m) % residualPart k n : ℕ) : ZMod (residualPart k n)) =
        (X.val : ZMod (residualPart k n)) :=
      congrArg (Nat.cast : ℕ → ZMod (residualPart k n)) hZ
    rw [ZMod.natCast_mod] at hcast; push_cast at hcast
    have hm0 : (m : ZMod (residualPart k n)) = 0 := by linear_combination sub_eq_zero.mpr hcast
    exact hm ((ZMod.natCast_eq_zero_iff m (residualPart k n)).mp hm0)
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

private lemma natCard_fixedBy_controlledCommutator_pow {k n m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hm : ¬ residualPart k n ∣ m) :
    Nat.card (MulAction.fixedBy (Fin (k * n)) (controlledCommutator k n ^ m)) = (k - 2) * n := by
  have hndvd : ¬ k ∣ residualPart k n := not_dvd_residualPart hk hn
  let P : Fin k → Prop := fun a ↦ a.val ≠ k - residualPart k n % k - 1 ∧ a.val ≠ k - 1
  have e : MulAction.fixedBy (Fin (k * n)) (controlledCommutator k n ^ m) ≃
      { a : Fin k // P a } × Fin (k ^ residualExp k n) × Fin (residualPart k n) :=
    { toFun := fun ⟨x, hx⟩ ↦
        let p := digitResidualEquiv k n x
        (⟨p.1, (mem_fixedBy_controlledCommutator_pow_iff hk hn hm x).mp hx⟩, p.2.1, p.2.2)
      invFun := fun ⟨⟨a, ha⟩, B, X⟩ ↦
        ⟨(digitResidualEquiv k n).symm (a, B, X), by
          rw [mem_fixedBy_controlledCommutator_pow_iff hk hn hm, Equiv.apply_symm_apply]; exact ha⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ x)
      right_inv := fun ⟨⟨a, _⟩, B, X⟩ ↦ by
        have h := Equiv.apply_symm_apply (digitResidualEquiv k n) (a, B, X)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Prod.ext (congrArg (fun q ↦ q.2.1) h) (congrArg (fun q ↦ q.2.2) h)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    pow_residualExp_mul_residualPart]
  congr 1
  have hr_pos : 1 ≤ residualPart k n % k :=
    Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : residualPart k n % k < k := Nat.mod_lt _ (by omega)
  let a₁ : Fin k := ⟨k - residualPart k n % k - 1, by omega⟩
  let a₂ : Fin k := ⟨k - 1, by omega⟩
  have hne : a₁ ≠ a₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a₁, a₂] at hv; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : Finset.filter P Finset.univ = (Finset.univ.erase a₁).erase a₂ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, P]
    dsimp only [a₁, a₂]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨fun h ↦ h2 (congrArg Fin.val h), fun h ↦ h1 (congrArg Fin.val h)⟩,
      fun ⟨h2, h1⟩ ↦ ⟨trivial, fun h ↦ h1 (Fin.ext h), fun h ↦ h2 (Fin.ext h)⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_fin]
  omega

private lemma fixedPointRatio_controlledCommutator_pow_of_not_dvd {k n m : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) (hm : ¬ residualPart k n ∣ m) :
    MulAction.fixedPointRatio (Equiv.Perm (Fin (k * n))) (Fin (k * n))
        (controlledCommutator k n ^ m) =
      ((k : ℝ) - 2) / (k : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [MulAction.fixedPointRatio_def, natCard_fixedBy_controlledCommutator_pow hk hn hm,
    Nat.card_fin, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat,
    mul_div_mul_right _ _ hn_ne]

/-- Bundled element `⟨controlledCommutator k n, ...⟩` in `cyclicShuffleGroup k n`. -/
def controlledCommutatorSub (k n : ℕ) : cyclicShuffleGroup k n :=
  ⟨controlledCommutator k n, controlledCommutator_mem_cyclicShuffleGroup k n⟩

/-- Unfolding equality for `controlledCommutatorSub k n`. -/
theorem controlledCommutatorSub_def (k n : ℕ) :
    (controlledCommutatorSub k n).1 = controlledCommutator k n := by
  unfold controlledCommutatorSub; rfl

/-- The subgroup element `controlledCommutatorSub k n` has order `residualPart k n`. -/
theorem orderOf_controlledCommutatorSub {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) :
    orderOf (controlledCommutatorSub k n) = residualPart k n := by
  rw [← Subgroup.orderOf_coe, controlledCommutatorSub_def]
  exact orderOf_controlledCommutator hk hn ht

/-- **Lemma 7.1**:
For $k \ge 2$, $n \ge 1$, and $t = \mathrm{residualPart}(k, n) > 1$,
$\mathrm{fpr}(c) = (k - 2) / k$. -/
theorem fixedPointRatio_controlledCommutator {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) :
    MulAction.fixedPointRatio (cyclicShuffleGroup k n) (Fin (k * n))
        (controlledCommutatorSub k n) =
      ((k : ℝ) - 2) / (k : ℝ) := by
  have hndvd : ¬ residualPart k n ∣ 1 := fun h ↦ by have := Nat.le_of_dvd Nat.one_pos h; omega
  have hfix : MulAction.fixedBy (Fin (k * n)) (controlledCommutatorSub k n) =
      MulAction.fixedBy (Fin (k * n)) (controlledCommutator k n ^ 1) := by
    ext x
    change (controlledCommutatorSub k n).1 x = x ↔ (controlledCommutator k n ^ 1) x = x
    rw [controlledCommutatorSub_def, pow_one]
  rw [MulAction.fixedPointRatio_def, hfix, ← MulAction.fixedPointRatio_def]
  exact fixedPointRatio_controlledCommutator_pow_of_not_dvd hk hn hndvd

/-- **Lemma 7.1 (`\label{lem:section-seven-fpr}`, `\label{eq:prime-order-power}` — order)**:
For $k \ge 2$, $n \ge 1$, $t = \mathrm{residualPart}(k, n) > 1$, and prime $p \mid t$,
$\mathrm{ord}(c^{t / p}) = p$. -/
theorem orderOf_controlledCommutator_pow_div {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) (hp : p.Prime) (hdvd : p ∣ residualPart k n) :
    orderOf (controlledCommutator k n ^ (residualPart k n / p)) = p := by
  have hord : orderOf (controlledCommutator k n) = residualPart k n :=
    orderOf_controlledCommutator hk hn ht
  set t := residualPart k n
  have hdiv_pos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
  have hmul : (t / p) * p = t := Nat.div_mul_cancel hdvd
  have hdvd_ord : (t / p) ∣ orderOf (controlledCommutator k n) := by
    rw [hord]; exact ⟨p, hmul.symm⟩
  rw [orderOf_pow_of_dvd hdiv_pos.ne' hdvd_ord, hord]
  exact Nat.div_eq_of_eq_mul_left hdiv_pos (by rw [Nat.mul_comm, hmul])

/-- Subgroup-element form of `orderOf_controlledCommutator_pow_div`. -/
theorem orderOf_controlledCommutatorSub_pow_div {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) (hp : p.Prime) (hdvd : p ∣ residualPart k n) :
    orderOf (controlledCommutatorSub k n ^ (residualPart k n / p)) = p := by
  rw [← Subgroup.orderOf_coe, Subgroup.coe_pow, controlledCommutatorSub_def]
  exact orderOf_controlledCommutator_pow_div hk hn ht hp hdvd

/-- Membership of `controlledCommutatorSub k n ^ (t / p)` in `Group.primeOrderSet`. -/
theorem controlledCommutatorSub_pow_div_primeOrder {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) (hp : p.Prime) (hdvd : p ∣ residualPart k n) :
    controlledCommutatorSub k n ^ (residualPart k n / p) ∈
      Group.primeOrderSet (cyclicShuffleGroup k n) := by
  rw [Group.mem_primeOrderSet, orderOf_controlledCommutatorSub_pow_div hk hn ht hp hdvd]
  exact hp

/-- **Lemma 7.1 (`\label{lem:section-seven-fpr}`, `\label{eq:prime-order-power}` — fixed point
ratio)**: for every prime $p \mid t$, $\mathrm{fpr}(c^{t / p}) = (k - 2) / k$. -/
theorem fixedPointRatio_controlledCommutator_pow_div {k n p : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (ht : 1 < residualPart k n) (hp : p.Prime) (hdvd : p ∣ residualPart k n) :
    MulAction.fixedPointRatio (cyclicShuffleGroup k n) (Fin (k * n))
        (controlledCommutatorSub k n ^ (residualPart k n / p)) =
      ((k : ℝ) - 2) / (k : ℝ) := by
  have hdiv_pos : 0 < residualPart k n / p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
  have hdiv_lt : residualPart k n / p < residualPart k n :=
    Nat.div_lt_self (by omega) hp.one_lt
  have hndvd : ¬ residualPart k n ∣ (residualPart k n / p) := fun h ↦ by
    have := Nat.le_of_dvd hdiv_pos h; omega
  have hfix : MulAction.fixedBy (Fin (k * n))
        (controlledCommutatorSub k n ^ (residualPart k n / p)) =
      MulAction.fixedBy (Fin (k * n)) (controlledCommutator k n ^ (residualPart k n / p)) := by
    ext x
    change ((controlledCommutatorSub k n ^ (residualPart k n / p)).1) x = x ↔
      (controlledCommutator k n ^ (residualPart k n / p)) x = x
    rw [Subgroup.coe_pow, controlledCommutatorSub_def]
  rw [MulAction.fixedPointRatio_def, hfix, ← MulAction.fixedPointRatio_def]
  exact fixedPointRatio_controlledCommutator_pow_of_not_dvd hk hn hndvd

end Papers.arxiv_2608_12526

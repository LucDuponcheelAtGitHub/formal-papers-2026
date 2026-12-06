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

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import Papers.arxiv_2608_12526.Defs
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Power-Deck Shuffle Groups and Wreath Products in Product Action

This module formalizes the power-deck wreath-product identifications in Section 2
(`\label{sec:power-parity}`, Proposition 2.1 `\label{prop:power-decks}`) and Section 9
(`\label{sec:pile-groups}`, Theorem 9.1(i) `\label{thm:cycle-containing-pile-groups}`) of Benjamin
Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification*
(`arXiv:2608.12526`):

1. **Base-$k$ digit bijections (`radixEquiv` and `baseDigitEquiv`)**:
   - `radixEquiv`: recursive base-$k$ word bijection
     $\mathrm{Fin}(k^m) \simeq (\mathrm{Fin}(m) \to \mathrm{Fin}(k))$ for $1 \le k$, placing the
     most significant digit at coordinate $0$ so that
     `((radixEquiv hk m).symm w).val = ∑ i : Fin m, (w i).val * k ^ (m - 1 - i.val)`.
   - `baseDigitEquiv`: specializes to a power deck $\mathrm{Fin}(k \cdot k^f) \simeq
     (\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k))$ of $k \cdot k^f = k^{f + 1}$ cards, under which
     `shufflePerm k (k ^ f)` rotates coordinates via `finRotate (f + 1)` and `pilePerm k (k ^ f) τ`
     acts on coordinate $0$ via `τ`.
2. **Product-action wreath subgroup (`pileWreathCyclicSubgroup`)**:
   - `pileWreathCyclicSubgroup P f`: the subgroup $P^{f + 1} \rtimes C_{f + 1}$ inside
     `TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))` acting in product action on
     $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$, together with the explicit semidirect-product
     isomorphism `pileWreathCyclicMulEquiv` onto
     `TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1))`.
3. **Generalized and cyclic power-deck classification**:
   - `pileShuffleGroup_power_mulEquiv`, `pileShuffleGroup_power_permSubgroupWreath_mulEquiv`,
     and `isPermActionEquiv_pileShuffleGroup_power`: for every $2 \le k$, $f \ge 0$, and
     $P \le \mathrm{Sym}(\mathrm{Fin}(k))$, $(J_{P, k^f}, \mathrm{Fin}(k \cdot k^f))$ is
     permutationally equivalent to `pileWreathCyclicSubgroup P f` in product action on
     $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$ (`\label{thm:cycle-containing-pile-groups}`(i)).
   - `cyclicShuffleGroup_power_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_power`, and
     `natCard_cyclicShuffleGroup_power`: specializes to $H_{k, k^f} \cong C_k \wr C_{f + 1}$ in
     product action of order $k^{f + 1}(f + 1)$ (`\label{prop:power-decks}`,
     `\label{thm:classification}`(i)).

## Main declarations

- `Papers.arxiv_2608_12526.radixEquiv`,
  `Papers.arxiv_2608_12526.val_radixEquiv_symm_apply`,
  `Papers.arxiv_2608_12526.baseDigitEquiv`,
  `Papers.arxiv_2608_12526.baseDigitEquiv_shufflePerm_symm_apply`,
  `Papers.arxiv_2608_12526.baseDigitEquiv_pilePerm_symm_apply`.
- `Papers.arxiv_2608_12526.pileWreathCyclicSubgroup`,
  `Papers.arxiv_2608_12526.pileWreathCyclicMulEquiv`,
  `Papers.arxiv_2608_12526.natCard_pileWreathCyclicSubgroup`.
- `Papers.arxiv_2608_12526.map_pileShuffleGroup_eq_range_pileWreathCyclicSubgroup`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_power_mulEquiv`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_power_permSubgroupWreath_mulEquiv`,
  `Papers.arxiv_2608_12526.baseDigitEquiv_smul_pileShuffleGroup_power`,
  `Papers.arxiv_2608_12526.isPermActionEquiv_pileShuffleGroup_power`,
  `Papers.arxiv_2608_12526.natCard_pileShuffleGroup_power`.
- `Papers.arxiv_2608_12526.cyclicShuffleGroup_power_mulEquiv`,
  `Papers.arxiv_2608_12526.isPermActionEquiv_cyclicShuffleGroup_power`,
  `Papers.arxiv_2608_12526.natCard_cyclicShuffleGroup_power`.

## Source correspondence

`main.tex` (`arXiv:2608.12526`):
- Section 1:
  - `\label{thm:classification}`(i), `\label{eq:power-deck-classification}`:
    `cyclicShuffleGroup_power_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_power`.
- Section 2:
  - `\label{prop:power-decks}` (`lines 163–187`):
    `radixEquiv`, `baseDigitEquiv`, `baseDigitEquiv_shufflePerm_symm_apply`,
    `baseDigitEquiv_pilePerm_symm_apply`, `cyclicShuffleGroup_power_mulEquiv`,
    `isPermActionEquiv_cyclicShuffleGroup_power`,
    `natCard_cyclicShuffleGroup_power`.
- Section 9:
  - `\label{thm:cycle-containing-pile-groups}`(i) (`lines 1176–1180, 1202–1204`):
    `pileShuffleGroup_power_mulEquiv`, `pileShuffleGroup_power_permSubgroupWreath_mulEquiv`,
    `isPermActionEquiv_pileShuffleGroup_power`,
    `natCard_pileShuffleGroup_power`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Base-$k$ radix bijection and generator coordinate formulas -/

private lemma baseWordVal_lt {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) (w : Fin m → Fin k), (∑ i : Fin m, (w i).val * k ^ (m - 1 - i.val)) < k ^ m
  | 0, _ => by simp
  | m + 1, w => by
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have htail := baseWordVal_lt hk m (fun i ↦ w i.succ)
    have hconv : (∑ i : Fin m, (w i.succ).val * k ^ (m - (i.succ).val)) =
        ∑ i : Fin m, (w i.succ).val * k ^ (m - 1 - i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ]; congr 2; omega
    rw [hconv, pow_succ']
    exact add_mul_lt_deck (w 0).isLt htail

/-- Base-$k$ radix bijection $\mathrm{Fin}(k^m) \simeq (\mathrm{Fin}(m) \to \mathrm{Fin}(k))$ for
$1 \le k$, placing the most significant base-$k$ digit at coordinate $0$. -/
def radixEquiv {k : ℕ} (hk : 1 ≤ k) : ∀ m : ℕ, Fin (k ^ m) ≃ (Fin m → Fin k)
  | 0 =>
    { toFun := fun _ i ↦ i.elim0
      invFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      left_inv := fun x ↦ Fin.ext (by
        have hx : x.val < 1 := x.isLt.trans_eq (pow_zero k)
        dsimp only; omega)
      right_inv := fun _ ↦ funext fun i ↦ i.elim0 }
  | m + 1 =>
    let e := radixEquiv hk m
    { toFun := fun x ↦
        Fin.cons ⟨x.val / k ^ m, Nat.div_lt_of_lt_mul (x.isLt.trans_eq (pow_succ k m))⟩
          (e ⟨x.val % k ^ m, Nat.mod_lt x.val (Nat.pow_pos hk)⟩)
      invFun := fun w ↦
        ⟨(w 0).val * k ^ m + (e.symm (Fin.tail w)).val, by
          rw [pow_succ']
          exact add_mul_lt_deck (w 0).isLt (e.symm (Fin.tail w)).isLt⟩
      left_inv := fun x ↦ by
        ext; dsimp only
        rw [Fin.cons_zero, Fin.tail_cons, Equiv.symm_apply_apply]
        exact Nat.div_add_mod' x.val (k ^ m)
      right_inv := fun w ↦ by
        have hpos : 0 < k ^ m := Nat.pow_pos hk
        have hlt := (e.symm (Fin.tail w)).isLt
        have hdiv : ((w 0).val * k ^ m + (e.symm (Fin.tail w)).val) / k ^ m = (w 0).val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hmod : ((w 0).val * k ^ m + (e.symm (Fin.tail w)).val) % k ^ m =
            (e.symm (Fin.tail w)).val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          exact Fin.ext hdiv
        · simp only [Fin.cons_succ]
          have hrem : (⟨((w 0).val * k ^ m + (e.symm (Fin.tail w)).val) % k ^ m,
              Nat.mod_lt _ hpos⟩ : Fin (k ^ m)) = e.symm (Fin.tail w) := Fin.ext hmod
          rw [hrem, Equiv.apply_symm_apply]; rfl }

/-- Step formula for `(radixEquiv hk (m + 1)).symm w` via leading digit `w 0` and `Fin.tail w`. -/
theorem val_radixEquiv_symm_succ_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w : Fin (m + 1) → Fin k) :
    ((radixEquiv hk (m + 1)).symm w).val =
      (w 0).val * k ^ m + ((radixEquiv hk m).symm (Fin.tail w)).val := by
  conv_lhs => unfold radixEquiv
  rfl

/-- Value of `(radixEquiv hk m).symm w` as $\sum_{i = 0}^{m - 1} w_i k^{m - 1 - i}$. -/
@[simp, grind =]
theorem val_radixEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w : Fin m → Fin k) :
    ((radixEquiv hk m).symm w).val = ∑ i : Fin m, (w i).val * k ^ (m - 1 - i.val) := by
  induction m with
  | zero =>
    unfold radixEquiv
    simp
  | succ m ih =>
    rw [val_radixEquiv_symm_succ_apply, ih (Fin.tail w), Fin.sum_univ_succ, Fin.val_zero,
      Nat.add_sub_cancel, Nat.sub_zero]
    exact congrArg ((w 0).val * k ^ m + ·)
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.tail, Fin.val_succ]; congr 2; omega)

/-- Base-$k$ word bijection $\mathrm{Fin}(k \cdot k^f) \simeq (\mathrm{Fin}(f + 1) \to
\mathrm{Fin}(k))$ for a power deck of $k \cdot k^f = k^{f + 1}$ cards ($1 \le k$). -/
def baseDigitEquiv {k : ℕ} (hk : 1 ≤ k) (f : ℕ) : Fin (k * k ^ f) ≃ (Fin (f + 1) → Fin k) :=
  (finCongr (pow_succ' k f).symm).trans (radixEquiv hk (f + 1))

/-- Unfolding equality for `baseDigitEquiv hk f`. -/
theorem baseDigitEquiv_def {k : ℕ} (hk : 1 ≤ k) (f : ℕ) :
    baseDigitEquiv hk f = (finCongr (pow_succ' k f).symm).trans (radixEquiv hk (f + 1)) := by
  unfold baseDigitEquiv; rfl

/-- Evaluation of `(baseDigitEquiv hk f).symm w` via leading digit $w_0$ and tail word. -/
theorem val_baseDigitEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (f : ℕ) (w : Fin (f + 1) → Fin k) :
    ((baseDigitEquiv hk f).symm w).val =
      (w 0).val * k ^ f + ∑ i : Fin f, (w i.succ).val * k ^ (f - 1 - i.val) := by
  rw [baseDigitEquiv_def, Equiv.symm_trans_apply, finCongr_symm_apply, Fin.val_cast,
    val_radixEquiv_symm_apply hk (f + 1) w, Fin.sum_univ_succ, Fin.val_zero,
    Nat.add_sub_cancel, Nat.sub_zero]
  exact congrArg ((w 0).val * k ^ f + ·)
    (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ]; congr 2; omega)

/-- Under `baseDigitEquiv`, $\sigma$ rotates coordinates via `finRotate (f + 1)`. -/
theorem baseDigitEquiv_shufflePerm_symm_apply {k : ℕ} (hk : 1 ≤ k) (f : ℕ)
    (w : Fin (f + 1) → Fin k) :
    baseDigitEquiv hk f (shufflePerm k (k ^ f) ((baseDigitEquiv hk f).symm w)) =
      fun i ↦ w (finRotate (f + 1) i) := by
  apply (baseDigitEquiv hk f).symm.injective
  rw [Equiv.symm_apply_apply]; ext
  have hb := baseWordVal_lt hk f (fun i ↦ w i.succ)
  have hx : (baseDigitEquiv hk f).symm w =
      ⟨(w 0).val * k ^ f + ∑ i : Fin f, (w i.succ).val * k ^ (f - 1 - i.val),
        add_mul_lt_deck (w 0).isLt hb⟩ := Fin.ext (val_baseDigitEquiv_symm_apply hk f w)
  rw [hx, shufflePerm_apply_add_mul (w 0).isLt hb]
  rw [baseDigitEquiv_def, Equiv.symm_trans_apply, finCongr_symm_apply, Fin.val_cast,
    val_radixEquiv_symm_apply, Fin.sum_univ_castSucc]
  dsimp only
  have hlast_term :
      (w (finRotate (f + 1) (Fin.last f))).val * k ^ (f + 1 - 1 - (Fin.last f).val) =
        (w 0).val := by
    rw [finRotate_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [hlast_term]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrot : finRotate (f + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have hexp : f + 1 - 1 - (i.castSucc).val = (f - 1 - i.val) + 1 := by
    rw [Fin.val_castSucc]; omega
  rw [hrot, hexp, pow_succ']; ring

/-- Under `baseDigitEquiv`, $\rho_\tau$ acts solely on coordinate $0$. -/
theorem baseDigitEquiv_pilePerm_symm_apply {k : ℕ} (hk : 1 ≤ k) (f : ℕ)
    (τ : Equiv.Perm (Fin k)) (w : Fin (f + 1) → Fin k) :
    baseDigitEquiv hk f (pilePerm k (k ^ f) τ ((baseDigitEquiv hk f).symm w)) =
      Function.update w 0 (τ (w 0)) := by
  apply (baseDigitEquiv hk f).symm.injective
  rw [Equiv.symm_apply_apply]; ext
  have hb := baseWordVal_lt hk f (fun i ↦ w i.succ)
  have hx : (baseDigitEquiv hk f).symm w =
      ⟨(w 0).val * k ^ f + ∑ i : Fin f, (w i.succ).val * k ^ (f - 1 - i.val),
        add_mul_lt_deck (w 0).isLt hb⟩ := Fin.ext (val_baseDigitEquiv_symm_apply hk f w)
  rw [hx, pilePerm_apply_add_mul τ (w 0).isLt hb, val_baseDigitEquiv_symm_apply]
  simp only [Function.update_self]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
    rw [Function.update_of_ne (Fin.succ_ne_zero i)])

/-! ### 2. The product-action wreath subgroup $P^{f + 1} \rtimes C_{f + 1}$ -/

/-- The wreath-product subgroup $P^{f + 1} \rtimes C_{f + 1}$ inside
`TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))`. -/
def pileWreathCyclicSubgroup {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))) where
  carrier := {w | (∀ i : Fin (f + 1), w.left i ∈ P) ∧ w.right ∈ cyclicPileGroup (f + 1)}
  one_mem' := ⟨fun _ ↦ P.one_mem, (cyclicPileGroup (f + 1)).one_mem⟩
  mul_mem' {a b} ha hb :=
    ⟨fun i ↦ TauCeti.PermutationWreathProduct.mul_left a b i ▸ P.mul_mem (ha.1 i) (hb.1 _),
      (cyclicPileGroup (f + 1)).mul_mem ha.2 hb.2⟩
  inv_mem' {a} ha :=
    ⟨fun i ↦ TauCeti.PermutationWreathProduct.inv_left a i ▸ P.inv_mem (ha.1 _),
      (cyclicPileGroup (f + 1)).inv_mem ha.2⟩

/-- Membership characterization for `pileWreathCyclicSubgroup P f`. -/
@[simp, grind =]
theorem mem_pileWreathCyclicSubgroup_iff {k : ℕ} {P : Subgroup (Equiv.Perm (Fin k))} {f : ℕ}
    {w : TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))} :
    w ∈ pileWreathCyclicSubgroup P f ↔
      (∀ i : Fin (f + 1), w.left i ∈ P) ∧ w.right ∈ cyclicPileGroup (f + 1) := by
  unfold pileWreathCyclicSubgroup; rfl

/-- Product-action evaluation of `pileWreathCyclicSubgroup P f` on `Fin (f + 1) → Fin k`. -/
@[simp, grind =]
theorem pileWreathCyclicSubgroup_smul_apply {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ)
    (g : pileWreathCyclicSubgroup P f) (w : Fin (f + 1) → Fin k) (i : Fin (f + 1)) :
    (g • w) i = g.1.left i (w (g.1.right⁻¹ i)) :=
  TauCeti.WreathProduct.product_smul (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k) g.1 w i

/-- Canonical group isomorphism identifying `pileWreathCyclicSubgroup P f` with
`TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1))`. -/
def pileWreathCyclicMulEquiv {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    pileWreathCyclicSubgroup P f ≃*
      TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1)) where
  toFun w := ⟨fun i ↦ ⟨w.1.left i, w.2.1 i⟩, ⟨w.1.right, w.2.2⟩⟩
  invFun z := ⟨⟨fun i ↦ (z.left i).1, z.right.1⟩, ⟨fun i ↦ (z.left i).2, z.right.2⟩⟩
  left_inv _ := Subtype.ext (SemidirectProduct.ext rfl rfl)
  right_inv _ := SemidirectProduct.ext rfl rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ ↦ Subtype.ext <| by
      simp [TauCeti.PermutationWreathProduct.mul_left]; rfl) rfl

/-- Left coordinate formula for `pileWreathCyclicMulEquiv P f`. -/
@[simp, grind =]
theorem pileWreathCyclicMulEquiv_left {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ)
    (w : pileWreathCyclicSubgroup P f) (i : Fin (f + 1)) :
    ((pileWreathCyclicMulEquiv P f w).left i : Equiv.Perm (Fin k)) = w.1.left i := by
  unfold pileWreathCyclicMulEquiv; rfl

/-- Right coordinate formula for `pileWreathCyclicMulEquiv P f`. -/
@[simp, grind =]
theorem pileWreathCyclicMulEquiv_right {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ)
    (w : pileWreathCyclicSubgroup P f) :
    ((pileWreathCyclicMulEquiv P f w).right : Equiv.Perm (Fin (f + 1))) = w.1.right := by
  unfold pileWreathCyclicMulEquiv; rfl

/-- Cardinality of `pileWreathCyclicSubgroup P f` equals $|P|^{f + 1} (f + 1)$. -/
theorem natCard_pileWreathCyclicSubgroup {k : ℕ} (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    Nat.card (pileWreathCyclicSubgroup P f) = Nat.card P ^ (f + 1) * (f + 1) := by
  rw [Nat.card_congr (pileWreathCyclicMulEquiv P f).toEquiv,
    TauCeti.PermSubgroupWreathProduct.card, Nat.card_fin,
    natCard_cyclicPileGroup (Nat.succ_pos f)]

/-! ### 3. Power-deck classification for generalized and cyclic shuffle groups -/

private lemma permCongr_shufflePerm_eq_productToPerm {k : ℕ} (hk : 1 ≤ k) (f : ℕ) :
    (baseDigitEquiv hk f).permCongr (shufflePerm k (k ^ f)) =
      TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)
        (SemidirectProduct.inr (finRotate (f + 1))⁻¹) := by
  apply Equiv.ext; intro w; funext i
  rw [Equiv.permCongr_apply, baseDigitEquiv_shufflePerm_symm_apply,
    TauCeti.WreathProduct.productToPerm_apply]
  simp only [SemidirectProduct.left_inr, Pi.one_apply, one_smul, SemidirectProduct.right_inr,
    inv_inv]

private lemma permCongr_pilePerm_eq_productToPerm {k : ℕ} (hk : 1 ≤ k) (f : ℕ)
    (τ : Equiv.Perm (Fin k)) :
    (baseDigitEquiv hk f).permCongr (pilePerm k (k ^ f) τ) =
      TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)
        (SemidirectProduct.inl (Pi.mulSingle 0 τ)) := by
  apply Equiv.ext; intro w; funext i
  rw [Equiv.permCongr_apply, baseDigitEquiv_pilePerm_symm_apply,
    TauCeti.WreathProduct.productToPerm_apply,
    ← TauCeti.WreathProduct.product_smul (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k),
    TauCeti.WreathProduct.product_inl_mulSingle_smul]
  rfl

/-- Image identification between `pileShuffleGroup P (k ^ f)` under `baseDigitEquiv` and
`pileWreathCyclicSubgroup P f` under `TauCeti.WreathProduct.productToPerm`. -/
theorem map_pileShuffleGroup_eq_range_pileWreathCyclicSubgroup {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    (pileShuffleGroup P (k ^ f)).map (baseDigitEquiv (by omega : 1 ≤ k) f).permCongrHom.toMonoidHom
      = (pileWreathCyclicSubgroup P f).map
          (TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)) := by
  set hk1 : 1 ≤ k := by omega
  set ψ := (baseDigitEquiv hk1 f).permCongrHom.toMonoidHom
  set φ := TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)
  apply le_antisymm
  · rw [pileShuffleGroup_eq_closure, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro g (rfl | ⟨τ, hτ, rfl⟩)
    · exact ⟨SemidirectProduct.inr (finRotate (f + 1))⁻¹,
        mem_pileWreathCyclicSubgroup_iff.mpr
          ⟨fun _ ↦ P.one_mem, inv_mem (finRotate_mem_cyclicPileGroup (f + 1))⟩,
        (permCongr_shufflePerm_eq_productToPerm hk1 f).symm⟩
    · refine ⟨SemidirectProduct.inl (Pi.mulSingle 0 τ),
        mem_pileWreathCyclicSubgroup_iff.mpr ⟨fun i ↦ ?_, (cyclicPileGroup (f + 1)).one_mem⟩, ?_⟩
      · by_cases hi : i = 0
        · subst hi; simpa using hτ
        · simp [Pi.mulSingle_eq_of_ne hi, P.one_mem]
      · rw [pilePermHom_apply]
        exact (permCongr_pilePerm_eq_productToPerm hk1 f τ).symm
  · rw [Subgroup.map_le_iff_le_comap]
    intro w hw
    rw [mem_pileWreathCyclicSubgroup_iff] at hw
    let H := (pileShuffleGroup P (k ^ f)).map ψ
    change φ w ∈ H
    have hrot_inv : φ (SemidirectProduct.inr (finRotate (f + 1))⁻¹) ∈ H :=
      ⟨shufflePerm k (k ^ f), shufflePerm_mem_pileShuffleGroup P (k ^ f),
        permCongr_shufflePerm_eq_productToPerm hk1 f⟩
    have hrot : φ (SemidirectProduct.inr (finRotate (f + 1))) ∈ H := by
      simpa [← map_inv] using inv_mem hrot_inv
    have hcoord : ∀ (i : Fin (f + 1)) (τ : Equiv.Perm (Fin k)), τ ∈ P →
        φ (SemidirectProduct.inl (Pi.mulSingle i τ)) ∈ H := by
      intro i τ hτ
      have h0 : φ (SemidirectProduct.inl (Pi.mulSingle 0 τ)) ∈ H :=
        ⟨pilePerm k (k ^ f) τ, pilePerm_mem_pileShuffleGroup P (k ^ f) hτ,
          permCongr_pilePerm_eq_productToPerm hk1 f τ⟩
      have hconj :
          (SemidirectProduct.inr (finRotate (f + 1)) :
              TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))) ^ i.val *
            SemidirectProduct.inl (Pi.mulSingle (0 : Fin (f + 1)) τ) *
            ((SemidirectProduct.inr (finRotate (f + 1)) :
                TauCeti.WreathProduct (Equiv.Perm (Fin k)) (Fin (f + 1))) ^ i.val)⁻¹ =
            SemidirectProduct.inl (Pi.mulSingle i τ) := by
        rw [← map_pow, ← map_inv]
        apply SemidirectProduct.ext
        · funext j
          simp only [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.left_inr,
            SemidirectProduct.right_inr, SemidirectProduct.left_inl, Pi.one_apply, one_mul,
            mul_one]
          have hrot_pow : (finRotate (f + 1) ^ i.val) 0 = i := Fin.ext <| by
            rw [val_finRotate_pow_apply, Fin.val_zero, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
          by_cases hji : j = i
          · subst hji
            have hj0 : (finRotate (f + 1) ^ j.val)⁻¹ • j = (0 : Fin (f + 1)) :=
              (finRotate (f + 1) ^ j.val).symm_apply_eq.mpr hrot_pow.symm
            rw [hj0, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
          · have hjne : (finRotate (f + 1) ^ i.val)⁻¹ • j ≠ (0 : Fin (f + 1)) :=
              fun hEq ↦ hji <| by
                have hEq' : (finRotate (f + 1) ^ i.val).symm j = 0 := hEq
                simpa [hrot_pow] using congrArg (finRotate (f + 1) ^ i.val) hEq'
            rw [Pi.mulSingle_eq_of_ne hjne, Pi.mulSingle_eq_of_ne hji]
        · simp
      rw [← hconj, map_mul, map_mul, map_inv, map_pow]
      exact mul_mem (mul_mem (pow_mem hrot i.val) h0) (inv_mem (pow_mem hrot i.val))
    rw [← SemidirectProduct.inl_left_mul_inr_right w, map_mul]
    refine mul_mem (Subgroup.pi_mem_of_mulSingle_mem (H := H.comap (φ.comp SemidirectProduct.inl))
      w.left fun i ↦ hcoord i (w.left i) (hw.1 i)) ?_
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (mem_cyclicPileGroup_iff.mp hw.2)
    rw [← hz, map_zpow, map_zpow]
    exact zpow_mem hrot z

/-- Explicit group isomorphism $J_{P, k^f} \simeq^* P^{f + 1} \rtimes C_{f + 1}$ onto
`pileWreathCyclicSubgroup P f` for $2 \le k$. -/
noncomputable def pileShuffleGroup_power_mulEquiv {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    pileShuffleGroup P (k ^ f) ≃* pileWreathCyclicSubgroup P f :=
  let hnt : Nontrivial (Fin k) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  let hk1 : 1 ≤ k := by omega
  let ψ := (baseDigitEquiv hk1 f).permCongrHom.toMonoidHom
  let φ := TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)
  have hinjψ : Function.Injective ψ := (baseDigitEquiv hk1 f).permCongrHom.injective
  have hinjφ : Function.Injective φ :=
    @TauCeti.WreathProduct.productToPerm_injective _ _ _ _ _ hnt inferInstance
  (Subgroup.equivMapOfInjective (pileShuffleGroup P (k ^ f)) ψ hinjψ).trans
    ((MulEquiv.subgroupCongr (map_pileShuffleGroup_eq_range_pileWreathCyclicSubgroup hk P f)).trans
      (Subgroup.equivMapOfInjective (pileWreathCyclicSubgroup P f) φ hinjφ).symm)

/-- Explicit group isomorphism $J_{P, k^f} \simeq^* P \wr C_{f + 1}$ onto
`TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1))` for $2 \le k$
(`\label{thm:cycle-containing-pile-groups}`(i)). -/
noncomputable def pileShuffleGroup_power_permSubgroupWreath_mulEquiv {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    pileShuffleGroup P (k ^ f) ≃*
      TauCeti.PermSubgroupWreathProduct P (Fin (f + 1)) (cyclicPileGroup (f + 1)) :=
  (pileShuffleGroup_power_mulEquiv hk P f).trans (pileWreathCyclicMulEquiv P f)

/-- Intertwining identity for `pileShuffleGroup_power_mulEquiv` and `baseDigitEquiv` in product
action on $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$. -/
theorem baseDigitEquiv_smul_pileShuffleGroup_power {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ)
    (g : pileShuffleGroup P (k ^ f)) (x : Fin (k * k ^ f)) :
    baseDigitEquiv (by omega : 1 ≤ k) f (g • x) =
      pileShuffleGroup_power_mulEquiv hk P f g • baseDigitEquiv (by omega : 1 ≤ k) f x := by
  unfold pileShuffleGroup_power_mulEquiv
  have hnt : Nontrivial (Fin k) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  set hk1 : 1 ≤ k := by omega
  set φ := TauCeti.WreathProduct.productToPerm (Equiv.Perm (Fin k)) (Fin (f + 1)) (Fin k)
  have hinj : Function.Injective φ :=
    @TauCeti.WreathProduct.productToPerm_injective _ _ _ _ _ hnt inferInstance
  let w : pileWreathCyclicSubgroup P f :=
    (Subgroup.equivMapOfInjective (pileWreathCyclicSubgroup P f) φ hinj).symm
      ⟨(baseDigitEquiv hk1 f).permCongr g.1,
        (map_pileShuffleGroup_eq_range_pileWreathCyclicSubgroup hk P f) ▸
          Subgroup.mem_map_of_mem _ g.2⟩
  have hφ : φ w.1 = (baseDigitEquiv hk1 f).permCongr g.1 := by
    have hsub := (Subgroup.equivMapOfInjective (pileWreathCyclicSubgroup P f) φ
      hinj).apply_symm_apply ⟨(baseDigitEquiv hk1 f).permCongr g.1,
        (map_pileShuffleGroup_eq_range_pileWreathCyclicSubgroup hk P f) ▸
          Subgroup.mem_map_of_mem _ g.2⟩
    exact congrArg Subtype.val hsub
  funext i
  change (baseDigitEquiv hk1 f (g.1 x)) i = (w • baseDigitEquiv hk1 f x) i
  have h1 : (w • baseDigitEquiv hk1 f x) i = φ w.1 (baseDigitEquiv hk1 f x) i := by
    rw [pileWreathCyclicSubgroup_smul_apply, TauCeti.WreathProduct.productToPerm_apply]
    rfl
  rw [h1, hφ, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- For every $2 \le k$, $f \ge 0$, and pile subgroup $P \le \mathrm{Sym}(\mathrm{Fin}(k))$, the
generalized shuffle group $(J_{P, k^f}, \mathrm{Fin}(k \cdot k^f))$ is permutationally equivalent
to $P^{f + 1} \rtimes C_{f + 1}$ (`pileWreathCyclicSubgroup P f`) in product action on
$\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$ (`\label{thm:cycle-containing-pile-groups}`(i)). -/
theorem isPermActionEquiv_pileShuffleGroup_power {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    MulAction.IsPermActionEquiv (pileShuffleGroup P (k ^ f)) (Fin (k * k ^ f))
      (pileWreathCyclicSubgroup P f) (Fin (f + 1) → Fin k) :=
  ⟨pileShuffleGroup_power_mulEquiv hk P f, baseDigitEquiv (by omega : 1 ≤ k) f,
    baseDigitEquiv_smul_pileShuffleGroup_power hk P f⟩

/-- Cardinality of $J_{P, k^f}$ equals $|P|^{f + 1} (f + 1)$ for $2 \le k$. -/
theorem natCard_pileShuffleGroup_power {k : ℕ} (hk : 2 ≤ k)
    (P : Subgroup (Equiv.Perm (Fin k))) (f : ℕ) :
    Nat.card (pileShuffleGroup P (k ^ f)) = Nat.card P ^ (f + 1) * (f + 1) := by
  rw [(isPermActionEquiv_pileShuffleGroup_power hk P f).natCard_group_eq,
    natCard_pileWreathCyclicSubgroup]

/-- Explicit group isomorphism $H_{k, k^f} \simeq^* C_k \wr C_{f + 1}$ for $2 \le k$
(`\label{prop:power-decks}`, `\label{thm:classification}`(i)). -/
noncomputable def cyclicShuffleGroup_power_mulEquiv {k : ℕ} (hk : 2 ≤ k) (f : ℕ) :
    cyclicShuffleGroup k (k ^ f) ≃*
      TauCeti.PermSubgroupWreathProduct (cyclicPileGroup k) (Fin (f + 1))
        (cyclicPileGroup (f + 1)) :=
  (MulEquiv.subgroupCongr (cyclicShuffleGroup_eq_pileShuffleGroup k (k ^ f))).trans
    (pileShuffleGroup_power_permSubgroupWreath_mulEquiv hk (cyclicPileGroup k) f)

/-- For every $2 \le k$ and $f \ge 0$, the cyclic shuffle group
$(H_{k, k^f}, \mathrm{Fin}(k \cdot k^f))$ is permutationally equivalent to
$C_k^{f + 1} \rtimes C_{f + 1}$ (`pileWreathCyclicSubgroup (cyclicPileGroup k) f`) in product
action on $\mathrm{Fin}(f + 1) \to \mathrm{Fin}(k)$. -/
theorem isPermActionEquiv_cyclicShuffleGroup_power {k : ℕ} (hk : 2 ≤ k) (f : ℕ) :
    MulAction.IsPermActionEquiv (cyclicShuffleGroup k (k ^ f)) (Fin (k * k ^ f))
      (pileWreathCyclicSubgroup (cyclicPileGroup k) f) (Fin (f + 1) → Fin k) := by
  have heq : MulAction.IsPermActionEquiv (cyclicShuffleGroup k (k ^ f)) (Fin (k * k ^ f))
      (pileShuffleGroup (cyclicPileGroup k) (k ^ f)) (Fin (k * k ^ f)) :=
    ⟨MulEquiv.subgroupCongr (cyclicShuffleGroup_eq_pileShuffleGroup k (k ^ f)),
      Equiv.refl _, fun _ _ ↦ rfl⟩
  exact heq.trans (isPermActionEquiv_pileShuffleGroup_power hk (cyclicPileGroup k) f)

/-- Cardinality of $H_{k, k^f}$ equals $k^{f + 1} (f + 1)$ for $2 \le k$. -/
theorem natCard_cyclicShuffleGroup_power {k : ℕ} (hk : 2 ≤ k) (f : ℕ) :
    Nat.card (cyclicShuffleGroup k (k ^ f)) = k ^ (f + 1) * (f + 1) := by
  rw [(isPermActionEquiv_cyclicShuffleGroup_power hk f).natCard_group_eq,
    natCard_pileWreathCyclicSubgroup, natCard_cyclicPileGroup (by omega : 1 ≤ k)]

end Papers.arxiv_2608_12526

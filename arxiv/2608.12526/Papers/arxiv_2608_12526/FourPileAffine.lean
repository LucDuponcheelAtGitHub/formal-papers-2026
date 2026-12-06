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
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2608_12526.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-!
# Four-Pile Exceptional Affine Shuffle Groups over $\mathbb{F}_2$

This module formalizes the four-pile affine shuffle-group identifications in Section 2
(`\label{sec:power-parity}`, Proposition 2.2 `\label{prop:four-pile-affine}`) and Section 9
(`\label{sec:pile-groups}`, Theorem 9.1(ii) `\label{thm:cycle-containing-pile-groups}`) of Benjamin
Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification*
(`arXiv:2608.12526`):

1. **Little-endian binary coordinate bijections (`binaryDigitEquiv` and `fourPileBinaryEquiv`)**:
   - `binaryDigitEquiv`: identifies $\mathrm{Fin}(2^m)$ with $\mathrm{Fin}(m) \to \mathrm{ZMod}(2)$
     via $x = \sum_{i = 0}^{m - 1} 2^i x_i$.
   - `fourPileBinaryEquiv`: identifies the four-pile deck $\mathrm{Fin}(4 \cdot (2 \cdot 4^j))$ of
     size $4 \cdot (2 \cdot 4^j) = 2^{2 j + 3}$ with $V = \mathbb{F}_2^{2 j + 3}$, placing the two
     pile bits in the top coordinates $2 j + 1$ and $2 j + 2$ ($a = x_{2 j + 1} + 2 x_{2 j + 2}$).
2. **Affine realization of four-pile generators**:
   - `fourPileBinaryEquiv_shufflePerm_symm_apply`: under `fourPileBinaryEquiv j`, the shuffle
     $\sigma$ acts linearly on $\mathbb{F}_2^{2 j + 3}$ as the coordinate shift
     $S(e_r) = e_{r + 2 \bmod (2 j + 3)}$ (`shiftTwoLinearEquiv`).
   - `exists_affine_of_fourPilePerm`: every four-pile permutation $\rho_\tau$
     ($\tau \in \mathrm{Sym}(\mathrm{Fin}(4))$) acts affinely on $\mathbb{F}_2^{2 j + 3}$ since
     $\mathrm{Sym}(4) = \mathrm{AGL}(2, 2)$ on the two pile bits.
   - `fourPileCycleAffine`: explicit presentation $\rho(v) = e_{m - 2} + (I + E_{m - 1, m - 2}) v$
     of the standard four-pile cycle, whose square $\rho^2 = t_{e_{m - 1}}$ and $S$-conjugates
     generate all translations and elementary transvections $I + E_{a, b}$ ($a \ne b$), hence all
     of $\mathrm{AGL}(2 j + 3, 2)$.
3. **Exceptional affine classification**:
   - `cyclicShuffleGroup_four_affine_mulEquiv` and
     `isPermActionEquiv_cyclicShuffleGroup_four_affine`: $(H_{4, 2 \cdot 4^j},
     \mathrm{Fin}(4 \cdot (2 \cdot 4^j)))$ is permutationally equivalent to
     `AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)` in its natural action on
     $\mathbb{F}_2^{2 j + 3}$ (`\label{prop:four-pile-affine}`, `\label{thm:classification}`(ii)).
   - `pileShuffleGroup_four_eq_cyclicShuffleGroup` and
     `isPermActionEquiv_pileShuffleGroup_four_affine`: for every $C_4 \le P \le
     \mathrm{Sym}(\mathrm{Fin}(4))$, $J_{P, 2 \cdot 4^j} = H_{4, 2 \cdot 4^j} \cong
     \mathrm{AGL}(2 j + 3, 2)$ (`\label{thm:cycle-containing-pile-groups}`(ii)).

## Main declarations

- `Papers.arxiv_2608_12526.binaryWordVal_lt`,
  `Papers.arxiv_2608_12526.binaryDigitEquiv`,
  `Papers.arxiv_2608_12526.four_mul_two_mul_four_pow`,
  `Papers.arxiv_2608_12526.fourPileBinaryEquiv`.
- `Papers.arxiv_2608_12526.shiftTwoLinearEquiv`,
  `Papers.arxiv_2608_12526.fourPileBinaryEquiv_shufflePerm_symm_apply`,
  `Papers.arxiv_2608_12526.exists_affine_of_fourPilePerm`,
  `Papers.arxiv_2608_12526.affineTransvection`,
  `Papers.arxiv_2608_12526.fourPileCycleAffine`.
- `Papers.arxiv_2608_12526.aglToPermHom`,
  `Papers.arxiv_2608_12526.map_cyclicShuffleGroup_four_eq_range_agl`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_four_affine_mulEquiv`,
  `Papers.arxiv_2608_12526.fourPileBinaryEquiv_smul_cyclicShuffleGroup`,
  `Papers.arxiv_2608_12526.isPermActionEquiv_cyclicShuffleGroup_four_affine`.
- `Papers.arxiv_2608_12526.pileShuffleGroup_four_eq_cyclicShuffleGroup`,
  `Papers.arxiv_2608_12526.isPermActionEquiv_pileShuffleGroup_four_affine`.

## Source correspondence

`main.tex` (`arXiv:2608.12526`):
- Section 1:
  - `\label{thm:classification}`(ii), `\label{eq:four-pile-classification}`:
    `cyclicShuffleGroup_four_affine_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_four_affine`.
- Section 2:
  - `\label{prop:four-pile-affine}` (`lines 189–229`):
    `binaryDigitEquiv`, `fourPileBinaryEquiv`, `shiftTwoLinearEquiv`,
    `fourPileBinaryEquiv_shufflePerm_symm_apply`, `fourPileCycleAffine`, `affineTransvection`,
    `cyclicShuffleGroup_four_affine_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_four_affine`.
- Section 9:
  - `\label{thm:cycle-containing-pile-groups}`(ii) (`lines 1182–1186, 1202–1206`):
    `exists_affine_of_fourPilePerm`, `pileShuffleGroup_four_eq_cyclicShuffleGroup`,
    `isPermActionEquiv_pileShuffleGroup_four_affine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Binary coordinate bijections for four-pile decks -/

/-- Upper bound $\sum_{i = 0}^{m - 1} v_i 2^i < 2^m$ for binary coordinate words. -/
theorem binaryWordVal_lt (m : ℕ) (v : Fin m → ZMod 2) :
    (∑ i : Fin m, (v i).val * 2 ^ i.val) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hinit : (∑ i : Fin m, (v i.castSucc).val * 2 ^ (i.castSucc).val) < 2 ^ m := by
      simpa [Fin.val_castSucc] using ih (fun i ↦ v i.castSucc)
    have hlast : (v (Fin.last m)).val < 2 := ZMod.val_lt (v (Fin.last m))
    calc
      (∑ i : Fin m, (v i.castSucc).val * 2 ^ (i.castSucc).val) + (v (Fin.last m)).val * 2 ^ m
        < 2 ^ m + (v (Fin.last m)).val * 2 ^ m := Nat.add_lt_add_right hinit _
      _ = ((v (Fin.last m)).val + 1) * 2 ^ m := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlast)
      _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- Binary coordinate bijection $\mathrm{Fin}(2^m) \simeq (\mathrm{Fin}(m) \to \mathrm{ZMod}(2))$
sending $x$ to its little-endian binary expansion $x = \sum_{i = 0}^{m - 1} 2^i x_i$. -/
def binaryDigitEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun x i := ((x.val / 2 ^ i.val : ℕ) : ZMod 2)
  invFun v := ⟨∑ i : Fin m, (v i).val * 2 ^ i.val, binaryWordVal_lt m v⟩
  left_inv x := by
    have hval : ∀ (n : ℕ) (y : Fin (2 ^ n)),
        (∑ i : Fin n, (((y.val / 2 ^ i.val : ℕ) : ZMod 2)).val * 2 ^ i.val) = y.val := by
      intro n
      induction n with
      | zero =>
        intro y
        have hy : y.val < 1 := y.isLt.trans_eq (pow_zero 2)
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        omega
      | succ n ih =>
        intro y
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        let y₀ : Fin (2 ^ n) := ⟨y.val % 2 ^ n, Nat.mod_lt y.val (Nat.pow_pos (by decide))⟩
        have hy₀ := ih y₀
        have hinit :
            (∑ i : Fin n, (((y.val / 2 ^ (i.castSucc).val : ℕ) : ZMod 2)).val *
                2 ^ (i.castSucc).val) = y.val % 2 ^ n := by
          change _ = y₀.val
          rw [← hy₀]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.val_castSucc]
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt i.isLt
          have hpow : 2 ^ n = (2 ^ c * 2) * 2 ^ i.val := by
            calc
              2 ^ n = 2 ^ (c + 1 + i.val) := congrArg (2 ^ ·) (by omega)
              _ = (2 ^ c * 2) * 2 ^ i.val := by rw [pow_add, pow_add, pow_one]
          have hmod2 : (y.val % 2 ^ n / 2 ^ i.val) % 2 = (y.val / 2 ^ i.val) % 2 := by
            have h1 : y.val = 2 ^ n * (y.val / 2 ^ n) + y.val % 2 ^ n :=
              (Nat.div_add_mod y.val (2 ^ n)).symm
            have hdiv : y.val / 2 ^ i.val =
                2 * (2 ^ c * (y.val / 2 ^ n)) + y.val % 2 ^ n / 2 ^ i.val := by
              have h1' : y.val = y.val % 2 ^ n + (2 * (2 ^ c * (y.val / 2 ^ n))) * 2 ^ i.val :=
                calc y.val = 2 ^ n * (y.val / 2 ^ n) + y.val % 2 ^ n := h1
                  _ = y.val % 2 ^ n + (2 * (2 ^ c * (y.val / 2 ^ n))) * 2 ^ i.val := by
                    rw [hpow]; ring
              conv_lhs => rw [h1']
              rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_comm]
            rw [hdiv, Nat.mul_add_mod]
          dsimp only [y₀]
          congr 1
          rw [ZMod.val_natCast, ZMod.val_natCast, hmod2]
        have htop_lt : y.val / 2 ^ n < 2 :=
          Nat.div_lt_of_lt_mul (y.isLt.trans_eq (pow_succ 2 n))
        have htop : (((y.val / 2 ^ n : ℕ) : ZMod 2)).val = y.val / 2 ^ n := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt htop_lt]
        rw [hinit, htop, Nat.add_comm, Nat.div_add_mod']
    exact Fin.ext (hval m x)
  right_inv v := by
    have hr : ∀ (n : ℕ) (u : Fin n → ZMod 2) (i : Fin n),
        ((((∑ r : Fin n, (u r).val * 2 ^ r.val) / 2 ^ i.val : ℕ) : ZMod 2)) = u i := by
      intro n
      induction n with
      | zero => intro _ i; exact i.elim0
      | succ n ih =>
        intro u i
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        have hinit_lt : (∑ j : Fin n, (u j.castSucc).val * 2 ^ (j.castSucc).val) < 2 ^ n := by
          simpa [Fin.val_castSucc] using binaryWordVal_lt n (fun j ↦ u j.castSucc)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.val_last, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hinit_lt, Nat.zero_add, ZMod.natCast_zmod_val]
        · rw [Fin.val_castSucc]
          have hj := ih (fun r ↦ u r.castSucc) j
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt j.isLt
          have hpow : 2 ^ n = 2 ^ j.val * (2 * 2 ^ c) := by
            calc
              2 ^ n = 2 ^ (j.val + (c + 1)) := congrArg (2 ^ ·) (by omega)
              _ = 2 ^ j.val * (2 * 2 ^ c) := by rw [pow_add, pow_succ']
          have hsum_eq : (∑ r : Fin n, (u r.castSucc).val * 2 ^ (r.castSucc).val) =
              ∑ r : Fin n, (u r.castSucc).val * 2 ^ r.val :=
            Finset.sum_congr rfl fun r _ ↦ by rw [Fin.val_castSucc]
          rw [hsum_eq, hpow, Nat.mul_left_comm (u (Fin.last n)).val (2 ^ j.val),
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
          push_cast
          have h2zero : (2 : ZMod 2) = 0 := by decide
          rw [← mul_assoc, mul_comm _ (2 : ZMod 2), mul_assoc, h2zero, zero_mul, add_zero]
          exact hj
    exact funext (hr m v)

/-- Binary evaluation formula for `binaryDigitEquiv m x i`. -/
@[simp, grind =]
theorem binaryDigitEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) (i : Fin m) :
    binaryDigitEquiv m x i = ((x.val / 2 ^ i.val : ℕ) : ZMod 2) := by
  unfold binaryDigitEquiv; rfl

/-- Binary reconstruction formula `((binaryDigitEquiv m).symm v).val = ∑ i, v_i 2^i`. -/
@[simp, grind =]
theorem val_binaryDigitEquiv_symm_apply (m : ℕ) (v : Fin m → ZMod 2) :
    ((binaryDigitEquiv m).symm v).val = ∑ i : Fin m, (v i).val * 2 ^ i.val := by
  unfold binaryDigitEquiv; rfl

/-- Deck size identity $4 \cdot (2 \cdot 4^j) = 2^{2 j + 3}$. -/
theorem four_mul_two_mul_four_pow (j : ℕ) : 4 * (2 * 4 ^ j) = 2 ^ (2 * j + 3) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h4, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega

/-- Deck-to-$\mathbb{F}_2^{2 j + 3}$ binary coordinate bijection for the four-pile deck of size
$4 \cdot (2 \cdot 4^j) = 2^{2 j + 3}$. -/
def fourPileBinaryEquiv (j : ℕ) : Fin (4 * (2 * 4 ^ j)) ≃ (Fin (2 * j + 3) → ZMod 2) :=
  (finCongr (four_mul_two_mul_four_pow j)).trans (binaryDigitEquiv (2 * j + 3))

/-- Unfolding equality for `fourPileBinaryEquiv j`. -/
theorem fourPileBinaryEquiv_def (j : ℕ) :
    fourPileBinaryEquiv j =
      (finCongr (four_mul_two_mul_four_pow j)).trans (binaryDigitEquiv (2 * j + 3)) := by
  unfold fourPileBinaryEquiv; rfl

/-- Reconstruction formula for `(fourPileBinaryEquiv j).symm v`. -/
@[simp, grind =]
theorem val_fourPileBinaryEquiv_symm_apply (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    ((fourPileBinaryEquiv j).symm v).val = ∑ i : Fin (2 * j + 3), (v i).val * 2 ^ i.val := by
  rw [fourPileBinaryEquiv_def, Equiv.symm_trans_apply, finCongr_symm_apply, Fin.val_cast,
    val_binaryDigitEquiv_symm_apply]

private lemma two_mul_four_pow_eq (j : ℕ) : 2 * 4 ^ j = 2 ^ (2 * j + 1) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h4, ← pow_mul, ← pow_succ']

private lemma topTwoVal_lt (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    (v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val < 4 := by
  have h1 := ZMod.val_lt (v ⟨2 * j + 1, by omega⟩)
  have h2 := ZMod.val_lt (v ⟨2 * j + 2, by omega⟩)
  omega

private lemma lowBitsVal_lt (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    (∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val) < 2 * 4 ^ j := by
  rw [two_mul_four_pow_eq j]
  exact binaryWordVal_lt (2 * j + 1) (fun i ↦ v ⟨i.val, by omega⟩)

private lemma split_binary_word_top_two (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    (∑ i : Fin (2 * j + 3), (v i).val * 2 ^ i.val) =
      ((v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val) * (2 * 4 ^ j) +
        ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hl1 : Fin.last (2 * j + 2) = ⟨2 * j + 2, by omega⟩ := rfl
  have hl2 : (Fin.last (2 * j + 1)).castSucc = ⟨2 * j + 1, by omega⟩ := rfl
  have hpow1 := (two_mul_four_pow_eq j).symm
  have hpow2 : 2 ^ (2 * j + 2) = 2 * (2 * 4 ^ j) := by rw [pow_succ', hpow1]
  have hsum :
      (∑ i : Fin (2 * j + 1), (v i.castSucc.castSucc).val * 2 ^ (i.castSucc.castSucc).val) =
        ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hl1, hl2, hsum]; dsimp only; rw [hpow1, hpow2]; ring

private lemma fourPileBinaryEquiv_symm_eq_mk (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    (fourPileBinaryEquiv j).symm v =
      ⟨((v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val) * (2 * 4 ^ j) +
        ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val,
        add_mul_lt_deck (topTwoVal_lt j v) (lowBitsVal_lt j v)⟩ :=
  Fin.ext ((val_fourPileBinaryEquiv_symm_apply j v).trans (split_binary_word_top_two j v))

private lemma split_binary_word_bot_two (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    (∑ i : Fin (2 * j + 3), (v i).val * 2 ^ i.val) =
      4 * (∑ i : Fin (2 * j + 1), (v ⟨i.val + 2, by omega⟩).val * 2 ^ i.val) +
        ((v ⟨0, by omega⟩).val + 2 * (v ⟨1, by omega⟩).val) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsum : (∑ i : Fin (2 * j + 1), (v i.succ.succ).val * 2 ^ (i.succ.succ).val) =
      4 * ∑ i : Fin (2 * j + 1), (v ⟨i.val + 2, by omega⟩).val * 2 ^ i.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (v ⟨i.val + 2, by omega⟩).val * 2 ^ (i.val + 2) = _
    rw [pow_add]; ring
  rw [hsum]
  change (v ⟨0, by omega⟩).val * 2 ^ 0 +
      ((v ⟨1, by omega⟩).val * 2 ^ 1 +
        4 * ∑ i : Fin (2 * j + 1), (v ⟨i.val + 2, by omega⟩).val * 2 ^ i.val) = _
  ring

/-! ### 2. Affine action of $\sigma$, $\rho_\tau$, and $\rho$ on $\mathbb{F}_2^{2 j + 3}$ -/

/-- Linear coordinate shift by $2$ on $\mathrm{Fin}(m) \to \mathrm{ZMod}(2)$ sending
$e_r \mapsto e_{r + 2 \bmod m}$. -/
def shiftTwoLinearEquiv (m : ℕ) : LinearMap.GeneralLinearGroup (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ((finRotate m)⁻¹ ^ 2))

/-- Coordinate evaluation of `shiftTwoLinearEquiv m` on `v : Fin m → ZMod 2`. -/
@[simp, grind =]
theorem shiftTwoLinearEquiv_smul_apply (m : ℕ) (v : Fin m → ZMod 2) (k : Fin m) :
    (shiftTwoLinearEquiv m • v) k = v (((finRotate m)⁻¹ ^ 2) k) := by
  unfold shiftTwoLinearEquiv; rfl

/-- Under `fourPileBinaryEquiv j`, the four-pile shuffle $\sigma$ acts on $\mathbb{F}_2^{2 j + 3}$
as the linear coordinate shift $S(e_r) = e_{r + 2 \bmod (2 j + 3)}$. -/
theorem fourPileBinaryEquiv_shufflePerm_symm_apply (j : ℕ) (v : Fin (2 * j + 3) → ZMod 2) :
    fourPileBinaryEquiv j (shufflePerm 4 (2 * 4 ^ j) ((fourPileBinaryEquiv j).symm v)) =
      (⟨0, shiftTwoLinearEquiv (2 * j + 3)⟩ :
        AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)) • v := by
  let m := 2 * j + 3
  apply (fourPileBinaryEquiv j).symm.injective
  rw [Equiv.symm_apply_apply]; ext
  rw [fourPileBinaryEquiv_symm_eq_mk j v,
    shufflePerm_apply_add_mul (topTwoVal_lt j v) (lowBitsVal_lt j v),
    val_fourPileBinaryEquiv_symm_apply]
  let w : Fin m → ZMod 2 :=
    (⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) • v
  change 4 * (∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val) +
    ((v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val) =
    ∑ i : Fin m, (w i).val * 2 ^ i.val
  rw [split_binary_word_bot_two j w]
  have hw_eval : ∀ (k u : Fin m), (finRotate m ^ 2) u = k → w k = v u := fun k u hu ↦ by
    change (0 : Fin m → ZMod 2) k + (shiftTwoLinearEquiv m • v) k = v u
    rw [Pi.zero_apply, zero_add, shiftTwoLinearEquiv_smul_apply, ← hu, inv_pow]
    exact congrArg v (Equiv.symm_apply_apply (finRotate m ^ 2) u)
  have hw0 : w ⟨0, by omega⟩ = v ⟨2 * j + 1, by omega⟩ :=
    hw_eval _ _ (Fin.ext <| by
      rw [val_finRotate_pow_apply]; dsimp only [m]
      rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, Nat.mod_self])
  have hw1 : w ⟨1, by omega⟩ = v ⟨2 * j + 2, by omega⟩ :=
    hw_eval _ _ (Fin.ext <| by
      rw [val_finRotate_pow_apply]; dsimp only [m]
      rw [show 2 * j + 2 + 2 = (2 * j + 3) + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)])
  have hw_shift : ∀ i : Fin (2 * j + 1), w ⟨i.val + 2, by omega⟩ = v ⟨i.val, by omega⟩ := fun i ↦
    hw_eval _ _ (Fin.ext <| by
      rw [val_finRotate_pow_apply]; dsimp only
      exact Nat.mod_eq_of_lt (by omega))
  rw [hw0, hw1]
  exact congrArg (· + _) (congrArg (4 * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hw_shift i]))

private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by revert u; decide

private lemma zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide

private lemma fin2_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by revert r; decide

private lemma fin_two_zmod2_add_check (gf : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2))
    (hbij : Function.Bijective gf) (hg0 : gf 0 = 0) (x y : Fin 2 → ZMod 2) :
    gf (x + y) = gf x + gf y := by
  have hsum_univ : (∑ v : Fin 2 → ZMod 2, v) = 0 := by decide
  have hsum_gf : (∑ v : Fin 2 → ZMod 2, gf v) = 0 := by
    rw [← hsum_univ]
    exact Fintype.sum_bijective gf hbij _ (fun v ↦ v) (fun _ ↦ rfl)
  by_cases hx0 : x = 0
  · subst hx0; simp [hg0]
  by_cases hy0 : y = 0
  · subst hy0; simp [hg0]
  by_cases hxy : x = y
  · subst hxy
    have hself : ∀ w : Fin 2 → ZMod 2, w + w = 0 := fun w ↦ funext fun r ↦ zmod2_add_self (w r)
    rw [hself, hself, hg0]
  · have huniv : ∀ a b : Fin 2 → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
        (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, a, b, a + b} := by decide
    have hx_ne : x ≠ x + y := fun h ↦ hy0 <| add_left_cancel (by rw [← h, add_zero])
    have hy_ne : y ≠ x + y := fun h ↦ hx0 <| add_right_cancel (by rw [← h, zero_add])
    have h0_ne : (0 : Fin 2 → ZMod 2) ≠ x + y := fun h ↦ hxy <| by
      have hchar : ∀ a b : Fin 2 → ZMod 2, 0 = a + b → a = b := by decide
      exact hchar x y h
    have h0_mem : (0 : Fin 2 → ZMod 2) ∉ ({x, y, x + y} : Finset (Fin 2 → ZMod 2)) := by
      simp [Ne.symm hx0, Ne.symm hy0, h0_ne]
    have hx_mem : x ∉ ({y, x + y} : Finset (Fin 2 → ZMod 2)) := by simp [hxy, hx_ne]
    have hy_mem : y ∉ ({x + y} : Finset (Fin 2 → ZMod 2)) := by simp [hy_ne]
    have hexp : (∑ v : Fin 2 → ZMod 2, gf v) = gf 0 + (gf x + (gf y + gf (x + y))) := by
      rw [huniv x y hx0 hy0 hxy, Finset.sum_insert h0_mem, Finset.sum_insert hx_mem,
        Finset.sum_insert hy_mem, Finset.sum_singleton]
    rw [hsum_gf, hg0, zero_add, ← add_assoc] at hexp
    exact (by decide : ∀ a c : Fin 2 → ZMod 2, a + c = 0 → c = a) _ _ hexp.symm

/-- Every permutation $\tau \in \mathrm{Sym}(\mathrm{Fin}(4))$ is an affine transformation on
$\mathbb{F}_2^2$ via $(a_0, a_1) \mapsto a_0 + 2 a_1$. -/
private lemma exists_affine_fin_two_of_perm_fin_four (τ : Equiv.Perm (Fin 4)) :
    ∃ g : AffineGeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2),
      ∀ v : Fin 2 → ZMod 2,
        binaryDigitEquiv 2 (τ ((binaryDigitEquiv 2).symm v)) = g • v := by
  let f : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun v ↦
    binaryDigitEquiv 2 (τ ((binaryDigitEquiv 2).symm v))
  let b := f 0
  let gf : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun v ↦ f v - b
  have hbij : Function.Bijective gf :=
    Function.Bijective.comp ⟨fun _ _ h ↦ sub_left_injective h, fun y ↦ ⟨y + b, by simp⟩⟩
      ((binaryDigitEquiv 2).bijective.comp (τ.bijective.comp (binaryDigitEquiv 2).symm.bijective))
  have hg0 : gf 0 = 0 := sub_self b
  let L : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofBijective
      { toFun := gf
        map_add' := fin_two_zmod2_add_check gf hbij hg0
        map_smul' := fun r x ↦ by
          rcases zmod2_eq_zero_or_one r with rfl | rfl
          · change gf (0 • x) = (0 : ZMod 2) • gf x
            rw [zero_smul, zero_smul, hg0]
          · change gf (1 • x) = (1 : ZMod 2) • gf x
            rw [one_smul, one_smul] }
      hbij
  exact ⟨⟨b, LinearMap.GeneralLinearGroup.ofLinearEquiv L⟩, fun v ↦ by
    change f v = b + gf v; simp [gf]⟩

private def projTopTwo (j : ℕ) : (Fin (2 * j + 3) → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v r := if r = 0 then v ⟨2 * j + 1, by omega⟩ else v ⟨2 * j + 2, by omega⟩
  map_add' _ _ := funext fun r ↦ by rcases fin2_eq_zero_or_one r with rfl | rfl <;> rfl
  map_smul' _ _ := funext fun r ↦ by rcases fin2_eq_zero_or_one r with rfl | rfl <;> rfl

private def liftTopTwoLinear (j : ℕ) (A : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)) :
    (Fin (2 * j + 3) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * j + 3) → ZMod 2) where
  toFun v i :=
    if i.val < 2 * j + 1 then v i
    else if i.val = 2 * j + 1 then A (projTopTwo j v) 0
    else A (projTopTwo j v) 1
  map_add' u v := funext fun i ↦ by
    by_cases h1 : i.val < 2 * j + 1
    · simp only [h1, ↓reduceIte, Pi.add_apply]
    · by_cases h2 : i.val = 2 * j + 1
      · simp only [h2, lt_self_iff_false, ↓reduceIte, map_add, Pi.add_apply]
      · simp only [h1, h2, ↓reduceIte, map_add, Pi.add_apply]
  map_smul' c v := funext fun i ↦ by
    by_cases h1 : i.val < 2 * j + 1
    · simp only [h1, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]
    · by_cases h2 : i.val = 2 * j + 1
      · simp only [h2, lt_self_iff_false, ↓reduceIte, map_smul, Pi.smul_apply, RingHom.id_apply]
      · simp only [h1, h2, ↓reduceIte, map_smul, Pi.smul_apply, RingHom.id_apply]

private lemma liftTopTwoLinear_apply (j : ℕ)
    (A : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))
    (v : Fin (2 * j + 3) → ZMod 2) (i : Fin (2 * j + 3)) :
    liftTopTwoLinear j A v i =
      if i.val < 2 * j + 1 then v i
      else if i.val = 2 * j + 1 then A (projTopTwo j v) 0
      else A (projTopTwo j v) 1 := rfl

private lemma liftTopTwoLinear_comp (j : ℕ)
    (A B : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)) (hAB : A.comp B = LinearMap.id) :
    (liftTopTwoLinear j A).comp (liftTopTwoLinear j B) = LinearMap.id := by
  have hproj : ∀ v, projTopTwo j (liftTopTwoLinear j B v) = B (projTopTwo j v) := fun v ↦ by
    ext r
    rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [projTopTwo, liftTopTwoLinear_apply]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change liftTopTwoLinear j A (liftTopTwoLinear j B v) i = v i
  have hAB_v : A (B (projTopTwo j v)) = projTopTwo j v := LinearMap.congr_fun hAB (projTopTwo j v)
  rw [liftTopTwoLinear_apply]
  by_cases hlt : i.val < 2 * j + 1
  · simp only [hlt, ↓reduceIte, liftTopTwoLinear_apply]
  · by_cases heq1 : i.val = 2 * j + 1
    · simp only [heq1, lt_self_iff_false, ↓reduceIte, hproj, hAB_v]
      have hi : i = ⟨2 * j + 1, by omega⟩ := Fin.ext heq1
      rw [hi]; rfl
    · have heq2 : i.val = 2 * j + 2 := by omega
      simp only [hlt, heq1, ↓reduceIte, hproj, hAB_v]
      have hi : i = ⟨2 * j + 2, by omega⟩ := Fin.ext heq2
      rw [hi]; rfl

private def liftTopTwoAffine (j : ℕ)
    (g : AffineGeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2)) :
    AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2) :=
  ⟨fun i ↦
      if i.val = 2 * j + 1 then g.translation 0
      else if i.val = 2 * j + 2 then g.translation 1
      else 0,
    LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.ofLinearMap
        (liftTopTwoLinear j g.linear.1) (liftTopTwoLinear j (g.linear⁻¹).1)
        (liftTopTwoLinear_comp j _ _ (Units.ext_iff.mp (mul_inv_cancel g.linear)))
        (liftTopTwoLinear_comp j _ _ (Units.ext_iff.mp (inv_mul_cancel g.linear))))⟩

/-- Every four-pile permutation $\rho_\tau$ ($\tau \in \mathrm{Sym}(\mathrm{Fin}(4))$) acts on
$\mathbb{F}_2^{2 j + 3}$ via `fourPileBinaryEquiv j` as an element of
`AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)`. -/
theorem exists_affine_of_fourPilePerm (j : ℕ) (τ : Equiv.Perm (Fin 4)) :
    ∃ g : AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2),
      ∀ v : Fin (2 * j + 3) → ZMod 2,
        fourPileBinaryEquiv j (pilePerm 4 (2 * 4 ^ j) τ ((fourPileBinaryEquiv j).symm v)) =
          g • v := by
  obtain ⟨g₂, hg₂⟩ := exists_affine_fin_two_of_perm_fin_four τ
  refine ⟨liftTopTwoAffine j g₂, fun v ↦ ?_⟩
  apply (fourPileBinaryEquiv j).symm.injective
  rw [Equiv.symm_apply_apply]; ext
  rw [fourPileBinaryEquiv_symm_eq_mk j v,
    pilePerm_apply_add_mul τ (topTwoVal_lt j v) (lowBitsVal_lt j v),
    val_fourPileBinaryEquiv_symm_apply]
  let v₂ := projTopTwo j v
  have hv₂_val : ((binaryDigitEquiv 2).symm v₂).val =
      (v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val := by
    rw [val_binaryDigitEquiv_symm_apply, Fin.sum_univ_two]
    change (v ⟨2 * j + 1, by omega⟩).val * 2 ^ 0 + (v ⟨2 * j + 2, by omega⟩).val * 2 ^ 1 = _
    ring
  let w := liftTopTwoAffine j g₂ • v
  change (τ ⟨(v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val,
      topTwoVal_lt j v⟩).val * (2 * 4 ^ j) +
      ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val =
    ∑ i : Fin (2 * j + 3), (w i).val * 2 ^ i.val
  rw [split_binary_word_top_two j w]
  have hτ_eq : (⟨(v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val,
      topTwoVal_lt j v⟩ : Fin 4) = (binaryDigitEquiv 2).symm v₂ := Fin.ext hv₂_val.symm
  have hg₂_val := congrArg (fun u ↦ ((binaryDigitEquiv 2).symm u).val) (hg₂ v₂)
  rw [Equiv.symm_apply_apply] at hg₂_val
  rw [hτ_eq, hg₂_val, val_binaryDigitEquiv_symm_apply, Fin.sum_univ_two]
  have hw_low : ∀ i : Fin (2 * j + 1), w ⟨i.val, by omega⟩ = v ⟨i.val, by omega⟩ := fun i ↦ by
    have hlt : i.val < 2 * j + 1 := i.isLt
    have hne1 : i.val ≠ 2 * j + 1 := by omega
    have hne2 : i.val ≠ 2 * j + 2 := by omega
    change (if i.val = 2 * j + 1 then _ else if i.val = 2 * j + 2 then _ else 0) +
      (if i.val < 2 * j + 1 then v ⟨i.val, by omega⟩ else _) = v ⟨i.val, by omega⟩
    simp only [hne1, hne2, hlt, ↓reduceIte, zero_add]
  have hw_1 : w ⟨2 * j + 1, by omega⟩ = (g₂ • v₂) 0 := by
    have h1 : ¬ (2 * j + 1 < 2 * j + 1) := by omega
    change (if 2 * j + 1 = 2 * j + 1 then g₂.translation 0 else _) +
      (if 2 * j + 1 < 2 * j + 1 then _ else if 2 * j + 1 = 2 * j + 1 then
        g₂.linear.1 v₂ 0 else _) = g₂.translation 0 + (g₂.linear • v₂) 0
    simp only [h1, ↓reduceIte]; rfl
  have hw_2 : w ⟨2 * j + 2, by omega⟩ = (g₂ • v₂) 1 := by
    have h1 : ¬ (2 * j + 2 < 2 * j + 1) := by omega
    have h2 : ¬ (2 * j + 2 = 2 * j + 1) := by omega
    change (if 2 * j + 2 = 2 * j + 1 then _ else if 2 * j + 2 = 2 * j + 2 then
        g₂.translation 1 else _) +
      (if 2 * j + 2 < 2 * j + 1 then _ else if 2 * j + 2 = 2 * j + 1 then _
        else g₂.linear.1 v₂ 1) = g₂.translation 1 + (g₂.linear • v₂) 1
    simp only [h1, h2, ↓reduceIte]; rfl
  have hlow_sum :
      (∑ i : Fin (2 * j + 1), (w ⟨i.val, by omega⟩).val * 2 ^ i.val) =
        ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hw_low i]
  rw [hw_1, hw_2, hlow_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring

/-- Elementary transvection $(0, I + E_{a, b})$ in `AffineGeneralLinearGroup (ZMod 2)
(Fin m → ZMod 2)` for $a \ne b$. -/
def affineTransvection {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2) :=
  ⟨0, Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection a b (1 : ZMod 2))
      (by rw [Matrix.det_transvection_of_ne a b hab]; decide))⟩

/-- Unfolding equality for `affineTransvection a b hab`. -/
theorem affineTransvection_def {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    affineTransvection a b hab =
      ⟨0, Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection a b (1 : ZMod 2))
          (by rw [Matrix.det_transvection_of_ne a b hab]; decide))⟩ := by
  unfold affineTransvection; rfl

/-- Explicit affine presentation of the four-pile cycle $\rho$:
$\rho(v) = e_{m - 2} + (I + E_{m - 1, m - 2}) v$ on $\mathbb{F}_2^{2 j + 3}$. -/
def fourPileCycleAffine (j : ℕ) :
    AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2) :=
  let i₁ : Fin (2 * j + 3) := ⟨2 * j + 1, by omega⟩
  let i₂ : Fin (2 * j + 3) := ⟨2 * j + 2, by omega⟩
  have hne : i₂ ≠ i₁ := by simp [i₁, i₂]
  ⟨Pi.single i₁ 1, (affineTransvection i₂ i₁ hne).linear⟩

/-- Unfolding equality for `fourPileCycleAffine j`. -/
theorem fourPileCycleAffine_def (j : ℕ) :
    fourPileCycleAffine j =
      ⟨Pi.single ⟨2 * j + 1, by omega⟩ 1,
        (affineTransvection ⟨2 * j + 2, by omega⟩ ⟨2 * j + 1, by omega⟩ (by simp)).linear⟩ := by
  unfold fourPileCycleAffine; rfl

private lemma transvection_mulVec_apply {m : ℕ} (a b : Fin m) (c : ZMod 2)
    (v : Fin m → ZMod 2) (k : Fin m) :
    (Matrix.transvection a b c).mulVec v k = if k = a then v k + c * v b else v k := by
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte]
    · intro r _ hrb
      simp only [Matrix.single_apply, hrb.symm, and_false, ↓reduceIte, zero_mul]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [hka, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    intro r _
    simp only [Matrix.single_apply, Ne.symm hka, false_and, ↓reduceIte, zero_mul]

private lemma fourPileBinaryEquiv_pileCyclePerm_symm_apply (j : ℕ)
    (v : Fin (2 * j + 3) → ZMod 2) :
    fourPileBinaryEquiv j (pileCyclePerm 4 (2 * 4 ^ j) ((fourPileBinaryEquiv j).symm v)) =
      fourPileCycleAffine j • v := by
  apply (fourPileBinaryEquiv j).symm.injective
  rw [Equiv.symm_apply_apply]; ext
  rw [fourPileBinaryEquiv_symm_eq_mk j v,
    pileCyclePerm_apply_add_mul (topTwoVal_lt j v) (lowBitsVal_lt j v),
    val_fourPileBinaryEquiv_symm_apply]
  let w := fourPileCycleAffine j • v
  change (((v ⟨2 * j + 1, by omega⟩).val + 2 * (v ⟨2 * j + 2, by omega⟩).val + 1) % 4) *
      (2 * 4 ^ j) + ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val =
    ∑ i : Fin (2 * j + 3), (w i).val * 2 ^ i.val
  rw [split_binary_word_top_two j w]
  let i₁ : Fin (2 * j + 3) := ⟨2 * j + 1, by omega⟩
  let i₂ : Fin (2 * j + 3) := ⟨2 * j + 2, by omega⟩
  have hw_eval : ∀ k : Fin (2 * j + 3), w k = Pi.single (M := fun _ ↦ ZMod 2) i₁ 1 k +
      (Matrix.transvection i₂ i₁ (1 : ZMod 2)).mulVec v k := by
    intro k
    dsimp only [w]
    unfold fourPileCycleAffine affineTransvection
    rfl
  have hw_low : ∀ i : Fin (2 * j + 1), w ⟨i.val, by omega⟩ = v ⟨i.val, by omega⟩ := fun i ↦ by
    let k : Fin (2 * j + 3) := ⟨i.val, by omega⟩
    have hk1 : k ≠ i₁ := by simp [k, i₁]; omega
    have hk2 : k ≠ i₂ := by simp [k, i₂]; omega
    rw [hw_eval k, Pi.single_eq_of_ne hk1, zero_add, transvection_mulVec_apply]
    simp only [hk2, ↓reduceIte]; rfl
  have hw_1 : w i₁ = 1 + v i₁ := by
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
    rw [hw_eval i₁, Pi.single_eq_same, transvection_mulVec_apply]
    simp only [h12, ↓reduceIte]
  have hw_2 : w i₂ = v i₂ + v i₁ := by
    rw [hw_eval i₂, Pi.single_eq_of_ne (by simp [i₁, i₂] : i₂ ≠ i₁), zero_add,
      transvection_mulVec_apply]
    simp only [↓reduceIte, one_mul]
  have hlow_sum :
      (∑ i : Fin (2 * j + 1), (w ⟨i.val, by omega⟩).val * 2 ^ i.val) =
        ∑ i : Fin (2 * j + 1), (v ⟨i.val, by omega⟩).val * 2 ^ i.val :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hw_low i]
  rw [hlow_sum]
  congr 1; congr 1
  change ((v i₁).val + 2 * (v i₂).val + 1) % 4 = (w i₁).val + 2 * (w i₂).val
  rw [hw_1, hw_2]
  generalize v i₁ = b₁, v i₂ = b₂; revert b₁ b₂; decide

/-! ### 3. Generation of $\mathrm{AGL}(2 j + 3, 2)$ and permutation equivalence -/

private lemma affineTransvection_linear_apply {m : ℕ} (a b : Fin m) (hab : a ≠ b)
    (v : Fin m → ZMod 2) :
    (affineTransvection a b hab).linear.1 v =
      (Matrix.transvection a b (1 : ZMod 2)).mulVec v := rfl

private lemma affineTransvection_eq_of_eq {m : ℕ} {a₁ a₂ b₁ b₂ : Fin m}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    affineTransvection a₁ b₁ h₁ = affineTransvection a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

private lemma affineTransvection_self_inv {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (affineTransvection a b hab)⁻¹ = affineTransvection a b hab := by
  apply inv_eq_of_mul_eq_one_right
  refine AffineGeneralLinearGroup.ext (by simp [affineTransvection])
    (Units.ext (LinearMap.ext fun v ↦ funext fun k ↦ ?_))
  simp only [AffineGeneralLinearGroup.mul_linear, AffineGeneralLinearGroup.one_linear,
    Units.val_mul, Units.val_one, mul_apply_eq_comp, one_apply_eq_self,
    affineTransvection_linear_apply, transvection_mulVec_apply]
  by_cases hka : k = a
  · simp [hka, hab.symm, one_mul, add_assoc, zmod2_add_self]
  · simp [hka]

private lemma affineTransvection_commutator {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (affineTransvection a b hab)⁻¹ * (affineTransvection b c hbc)⁻¹ *
      affineTransvection a b hab * affineTransvection b c hbc =
      affineTransvection a c hac := by
  rw [affineTransvection_self_inv a b hab, affineTransvection_self_inv b c hbc]
  refine AffineGeneralLinearGroup.ext (by simp [affineTransvection])
    (Units.ext (LinearMap.ext fun v ↦ funext fun r ↦ ?_))
  simp only [AffineGeneralLinearGroup.mul_linear, Units.val_mul, mul_apply_eq_comp,
    affineTransvection_linear_apply, transvection_mulVec_apply]
  by_cases hra : r = a
  · rw [hra]
    simp only [hab, hab.symm, hbc.symm, hac.symm, ↓reduceIte, one_mul]
    calc v a + (v b + v c) + (v b + v c + v c)
      _ = v a + (v b + v b) + ((v c + v c) + v c) := by ring
      _ = v a + 0 + (0 + v c) := by rw [zmod2_add_self, zmod2_add_self]
      _ = v a + v c := by ring
  · by_cases hrb : r = b
    · rw [hrb]
      simp only [hab.symm, hbc.symm, hac.symm, ↓reduceIte, one_mul]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp only [hra, hrb, ↓reduceIte]

private lemma finRotate_two_mul_step_eq (j : ℕ) :
    finRotate (2 * j + 3) ^ (2 * (j + 2)) = finRotate (2 * j + 3) := by
  ext u
  rw [val_finRotate_pow_apply, val_finRotate_apply]
  have hu := u.isLt
  have hsum : u.val + 2 * (j + 2) = (u.val + 1) + (2 * j + 3) := by omega
  rw [hsum, Nat.add_mod_right]

private lemma finRotate_pow_ne_self {m len : ℕ} (hlen1 : 1 ≤ len) (hlen_lt : len < m)
    (r : Fin m) : (finRotate m ^ len) r ≠ r := by
  intro hEq
  have hv := congrArg Fin.val hEq
  rw [val_finRotate_pow_apply] at hv
  have hr := r.isLt
  by_cases hsum : r.val + len < m
  · rw [Nat.mod_eq_of_lt hsum] at hv; omega
  · have hlt2 : r.val + len - m < m := by omega
    have heq2 : r.val + len = m + (r.val + len - m) := by omega
    rw [heq2, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hv
    omega

private lemma shiftTwo_conj_translation (m n : ℕ) (r : Fin m) :
    (⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ^ n *
      (⟨Pi.single r 1, 1⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) *
      ((⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ^ n)⁻¹ =
      ⟨Pi.single ((finRotate m ^ (2 * n)) r) 1, 1⟩ := by
  set S : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2) := ⟨0, shiftTwoLinearEquiv m⟩
  set tr : Fin m → AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2) :=
    fun u ↦ ⟨Pi.single u 1, 1⟩
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hgrp : S ^ (n + 1) * tr r * (S ^ (n + 1))⁻¹ = S * (S ^ n * tr r * (S ^ n)⁻¹) * S⁻¹ := by
      rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
    rw [hgrp, ih]
    refine AffineGeneralLinearGroup.ext ?_ (by simp [S])
    ext k
    simp only [S, AffineGeneralLinearGroup.mul_translation,
      AffineGeneralLinearGroup.inv_translation, smul_zero, neg_zero, add_zero, zero_add,
      shiftTwoLinearEquiv_smul_apply]
    have hpow : finRotate m ^ (2 * (n + 1)) = finRotate m ^ 2 * finRotate m ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, Equiv.Perm.mul_apply]
    by_cases hk : ((finRotate m)⁻¹ ^ 2) k = (finRotate m ^ (2 * n)) r
    · have hk' : k = (finRotate m ^ 2) ((finRotate m ^ (2 * n)) r) := by
        rw [← hk, inv_pow]
        exact (Equiv.apply_symm_apply (finRotate m ^ 2) k).symm
      rw [hk, Pi.single_eq_same, hk', Pi.single_eq_same]
    · have hk' : k ≠ (finRotate m ^ 2) ((finRotate m ^ (2 * n)) r) := fun hEq ↦
        hk (by rw [hEq, inv_pow]; exact Equiv.symm_apply_apply (finRotate m ^ 2) _)
      rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']

private lemma shiftTwo_conj_transvection (m n : ℕ) {a b : Fin m} (hab : a ≠ b) :
    (⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ^ n *
      affineTransvection a b hab *
      ((⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ^ n)⁻¹ =
      affineTransvection ((finRotate m ^ (2 * n)) a) ((finRotate m ^ (2 * n)) b)
        ((finRotate m ^ (2 * n)).injective.ne hab) := by
  set S : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2) := ⟨0, shiftTwoLinearEquiv m⟩
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hgrp : S ^ (n + 1) * affineTransvection a b hab * (S ^ (n + 1))⁻¹ =
        S * (S ^ n * affineTransvection a b hab * (S ^ n)⁻¹) * S⁻¹ := by
      rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
    rw [hgrp, ih]
    refine AffineGeneralLinearGroup.ext (by simp [S, affineTransvection])
      (Units.ext (LinearMap.ext fun v ↦ funext fun k ↦ ?_))
    have hpow : finRotate m ^ (2 * (n + 1)) = finRotate m ^ 2 * finRotate m ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    set a' := (finRotate m ^ (2 * n)) a
    set b' := (finRotate m ^ (2 * n)) b
    let rot := finRotate m ^ 2
    have hSinv : ∀ u : Fin m → ZMod 2, (S⁻¹.linear.1 u) = fun r ↦ u (rot r) := fun u ↦ by
      ext r
      change ((shiftTwoLinearEquiv m)⁻¹ • u) r = u (rot r)
      unfold shiftTwoLinearEquiv
      change u (((((finRotate m)⁻¹ ^ 2)).symm) r) = u (rot r)
      rw [inv_pow]; rfl
    simp only [AffineGeneralLinearGroup.mul_linear, Units.val_mul, mul_apply_eq_comp,
      affineTransvection_linear_apply]
    change (Matrix.transvection a' b' (1 : ZMod 2)).mulVec (fun r ↦ v (rot r))
        (rot.symm k) =
      (Matrix.transvection ((finRotate m ^ (2 * (n + 1))) a)
        ((finRotate m ^ (2 * (n + 1))) b) (1 : ZMod 2)).mulVec v k
    rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change (Matrix.transvection a' b' (1 : ZMod 2)).mulVec (fun r ↦ v (rot r))
        (rot.symm k) =
      (Matrix.transvection (rot a') (rot b') (1 : ZMod 2)).mulVec v k
    rw [transvection_mulVec_apply, transvection_mulVec_apply, Equiv.apply_symm_apply]
    by_cases hk : k = rot a'
    · simp [hk]
    · have hk' : rot.symm k ≠ a' := fun h ↦ hk ((Equiv.symm_apply_eq rot).mp h)
      simp [hk, hk']

private lemma gl_mem_of_all_transvections_mem {m : ℕ}
    {G : Subgroup (AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2))}
    (hall : ∀ (a b : Fin m) (hab : a ≠ b), affineTransvection a b hab ∈ G)
    (A : LinearMap.GeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) :
    (⟨0, A⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G := by
  let M : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) := Matrix.GeneralLinearGroup.toLin.symm A
  have hM_det : (M : Matrix (Fin m) (Fin m) (ZMod 2)).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero M
  have hind : ∀ (N : Matrix (Fin m) (Fin m) (ZMod 2)) (hN : N.det ≠ 0),
      (⟨0, Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.mkOfDetNeZero N hN)⟩ :
        AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G := by
    intro N hN
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun Q ↦ ∀ hQ : Q.det ≠ 0,
        (⟨0, Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ)⟩ :
          AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G)
      N hN ?_ ?_ ?_ hN
    · intro D hD _
      have hD1 : D = 1 := funext fun k ↦ by
        rw [Matrix.det_diagonal] at hD
        have hk_ne : D k ≠ 0 := fun hk0 ↦ hD (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
        rcases zmod2_eq_zero_or_one (D k) with hk0 | hk1
        · exact False.elim (hk_ne hk0)
        · exact hk1
      subst hD1
      convert G.one_mem using 1
      exact AffineGeneralLinearGroup.ext rfl (Units.ext (LinearMap.ext fun v ↦ by
        change (Matrix.diagonal (1 : Fin m → ZMod 2)).mulVec v = v; simp))
    · intro t _
      rcases zmod2_eq_zero_or_one t.c with hc0 | hc1
      · convert G.one_mem using 1
        refine AffineGeneralLinearGroup.ext rfl (Units.ext (LinearMap.ext fun v ↦ ?_))
        change (Matrix.transvection t.i t.j t.c).mulVec v = v
        rw [hc0, Matrix.transvection_zero, Matrix.one_mulVec]
      · convert hall t.i t.j t.hij using 1
        unfold affineTransvection
        refine AffineGeneralLinearGroup.ext rfl (Units.ext (LinearMap.ext fun v ↦ ?_))
        change (Matrix.transvection t.i t.j t.c).mulVec v =
          (Matrix.transvection t.i t.j (1 : ZMod 2)).mulVec v
        rw [hc1]
    · intro B₁ B₂ hB₁ hB₂ ih₁ ih₂ hB₁₂
      convert mul_mem (ih₁ hB₁) (ih₂ hB₂) using 1
      refine AffineGeneralLinearGroup.ext (by simp) ?_
      simp only [AffineGeneralLinearGroup.mul_linear, ← map_mul]
      congr 1; ext; rfl
  have hMK : Matrix.GeneralLinearGroup.mkOfDetNeZero (M : Matrix (Fin m) (Fin m) (ZMod 2))
      hM_det = M := by ext; rfl
  have hA : A = Matrix.GeneralLinearGroup.toLin M :=
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply A).symm
  rw [hA, ← hMK]
  exact hind _ hM_det

private lemma four_pile_generators_eq_top (j : ℕ) :
    Subgroup.closure
      ({(⟨0, shiftTwoLinearEquiv (2 * j + 3)⟩ :
          AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)),
        fourPileCycleAffine j} :
        Set (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))) = ⊤ := by
  let m := 2 * j + 3
  set G := Subgroup.closure
    ({(⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)),
      fourPileCycleAffine j} : Set (AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)))
  have hS : (⟨0, shiftTwoLinearEquiv m⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G :=
    Subgroup.subset_closure (by simp)
  have hρ : fourPileCycleAffine j ∈ G := Subgroup.subset_closure (by simp)
  let i₁ : Fin m := ⟨2 * j + 1, by omega⟩
  let i₂ : Fin m := ⟨2 * j + 2, by omega⟩
  have hi₂₁ : i₂ ≠ i₁ := by simp [i₁, i₂]
  have hρ2 : fourPileCycleAffine j * fourPileCycleAffine j =
      (⟨Pi.single i₂ 1, 1⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) := by
    refine AffineGeneralLinearGroup.ext (funext fun k ↦ ?_) ?_
    · rw [fourPileCycleAffine_def]
      change Pi.single (M := fun _ ↦ ZMod 2) i₁ 1 k +
          (Matrix.transvection i₂ i₁ (1 : ZMod 2)).mulVec
            (Pi.single (M := fun _ ↦ ZMod 2) i₁ 1) k =
        Pi.single (M := fun _ ↦ ZMod 2) i₂ 1 k
      rw [transvection_mulVec_apply]
      by_cases hk1 : k = i₁ <;> by_cases hk2 : k = i₂ <;>
        simp [hk1, hk2, hi₂₁, hi₂₁.symm, zmod2_add_self]
    · have hlin_sq : affineTransvection i₂ i₁ hi₂₁ * affineTransvection i₂ i₁ hi₂₁ = 1 := by
        nth_rw 1 [← affineTransvection_self_inv i₂ i₁ hi₂₁]
        exact inv_mul_cancel _
      have hlin := congrArg AffineGeneralLinearGroup.linear hlin_sq
      simpa only [fourPileCycleAffine_def, AffineGeneralLinearGroup.mul_linear,
        AffineGeneralLinearGroup.one_linear] using hlin
  have ht_i₂ : (⟨Pi.single i₂ 1, 1⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G :=
    hρ2 ▸ mul_mem hρ hρ
  have ht_coord : ∀ r : Fin m,
      (⟨Pi.single r 1, 1⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G := fun r ↦ by
    let d := (r.val + 1) % m
    have hd : (finRotate m ^ (2 * ((j + 2) * d))) i₂ = r := by
      rw [show 2 * ((j + 2) * d) = 2 * (j + 2) * d by ring, pow_mul, finRotate_two_mul_step_eq j]
      ext
      rw [val_finRotate_pow_apply]; dsimp only [i₂, d]
      rw [Nat.add_mod_mod, ← Nat.add_assoc, show 2 * j + 2 + r.val + 1 = m + r.val by omega,
        Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    rw [← hd, ← shiftTwo_conj_translation m ((j + 2) * d) i₂]
    exact mul_mem (mul_mem (pow_mem hS _) ht_i₂) (inv_mem (pow_mem hS _))
  have ht_all : ∀ v : Fin m → ZMod 2,
      (⟨v, 1⟩ : AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G := fun v ↦ by
    have hv : v = ∑ r : Fin m, (v r) • Pi.single (M := fun _ ↦ ZMod 2) r 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    suffices hsum : ∀ s : Finset (Fin m),
        (⟨∑ r ∈ s, (v r) • Pi.single (M := fun _ ↦ ZMod 2) r 1, 1⟩ :
          AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) ∈ G from hsum Finset.univ
    intro s
    refine Finset.induction_on s (by convert G.one_mem; simp)
      fun r s hrs ih ↦ ?_
    rw [Finset.sum_insert hrs]
    have hmul : (⟨(v r) • Pi.single (M := fun _ ↦ ZMod 2) r 1 +
          ∑ u ∈ s, (v u) • Pi.single (M := fun _ ↦ ZMod 2) u 1, 1⟩ :
        AffineGeneralLinearGroup (ZMod 2) (Fin m → ZMod 2)) =
        ⟨(v r) • Pi.single (M := fun _ ↦ ZMod 2) r 1, 1⟩ *
          ⟨∑ u ∈ s, (v u) • Pi.single (M := fun _ ↦ ZMod 2) u 1, 1⟩ := by
      ext <;> simp
    rw [hmul]
    refine mul_mem ?_ ih
    rcases zmod2_eq_zero_or_one (v r) with hv0 | hv1
    · rw [hv0, zero_smul]; convert G.one_mem
    · rw [hv1, one_smul]; exact ht_coord r
  have hL : affineTransvection i₂ i₁ hi₂₁ ∈ G := by
    convert mul_mem (ht_coord i₁) hρ using 1
    rw [fourPileCycleAffine_def]
    refine AffineGeneralLinearGroup.ext (funext fun k ↦ ?_) ?_
    · change (0 : Fin m → ZMod 2) k =
        Pi.single (M := fun _ ↦ ZMod 2) i₁ 1 k +
          ((1 : LinearMap.GeneralLinearGroup _ _) •
            Pi.single (M := fun _ ↦ ZMod 2) i₁ 1) k
      rw [one_smul, zmod2_add_self, Pi.zero_apply]
    · simp only [AffineGeneralLinearGroup.mul_linear, one_mul]; rfl
  have hne_adj : ∀ r : Fin m, finRotate m r ≠ r := fun r ↦ by
    simpa only [pow_one] using finRotate_pow_ne_self (le_refl 1) (by omega) r
  have hadj : ∀ r : Fin m, affineTransvection (finRotate m r) r (hne_adj r) ∈ G := fun r ↦ by
    let d := (r.val + 2) % m
    have hd_b : (finRotate m ^ (2 * ((j + 2) * d))) i₁ = r := by
      rw [show 2 * ((j + 2) * d) = 2 * (j + 2) * d by ring, pow_mul, finRotate_two_mul_step_eq j]
      ext
      rw [val_finRotate_pow_apply]; dsimp only [i₁, d]
      rw [Nat.add_mod_mod, ← Nat.add_assoc, show 2 * j + 1 + r.val + 2 = m + r.val by omega,
        Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hi₂_eq : i₂ = finRotate m i₁ := Fin.ext <| by
      rw [val_finRotate_apply]; dsimp only [i₁, i₂]; exact (Nat.mod_eq_of_lt (by omega)).symm
    have hd_a : (finRotate m ^ (2 * ((j + 2) * d))) i₂ = finRotate m r := by
      rw [hi₂_eq, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hd_b]
    have hmem := mul_mem (mul_mem (pow_mem hS ((j + 2) * d)) hL)
      (inv_mem (pow_mem hS ((j + 2) * d)))
    rw [shiftTwo_conj_transvection m ((j + 2) * d) hi₂₁] at hmem
    rw [affineTransvection_eq_of_eq hd_a.symm hd_b.symm (hne_adj r) _]
    exact hmem
  have hpath : ∀ (len : ℕ) (hlen1 : 1 ≤ len) (hlen_lt : len < m) (r : Fin m),
      affineTransvection ((finRotate m ^ len) r) r
        (finRotate_pow_ne_self hlen1 hlen_lt r) ∈ G := by
    intro len hlen1 hlen_lt
    induction len with
    | zero => omega
    | succ len ih =>
      intro r
      rcases Nat.eq_zero_or_pos len with rfl | hpos
      · have h1 := hadj r
        rw [affineTransvection_eq_of_eq (by rw [pow_one]) rfl
          (finRotate_pow_ne_self hlen1 hlen_lt r) (hne_adj r)]
        exact h1
      · let mid := (finRotate m ^ len) r
        have h1 := hadj mid
        have h2 := ih hpos (by omega) r
        have heq : finRotate m mid = (finRotate m ^ (len + 1)) r := by simp [mid, pow_succ']
        have htop_ne_r : finRotate m mid ≠ r :=
          heq ▸ finRotate_pow_ne_self hlen1 hlen_lt r
        have hmem : affineTransvection (finRotate m mid) r htop_ne_r ∈ G :=
          (affineTransvection_commutator _ _ htop_ne_r) ▸
            mul_mem (mul_mem (mul_mem (inv_mem h1) (inv_mem h2)) h1) h2
        rw [affineTransvection_eq_of_eq heq.symm rfl
          (finRotate_pow_ne_self hlen1 hlen_lt r) htop_ne_r]
        exact hmem
  have hall_transv : ∀ (a b : Fin m) (hab : a ≠ b), affineTransvection a b hab ∈ G := by
    intro a b hab
    let len := (a.val + m - b.val) % m
    have hlen_lt : len < m := Nat.mod_lt _ (by omega)
    have hlen_pos : 1 ≤ len := Nat.pos_of_ne_zero fun h0 ↦ hab <| Fin.ext <| by
      have ha_lt : a.val < 2 * j + 3 := a.isLt
      have hb_lt : b.val < 2 * j + 3 := b.isLt
      dsimp only [len, m] at h0
      by_cases hlt : a.val < b.val
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · have heq : a.val + (2 * j + 3) - b.val = (2 * j + 3) + (a.val - b.val) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
        omega
    have hrot_len : (finRotate m ^ len) b = a := Fin.ext <| by
      rw [val_finRotate_pow_apply]; dsimp only [len]
      have ha_lt := a.isLt; have hb_lt := b.isLt
      rw [Nat.add_mod_mod, show b.val + (a.val + m - b.val) = m + a.val by omega,
        Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
    exact affineTransvection_eq_of_eq hrot_len rfl _ _ ▸ hpath len hlen_pos hlen_lt b
  rw [eq_top_iff]
  intro g _
  have hdecomp : g = ⟨g.translation, 1⟩ * ⟨0, g.linear⟩ := by ext <;> simp
  rw [hdecomp]
  exact mul_mem (ht_all g.translation) (gl_mem_of_all_transvections_mem hall_transv g.linear)

/-- Permutation representation homomorphism from $\mathrm{AGL}(2 j + 3, 2)$ into
$\mathrm{Sym}(\mathbb{F}_2^{2 j + 3})$. -/
def aglToPermHom (j : ℕ) :
    AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2) →*
      Equiv.Perm (Fin (2 * j + 3) → ZMod 2) :=
  MulAction.toPermHom (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
    (Fin (2 * j + 3) → ZMod 2)

/-- Evaluation of `aglToPermHom j g v`. -/
@[simp, grind =]
theorem aglToPermHom_apply (j : ℕ)
    (g : AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
    (v : Fin (2 * j + 3) → ZMod 2) :
    aglToPermHom j g v = g • v := by
  unfold aglToPermHom; rfl

/-- Image identification between `cyclicShuffleGroup 4 (2 * 4 ^ j)` under `fourPileBinaryEquiv`
and the full affine group `aglToPermHom j`. -/
theorem map_cyclicShuffleGroup_four_eq_range_agl (j : ℕ) :
    (cyclicShuffleGroup 4 (2 * 4 ^ j)).map (fourPileBinaryEquiv j).permCongrHom.toMonoidHom =
      (aglToPermHom j).range := by
  apply le_antisymm
  · rw [cyclicShuffleGroup_def, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact ⟨⟨0, shiftTwoLinearEquiv (2 * j + 3)⟩,
        Equiv.ext fun v ↦ funext fun i ↦
          (congrFun (fourPileBinaryEquiv_shufflePerm_symm_apply j v) i).symm⟩
    · rw [Set.mem_singleton_iff.mp hg']
      exact ⟨fourPileCycleAffine j,
        Equiv.ext fun v ↦ funext fun i ↦
          (congrFun (fourPileBinaryEquiv_pileCyclePerm_symm_apply j v) i).symm⟩
  · rintro _ ⟨g, rfl⟩
    have hmem_top : g ∈ (⊤ : Subgroup
        (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))) := Subgroup.mem_top g
    rw [← four_pile_generators_eq_top j] at hmem_top
    let H := (cyclicShuffleGroup 4 (2 * 4 ^ j)).map
      (fourPileBinaryEquiv j).permCongrHom.toMonoidHom
    change aglToPermHom j g ∈ H
    refine Subgroup.closure_induction ?_ (by simp [map_one, H.one_mem])
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact H.mul_mem ha hb)
      (fun _ _ ha ↦ by rw [map_inv]; exact H.inv_mem ha) hmem_top
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · exact ⟨shufflePerm 4 (2 * 4 ^ j), shufflePerm_mem_cyclicShuffleGroup _ _,
        Equiv.ext fun v ↦ funext fun i ↦
          congrFun (fourPileBinaryEquiv_shufflePerm_symm_apply j v) i⟩
    · rw [Set.mem_singleton_iff.mp ha']
      exact ⟨pileCyclePerm 4 (2 * 4 ^ j), pileCyclePerm_mem_cyclicShuffleGroup _ _,
        Equiv.ext fun v ↦ funext fun i ↦
          congrFun (fourPileBinaryEquiv_pileCyclePerm_symm_apply j v) i⟩

/-- Explicit group isomorphism $H_{4, 2 \cdot 4^j} \simeq^* \mathrm{AGL}(2 j + 3, 2)$. -/
noncomputable def cyclicShuffleGroup_four_affine_mulEquiv (j : ℕ) :
    cyclicShuffleGroup 4 (2 * 4 ^ j) ≃*
      AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2) :=
  let ψ := (fourPileBinaryEquiv j).permCongrHom.toMonoidHom
  have hinjψ : Function.Injective ψ := (fourPileBinaryEquiv j).permCongrHom.injective
  have hinj_agl : Function.Injective (aglToPermHom j) := by
    unfold aglToPermHom; exact MulAction.toPerm_injective
  (Subgroup.equivMapOfInjective (cyclicShuffleGroup 4 (2 * 4 ^ j)) ψ hinjψ).trans
    ((MulEquiv.subgroupCongr (map_cyclicShuffleGroup_four_eq_range_agl j)).trans
      (MonoidHom.ofInjective hinj_agl).symm)

/-- Intertwining identity for `cyclicShuffleGroup_four_affine_mulEquiv` and `fourPileBinaryEquiv`
on $\mathbb{F}_2^{2 j + 3}$. -/
theorem fourPileBinaryEquiv_smul_cyclicShuffleGroup (j : ℕ)
    (g : cyclicShuffleGroup 4 (2 * 4 ^ j)) (x : Fin (4 * (2 * 4 ^ j))) :
    fourPileBinaryEquiv j (g • x) =
      cyclicShuffleGroup_four_affine_mulEquiv j g • fourPileBinaryEquiv j x := by
  unfold cyclicShuffleGroup_four_affine_mulEquiv
  have hinj_agl : Function.Injective (aglToPermHom j) := by
    unfold aglToPermHom; exact MulAction.toPerm_injective
  let a : AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2) :=
    (MonoidHom.ofInjective hinj_agl).symm
      ⟨(fourPileBinaryEquiv j).permCongr g.1,
        (map_cyclicShuffleGroup_four_eq_range_agl j) ▸ Subgroup.mem_map_of_mem _ g.2⟩
  have ha : aglToPermHom j a = (fourPileBinaryEquiv j).permCongr g.1 :=
    MonoidHom.apply_ofInjective_symm hinj_agl
      ⟨(fourPileBinaryEquiv j).permCongr g.1,
        (map_cyclicShuffleGroup_four_eq_range_agl j) ▸ Subgroup.mem_map_of_mem _ g.2⟩
  funext i
  change (fourPileBinaryEquiv j (g.1 x)) i = (a • fourPileBinaryEquiv j x) i
  rw [← aglToPermHom_apply, ha, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- For every $j \ge 0$ and $n = 2 \cdot 4^j$, the cyclic shuffle group
$(H_{4, n}, \mathrm{Fin}(4 \cdot n))$ is permutationally equivalent to
`AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)` in its natural affine action on
$\mathbb{F}_2^{2 j + 3}$. -/
theorem isPermActionEquiv_cyclicShuffleGroup_four_affine (j : ℕ) :
    MulAction.IsPermActionEquiv (cyclicShuffleGroup 4 (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j)))
      (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
      (Fin (2 * j + 3) → ZMod 2) :=
  ⟨cyclicShuffleGroup_four_affine_mulEquiv j, fourPileBinaryEquiv j,
    fourPileBinaryEquiv_smul_cyclicShuffleGroup j⟩

/-- For every pile group $C_4 \le P \le \mathrm{Sym}(\mathrm{Fin}(4))$ and $n = 2 \cdot 4^j$, the
generalized shuffle group $J_{P, n}$ coincides with $H_{4, n}$ (since $\mathrm{Sym}(4) =
\mathrm{AGL}(2, 2)$ acts affinely on the two pile bits). -/
theorem pileShuffleGroup_four_eq_cyclicShuffleGroup (j : ℕ)
    {P : Subgroup (Equiv.Perm (Fin 4))} (hP : cyclicPileGroup 4 ≤ P) :
    pileShuffleGroup P (2 * 4 ^ j) = cyclicShuffleGroup 4 (2 * 4 ^ j) := by
  refine le_antisymm ?_ (cyclicShuffleGroup_le_pileShuffleGroup hP)
  have hmap_le :
      (pileShuffleGroup P (2 * 4 ^ j)).map (fourPileBinaryEquiv j).permCongrHom.toMonoidHom ≤
        (cyclicShuffleGroup 4 (2 * 4 ^ j)).map
          (fourPileBinaryEquiv j).permCongrHom.toMonoidHom := by
    rw [map_cyclicShuffleGroup_four_eq_range_agl j, pileShuffleGroup_eq_closure,
      Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro g (rfl | ⟨τ, _, rfl⟩)
    · exact ⟨⟨0, shiftTwoLinearEquiv (2 * j + 3)⟩,
        Equiv.ext fun v ↦ funext fun i ↦
          (congrFun (fourPileBinaryEquiv_shufflePerm_symm_apply j v) i).symm⟩
    · obtain ⟨g_aff, hg_aff⟩ := exists_affine_of_fourPilePerm j τ
      refine ⟨g_aff, ?_⟩
      rw [pilePermHom_apply]
      exact Equiv.ext fun v ↦ funext fun i ↦ (congrFun (hg_aff v) i).symm
  intro g hg
  rcases hmap_le (Subgroup.mem_map_of_mem _ hg) with ⟨h, hh, hEq⟩
  exact (fourPileBinaryEquiv j).permCongr.injective hEq ▸ hh

/-- For every $C_4 \le P \le \mathrm{Sym}(\mathrm{Fin}(4))$ and $j \ge 0$, the generalized shuffle
group $(J_{P, 2 \cdot 4^j}, \mathrm{Fin}(4 \cdot (2 \cdot 4^j)))$ is permutationally equivalent to
`AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2)` on $\mathbb{F}_2^{2 j + 3}$
(`\label{thm:cycle-containing-pile-groups}`(ii)). -/
theorem isPermActionEquiv_pileShuffleGroup_four_affine (j : ℕ)
    {P : Subgroup (Equiv.Perm (Fin 4))} (hP : cyclicPileGroup 4 ≤ P) :
    MulAction.IsPermActionEquiv (pileShuffleGroup P (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j)))
      (AffineGeneralLinearGroup (ZMod 2) (Fin (2 * j + 3) → ZMod 2))
      (Fin (2 * j + 3) → ZMod 2) := by
  have heq : MulAction.IsPermActionEquiv (pileShuffleGroup P (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j)))
      (cyclicShuffleGroup 4 (2 * 4 ^ j)) (Fin (4 * (2 * 4 ^ j))) :=
    ⟨MulEquiv.subgroupCongr (pileShuffleGroup_four_eq_cyclicShuffleGroup j hP),
      Equiv.refl _, fun _ _ ↦ rfl⟩
  exact heq.trans (isPermActionEquiv_cyclicShuffleGroup_four_affine j)

end Papers.arxiv_2608_12526

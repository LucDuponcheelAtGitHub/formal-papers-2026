module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17897.BoolFunBasics
public import Papers.arxiv_2610_17897.SpectralTransforms

/-!
# Balanced Nonlinearity Bounds and Dobbertin's Recursive Lower Bound

This module formalizes the general even-variable balanced nonlinearity upper bound, tightness
for $n \in \{2, 3\}$ ($2n \in \{4, 6\}$), the maximum balanced nonlinearity $NLB_n$, and Dobbertin's
recursive modified Maiorana–McFarland construction producing explicit balanced Boolean functions of
nonlinearity $0$, $2$, $0$, $4$, $26$, and $116$ in $1$, $3$, $2$, $4$, $6$, and $8$ variables
under standard Lean axioms:

1. **Dobbertin's recursive Maiorana–McFarland step**:
   `dobbertinStep`, `walshTransform_dobbertinStep`, `isZModBalanced_dobbertinStep`,
   `maxAbsWalsh_dobbertinStep`, and `reedMullerNonlinearity_dobbertinStep`.
2. **Maximum balanced nonlinearity $NLB_n$ and the general upper bound**:
   `exists_isZModBalanced`, `maxBalancedNonlinearity`,
   `reedMullerNonlinearity_le_maxBalancedNonlinearity`, `maxBalancedNonlinearity_le`,
   `maxBalancedNonlinearity_eq_iff`, `coveringRadiusRM_one_isResilient_zero_eq_nlb`, and
   `reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced`.
3. **Explicit balanced witnesses in $n = 1, 2, 3, 4, 6, 8$ and Dobbertin recursion instances**:
   `balancedOneWitness`, `maxBalancedNonlinearity_one_eq_zero`,
   `balancedTwoWitness`, `maxBalancedNonlinearity_two_eq_zero`,
   `not_forall_ge_one_reedMullerNonlinearity_le_signed_bound`, `dobbertin_recursion_one`,
   `balancedThreeWitness`, `maxBalancedNonlinearity_three_eq_two`,
   `balancedFourWitness`, `reedMullerNonlinearity_le_four_of_isZModBalanced_four`,
   `maxBalancedNonlinearity_four_eq_four`, `dobbertin_recursion_two`,
   `balancedSixWitness`, `reedMullerNonlinearity_le_26_of_isZModBalanced_six`,
   `maxBalancedNonlinearity_six_eq_26`, `dobbertin_recursion_three`,
   `reedMullerNonlinearity_bound_tight_two_three`,
   `reedMullerNonlinearity_bound_tight_two_three_int`, `balancedEightWitness`,
   `even_reedMullerNonlinearity_of_isZModBalanced_eight`,
   `reedMullerNonlinearity_le_118_of_isZModBalanced_eight`,
   `reedMullerNonlinearity_le_116_or_eq_118_of_isZModBalanced_eight`, and
   `dobbertin_recursion_four_ge`.

## Main declarations

* `Papers.arxiv_2610_17897.dobbertinStep`,
  `Papers.arxiv_2610_17897.walshTransform_dobbertinStep`,
  `Papers.arxiv_2610_17897.isZModBalanced_dobbertinStep`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_dobbertinStep`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_dobbertinStep`.
* `Papers.arxiv_2610_17897.exists_isZModBalanced`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_maxBalancedNonlinearity`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_le`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_eq_iff`,
  `Papers.arxiv_2610_17897.coveringRadiusRM_one_isResilient_zero_eq_nlb`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced`.
* `Papers.arxiv_2610_17897.balancedOneWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedOneWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedOneWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedOneWitness`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_one_eq_zero`,
  `Papers.arxiv_2610_17897.balancedTwoWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedTwoWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedTwoWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedTwoWitness`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_two_eq_zero`,
  `Papers.arxiv_2610_17897.dobbertin_recursion_one`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_two_gt_int_bound`,
  `Papers.arxiv_2610_17897.not_forall_ge_one_reedMullerNonlinearity_le_signed_bound`.
* `Papers.arxiv_2610_17897.balancedThreeWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedThreeWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedThreeWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedThreeWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_two_of_isZModBalanced_three`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_three_eq_two`,
  `Papers.arxiv_2610_17897.balancedFourWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedFourWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedFourWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedFourWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_four_of_isZModBalanced_four`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_four_eq_four`,
  `Papers.arxiv_2610_17897.dobbertin_recursion_two`,
  `Papers.arxiv_2610_17897.balancedSixWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedSixWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedSixWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedSixWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_26_of_isZModBalanced_six`,
  `Papers.arxiv_2610_17897.maxBalancedNonlinearity_six_eq_26`,
  `Papers.arxiv_2610_17897.dobbertin_recursion_three`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_bound_tight_two_three`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_bound_tight_two_three_int`.
* `Papers.arxiv_2610_17897.balancedEightWitness`,
  `Papers.arxiv_2610_17897.isZModBalanced_balancedEightWitness`,
  `Papers.arxiv_2610_17897.maxAbsWalsh_balancedEightWitness`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_balancedEightWitness`,
  `Papers.arxiv_2610_17897.even_reedMullerNonlinearity_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_118_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_116_or_eq_118_of_isZModBalanced_eight`,
  `Papers.arxiv_2610_17897.dobbertin_recursion_four_ge`.

## Source correspondence

* Section 1 (lines 40–48, 53) of `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None in this module (see `Papers.arxiv_2610_17897.SpectralTransforms`,
`Papers.arxiv_2610_17897.BentDistance`, and `README.md#formalization-notes`).
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Dobbertin's recursive modified Maiorana–McFarland construction -/

/-- Dobbertin's modified Maiorana–McFarland recursive step, mapping an $m$-variable Boolean
function $g \in B_m$ to the $2m$-variable Boolean function
$(x, y) \mapsto g(x)$ if $y = 0$ and $x \cdot y$ if $y \neq 0$. -/
def dobbertinStep {m : ℕ} (g : BoolFun m) (z : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  let x : Fin m → ZMod 2 := fun i ↦ z ⟨i.1, by omega⟩
  let y : Fin m → ZMod 2 := fun i ↦ z ⟨m + i.1, by omega⟩
  if y = 0 then g x else dotProduct x y

/-- Definitional formula for `dobbertinStep`. -/
theorem dobbertinStep_def {m : ℕ} (g : BoolFun m) (z : Fin (2 * m) → ZMod 2) :
    dobbertinStep g z =
      let x : Fin m → ZMod 2 := fun i ↦ z ⟨i.1, by omega⟩
      let y : Fin m → ZMod 2 := fun i ↦ z ⟨m + i.1, by omega⟩
      if y = 0 then g x else dotProduct x y := by rfl

private def leftHalf {m : ℕ} (z : Fin (2 * m) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ z ⟨i.1, by omega⟩

private def rightHalf {m : ℕ} (z : Fin (2 * m) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ z ⟨m + i.1, by omega⟩

private lemma dobbertinStep_eq_ite {m : ℕ} (g : BoolFun m) (z : Fin (2 * m) → ZMod 2) :
    dobbertinStep g z =
      if rightHalf z = 0 then g (leftHalf z)
      else dotProduct (leftHalf z) (rightHalf z) := by rfl

private def finSumEquivTwoMul (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨m + i.1, by omega⟩
  invFun k := if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - m, by omega⟩
  left_inv x := by
    rcases x with i | i
    · dsimp; split_ifs with h
      · rfl
      · exact absurd i.2 h
    · dsimp; split_ifs with h
      · omega
      · congr 1; ext; dsimp; omega
  right_inv k := by
    dsimp; split_ifs with hk
    · ext; rfl
    · ext; dsimp; omega

private def splitFinTwoMulEquiv (m : ℕ) :
    (Fin (2 * m) → ZMod 2) ≃ (Fin m → ZMod 2) × (Fin m → ZMod 2) where
  toFun z := (leftHalf z, rightHalf z)
  invFun p k := if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, by omega⟩
  left_inv z := by
    ext k; dsimp [leftHalf, rightHalf]
    split_ifs with hk
    · rfl
    · exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv p := by
    apply Prod.ext
    · ext i; dsimp [leftHalf]; split_ifs with h
      · rfl
      · exact absurd i.2 h
    · ext i; dsimp [rightHalf]; split_ifs with h
      · omega
      · exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma dotProduct_splitFinTwoMul {m : ℕ} (w z : Fin (2 * m) → ZMod 2) :
    dotProduct w z =
      dotProduct (leftHalf w) (leftHalf z) + dotProduct (rightHalf w) (rightHalf z) := by
  dsimp [dotProduct, leftHalf, rightHalf]
  rw [← Equiv.sum_comp (finSumEquivTwoMul m) (fun k ↦ w k * z k), Fintype.sum_sum_type]
  rfl

/-- Explicit Walsh spectrum of `dobbertinStep g` at any frequency $w = (a, b) \in \mathbb{F}_2^{2m}$
with $a_i = w_i$ and $b_i = w_{m + i}$:
$W_{\mathrm{dobbertinStep}(g)}(a, b) = W_g(0)$ if $a = 0$, and
$W_g(a) + 2^m (-1)^{b \cdot a}$ if $a \neq 0$. -/
theorem walshTransform_dobbertinStep {m : ℕ} (g : BoolFun m) (w : Fin (2 * m) → ZMod 2) :
    walshTransform (dobbertinStep g) w =
      let a : Fin m → ZMod 2 := fun i ↦ w ⟨i.1, by omega⟩
      let b : Fin m → ZMod 2 := fun i ↦ w ⟨m + i.1, by omega⟩
      if a = 0 then walshTransform g 0
      else walshTransform g a + (2 : ℤ) ^ m * zmod2SignInt (dotProduct b a) := by
  let a := leftHalf w
  let b := rightHalf w
  change walshTransform (dobbertinStep g) w =
    if a = 0 then walshTransform g 0
    else walshTransform g a + (2 : ℤ) ^ m * zmod2SignInt (dotProduct b a)
  rw [walshTransform_def,
    ← Equiv.sum_comp (splitFinTwoMulEquiv m).symm
      (fun z ↦ zmod2SignInt (dobbertinStep g z + dotProduct w z)),
    Fintype.sum_prod_type]
  have hpoint : ∀ (x y : Fin m → ZMod 2),
      zmod2SignInt (dobbertinStep g ((splitFinTwoMulEquiv m).symm (x, y)) +
        dotProduct w ((splitFinTwoMulEquiv m).symm (x, y))) =
      zmod2SignInt (dotProduct a x) * zmod2SignInt (dotProduct (x + b) y) +
        (if y = 0 then zmod2SignInt (g x + dotProduct a x) - zmod2SignInt (dotProduct a x)
         else 0) := by
    intro x y
    have hxy := (splitFinTwoMulEquiv m).apply_symm_apply (x, y)
    have hx : leftHalf ((splitFinTwoMulEquiv m).symm (x, y)) = x := congrArg Prod.fst hxy
    have hy : rightHalf ((splitFinTwoMulEquiv m).symm (x, y)) = y := congrArg Prod.snd hxy
    rw [dobbertinStep_eq_ite, dotProduct_splitFinTwoMul, hx, hy]
    change zmod2SignInt ((if y = 0 then g x else dotProduct x y) +
      (dotProduct a x + dotProduct b y)) = _
    by_cases hy0 : y = 0
    · subst hy0; simp
    · simp only [hy0, ↓reduceIte, add_zero, ← zmod2SignInt_add, add_dotProduct]
      congr 1; ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hsum2 : (∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2,
      (if y = 0 then zmod2SignInt (g x + dotProduct a x) - zmod2SignInt (dotProduct a x)
       else 0)) =
      walshTransform g a - (if a = 0 then (2 : ℤ) ^ m else 0) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_sub_distrib, ← walshTransform_def, sum_zmod2SignInt_dotProduct]
  have hsum1 : (∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2,
      zmod2SignInt (dotProduct a x) * zmod2SignInt (dotProduct (x + b) y)) =
      (2 : ℤ) ^ m * zmod2SignInt (dotProduct b a) := by
    simp_rw [← Finset.mul_sum, sum_zmod2SignInt_dotProduct]
    have heq_b : ∀ x : Fin m → ZMod 2, x + b = 0 ↔ x = b := by
      intro x
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact vec_add_self _⟩
      have h2 := congrArg (fun v ↦ v + b) h
      simpa [add_assoc, vec_add_self] using h2
    simp_rw [heq_b]
    rw [Fintype.sum_eq_single b (fun x hxb ↦ by simp [hxb])]
    simp [dotProduct_comm a b, mul_comm]
  rw [hsum1, hsum2]
  by_cases ha0 : a = 0
  · simp [ha0]
  · simp [ha0]; ring

/-- If $m \ge 1$ and $g \in B_m$ is balanced, then `dobbertinStep g` is balanced. -/
theorem isZModBalanced_dobbertinStep {m : ℕ} (hm : 1 ≤ m) {g : BoolFun m}
    (hg : BooleanFunction.IsZModBalanced g) : BooleanFunction.IsZModBalanced (dobbertinStep g) := by
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_dobbertinStep]
  have h0 : (fun i : Fin m ↦ (0 : Fin (2 * m) → ZMod 2) ⟨i.1, by omega⟩) = 0 := rfl
  dsimp only
  split_ifs with h'
  · exact (isZModBalanced_iff_walshTransform_zero g).mp hg
  · exact absurd h0 h'

/-- If $m \ge 1$ and $g \in B_m$ is balanced, the Walsh peak of `dobbertinStep g` satisfies
$\max_w |W_{\mathrm{dobbertinStep}(g)}(w)| = 2^m + \max_a |W_g(a)|$. -/
theorem maxAbsWalsh_dobbertinStep {m : ℕ} (hm : 1 ≤ m) {g : BoolFun m}
    (hg : BooleanFunction.IsZModBalanced g) :
    maxAbsWalsh (dobbertinStep g) = 2 ^ m + maxAbsWalsh g := by
  have hg0 : walshTransform g 0 = 0 := (isZModBalanced_iff_walshTransform_zero g).mp hg
  have hpow : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; rfl
  refine le_antisymm ?_ ?_
  · rw [maxAbsWalsh_def]
    refine Finset.sup'_le _ _ fun w _ ↦ ?_
    rw [walshTransform_dobbertinStep]
    let a : Fin m → ZMod 2 := fun i ↦ w ⟨i.1, by omega⟩
    let b : Fin m → ZMod 2 := fun i ↦ w ⟨m + i.1, by omega⟩
    change (if a = 0 then walshTransform g 0
      else walshTransform g a + (2 : ℤ) ^ m * zmod2SignInt (dotProduct b a)).natAbs ≤
        2 ^ m + maxAbsWalsh g
    by_cases ha0 : a = 0
    · simp [ha0, hg0]
    · simp only [ha0, ↓reduceIte]
      have hle : (walshTransform g a).natAbs ≤ maxAbsWalsh g :=
        natAbs_walshTransform_le_maxAbsWalsh g a
      have hsign : (zmod2SignInt (dotProduct b a)).natAbs = 1 := by
        rcases zmod2_eq_zero_or_one (dotProduct b a) with h | h <;> simp [h]
      have hterm : ((2 : ℤ) ^ m * zmod2SignInt (dotProduct b a)).natAbs = 2 ^ m := by
        rw [Int.natAbs_mul, hsign, mul_one, hpow, Int.natAbs_natCast]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [hterm]
      omega
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : Fin m → ZMod 2 ↦ (walshTransform g a).natAbs)
    rw [← maxAbsWalsh_def] at ha₀
    have hpos : 0 < maxAbsWalsh g := by
      have hsq := two_pow_le_maxAbsWalsh_sq g
      have : 0 < 2 ^ m := by positivity
      nlinarith
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0; subst h0; simp [hg0] at ha₀; omega
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha₀_ne
    have hai₀ : a₀ i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (a₀ i₀) with h0 | h1
      · exact False.elim (hi₀ h0)
      · exact h1
    let b₀ : Fin m → ZMod 2 := if 0 ≤ walshTransform g a₀ then 0 else Pi.single i₀ 1
    let w₀ : Fin (2 * m) → ZMod 2 := (splitFinTwoMulEquiv m).symm (a₀, b₀)
    have hleft : (fun i : Fin m ↦ w₀ ⟨i.1, by omega⟩) = a₀ :=
      congrArg Prod.fst ((splitFinTwoMulEquiv m).apply_symm_apply (a₀, b₀))
    have hright : (fun i : Fin m ↦ w₀ ⟨m + i.1, by omega⟩) = b₀ :=
      congrArg Prod.snd ((splitFinTwoMulEquiv m).apply_symm_apply (a₀, b₀))
    have hle_max : (walshTransform (dobbertinStep g) w₀).natAbs ≤
        maxAbsWalsh (dobbertinStep g) :=
      natAbs_walshTransform_le_maxAbsWalsh (dobbertinStep g) w₀
    rw [walshTransform_dobbertinStep] at hle_max
    dsimp only at hle_max
    simp only [hleft, hright, ha₀_ne, ↓reduceIte, hpow] at hle_max
    rw [ha₀]
    by_cases hw : 0 ≤ walshTransform g a₀
    · have hb₀ : dotProduct b₀ a₀ = 0 := by simp [b₀, hw]
      rw [hb₀, zmod2SignInt_zero, mul_one] at hle_max
      omega
    · have hb₀ : dotProduct b₀ a₀ = 1 := by simp [b₀, hw, hai₀]
      rw [hb₀, zmod2SignInt_one, mul_neg_one] at hle_max
      omega

/-- **Dobbertin's nonlinearity recursion for `dobbertinStep`**: if $m \ge 1$ and $g \in B_m$ is
balanced, then
$\mathrm{nl}(\mathrm{dobbertinStep}(g)) = 2^{2m - 1} - 2^m + \mathrm{nl}(g)$. -/
theorem reedMullerNonlinearity_dobbertinStep {m : ℕ} (hm : 1 ≤ m) {g : BoolFun m}
    (hg : BooleanFunction.IsZModBalanced g) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 (dobbertinStep g) =
      2 ^ (2 * m - 1) - 2 ^ m + ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g := by
  have hrel2m := two_mul_reedMullerNonlinearity_add_maxAbsWalsh (dobbertinStep g)
  have hrelm := two_mul_reedMullerNonlinearity_add_maxAbsWalsh g
  have hmax := maxAbsWalsh_dobbertinStep hm hg
  have hpow2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * m by omega), pow_succ']
  have hle_pow : 2 ^ m ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### 2. Maximum balanced nonlinearity $NLB_n$ and the general balanced upper bound -/

/-- For every $n \ge 1$, there exists a balanced $n$-variable Boolean function (for instance the
first coordinate projection $x \mapsto x_0$). -/
theorem exists_isZModBalanced {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : BoolFun n, BooleanFunction.IsZModBalanced f := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun x ↦ x i₀, ?_⟩
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_def]
  have hdot : ∀ x : Fin n → ZMod 2,
      zmod2SignInt (x i₀ + dotProduct 0 x) =
        zmod2SignInt (dotProduct (Pi.single i₀ 1) x) := by
    intro x
    rw [zero_dotProduct, add_zero, dotProduct,
      Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]),
      Pi.single_eq_same, one_mul]
  rw [Finset.sum_congr rfl fun x _ ↦ hdot x, sum_zmod2SignInt_dotProduct]
  have hne : (Pi.single i₀ (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := by
    intro h0
    have hval := congrFun h0 i₀
    rw [Pi.single_eq_same, Pi.zero_apply] at hval
    exact one_ne_zero hval
  simp [hne]

/-- The maximum nonlinearity $NLB_n$ of $n$-variable balanced Boolean functions. -/
noncomputable def maxBalancedNonlinearity (n : ℕ) : ℕ :=
  sSup ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
    {f : BoolFun n | BooleanFunction.IsZModBalanced f})

/-- Definitional formula for `maxBalancedNonlinearity`. -/
theorem maxBalancedNonlinearity_def (n : ℕ) :
    maxBalancedNonlinearity n =
      sSup ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
        {f : BoolFun n | BooleanFunction.IsZModBalanced f}) := by rfl

/-- Every balanced $n$-variable Boolean function has nonlinearity at most
`maxBalancedNonlinearity n`. -/
theorem reedMullerNonlinearity_le_maxBalancedNonlinearity {n : ℕ} {f : BoolFun n}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ maxBalancedNonlinearity n := by
  rw [maxBalancedNonlinearity_def]
  have hbdd : BddAbove ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
      {g : BoolFun n | BooleanFunction.IsZModBalanced g}) :=
    ((Set.toFinite _).image _).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hf)

/-- Upper bound criterion for `maxBalancedNonlinearity n`. -/
theorem maxBalancedNonlinearity_le {n m : ℕ}
    (hle : ∀ f : BoolFun n, BooleanFunction.IsZModBalanced f →
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ m) :
    maxBalancedNonlinearity n ≤ m := by
  rw [maxBalancedNonlinearity_def]
  by_cases hne :
      ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
        {f : BoolFun n | BooleanFunction.IsZModBalanced f}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hle f hf
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le m

/-- Equivalence characterizing `maxBalancedNonlinearity n = m` for $n \ge 1$. -/
theorem maxBalancedNonlinearity_eq_iff {n m : ℕ} (hn : 1 ≤ n) :
    maxBalancedNonlinearity n = m ↔
      (∀ f : BoolFun n, BooleanFunction.IsZModBalanced f →
        ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ m) ∧
        ∃ f : BoolFun n, BooleanFunction.IsZModBalanced f ∧
          ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = m := by
  constructor
  · intro hm
    refine ⟨fun f hf ↦ hm ▸ reedMullerNonlinearity_le_maxBalancedNonlinearity hf, ?_⟩
    obtain ⟨f₀, hf₀⟩ := exists_isZModBalanced hn
    have hne : ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
        {f : BoolFun n | BooleanFunction.IsZModBalanced f}).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ hf₀⟩
    have hbdd : BddAbove ((ReedMuller.reedMullerNonlinearity (ZMod 2) 1 ·) ''
        {f : BoolFun n | BooleanFunction.IsZModBalanced f}) :=
      ((Set.toFinite _).image _).bddAbove
    obtain ⟨f, hf, hfeq⟩ := Nat.sSup_mem hne hbdd
    exact ⟨f, hf, hfeq.trans hm⟩
  · rintro ⟨hle, f, hf, hfeq⟩
    exact le_antisymm (maxBalancedNonlinearity_le hle)
      (hfeq ▸ reedMullerNonlinearity_le_maxBalancedNonlinearity hf)

/-- For every $m \ge 1$, the relative covering radius of $\mathrm{RM}(1, m)$ inside the set of
$0$-resilient $m$-variable Boolean functions equals $NLB_m$ (Section 1, line 53). -/
theorem coveringRadiusRM_one_isResilient_zero_eq_nlb {m : ℕ} (hm : 1 ≤ m) :
    InformationTheory.relativeCoveringRadius
        (TauCeti.reedMullerCode (ZMod 2) 1 m : Set (BoolFun m))
        {f : BoolFun m | BooleanFunction.IsResilient 0 f} =
      maxBalancedNonlinearity m := by
  obtain ⟨f₀, hf₀⟩ := exists_isZModBalanced hm
  have hne : ({f : BoolFun m | BooleanFunction.IsResilient 0 f}).Nonempty :=
    ⟨f₀, (BooleanFunction.isResilient_zero_iff_isZModBalanced f₀).mpr hf₀⟩
  obtain ⟨fmax, hfmax_bal, hfmax_nl⟩ := ((maxBalancedNonlinearity_eq_iff hm).mp rfl).2
  refine (relativeCoveringRadius_reedMullerCode_one_eq_iff hne).mpr ⟨fun f hf ↦ ?_,
    ⟨fmax, (BooleanFunction.isResilient_zero_iff_isZModBalanced fmax).mpr hfmax_bal, hfmax_nl⟩⟩
  exact reedMullerNonlinearity_le_maxBalancedNonlinearity
    ((BooleanFunction.isResilient_zero_iff_isZModBalanced f).mp hf)

private lemma zmod2SignInt_add_eq_mod_four (a b : ZMod 2) :
    zmod2SignInt (a + b) =
      zmod2SignInt b - 2 * (if a = 1 then (1 : ℤ) else 0) +
        4 * (if a = 1 ∧ b = 1 then (1 : ℤ) else 0) := by
  simp only [zmod2SignInt_def]
  fin_cases a <;> fin_cases b <;> decide

private lemma four_dvd_maxAbsWalsh_of_even_hammingNorm {n : ℕ} (hn : 2 ≤ n)
    {f : BoolFun n} (hf : Even (hammingNorm f)) : 4 ∣ maxAbsWalsh f := by
  have hwt_dvd : (2 : ℤ) ∣ (hammingNorm f : ℤ) :=
    Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hf)
  have hpow4 : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
      norm_num
    exact ⟨(2 : ℤ) ^ (n - 2), this⟩
  have hwalsh_dvd : ∀ ω : Fin n → ZMod 2, (4 : ℤ) ∣ walshTransform f ω := by
    intro ω
    rw [walshTransform_def]
    simp_rw [zmod2SignInt_add_eq_mod_four]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_zmod2SignInt_dotProduct,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_wt : (∑ x : Fin n → ZMod 2, (if f x = 1 then (1 : ℤ) else 0)) =
        (hammingNorm f : ℤ) := by
      rw [← card_boolSupp_eq_hammingNorm, boolSupp_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
    rw [hsum_wt]
    rcases hwt_dvd with ⟨m, hm⟩
    have h1 : (4 : ℤ) ∣ (if ω = 0 then (2 : ℤ) ^ n else 0) := by
      by_cases hω : ω = 0 <;> simp [hω, hpow4]
    have h2 : (4 : ℤ) ∣ 2 * (hammingNorm f : ℤ) := ⟨m, by linarith⟩
    have h3 : (4 : ℤ) ∣ 4 * ∑ x : Fin n → ZMod 2,
        (if f x = 1 ∧ dotProduct ω x = 1 then (1 : ℤ) else 0) := dvd_mul_right _ _
    exact (dvd_sub h1 h2).add h3
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ω : Fin n → ZMod 2 ↦ (walshTransform f ω).natAbs)
  rw [← maxAbsWalsh_def] at hω₀
  obtain ⟨k, hk⟩ := hwalsh_dvd ω₀
  have hnat : (walshTransform f ω₀).natAbs = 4 * k.natAbs := by
    rw [hk, Int.natAbs_mul]; rfl
  exact ⟨k.natAbs, by omega⟩

private lemma even_reedMullerNonlinearity_of_even_hammingNorm_local {n : ℕ} (hn : 2 ≤ n)
    {f : BoolFun n} (hf : Even (hammingNorm f)) :
    Even (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f) := by
  have hpow4 : 4 ∣ 2 ^ n := by
    have : 2 ^ n = 4 * 2 ^ (n - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
      norm_num
    exact ⟨2 ^ (n - 2), this⟩
  have hmax4 := four_dvd_maxAbsWalsh_of_even_hammingNorm hn hf
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  rcases hmax4 with ⟨a, ha⟩
  rcases hpow4 with ⟨b, hb⟩
  rw [even_iff_two_dvd]
  exact ⟨b - a, by omega⟩

/-- Every balanced $2k$-variable Boolean function ($k \ge 2$) satisfies the upper bound
$\mathrm{nl}(f) \le 2^{2k - 1} - 2^{k - 1} - 2$ (Section 1, line 41; note that for $k = 1$,
$NLB_2 = 0$ equals the truncated natural subtraction $2^1 - 2^0 - 2$, whereas over $\mathbb{Z}$
the expression $2^1 - 2^0 - 2$ evaluates to $-1 < 0$). -/
theorem reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced {k : ℕ} (hk : 2 ≤ k)
    {f : BoolFun (2 * k)} (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1) - 2 := by
  have hle := reedMullerNonlinearity_le_of_even (k := k) (by omega) f
  have hne : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≠ 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
    intro heq
    have hbent : BooleanFunction.IsZModBent f :=
      (isZModBent_two_mul_iff_reedMullerNonlinearity_eq (by omega) f).mpr heq
    exact not_isZModBalanced_of_isZModBent hbent hf
  have heven_wt : Even (hammingNorm f) := by
    rw [(isZModBalanced_iff_hammingNorm (by omega) f).mp hf]
    have hexp : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [hexp, pow_succ']
    exact even_two_mul _
  have heven_nl := even_reedMullerNonlinearity_of_even_hammingNorm_local (by omega) heven_wt
  have heven_bd : Even (2 ^ (2 * k - 1) - 2 ^ (k - 1)) := by
    have h1 : Even (2 ^ (2 * k - 1)) := by
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']; exact even_two_mul _
    have h2 : Even (2 ^ (k - 1)) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact even_two_mul _
    exact h1.tsub h2
  rcases heven_nl with ⟨a, ha⟩
  rcases heven_bd with ⟨b, hb⟩
  omega

/-! ### 3. Explicit balanced witnesses in $n = 1, 2, 3, 4, 6, 8$ and Dobbertin recursions -/

/-- The explicit $1$-variable balanced coordinate Boolean function $x \mapsto x_0$ with
nonlinearity $0$. -/
def balancedOneWitness : BoolFun 1 := fun x ↦ x 0

/-- Definitional formula for `balancedOneWitness`. -/
theorem balancedOneWitness_def : balancedOneWitness = (fun x : Fin 1 → ZMod 2 ↦ x 0) := by rfl

/-- `balancedOneWitness` is balanced. -/
theorem isZModBalanced_balancedOneWitness : BooleanFunction.IsZModBalanced balancedOneWitness := by
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_def]
  simp only [zmod2SignInt_def, balancedOneWitness]
  decide

/-- `balancedOneWitness` has Walsh peak `2`. -/
theorem maxAbsWalsh_balancedOneWitness : maxAbsWalsh balancedOneWitness = 2 := by
  rw [maxAbsWalsh_def]
  simp only [walshTransform_def, zmod2SignInt_def, balancedOneWitness]
  decide

/-- `balancedOneWitness` has nonlinearity `0`. -/
theorem reedMullerNonlinearity_balancedOneWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedOneWitness = 0 := by
  have h := two_mul_reedMullerNonlinearity_add_maxAbsWalsh balancedOneWitness
  rw [maxAbsWalsh_balancedOneWitness] at h; omega

/-- The maximum nonlinearity of balanced $1$-variable Boolean functions is $NLB_1 = 0$. -/
theorem maxBalancedNonlinearity_one_eq_zero : maxBalancedNonlinearity 1 = 0 := by
  refine (maxBalancedNonlinearity_eq_iff (by decide)).mpr ⟨fun f _ ↦ ?_,
    ⟨balancedOneWitness, isZModBalanced_balancedOneWitness,
      reedMullerNonlinearity_balancedOneWitness⟩⟩
  have hsq := two_pow_le_maxAbsWalsh_sq f
  have hge2 : 2 ≤ maxAbsWalsh f := by nlinarith
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  omega

/-- The explicit $2$-variable balanced coordinate Boolean function $x \mapsto x_0$ with
nonlinearity $0$. -/
def balancedTwoWitness : BoolFun 2 := fun x ↦ x 0

/-- Definitional formula for `balancedTwoWitness`. -/
theorem balancedTwoWitness_def : balancedTwoWitness = (fun x : Fin 2 → ZMod 2 ↦ x 0) := by rfl

/-- `balancedTwoWitness` is balanced. -/
theorem isZModBalanced_balancedTwoWitness : BooleanFunction.IsZModBalanced balancedTwoWitness := by
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_def]
  simp only [zmod2SignInt_def, balancedTwoWitness]
  decide

/-- `balancedTwoWitness` has Walsh peak `4`. -/
theorem maxAbsWalsh_balancedTwoWitness : maxAbsWalsh balancedTwoWitness = 4 := by
  rw [maxAbsWalsh_def]
  simp only [walshTransform_def, zmod2SignInt_def, balancedTwoWitness]
  decide

/-- `balancedTwoWitness` has nonlinearity `0`. -/
theorem reedMullerNonlinearity_balancedTwoWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedTwoWitness = 0 := by
  have h := two_mul_reedMullerNonlinearity_add_maxAbsWalsh balancedTwoWitness
  rw [maxAbsWalsh_balancedTwoWitness] at h; omega

/-- The maximum nonlinearity of balanced $2$-variable Boolean functions is $NLB_2 = 0$. -/
theorem maxBalancedNonlinearity_two_eq_zero : maxBalancedNonlinearity 2 = 0 := by
  refine (maxBalancedNonlinearity_eq_iff (by decide)).mpr ⟨fun f hf ↦ ?_,
    ⟨balancedTwoWitness, isZModBalanced_balancedTwoWitness,
      reedMullerNonlinearity_balancedTwoWitness⟩⟩
  have hle1 : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 1 := by
    simpa using reedMullerNonlinearity_le_of_even (k := 1) (by decide) f
  have hne1 : ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≠ 1 := by
    intro h1
    have hbent : BooleanFunction.IsZModBent f :=
      (isZModBent_two_mul_iff_reedMullerNonlinearity_eq (k := 1) (by decide) f).mpr
        (by simpa using h1)
    exact not_isZModBalanced_of_isZModBent hbent hf
  omega

/-- Dobbertin's conjectured recursion holds with equality at $n = 1$:
$NLB_2 = 2^{2 \cdot 1 - 1} - 2^1 + NLB_1$. -/
theorem dobbertin_recursion_one :
    maxBalancedNonlinearity 2 = 2 ^ (2 * 1 - 1) - 2 ^ 1 + maxBalancedNonlinearity 1 := by
  rw [maxBalancedNonlinearity_two_eq_zero, maxBalancedNonlinearity_one_eq_zero]
  decide

/-- Over $\mathbb{Z}$, at $k = 1$ the formula $2^{2k - 1} - 2^{k - 1} - 2$ evaluates to $-1 < 0 =
NLB_2$, clarifying why $k \ge 2$ is required in the signed balanced bound (Section 1, line 41). -/
theorem maxBalancedNonlinearity_two_gt_int_bound :
    ((2 : ℤ) ^ (2 * 1 - 1) - (2 : ℤ) ^ (1 - 1) - 2) < (maxBalancedNonlinearity 2 : ℤ) := by
  rw [maxBalancedNonlinearity_two_eq_zero]
  decide

/-- Over $\mathbb{Z}$, the signed upper bound $2^{2k - 1} - 2^{k - 1} - 2$ fails at $k = 1$,
witnessed by `balancedTwoWitness`. -/
theorem not_forall_ge_one_reedMullerNonlinearity_le_signed_bound :
    ¬ (∀ (k : ℕ) (f : BoolFun (2 * k)), 1 ≤ k → BooleanFunction.IsZModBalanced f →
      (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f : ℤ) ≤
        (2 : ℤ) ^ (2 * k - 1) - (2 : ℤ) ^ (k - 1) - 2) := by
  intro hall
  have hle := hall 1 balancedTwoWitness (by decide) isZModBalanced_balancedTwoWitness
  rw [reedMullerNonlinearity_balancedTwoWitness] at hle
  norm_num at hle

/-- The explicit $3$-variable balanced Boolean function $x \mapsto x_0 x_1 + x_2$, achieving the
maximum balanced $3$-variable nonlinearity $2$. -/
def balancedThreeWitness : BoolFun 3 := fun x ↦ x 0 * x 1 + x 2

/-- Definitional formula for `balancedThreeWitness`. -/
theorem balancedThreeWitness_def :
    balancedThreeWitness = (fun x : Fin 3 → ZMod 2 ↦ x 0 * x 1 + x 2) := by rfl

/-- `balancedThreeWitness` is balanced. -/
theorem isZModBalanced_balancedThreeWitness :
    BooleanFunction.IsZModBalanced balancedThreeWitness := by
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_def]
  simp only [zmod2SignInt_def, balancedThreeWitness]
  decide

/-- `balancedThreeWitness` has Walsh peak `4`. -/
theorem maxAbsWalsh_balancedThreeWitness : maxAbsWalsh balancedThreeWitness = 4 := by
  rw [maxAbsWalsh_def]
  simp only [walshTransform_def, zmod2SignInt_def, balancedThreeWitness]
  decide

/-- `balancedThreeWitness` has nonlinearity `2`. -/
theorem reedMullerNonlinearity_balancedThreeWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedThreeWitness = 2 := by
  have h := two_mul_reedMullerNonlinearity_add_maxAbsWalsh balancedThreeWitness
  rw [maxAbsWalsh_balancedThreeWitness] at h; omega

/-- Every balanced $3$-variable Boolean function $f \in B_3$ satisfies $\mathrm{nl}(f) \le 2$. -/
theorem reedMullerNonlinearity_le_two_of_isZModBalanced_three {f : BoolFun 3}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 := by
  have heven : Even (hammingNorm f) := by
    rw [(isZModBalanced_iff_hammingNorm (by decide) f).mp hf]; decide
  have h4 := four_dvd_maxAbsWalsh_of_even_hammingNorm (by decide) heven
  have hsq := two_pow_le_maxAbsWalsh_sq f
  have hge4 : 4 ≤ maxAbsWalsh f := by
    rcases h4 with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by nlinarith
    omega
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  omega

/-- The maximum nonlinearity of balanced $3$-variable Boolean functions is $NLB_3 = 2$. -/
theorem maxBalancedNonlinearity_three_eq_two : maxBalancedNonlinearity 3 = 2 :=
  (maxBalancedNonlinearity_eq_iff (by decide)).mpr
    ⟨fun _ hf ↦ reedMullerNonlinearity_le_two_of_isZModBalanced_three hf,
      ⟨balancedThreeWitness, isZModBalanced_balancedThreeWitness,
        reedMullerNonlinearity_balancedThreeWitness⟩⟩

/-- The explicit $4$-variable balanced Boolean function obtained by applying `dobbertinStep` to
`balancedTwoWitness`, achieving the maximum balanced $4$-variable nonlinearity $4$. -/
def balancedFourWitness : BoolFun 4 := dobbertinStep balancedTwoWitness

/-- Definitional formula for `balancedFourWitness`. -/
theorem balancedFourWitness_def : balancedFourWitness = dobbertinStep balancedTwoWitness := by rfl

/-- `balancedFourWitness` is balanced. -/
theorem isZModBalanced_balancedFourWitness : BooleanFunction.IsZModBalanced balancedFourWitness :=
  isZModBalanced_dobbertinStep (by decide) isZModBalanced_balancedTwoWitness

/-- `balancedFourWitness` has Walsh peak `8`. -/
theorem maxAbsWalsh_balancedFourWitness : maxAbsWalsh balancedFourWitness = 8 := by
  rw [balancedFourWitness_def,
    maxAbsWalsh_dobbertinStep (by decide) isZModBalanced_balancedTwoWitness,
    maxAbsWalsh_balancedTwoWitness]
  rfl

/-- `balancedFourWitness` has nonlinearity `4`. -/
theorem reedMullerNonlinearity_balancedFourWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedFourWitness = 4 := by
  rw [balancedFourWitness_def,
    reedMullerNonlinearity_dobbertinStep (by decide) isZModBalanced_balancedTwoWitness,
    reedMullerNonlinearity_balancedTwoWitness]
  rfl

/-- Every balanced $4$-variable Boolean function $f \in B_4$ satisfies $\mathrm{nl}(f) \le 4$. -/
theorem reedMullerNonlinearity_le_four_of_isZModBalanced_four {f : BoolFun 4}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 4 := by
  simpa using reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced (k := 2) (by decide) hf

/-- The maximum nonlinearity of balanced $4$-variable Boolean functions is $NLB_4 = 4$. -/
theorem maxBalancedNonlinearity_four_eq_four : maxBalancedNonlinearity 4 = 4 :=
  (maxBalancedNonlinearity_eq_iff (by decide)).mpr
    ⟨fun _ hf ↦ reedMullerNonlinearity_le_four_of_isZModBalanced_four hf,
      ⟨balancedFourWitness, isZModBalanced_balancedFourWitness,
        reedMullerNonlinearity_balancedFourWitness⟩⟩

/-- Dobbertin's conjectured recursion holds with equality at $n = 2$:
$NLB_4 = 2^{2 \cdot 2 - 1} - 2^2 + NLB_2$. -/
theorem dobbertin_recursion_two :
    maxBalancedNonlinearity 4 = 2 ^ (2 * 2 - 1) - 2 ^ 2 + maxBalancedNonlinearity 2 := by
  rw [maxBalancedNonlinearity_four_eq_four, maxBalancedNonlinearity_two_eq_zero]
  decide

/-- The explicit $6$-variable balanced Boolean function obtained by applying `dobbertinStep` to
`balancedThreeWitness`, achieving Walsh peak $12$ and maximum balanced $6$-variable nonlinearity
$26$. -/
def balancedSixWitness : BoolFun 6 := dobbertinStep balancedThreeWitness

/-- Definitional formula for `balancedSixWitness`. -/
theorem balancedSixWitness_def :
    balancedSixWitness = dobbertinStep balancedThreeWitness := by rfl

/-- `balancedSixWitness` is balanced. -/
theorem isZModBalanced_balancedSixWitness :
    BooleanFunction.IsZModBalanced balancedSixWitness :=
  isZModBalanced_dobbertinStep (by decide) isZModBalanced_balancedThreeWitness

/-- `balancedSixWitness` has Walsh peak `12`. -/
theorem maxAbsWalsh_balancedSixWitness : maxAbsWalsh balancedSixWitness = 12 := by
  rw [balancedSixWitness_def,
    maxAbsWalsh_dobbertinStep (by decide) isZModBalanced_balancedThreeWitness,
    maxAbsWalsh_balancedThreeWitness]
  rfl

/-- `balancedSixWitness` has nonlinearity `26`. -/
theorem reedMullerNonlinearity_balancedSixWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedSixWitness = 26 := by
  rw [balancedSixWitness_def,
    reedMullerNonlinearity_dobbertinStep (by decide) isZModBalanced_balancedThreeWitness,
    reedMullerNonlinearity_balancedThreeWitness]
  rfl

/-- Every balanced $6$-variable Boolean function $f \in B_6$ satisfies $\mathrm{nl}(f) \le 26$. -/
theorem reedMullerNonlinearity_le_26_of_isZModBalanced_six {f : BoolFun 6}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 26 := by
  simpa using reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced (k := 3) (by decide) hf

/-- The maximum nonlinearity of balanced $6$-variable Boolean functions is $NLB_6 = 26$. -/
theorem maxBalancedNonlinearity_six_eq_26 : maxBalancedNonlinearity 6 = 26 :=
  (maxBalancedNonlinearity_eq_iff (by decide)).mpr
    ⟨fun _ hf ↦ reedMullerNonlinearity_le_26_of_isZModBalanced_six hf,
      ⟨balancedSixWitness, isZModBalanced_balancedSixWitness,
        reedMullerNonlinearity_balancedSixWitness⟩⟩

/-- Dobbertin's conjectured recursion holds with equality at $n = 3$:
$NLB_6 = 2^{2 \cdot 3 - 1} - 2^3 + NLB_3$. -/
theorem dobbertin_recursion_three :
    maxBalancedNonlinearity 6 = 2 ^ (2 * 3 - 1) - 2 ^ 3 + maxBalancedNonlinearity 3 := by
  rw [maxBalancedNonlinearity_six_eq_26, maxBalancedNonlinearity_three_eq_two]
  decide

/-- Tightness of the balanced upper bound $2^{2k - 1} - 2^{k - 1} - 2$ for $k \in \{2, 3\}$
($2k \in \{4, 6\}$, without natural-number subtraction truncation; see
`maxBalancedNonlinearity_two_gt_int_bound` for $k = 1$; Section 1, line 41). -/
theorem reedMullerNonlinearity_bound_tight_two_three :
    ∀ k ∈ ({2, 3} : Finset ℕ),
      maxBalancedNonlinearity (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) - 2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [maxBalancedNonlinearity_four_eq_four]; decide
  · rw [maxBalancedNonlinearity_six_eq_26]; decide

/-- Integer-valued form of tightness of the balanced upper bound $2^{2k - 1} - 2^{k - 1} - 2$
for $k \in \{2, 3\}$. -/
theorem reedMullerNonlinearity_bound_tight_two_three_int :
    ∀ k ∈ ({2, 3} : Finset ℕ),
      (maxBalancedNonlinearity (2 * k) : ℤ) =
        (2 : ℤ) ^ (2 * k - 1) - (2 : ℤ) ^ (k - 1) - 2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [maxBalancedNonlinearity_four_eq_four]; decide
  · rw [maxBalancedNonlinearity_six_eq_26]; decide

/-- The explicit $8$-variable balanced Boolean function obtained by applying `dobbertinStep` to
`balancedFourWitness`, achieving Walsh peak $24$ and nonlinearity $116$. -/
def balancedEightWitness : BoolFun 8 := dobbertinStep balancedFourWitness

/-- Definitional formula for `balancedEightWitness`. -/
theorem balancedEightWitness_def :
    balancedEightWitness = dobbertinStep balancedFourWitness := by rfl

/-- `balancedEightWitness` is balanced. -/
theorem isZModBalanced_balancedEightWitness :
    BooleanFunction.IsZModBalanced balancedEightWitness :=
  isZModBalanced_dobbertinStep (by decide) isZModBalanced_balancedFourWitness

/-- `balancedEightWitness` has Walsh peak `24`. -/
theorem maxAbsWalsh_balancedEightWitness : maxAbsWalsh balancedEightWitness = 24 := by
  rw [balancedEightWitness_def,
    maxAbsWalsh_dobbertinStep (by decide) isZModBalanced_balancedFourWitness,
    maxAbsWalsh_balancedFourWitness]
  rfl

/-- `balancedEightWitness` has nonlinearity `116`. -/
theorem reedMullerNonlinearity_balancedEightWitness :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 balancedEightWitness = 116 := by
  rw [balancedEightWitness_def,
    reedMullerNonlinearity_dobbertinStep (by decide) isZModBalanced_balancedFourWitness,
    reedMullerNonlinearity_balancedFourWitness]
  rfl

/-- Every balanced $8$-variable Boolean function $f \in B_8$ has even nonlinearity. -/
theorem even_reedMullerNonlinearity_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    Even (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f) := by
  have heven_wt : Even (hammingNorm f) := by
    rw [(isZModBalanced_iff_hammingNorm (by decide) f).mp hf]; decide
  exact even_reedMullerNonlinearity_of_even_hammingNorm_local (by decide) heven_wt

/-- Every balanced $8$-variable Boolean function $f \in B_8$ satisfies $\mathrm{nl}(f) \le 118$. -/
theorem reedMullerNonlinearity_le_118_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 118 := by
  simpa using reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced (k := 4) (by decide) hf

/-- Every balanced $8$-variable Boolean function $f \in B_8$ satisfies either
$\mathrm{nl}(f) \le 116$ or $\mathrm{nl}(f) = 118$. -/
theorem reedMullerNonlinearity_le_116_or_eq_118_of_isZModBalanced_eight {f : BoolFun 8}
    (hf : BooleanFunction.IsZModBalanced f) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 116 ∨
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 118 := by
  have hle118 := reedMullerNonlinearity_le_118_of_isZModBalanced_eight hf
  rcases even_reedMullerNonlinearity_of_isZModBalanced_eight hf with ⟨k, hk⟩
  omega

/-- Dobbertin's lower bound at $n = 4$: $2^{2 \cdot 4 - 1} - 2^4 + NLB_4 \le NLB_8$. -/
theorem dobbertin_recursion_four_ge :
    2 ^ (2 * 4 - 1) - 2 ^ 4 + maxBalancedNonlinearity 4 ≤ maxBalancedNonlinearity 8 := by
  rw [maxBalancedNonlinearity_four_eq_four]
  norm_num
  rw [← reedMullerNonlinearity_balancedEightWitness]
  exact reedMullerNonlinearity_le_maxBalancedNonlinearity isZModBalanced_balancedEightWitness

end Papers.arxiv_2610_17897

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "A Schur--Zassenhaus Theorem
   for Finite Skew Braces", arXiv:2606.29295v2, https://arxiv.org/abs/2606.29295. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.SkewBrace.Subbrace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Counterexample: A $\pi$-Subbrace Not Contained in Any Hall $\pi$-Subbrace

This module formalizes the order-$12$ counterexample from Marco Damele, *A Schur--Zassenhaus
Theorem for Finite Skew Braces* (`arXiv:2606.29295v2`), showing that a $\pi$-sub-skew brace of a
finite skew brace need not be contained in any Hall $\pi$-sub-skew brace. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_29295.S3C2Brace`: the order-$12$ skew left brace $(S_3 \times C_2, +, \cdot)$
  whose additive group is $S_3 \times C_2$ and whose multiplicative group is $S_3 \rtimes C_2$ with
  $C_2$ acting by conjugation by the fixed transposition $s = (0\,1)$.
- `Papers.arxiv_2606_29295.thetaAut`, `Papers.arxiv_2606_29295.lambdaFun_eq_thetaAut`:
  verification of the $\lambda$-automorphism action $\lambda_{(g,i)} = \theta^i$ and skew brace
  distributivity.
- `Papers.arxiv_2606_29295.sylowTwoAddSubgroup`,
  `Papers.arxiv_2606_29295.exists_isSwap_sylowTwoAddSubgroup_of_natCard_eq_four`,
  `Papers.arxiv_2606_29295.mem_sylowTwo_mul_closed_iff`: classification of all Sylow $2$-subgroups
  $P_t$ of $(B, +)$ and characterization that $P_t$ is closed under multiplication iff $t = s$.
- `Papers.arxiv_2606_29295.uniqueSylowTwoSubbrace`,
  `Papers.arxiv_2606_29295.eq_uniqueSylowTwoSubbrace_of_isHallPiSubbrace`: uniqueness of $P_s$ as
  the sole Hall $\{2\}$-subbrace (Sylow $2$-subbrace) of $B$.
- `Papers.arxiv_2606_29295.counterexampleSubbrace`,
  `Papers.arxiv_2606_29295.not_exists_hallPiSubbrace_le`,
  `Papers.arxiv_2606_29295.exists_piSubbrace_not_le_hallPiSubbrace`: the order-$2$
  $\{2\}$-subbrace $A = \{(1, 0), (t, 0)\}$ ($t \ne s$) not contained in any Hall
  $\{2\}$-subbrace.
-/

public section

namespace Papers.arxiv_2606_29295

open PaperLib

private theorem zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

/-! ### 1. The Order-12 Skew Left Brace $B = (S_3 \times C_2, +, \cdot)$ -/

/-- Elements of the order-$12$ skew left brace $B = (S_3 \times C_2, +, \cdot)$, represented as
pairs $(g, i) \in S_3 \times \mathbb{Z}/2\mathbb{Z}$. -/
structure S3C2Brace where
  /-- First coordinate in $S_3 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,3)$. -/
  g : Equiv.Perm (Fin 3)
  /-- Second coordinate in $C_2 = \mathbb{Z}/2\mathbb{Z}$. -/
  i : ZMod 2

namespace S3C2Brace

/-- Extensionality for `S3C2Brace`. -/
@[ext]
theorem ext {x y : S3C2Brace} (hg : x.g = y.g) (hi : x.i = y.i) : x = y := by
  cases x
  cases y
  cases hg
  cases hi
  rfl

/-- Decidable equality on `S3C2Brace`. -/
instance instDecidableEq : DecidableEq S3C2Brace := fun x y ↦
  decidable_of_iff (x.g = y.g ∧ x.i = y.i) ⟨fun h ↦ ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Canonical bijection `S3C2Brace ≃ Equiv.Perm (Fin 3) × ZMod 2`. -/
def equiv : S3C2Brace ≃ Equiv.Perm (Fin 3) × ZMod 2 where
  toFun x := (x.g, x.i)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Definitional equality for `S3C2Brace.equiv`. -/
theorem equiv_def (x : S3C2Brace) : equiv x = (x.g, x.i) := by rfl

/-- Applying `S3C2Brace.equiv` returns the coordinate pair `(x.g, x.i)`. -/
@[simp, grind =]
theorem equiv_apply (x : S3C2Brace) : equiv x = (x.g, x.i) := by rfl

/-- Applying `S3C2Brace.equiv.symm` constructs `⟨p.1, p.2⟩`. -/
@[simp, grind =]
theorem equiv_symm_apply (p : Equiv.Perm (Fin 3) × ZMod 2) : equiv.symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- `Fintype` instance on `S3C2Brace`. -/
instance instFintype : Fintype S3C2Brace := Fintype.ofEquiv _ equiv.symm

/-- `Finite` instance on `S3C2Brace`. -/
instance instFinite : Finite S3C2Brace := Finite.of_equiv _ equiv.symm

/-- `S3C2Brace` is nontrivial (`⟨1, 0⟩ ≠ ⟨1, 1⟩`). -/
instance instNontrivial : Nontrivial S3C2Brace :=
  ⟨⟨⟨1, 0⟩, ⟨1, 1⟩, fun h ↦ by
    have hi : (0 : ZMod 2) = 1 := congrArg i h
    revert hi
    decide⟩⟩

end S3C2Brace

/-- The order of `S3C2Brace` is $12$. -/
theorem natCard_s3C2Brace : Nat.card S3C2Brace = 12 := by
  rw [Nat.card_congr S3C2Brace.equiv, Nat.card_prod, Nat.card_perm, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- The fixed transposition $s = (0\,1) \in S_3$ used in the semidirect product $\cdot$ on
`S3C2Brace`. -/
def swapTransposition : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Definitional equality for `swapTransposition`. -/
theorem swapTransposition_def : swapTransposition = Equiv.swap 0 1 := by rfl

/-- `swapTransposition` is a transposition (`Equiv.Perm.IsSwap`). -/
theorem isSwap_swapTransposition : swapTransposition.IsSwap :=
  ⟨0, 1, by decide, by rfl⟩

/-- `swapTransposition * swapTransposition = 1`. -/
@[simp, grind =]
theorem swapTransposition_mul_self : swapTransposition * swapTransposition = 1 := by
  rw [swapTransposition_def]
  exact Equiv.swap_mul_self 0 1

/-- `swapTransposition⁻¹ = swapTransposition`. -/
@[simp, grind =]
theorem swapTransposition_inv : swapTransposition⁻¹ = swapTransposition := by
  rw [swapTransposition_def]
  exact Equiv.swap_inv 0 1

/-- Conjugation by $s^i$ on $S_3$ for $i \in \mathbb{Z}/2\mathbb{Z}$. -/
def conjByS (i : ZMod 2) (h : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  if i = 0 then h else swapTransposition * h * swapTransposition⁻¹

/-- Definitional equality for `conjByS`. -/
theorem conjByS_def (i : ZMod 2) (h : Equiv.Perm (Fin 3)) :
    conjByS i h = if i = 0 then h else swapTransposition * h * swapTransposition⁻¹ := by
  rfl

/-- `conjByS 0` is the identity on $S_3$. -/
@[simp, grind =]
theorem conjByS_zero (h : Equiv.Perm (Fin 3)) : conjByS 0 h = h := by
  rw [conjByS_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne

/-- `conjByS 1` conjugates by `swapTransposition`. -/
@[simp, grind =]
theorem conjByS_one (h : Equiv.Perm (Fin 3)) :
    conjByS 1 h = swapTransposition * h * swapTransposition⁻¹ := by
  rw [conjByS_def]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)

/-- `conjByS` is an action of $(\mathbb{Z}/2\mathbb{Z}, +)$ on $S_3$. -/
theorem conjByS_add (i j : ZMod 2) (h : Equiv.Perm (Fin 3)) :
    conjByS (i + j) h = conjByS i (conjByS j h) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp [conjByS_zero]
  · simp [conjByS_zero, conjByS_one]
  · simp [conjByS_zero, conjByS_one]
  · rw [h11, conjByS_zero, conjByS_one, conjByS_one, swapTransposition_inv]
    simp only [mul_assoc, swapTransposition_mul_self, mul_one]
    rw [← mul_assoc, swapTransposition_mul_self, one_mul]

/-- `conjByS i` preserves the identity of $S_3$. -/
@[simp, grind =]
theorem conjByS_one_perm (i : ZMod 2) : conjByS i 1 = 1 := by
  rcases zmod2_cases i with rfl | rfl
  · exact conjByS_zero 1
  · rw [conjByS_one, mul_one, mul_inv_cancel]

/-- `conjByS i` is a multiplicative endomorphism of $S_3$. -/
@[simp, grind =]
theorem conjByS_mul (i : ZMod 2) (h₁ h₂ : Equiv.Perm (Fin 3)) :
    conjByS i (h₁ * h₂) = conjByS i h₁ * conjByS i h₂ := by
  rcases zmod2_cases i with rfl | rfl
  · simp [conjByS_zero]
  · simp only [conjByS_one]; group

/-- `conjByS (-i)` equals `conjByS i` since $-i = i$ in $\mathbb{Z}/2\mathbb{Z}$. -/
@[grind =]
theorem conjByS_neg (i : ZMod 2) (h : Equiv.Perm (Fin 3)) : conjByS (-i) h = conjByS i h := by
  have hn1 : -(1 : ZMod 2) = 1 := by decide
  rcases zmod2_cases i with rfl | rfl
  · simp [conjByS_zero]
  · rw [hn1]

/-- Explicit power formula `conjByS i h = s^i * h * (s^i)⁻¹` matching the paper's definition. -/
theorem conjByS_eq_pow (i : ZMod 2) (h : Equiv.Perm (Fin 3)) :
    conjByS i h = swapTransposition ^ i.val * h * (swapTransposition ^ i.val)⁻¹ := by
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_cases i with rfl | rfl
  · rw [conjByS_zero, hv0, pow_zero, one_mul, inv_one, mul_one]
  · rw [conjByS_one, hv1, pow_one]

namespace S3C2Brace

/-- Direct-product additive group structure $(S_3 \times C_2, +)$ on `S3C2Brace` (denoted $\cdot$ in
the paper). -/
instance instAddGroup : AddGroup S3C2Brace where
  zero := ⟨1, 0⟩
  add x y := ⟨x.g * y.g, x.i + y.i⟩
  neg x := ⟨x.g⁻¹, -x.i⟩
  sub x y := ⟨x.g * y.g⁻¹, x.i - y.i⟩
  nsmul n x := ⟨x.g ^ n, n • x.i⟩
  zsmul n x := ⟨x.g ^ n, n • x.i⟩
  add_assoc x y z := ext (mul_assoc x.g y.g z.g) (add_assoc x.i y.i z.i)
  zero_add x := ext (one_mul x.g) (zero_add x.i)
  add_zero x := ext (mul_one x.g) (add_zero x.i)
  neg_add_cancel x := ext (inv_mul_cancel x.g) (neg_add_cancel x.i)
  sub_eq_add_neg x y := ext rfl (sub_eq_add_neg x.i y.i)
  nsmul_zero x := ext (pow_zero x.g) (zero_nsmul x.i)
  nsmul_succ n x := ext (pow_succ x.g n) (succ_nsmul x.i n)
  zsmul_zero' x := ext (zpow_zero x.g) (zero_zsmul x.i)
  zsmul_succ' n x := ext
    (by
      change x.g ^ (n + 1 : ℤ) = x.g ^ (n : ℤ) * x.g
      rw [← Int.natCast_add_one, zpow_natCast, zpow_natCast, pow_succ])
    (SubNegMonoid.zsmul_succ' n x.i)
  zsmul_neg' n x := ext
    (by
      change x.g ^ Int.negSucc n = (x.g ^ ((n + 1 : ℕ) : ℤ))⁻¹
      rw [zpow_negSucc, zpow_natCast])
    (SubNegMonoid.zsmul_neg' n x.i)

/-- Semidirect-product multiplicative group structure $(S_3 \rtimes C_2, \cdot)$ on `S3C2Brace`
(denoted $\circ$ in the paper). -/
instance instGroup : Group S3C2Brace where
  one := ⟨1, 0⟩
  mul x y := ⟨x.g * conjByS x.i y.g, x.i + y.i⟩
  inv x := ⟨conjByS x.i x.g⁻¹, -x.i⟩
  mul_assoc x y z := ext
    (by
      change (x.g * conjByS x.i y.g) * conjByS (x.i + y.i) z.g =
        x.g * conjByS x.i (y.g * conjByS y.i z.g)
      rw [mul_assoc, conjByS_add, conjByS_mul])
    (add_assoc x.i y.i z.i)
  one_mul x := ext
    (by
      change (1 : Equiv.Perm (Fin 3)) * conjByS 0 x.g = x.g
      rw [one_mul, conjByS_zero])
    (zero_add x.i)
  mul_one x := ext
    (by
      change x.g * conjByS x.i 1 = x.g
      rw [conjByS_one_perm, mul_one])
    (add_zero x.i)
  inv_mul_cancel x := ext
    (by
      change conjByS x.i x.g⁻¹ * conjByS (-x.i) x.g = 1
      rw [conjByS_neg, ← conjByS_mul, inv_mul_cancel, conjByS_one_perm])
    (neg_add_cancel x.i)

/-- First coordinate of `0 : S3C2Brace`. -/
@[simp, grind =]
theorem g_zero : (0 : S3C2Brace).g = 1 := by rfl

/-- Second coordinate of `0 : S3C2Brace`. -/
@[simp, grind =]
theorem i_zero : (0 : S3C2Brace).i = 0 := by rfl

/-- First coordinate of `1 : S3C2Brace`. -/
@[grind =]
theorem g_one : (1 : S3C2Brace).g = 1 := by rfl

/-- Second coordinate of `1 : S3C2Brace`. -/
@[grind =]
theorem i_one : (1 : S3C2Brace).i = 0 := by rfl

/-- First coordinate of `x + y` in `S3C2Brace`. -/
@[simp, grind =]
theorem g_add (x y : S3C2Brace) : (x + y).g = x.g * y.g := by rfl

/-- Second coordinate of `x + y` in `S3C2Brace`. -/
@[simp, grind =]
theorem i_add (x y : S3C2Brace) : (x + y).i = x.i + y.i := by rfl

/-- First coordinate of `-x` in `S3C2Brace`. -/
@[simp, grind =]
theorem g_neg (x : S3C2Brace) : (-x).g = x.g⁻¹ := by rfl

/-- Second coordinate of `-x` in `S3C2Brace`. -/
@[simp, grind =]
theorem i_neg (x : S3C2Brace) : (-x).i = -x.i := by rfl

/-- First coordinate of `x - y` in `S3C2Brace`. -/
@[simp, grind =]
theorem g_sub (x y : S3C2Brace) : (x - y).g = x.g * y.g⁻¹ := by rfl

/-- Second coordinate of `x - y` in `S3C2Brace`. -/
@[simp, grind =]
theorem i_sub (x y : S3C2Brace) : (x - y).i = x.i - y.i := by rfl

/-- First coordinate of `x * y` in `S3C2Brace`. -/
@[simp, grind =]
theorem g_mul (x y : S3C2Brace) : (x * y).g = x.g * conjByS x.i y.g := by rfl

/-- Second coordinate of `x * y` in `S3C2Brace`. -/
@[simp, grind =]
theorem i_mul (x y : S3C2Brace) : (x * y).i = x.i + y.i := by rfl

/-- First coordinate of `x⁻¹` in `S3C2Brace`. -/
@[simp, grind =]
theorem g_inv (x : S3C2Brace) : x⁻¹.g = conjByS x.i x.g⁻¹ := by rfl

/-- Second coordinate of `x⁻¹` in `S3C2Brace`. -/
@[simp, grind =]
theorem i_inv (x : S3C2Brace) : x⁻¹.i = -x.i := by rfl

end S3C2Brace

/-- The additive automorphism $\theta \in \mathrm{Aut}(B, +)$ given by
$\theta(h, j) = (s h s^{-1}, j)$. -/
def thetaAut : AddAut S3C2Brace where
  toFun y := ⟨swapTransposition * y.g * swapTransposition⁻¹, y.i⟩
  invFun y := ⟨swapTransposition⁻¹ * y.g * swapTransposition, y.i⟩
  left_inv y := S3C2Brace.ext (by dsimp; group) rfl
  right_inv y := S3C2Brace.ext (by dsimp; group) rfl
  map_add' y z := S3C2Brace.ext (by simp only [S3C2Brace.g_add]; group) rfl

/-- Definitional equality for `thetaAut`. -/
theorem thetaAut_def (y : S3C2Brace) :
    thetaAut y = ⟨swapTransposition * y.g * swapTransposition⁻¹, y.i⟩ := by
  rfl

/-- Evaluation of `thetaAut`. -/
@[simp, grind =]
theorem thetaAut_apply (y : S3C2Brace) :
    thetaAut y = ⟨swapTransposition * y.g * swapTransposition⁻¹, y.i⟩ := by
  rfl

/-- Evaluation of `thetaAut.symm`. -/
@[simp, grind =]
theorem thetaAut_symm_apply (y : S3C2Brace) :
    thetaAut.symm y = ⟨swapTransposition⁻¹ * y.g * swapTransposition, y.i⟩ := by
  rfl

/-- `thetaAut` has order dividing $2$: `thetaAut + thetaAut = 0` in `AddAut S3C2Brace`. -/
theorem thetaAut_add_self : thetaAut + thetaAut = 0 := by
  refine AddEquiv.ext fun y ↦ S3C2Brace.ext ?_ rfl
  change (thetaAut (thetaAut y)).g = y.g
  rw [thetaAut_apply, thetaAut_apply, swapTransposition_inv]
  simp only [mul_assoc, swapTransposition_mul_self, mul_one]
  rw [← mul_assoc, swapTransposition_mul_self, one_mul]

private def thetaPow (i : ZMod 2) : AddAut S3C2Brace :=
  if i = 0 then 0 else thetaAut

private theorem thetaPow_zero : thetaPow 0 = 0 := by
  rw [thetaPow]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne

private theorem thetaPow_one : thetaPow 1 = thetaAut := by
  rw [thetaPow]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)

private theorem thetaPow_apply (i : ZMod 2) (y : S3C2Brace) :
    thetaPow i y = ⟨conjByS i y.g, y.i⟩ := by
  rcases zmod2_cases i with rfl | rfl
  · rw [thetaPow_zero, conjByS_zero]; rfl
  · rw [thetaPow_one, conjByS_one, thetaAut_apply]

private theorem neg_add_mul_eq_thetaPow (x y : S3C2Brace) : -x + x * y = thetaPow x.i y := by
  rw [thetaPow_apply]
  exact S3C2Brace.ext
    (by simp only [S3C2Brace.g_add, S3C2Brace.g_neg, S3C2Brace.g_mul, inv_mul_cancel_left])
    (by simp only [S3C2Brace.i_add, S3C2Brace.i_neg, S3C2Brace.i_mul, neg_add_cancel_left])

private theorem thetaPow_add (i j : ZMod 2) : thetaPow (i + j) = thetaPow i + thetaPow j := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp [thetaPow_zero]
  · simp [thetaPow_zero, thetaPow_one]
  · simp [thetaPow_zero, thetaPow_one]
  · rw [h11, thetaPow_zero, thetaPow_one, thetaAut_add_self]

/-- Verification that $(B, +, \cdot)$ satisfies the skew left brace law via the $\lambda$-action
homomorphism $\lambda_{(g,i)} = \theta^i$. -/
instance instSkewLeftBraceS3C2Brace : SkewLeftBrace S3C2Brace where
  mul_add a b c := by
    have hmul : ∀ x y : S3C2Brace, x * y = x + thetaPow x.i y := fun x y ↦ by
      rw [← neg_add_mul_eq_thetaPow, add_neg_cancel_left]
    rw [hmul a (b + c), map_add, hmul a b, hmul a c]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- Exact formula for `SkewLeftBrace.lambdaFun` on `S3C2Brace`:
$\lambda_{(g,i)}(h,j) = \theta^i(h,j)$. -/
theorem lambdaFun_eq_thetaAut (x y : S3C2Brace) :
    SkewLeftBrace.lambdaFun x y = if x.i = 0 then y else thetaAut y := by
  rw [SkewLeftBrace.lambdaFun_apply, neg_add_mul_eq_thetaPow]
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases x.i with hx | hx
  · rw [hx, thetaPow_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; rfl
  · rw [hx, thetaPow_one, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- Formula for `SkewLeftBrace.lambdaAddAut` on `S3C2Brace`:
$\lambda_{(g,i)} = \theta^i$ in `AddAut S3C2Brace`. -/
theorem lambdaAddAut_eq_thetaAut (x : S3C2Brace) :
    SkewLeftBrace.lambdaAddAut x = if x.i = 0 then 0 else thetaAut := by
  refine AddEquiv.ext fun y ↦ ?_
  change SkewLeftBrace.lambdaFun x y = (if x.i = 0 then (0 : AddAut S3C2Brace) else thetaAut) y
  rw [lambdaFun_eq_thetaAut]
  split_ifs <;> rfl

/-- Homomorphism law for the $\lambda$-action on `S3C2Brace`:
$\lambda_{(g,i) \cdot (h,j)} = \lambda_{(g,i)} \circ \lambda_{(h,j)}$. -/
theorem lambdaAddAut_mul (x y : S3C2Brace) :
    SkewLeftBrace.lambdaAddAut (x * y) =
      SkewLeftBrace.lambdaAddAut x + SkewLeftBrace.lambdaAddAut y := by
  refine AddEquiv.ext fun z ↦ ?_
  change SkewLeftBrace.lambdaFun (x * y) z =
    SkewLeftBrace.lambdaFun x (SkewLeftBrace.lambdaFun y z)
  exact SkewLeftBrace.lambdaFun_mul x y z

/-! ### 2. Sylow 2-Subgroups of `(S3C2Brace, +)` and Uniqueness of `P_s` -/

/-- The subgroup $P_t = \{(1, 0), (1, 1), (t, 0), (t, 1)\} \le (B, +)$ associated with an
involution $t \in S_3$ ($t^2 = 1$). -/
def sylowTwoAddSubgroup (t : Equiv.Perm (Fin 3)) (ht : t * t = 1) : AddSubgroup S3C2Brace where
  carrier := {⟨1, 0⟩, ⟨1, 1⟩, ⟨t, 0⟩, ⟨t, 1⟩}
  zero_mem' := by left; exact S3C2Brace.ext S3C2Brace.g_zero S3C2Brace.i_zero
  add_mem' := by
    have hinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [S3C2Brace.ext_iff, ht, h11]
  neg_mem' := by
    have hinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
    have hn1 : -(1 : ZMod 2) = 1 := by decide
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp [S3C2Brace.ext_iff, hinv, hn1]

/-- Definitional equality for `sylowTwoAddSubgroup`. -/
theorem sylowTwoAddSubgroup_def (t : Equiv.Perm (Fin 3)) (ht : t * t = 1) :
    (sylowTwoAddSubgroup t ht : Set S3C2Brace) = {⟨1, 0⟩, ⟨1, 1⟩, ⟨t, 0⟩, ⟨t, 1⟩} := by
  rfl

/-- Membership characterization for `sylowTwoAddSubgroup`. -/
@[simp, grind =]
theorem mem_sylowTwoAddSubgroup (t : Equiv.Perm (Fin 3)) (ht : t * t = 1) {x : S3C2Brace} :
    x ∈ sylowTwoAddSubgroup t ht ↔
      x = ⟨1, 0⟩ ∨ x = ⟨1, 1⟩ ∨ x = ⟨t, 0⟩ ∨ x = ⟨t, 1⟩ := by
  rfl

private theorem isSwap_mul_self {t : Equiv.Perm (Fin 3)} (ht : t.IsSwap) : t * t = 1 := by
  obtain ⟨a, b, _, rfl⟩ := ht
  exact Equiv.swap_mul_self a b

private theorem isSwap_ne_one {t : Equiv.Perm (Fin 3)} (ht : t.IsSwap) : t ≠ 1 := by
  obtain ⟨a, b, hab, rfl⟩ := ht
  intro h
  exact hab (Equiv.swap_apply_left a b ▸ congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ a) h).symm

/-- Every `sylowTwoAddSubgroup t` for a nontrivial involution `t` has cardinality $4$. -/
theorem natCard_sylowTwoAddSubgroup {t : Equiv.Perm (Fin 3)} (ht : t * t = 1) (ht1 : t ≠ 1) :
    Nat.card (sylowTwoAddSubgroup t ht) = 4 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  let f : sylowTwoAddSubgroup t ht → Fin 2 × Fin 2 := fun x ↦
    (if x.1.g = 1 then 0 else 1, if x.1.i = 0 then 0 else 1)
  let g : Fin 2 × Fin 2 → sylowTwoAddSubgroup t ht := fun p ↦
    ⟨⟨if p.1 = 0 then 1 else t, if p.2 = 0 then 0 else 1⟩, by
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp⟩
  have hleft : Function.LeftInverse g f := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [f, g, ht1, h01.symm]
  have hright : Function.RightInverse g f := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, g, ht1, h01.symm]
  rw [Nat.card_congr ⟨f, g, hleft, hright⟩, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem isSwap_of_mul_self_of_ne_one {t : Equiv.Perm (Fin 3)}
    (ht2 : t * t = 1) (ht1 : t ≠ 1) : t.IsSwap := by
  have hex : ∃ a : Fin 3, t a ≠ a := by
    by_contra h
    push Not at h
    exact ht1 (Equiv.ext h)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, t a, ha.symm, Equiv.ext fun c ↦ ?_⟩
  have htb : t (t a) = a := by
    calc
      t (t a) = (t * t) a := rfl
      _ = (1 : Equiv.Perm (Fin 3)) a := by rw [ht2]
      _ = a := rfl
  by_cases hca : c = a
  · subst hca; simp [Equiv.swap_apply_left]
  · by_cases hcb : c = t a
    · subst hcb; simp [Equiv.swap_apply_right, htb]
    · have hc_fix : t c = c := by
        have h1 : t c ≠ t a := fun h ↦ hca (t.injective h)
        have h2 : t c ≠ a := by
          intro h
          apply hcb
          apply t.injective
          rw [htb, h]
        have h3 : t a ≠ a := ha
        revert h1 h2 h3 hca hcb
        generalize t a = b
        generalize t c = d
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
      rw [hc_fix, Equiv.swap_apply_of_ne_of_ne hca hcb]

private theorem zmod2_eq_one_of_ne_zero {i : ZMod 2} (hi : i ≠ 0) : i = 1 := by
  rcases zmod2_cases i with rfl | rfl
  · exact absurd rfl hi
  · rfl

/-- **Sylow $2$-subgroup classification for $(S_3 \times C_2, +)$**: every additive subgroup $P$ of
order $4$ equals $P_t = \{(1, 0), (1, 1), (t, 0), (t, 1)\}$ for some transposition $t \in S_3$. -/
theorem exists_isSwap_sylowTwoAddSubgroup_of_natCard_eq_four
    (P : AddSubgroup S3C2Brace) (hcard : Nat.card P = 4) :
    ∃ t : Equiv.Perm (Fin 3), t.IsSwap ∧
      (P : Set S3C2Brace) = {⟨1, 0⟩, ⟨1, 1⟩, ⟨t, 0⟩, ⟨t, 1⟩} := by
  let projG : P.toSubgroup →* Equiv.Perm (Fin 3) :=
    { toFun := fun x ↦ (Multiplicative.toAdd x.1).g
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcardP : Nat.card P.toSubgroup = 4 := by
    have e : P ≃ P.toSubgroup := Equiv.subtypeEquiv Multiplicative.ofAdd fun _ ↦ Iff.rfl
    rw [← Nat.card_congr e, hcard]
  have hmul : Nat.card projG.ker * Nat.card projG.range = 4 := by
    have hidx : projG.ker.index = Nat.card projG.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange projG).toEquiv
    rw [← hidx, projG.ker.card_mul_index, hcardP]
  have hker_le : Nat.card projG.ker ≤ 2 := by
    let f : projG.ker → ZMod 2 := fun x ↦ (Multiplicative.toAdd x.1.1).i
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext; apply Subtype.ext; apply Multiplicative.toAdd.injective
      exact S3C2Brace.ext (x.2.trans y.2.symm) hxy
    have hle := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_zmod] at hle
  have hrange_dvd6 : Nat.card projG.range ∣ 6 := by
    have hs3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    have hdvd := Subgroup.card_subgroup_dvd_card projG.range
    rwa [hs3] at hdvd
  have hrange_dvd4 : Nat.card projG.range ∣ 4 := ⟨Nat.card projG.ker, by rw [mul_comm, hmul]⟩
  have hrange_dvd2 : Nat.card projG.range ∣ 2 :=
    (Nat.dvd_gcd hrange_dvd4 hrange_dvd6).trans (by decide)
  have hrange_pos : 0 < Nat.card projG.range := Nat.card_pos
  have hrange_le2 : Nat.card projG.range ≤ 2 := Nat.le_of_dvd (by decide) hrange_dvd2
  have hker_eq : Nat.card projG.ker = 2 := by
    interval_cases hr : Nat.card projG.range
    · omega
    · omega
  have hrange_eq : Nat.card projG.range = 2 := by
    rw [hker_eq] at hmul
    omega
  have hker_nontriv : Nontrivial projG.ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hk⟩ := exists_ne (1 : projG.ker)
  have hk_g : (Multiplicative.toAdd k.1.1).g = 1 := k.2
  have hk_i_ne : (Multiplicative.toAdd k.1.1).i ≠ 0 := by
    intro hi0
    apply hk; apply Subtype.ext; apply Subtype.ext; apply Multiplicative.toAdd.injective
    exact S3C2Brace.ext hk_g hi0
  have h11_mem : (⟨1, 1⟩ : S3C2Brace) ∈ P := by
    have hk_eq : Multiplicative.toAdd k.1.1 = ⟨1, 1⟩ :=
      S3C2Brace.ext hk_g (zmod2_eq_one_of_ne_zero hk_i_ne)
    exact hk_eq ▸ k.1.2
  have hrange_nontriv : Nontrivial projG.range :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t_sub, ht_ne⟩ := exists_ne (1 : projG.range)
  have ht_ne_one : (t_sub : Equiv.Perm (Fin 3)) ≠ 1 := fun h ↦
    ht_ne (Subtype.ext h)
  have ht_ord_dvd : orderOf t_sub ∣ 2 := by
    have hd := orderOf_dvd_natCard t_sub
    rwa [hrange_eq] at hd
  have ht_ord_eq : orderOf (t_sub : Equiv.Perm (Fin 3)) = 2 := by
    have h1 : orderOf t_sub = orderOf (t_sub : Equiv.Perm (Fin 3)) :=
      (Subgroup.orderOf_coe t_sub).symm
    have hne1 : orderOf (t_sub : Equiv.Perm (Fin 3)) ≠ 1 := mt orderOf_eq_one_iff.mp ht_ne_one
    rw [← h1] at hne1 ⊢
    exact (Nat.dvd_prime Nat.prime_two).mp ht_ord_dvd |>.resolve_left hne1
  have ht_sq : (t_sub : Equiv.Perm (Fin 3)) * (t_sub : Equiv.Perm (Fin 3)) = 1 := by
    simpa [sq, ht_ord_eq] using pow_orderOf_eq_one (t_sub : Equiv.Perm (Fin 3))
  have ht_swap : (t_sub : Equiv.Perm (Fin 3)).IsSwap :=
    isSwap_of_mul_self_of_ne_one ht_sq ht_ne_one
  obtain ⟨⟨x, hxP⟩, hxt⟩ := t_sub.2
  have hxg : (Multiplicative.toAdd x).g = (t_sub : Equiv.Perm (Fin 3)) := hxt
  have ht0_mem : (⟨(t_sub : Equiv.Perm (Fin 3)), 0⟩ : S3C2Brace) ∈ P := by
    have hx_mem : Multiplicative.toAdd x ∈ P := hxP
    rcases zmod2_cases (Multiplicative.toAdd x).i with hi0 | hi1
    · have hxeq : Multiplicative.toAdd x = ⟨(t_sub : Equiv.Perm (Fin 3)), 0⟩ :=
        S3C2Brace.ext hxg hi0
      exact hxeq ▸ hx_mem
    · have hadd : Multiplicative.toAdd x + ⟨1, 1⟩ = ⟨(t_sub : Equiv.Perm (Fin 3)), 0⟩ :=
        S3C2Brace.ext (by simp [hxg])
          (by rw [S3C2Brace.i_add, hi1]; change (1 + 1 : ZMod 2) = 0; decide)
      exact hadd ▸ P.add_mem hx_mem h11_mem
  have hle : sylowTwoAddSubgroup (t_sub : Equiv.Perm (Fin 3)) ht_sq ≤ P := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact P.zero_mem
    · exact h11_mem
    · exact ht0_mem
    · have hsum : (⟨(t_sub : Equiv.Perm (Fin 3)), 0⟩ : S3C2Brace) + ⟨1, 1⟩ =
          ⟨(t_sub : Equiv.Perm (Fin 3)), 1⟩ := S3C2Brace.ext (mul_one _) (zero_add _)
      exact hsum ▸ P.add_mem ht0_mem h11_mem
  have hcard_le : Nat.card P ≤
      Nat.card (sylowTwoAddSubgroup (t_sub : Equiv.Perm (Fin 3)) ht_sq) := by
    rw [hcard, natCard_sylowTwoAddSubgroup ht_sq ht_ne_one]
  have heq : sylowTwoAddSubgroup (t_sub : Equiv.Perm (Fin 3)) ht_sq = P :=
    AddSubgroup.eq_of_le_of_card_ge hle hcard_le
  refine ⟨t_sub, ht_swap, ?_⟩
  exact (congrArg SetLike.coe heq).symm.trans (sylowTwoAddSubgroup_def _ _)

private theorem conj_swapTransposition_eq_self_iff {t : Equiv.Perm (Fin 3)} (ht : t.IsSwap) :
    swapTransposition * t * swapTransposition⁻¹ = t ↔ t = swapTransposition := by
  constructor
  · intro hconj
    obtain ⟨a, b, hab, rfl⟩ := ht
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rfl
    · exfalso
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hconj
      revert h0; decide
    · exact Equiv.swap_comm 1 0
    · exact absurd rfl hab
    · exfalso
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hconj
      revert h0; decide
    · exfalso
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hconj
      revert h0; decide
    · exfalso
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hconj
      revert h0; decide
    · exact absurd rfl hab
  · rintro rfl
    simp [swapTransposition_inv, swapTransposition_mul_self]

/-- **Subbrace closure criterion for $P_t$**: for a transposition $t \in S_3$, $P_t$ is closed under
the semidirect multiplication $\cdot$ if and only if $t = s = (0\,1)$. -/
theorem mem_sylowTwo_mul_closed_iff {t : Equiv.Perm (Fin 3)} (ht : t.IsSwap) (ht2 : t * t = 1) :
    (∀ x ∈ sylowTwoAddSubgroup t ht2, ∀ y ∈ sylowTwoAddSubgroup t ht2,
      x * y ∈ sylowTwoAddSubgroup t ht2) ↔ t = swapTransposition := by
  constructor
  · intro hclosed
    have hmem : (⟨1, 1⟩ : S3C2Brace) * ⟨t, 0⟩ ∈ sylowTwoAddSubgroup t ht2 :=
      hclosed ⟨1, 1⟩ (by simp) ⟨t, 0⟩ (by simp)
    have hprod : (⟨1, 1⟩ : S3C2Brace) * ⟨t, 0⟩ =
        ⟨swapTransposition * t * swapTransposition⁻¹, 1⟩ :=
      S3C2Brace.ext (by simp) (by simp)
    rw [hprod, mem_sylowTwoAddSubgroup] at hmem
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hmem with h | h | h | h
    · exact absurd (congrArg S3C2Brace.i h) h01
    · exfalso
      have hg : swapTransposition * t * swapTransposition⁻¹ = 1 := congrArg S3C2Brace.g h
      have ht1 : t = 1 := by
        calc
          t = swapTransposition⁻¹ * (swapTransposition * t * swapTransposition⁻¹) *
              swapTransposition := by group
          _ = swapTransposition⁻¹ * 1 * swapTransposition := by rw [hg]
          _ = 1 := by group
      exact isSwap_ne_one ht ht1
    · exact absurd (congrArg S3C2Brace.i h) h01
    · exact (conj_swapTransposition_eq_self_iff ht).mp (congrArg S3C2Brace.g h)
  · rintro rfl x hx y hy
    have hconj : ∀ (i : ZMod 2) (g : Equiv.Perm (Fin 3)),
        g = 1 ∨ g = swapTransposition → conjByS i g = g := by
      intro i g hg
      rcases hg with rfl | rfl
      · exact conjByS_one_perm i
      · rcases zmod2_cases i with rfl | rfl
        · exact conjByS_zero swapTransposition
        · rw [conjByS_one, swapTransposition_inv, swapTransposition_mul_self, one_mul]
    have hyg : y.g = 1 ∨ y.g = swapTransposition := by
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    have hmul_eq : x * y = x + y := S3C2Brace.ext (by simp [hconj x.i y.g hyg]) rfl
    exact hmul_eq ▸ (sylowTwoAddSubgroup swapTransposition ht2).add_mem hx hy

/-- The unique Sylow $2$-subbrace / Hall $\{2\}$-subbrace $P_s = \{(1, 0), (1, 1), (s, 0), (s, 1)\}$
of `S3C2Brace`. -/
def uniqueSylowTwoSubbrace : SkewLeftBrace.Subbrace S3C2Brace where
  carrier := sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self
  zero_mem' := (sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self).zero_mem
  add_mem' := (sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self).add_mem
  neg_mem' := (sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self).neg_mem
  mul_mem' {x y} hx hy :=
    (mem_sylowTwo_mul_closed_iff isSwap_swapTransposition swapTransposition_mul_self).mpr rfl
      x hx y hy
  inv_mem' {x} hx := by
    have hx' : x ∈ sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self := hx
    have hinv_eq : x⁻¹ = -x := by
      rcases hx' with rfl | rfl | rfl | rfl
      · exact S3C2Brace.ext (by simp) rfl
      · exact S3C2Brace.ext (by simp) rfl
      · exact S3C2Brace.ext (by simp) rfl
      · exact S3C2Brace.ext (by simp [swapTransposition_mul_self]) rfl
    exact hinv_eq ▸ (sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self).neg_mem hx

/-- Definitional equality for `uniqueSylowTwoSubbrace`. -/
theorem uniqueSylowTwoSubbrace_def :
    (uniqueSylowTwoSubbrace : Set S3C2Brace) =
      {⟨1, 0⟩, ⟨1, 1⟩, ⟨swapTransposition, 0⟩, ⟨swapTransposition, 1⟩} := by
  rfl

/-- Membership characterization for `uniqueSylowTwoSubbrace`. -/
@[simp, grind =]
theorem mem_uniqueSylowTwoSubbrace {x : S3C2Brace} :
    x ∈ uniqueSylowTwoSubbrace ↔
      x = ⟨1, 0⟩ ∨ x = ⟨1, 1⟩ ∨ x = ⟨swapTransposition, 0⟩ ∨ x = ⟨swapTransposition, 1⟩ := by
  rfl

/-- The underlying additive subgroup of `uniqueSylowTwoSubbrace` is `sylowTwoAddSubgroup s`. -/
theorem toAddSubgroup_uniqueSylowTwoSubbrace :
    uniqueSylowTwoSubbrace.toAddSubgroup =
      sylowTwoAddSubgroup swapTransposition swapTransposition_mul_self := by
  ext x
  rw [SkewLeftBrace.Subbrace.mem_toAddSubgroup, mem_uniqueSylowTwoSubbrace,
    mem_sylowTwoAddSubgroup]

/-- `uniqueSylowTwoSubbrace` has order $4$. -/
theorem natCard_uniqueSylowTwoSubbrace : Nat.card uniqueSylowTwoSubbrace = 4 :=
  natCard_sylowTwoAddSubgroup swapTransposition_mul_self (isSwap_ne_one isSwap_swapTransposition)

/-- `uniqueSylowTwoSubbrace` is a Hall $\{2\}$-subbrace of `S3C2Brace`. -/
theorem isHallPiSubbrace_uniqueSylowTwoSubbrace :
    uniqueSylowTwoSubbrace.IsHallPiSubbrace {2} := by
  have hind : uniqueSylowTwoSubbrace.index = 3 := by
    have hmul := uniqueSylowTwoSubbrace.toSubgroup.card_mul_index
    have hcard' : Nat.card uniqueSylowTwoSubbrace.toSubgroup = 4 :=
      natCard_uniqueSylowTwoSubbrace
    rw [hcard', natCard_s3C2Brace] at hmul
    change uniqueSylowTwoSubbrace.toSubgroup.index = 3
    omega
  rw [SkewLeftBrace.Subbrace.isHallPiSubbrace_iff,
    SkewLeftBrace.Subbrace.isPiSubbrace_iff_of_finite, natCard_uniqueSylowTwoSubbrace, hind]
  refine ⟨fun p hp hdvd ↦ ?_, by decide, fun p _ hp hdvd ↦ ?_⟩
  · have h2 : p ∣ 2 ^ 2 := by simpa using hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow h2))
  · rw [Set.mem_singleton_iff.mp hp] at hdvd
    revert hdvd; decide

/-- `uniqueSylowTwoSubbrace` is a Sylow $2$-subbrace of `S3C2Brace`. -/
theorem isSylowSubbrace_uniqueSylowTwoSubbrace :
    uniqueSylowTwoSubbrace.IsSylowSubbrace 2 :=
  isHallPiSubbrace_uniqueSylowTwoSubbrace

/-- **Uniqueness**: every Hall $\{2\}$-subbrace of `S3C2Brace` equals `uniqueSylowTwoSubbrace`. -/
theorem eq_uniqueSylowTwoSubbrace_of_isHallPiSubbrace
    {H : SkewLeftBrace.Subbrace S3C2Brace} (hH : H.IsHallPiSubbrace {2}) :
    H = uniqueSylowTwoSubbrace := by
  have hcard : Nat.card H.toAddSubgroup = 4 := by
    have hsub1 :=
      (SkewLeftBrace.Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {2} H).mp hH
    have hsub2 := (SkewLeftBrace.Subbrace.isHallPiSubbrace_iff_subgroup_of_finite {2}
      uniqueSylowTwoSubbrace).mp isHallPiSubbrace_uniqueSylowTwoSubbrace
    have heq := Subgroup.IsHallPiSubgroup.natCard_eq hsub1 hsub2
    change Nat.card H.toSubgroup = Nat.card uniqueSylowTwoSubbrace.toSubgroup at heq
    have huniq : Nat.card uniqueSylowTwoSubbrace.toSubgroup = 4 := natCard_uniqueSylowTwoSubbrace
    rw [huniq] at heq
    exact heq
  obtain ⟨t, ht, hset⟩ :=
    exists_isSwap_sylowTwoAddSubgroup_of_natCard_eq_four H.toAddSubgroup hcard
  have ht2 : t * t = 1 := isSwap_mul_self ht
  have hmem_iff : ∀ x : S3C2Brace, x ∈ H ↔ x ∈ sylowTwoAddSubgroup t ht2 := fun x ↦ by
    change x ∈ (H.toAddSubgroup : Set S3C2Brace) ↔
      x ∈ (sylowTwoAddSubgroup t ht2 : Set S3C2Brace)
    rw [hset, sylowTwoAddSubgroup_def]
  have hclosed : ∀ x ∈ sylowTwoAddSubgroup t ht2, ∀ y ∈ sylowTwoAddSubgroup t ht2,
      x * y ∈ sylowTwoAddSubgroup t ht2 := fun x hx y hy ↦
    (hmem_iff (x * y)).mp (H.mul_mem' ((hmem_iff x).mpr hx) ((hmem_iff y).mpr hy))
  have hts : t = swapTransposition := (mem_sylowTwo_mul_closed_iff ht ht2).mp hclosed
  subst hts
  ext x
  exact (hmem_iff x).trans mem_uniqueSylowTwoSubbrace.symm

/-- **Uniqueness (Sylow form)**: every Sylow $2$-subbrace of `S3C2Brace` equals
`uniqueSylowTwoSubbrace`. -/
theorem eq_uniqueSylowTwoSubbrace_of_isSylowSubbrace
    {H : SkewLeftBrace.Subbrace S3C2Brace} (hH : H.IsSylowSubbrace 2) :
    H = uniqueSylowTwoSubbrace :=
  eq_uniqueSylowTwoSubbrace_of_isHallPiSubbrace hH

/-! ### 3. The Order-2 Subbrace `A` Not Contained in Any Hall $\{2\}$-Subbrace -/

/-- A transposition $t = (0\,2) \in S_3$ distinct from $s = (0\,1)$. -/
def otherTransposition : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Definitional equality for `otherTransposition`. -/
theorem otherTransposition_def : otherTransposition = Equiv.swap 0 2 := by rfl

/-- `otherTransposition` is a transposition. -/
theorem isSwap_otherTransposition : otherTransposition.IsSwap :=
  ⟨0, 2, by decide, by rfl⟩

/-- `otherTransposition ≠ swapTransposition`. -/
theorem otherTransposition_ne_swapTransposition : otherTransposition ≠ swapTransposition := by
  intro h
  have h0 : otherTransposition 0 = swapTransposition 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0
  decide

/-- `otherTransposition * otherTransposition = 1`. -/
@[simp, grind =]
theorem otherTransposition_mul_self : otherTransposition * otherTransposition = 1 := by
  rw [otherTransposition_def]
  exact Equiv.swap_mul_self 0 2

/-- `otherTransposition⁻¹ = otherTransposition`. -/
@[simp, grind =]
theorem otherTransposition_inv : otherTransposition⁻¹ = otherTransposition := by
  rw [otherTransposition_def]
  exact Equiv.swap_inv 0 2

/-- The order-$2$ subbrace $A = \{(1, 0), (t, 0)\} \le B$ where $t = (0\,2) \ne s$. -/
def counterexampleSubbrace : SkewLeftBrace.Subbrace S3C2Brace where
  carrier := {⟨1, 0⟩, ⟨otherTransposition, 0⟩}
  zero_mem' := by left; exact S3C2Brace.ext S3C2Brace.g_zero S3C2Brace.i_zero
  add_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [S3C2Brace.ext_iff]
  neg_mem' := by
    rintro x (rfl | rfl) <;> simp [S3C2Brace.ext_iff]
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [S3C2Brace.ext_iff]
  inv_mem' := by
    rintro x (rfl | rfl) <;> simp [S3C2Brace.ext_iff]

/-- Definitional equality for `counterexampleSubbrace`. -/
theorem counterexampleSubbrace_def :
    (counterexampleSubbrace : Set S3C2Brace) = {⟨1, 0⟩, ⟨otherTransposition, 0⟩} := by
  rfl

/-- Membership characterization for `counterexampleSubbrace`. -/
@[simp, grind =]
theorem mem_counterexampleSubbrace {x : S3C2Brace} :
    x ∈ counterexampleSubbrace ↔ x = ⟨1, 0⟩ ∨ x = ⟨otherTransposition, 0⟩ := by
  rfl

/-- `counterexampleSubbrace` has order $2$. -/
theorem natCard_counterexampleSubbrace : Nat.card counterexampleSubbrace = 2 := by
  have hne : (⟨otherTransposition, 0⟩ : S3C2Brace) ≠ ⟨1, 0⟩ := by
    intro h
    have h0 : otherTransposition 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun x : S3C2Brace ↦ x.g 0) h
    revert h0
    decide
  let e : counterexampleSubbrace ≃ Bool :=
    ⟨fun x ↦ if x.1 = ⟨1, 0⟩ then false else true,
     fun b ↦ if b then ⟨⟨otherTransposition, 0⟩, Or.inr rfl⟩ else ⟨⟨1, 0⟩, Or.inl rfl⟩,
     by rintro ⟨x, rfl | rfl⟩ <;> simp [hne],
     by rintro (_ | _) <;> simp [hne]⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `counterexampleSubbrace` is a $\{2\}$-subbrace of `S3C2Brace`. -/
theorem isPiSubbrace_counterexampleSubbrace : counterexampleSubbrace.IsPiSubbrace {2} := by
  rw [SkewLeftBrace.Subbrace.isPiSubbrace_iff_of_finite, natCard_counterexampleSubbrace]
  intro p hp hdvd
  exact Set.mem_singleton_iff.mpr ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)

/-- `(otherTransposition, 0)` does not belong to `uniqueSylowTwoSubbrace`. -/
theorem not_mem_uniqueSylowTwoSubbrace :
    (⟨otherTransposition, 0⟩ : S3C2Brace) ∉ uniqueSylowTwoSubbrace := by
  rw [mem_uniqueSylowTwoSubbrace]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have ht1 : otherTransposition ≠ 1 := isSwap_ne_one isSwap_otherTransposition
  rintro (h | h | h | h)
  · exact ht1 (congrArg S3C2Brace.g h)
  · exact h01 (congrArg S3C2Brace.i h)
  · exact otherTransposition_ne_swapTransposition (congrArg S3C2Brace.g h)
  · exact h01 (congrArg S3C2Brace.i h)

/-- `counterexampleSubbrace` is not contained in `uniqueSylowTwoSubbrace`. -/
theorem not_le_uniqueSylowTwoSubbrace :
    ¬ counterexampleSubbrace ≤ uniqueSylowTwoSubbrace := fun hle ↦
  not_mem_uniqueSylowTwoSubbrace (hle (Or.inr rfl))

/-- `counterexampleSubbrace` is not contained in any Hall $\{2\}$-subbrace of `S3C2Brace`. -/
theorem not_exists_hallPiSubbrace_le :
    ¬ ∃ H : SkewLeftBrace.Subbrace S3C2Brace,
      H.IsHallPiSubbrace {2} ∧ counterexampleSubbrace ≤ H := by
  rintro ⟨H, hH, hle⟩
  rw [eq_uniqueSylowTwoSubbrace_of_isHallPiSubbrace hH] at hle
  exact not_le_uniqueSylowTwoSubbrace hle

/-- `counterexampleSubbrace` is not contained in any Sylow $2$-subbrace of `S3C2Brace`. -/
theorem not_exists_sylowSubbrace_le :
    ¬ ∃ H : SkewLeftBrace.Subbrace S3C2Brace,
      H.IsSylowSubbrace 2 ∧ counterexampleSubbrace ≤ H :=
  not_exists_hallPiSubbrace_le

/-- **Main Counterexample**: in general, a $\pi$-subbrace of a finite skew left brace need not be
contained in any Hall $\pi$-subbrace. -/
theorem exists_piSubbrace_not_le_hallPiSubbrace :
    ∃ (B : Type) (_ : SkewLeftBrace B) (_ : Finite B) (π : Set ℕ)
      (A : SkewLeftBrace.Subbrace B),
      A.IsPiSubbrace π ∧ ¬ ∃ H : SkewLeftBrace.Subbrace B, H.IsHallPiSubbrace π ∧ A ≤ H :=
  ⟨S3C2Brace, inferInstance, inferInstance, {2}, counterexampleSubbrace,
    isPiSubbrace_counterexampleSubbrace, not_exists_hallPiSubbrace_le⟩

/-- **Sylow form of the counterexample**: there exist a finite skew left brace $B$, a prime $p$,
and a $\{p\}$-subbrace $A \le B$ not contained in any Sylow $p$-subbrace of $B$. -/
theorem exists_pSubbrace_not_le_sylowSubbrace :
    ∃ (B : Type) (_ : SkewLeftBrace B) (_ : Finite B) (p : ℕ) (_ : Nat.Prime p)
      (A : SkewLeftBrace.Subbrace B),
      A.IsPiSubbrace {p} ∧ ¬ ∃ H : SkewLeftBrace.Subbrace B, H.IsSylowSubbrace p ∧ A ≤ H :=
  ⟨S3C2Brace, inferInstance, inferInstance, 2, Nat.prime_two, counterexampleSubbrace,
    isPiSubbrace_counterexampleSubbrace, not_exists_sylowSubbrace_le⟩

end Papers.arxiv_2606_29295

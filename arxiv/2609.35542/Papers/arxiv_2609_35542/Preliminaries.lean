module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele, "Classification of finite
   left-simple skew braces", arXiv:2609.35542, https://arxiv.org/abs/2609.35542. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.SkewBrace.Minimal
public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds
public import Mathlib.Basic.Real.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Preliminaries for the Classification of Finite Left-Simple Skew Braces

This module formalizes the foundational definitions from Section 1 and all preliminary lemmas from
Section 2 of Marco Damele, *Classification of finite left-simple skew braces* (`arXiv:2609.35542`).

In Damele's notation, a skew brace is written multiplicatively as $(A, \cdot, \circ)$ with additive
group $(A, \cdot)$ and circle group $(A, \circ)$ satisfying
$a \circ (b \cdot c) = (a \circ b) \cdot a^{-1} \cdot (a \circ c)$. On `SkewLeftBrace A`, the two
group structures are written $(A, +)$ and $(A, \cdot)$ (with $(A, +)$ not assumed commutative),
satisfying $a \cdot (b + c) = a \cdot b - a + a \cdot c$, so `Multiplicative A` carries the
multiplicative group structure of Damele's $(A, \cdot)$.

All skew-brace constructions, canonical action identities, Tsang's left-ideal setup, Scott's
subdirect diagonal decomposition, the $A_6$ equality witness, and Legendre's $p$-adic factorial
valuation bound are proved under standard Lean axioms. The outer-automorphism estimate
`outAut_card_lt_minimalProperIndex_and_cubed_lt_card` invokes the Classification-of-Finite-Simple-
Groups pillars `Group.three_mul_card_outAut_le_two_mul_minimalProperIndex` and
`Group.card_outAut_cubed_lt_card` from `PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds`.

## Main declarations

- **Left-simple and almost trivial skew braces**:
  - `Papers.arxiv_2609_35542.IsLeftSimple`, `Papers.arxiv_2609_35542.isLeftSimple_congr`,
    `Papers.arxiv_2609_35542.isCharacteristicallySimple_multiplicative_of_isLeftSimple`:
    left-simplicity of skew left braces, isomorphism invariance, and characteristic simplicity of
    the additive group `Multiplicative A`.
  - `Papers.arxiv_2609_35542.IsAlmostTrivial`, `Papers.arxiv_2609_35542.isAlmostTrivial_congr`,
    `Papers.arxiv_2609_35542.lambdaFun_eq_of_isAlmostTrivial`: almost triviality
    ($a \cdot b = b + a$) and its $\lambda$-map conjugation formula.
  - `Papers.arxiv_2609_35542.AlmostTrivialSkewLeftBrace`,
    `Papers.arxiv_2609_35542.AlmostTrivialSkewLeftBrace.toAddGroupMulEquiv`,
    `Papers.arxiv_2609_35542.AlmostTrivialSkewLeftBrace.toMulGroupMulEquiv`,
    `Papers.arxiv_2609_35542.AlmostTrivialSkewLeftBrace.congr`,
    `Papers.arxiv_2609_35542.AlmostTrivialSkewLeftBrace.subbraceOfSubgroup`,
    `Papers.arxiv_2609_35542.equivAlmostTrivialAddOfIsAlmostTrivial`,
    `Papers.arxiv_2609_35542.equivAlmostTrivialMulOfIsAlmostTrivial`: the model
    $\mathrm{aTriv}(G) = (G, \cdot, \cdot^{\mathrm{opp}})$, its group/brace equivalences, and
    subgroup-to-subbrace correspondence.
  - `Papers.arxiv_2609_35542.isLeftSimple_trivialSkewLeftBrace_zmod`,
    `Papers.arxiv_2609_35542.isLeftSimple_almostTrivialSkewLeftBrace`: left-simplicity of
    $\mathrm{Triv}(C_p)$ ($p$ prime) and $\mathrm{aTriv}(S)$ ($S$ non-abelian simple).
- **Canonical actions, Tsang's left ideals, and transport**:
  - `Papers.arxiv_2609_35542.addConj`, `Papers.arxiv_2609_35542.rho`,
    `Papers.arxiv_2609_35542.rho_eq_addConj_mul_lambda`,
    `Papers.arxiv_2609_35542.lambda_eq_addConj_neg_mul_rho`,
    `Papers.arxiv_2609_35542.lambda_range_sup_addConj_range_eq_rho_range_sup_addConj_range`,
    `Papers.arxiv_2609_35542.lambda_range_mul_addConj_range_eq_rho_range_mul_addConj_range`.
  - `Papers.arxiv_2609_35542.tsangFirstLeftIdeal`,
    `Papers.arxiv_2609_35542.isLeftIdeal_tsangFirstLeftIdeal`,
    `Papers.arxiv_2609_35542.tsangSecondLeftIdeal`,
    `Papers.arxiv_2609_35542.isLeftIdeal_tsangSecondLeftIdeal`,
    `Papers.arxiv_2609_35542.tsangSecondLeftIdeal_eq_top_iff`,
    `Papers.arxiv_2609_35542.tsangSecondLeftIdeal_eq_bot_iff`.
  - `Papers.arxiv_2609_35542.autMulEquiv`, `Papers.arxiv_2609_35542.lambdaMulAutHom`,
    `Papers.arxiv_2609_35542.rhoMulAutHom`.
- **Section 2 preliminary lemmas**:
  - `Papers.arxiv_2609_35542.tsang_setup` (and individual parts): Tsang's structural conditions
    for a finite left-simple skew brace with additive group $S^n$ ($n \ge 2$).
  - `Papers.arxiv_2609_35542.outAut_card_lt_minimalProperIndex_and_cubed_lt_card` and
    `not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six`:
    outer-automorphism bounds $|\mathrm{Out}(S)| < m(S)$ and $|\mathrm{Out}(S)|^3 < |S|$ together
    with the $A_6$ equality witness for $3 |\mathrm{Out}(S)| \le 2 m(S)$.
  - `Papers.arxiv_2609_35542.IsFullDiagonalOn`,
    `Papers.arxiv_2609_35542.scott_subdirect_diagonal_decomposition`,
    `Papers.arxiv_2609_35542.coordSupport`: Scott's subdirect diagonal decomposition and minimal
    normal factor / coordinate-support transport helpers.
  - `Papers.arxiv_2609_35542.padicValNat_factorial_lt_div`,
    `Papers.arxiv_2609_35542.padicValNat_factorial_lt`: Legendre's $p$-adic valuation bounds on
    $n!$.

## Source correspondence

- Section 1 (`mainA.tex`, lines 61–92): `IsLeftSimple`, `IsAlmostTrivial`,
  `AlmostTrivialSkewLeftBrace`, `isLeftSimple_trivialSkewLeftBrace_zmod`,
  `isLeftSimple_almostTrivialSkewLeftBrace`,
  `isCharacteristicallySimple_multiplicative_of_isLeftSimple`.
- Section 2, Equations (1)–(2) and canonical left ideals $J_1, J_2$ (`mainA.tex`, lines 102–120):
  `addConj`, `rho`, `rho_eq_addConj_mul_lambda`, `lambda_eq_addConj_neg_mul_rho`,
  `lambda_range_sup_addConj_range_eq_rho_range_sup_addConj_range`,
  `lambda_range_mul_addConj_range_eq_rho_range_mul_addConj_range`,
  `tsangFirstLeftIdeal`, `tsangSecondLeftIdeal`.
- Lemma 2.1 (`\label{lem:TsangSetup}`, `mainA.tex`, lines 122–195):
  `lambdaMulAutHom_range_inf_innerAut_eq_bot`, `rhoMulAutHom_injective_and_card_eq`,
  `lambdaMulAutHom_range_sup_innerAut_eq_rhoMulAutHom_range_sup_innerAut`,
  `lambdaMulAutHom_range_mul_innerAut_eq_rhoMulAutHom_range_mul_innerAut`,
  `map_coordPermHom_lambdaMulAutHom_eq_and_isPretransitive`, `tsang_setup`.
- Lemma 2.2 (`\label{lem:out-bounds}`, `mainA.tex`, lines 204–210):
  `outAut_card_lt_minimalProperIndex_and_cubed_lt_card`,
  `not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six`.
- Lemma 2.3 (`\label{lem:Scott}`, `mainA.tex`, lines 218–227):
  `IsFullDiagonalOn`, `scott_subdirect_diagonal_decomposition`.
- Lemma 2.4 (`\label{lem:vp-bound}`, `mainA.tex`, lines 236–264):
  `padicValNat_factorial_lt_div`, `padicValNat_factorial_lt`.

## Formalization notes

- Lemma 2.2 (`\label{lem:out-bounds}`, `mainA.tex`, line 209): The statement of Lemma 2.2
  ($|\mathrm{Out}(S)| < m(S)$ and $|\mathrm{Out}(S)|^3 < |S|$) holds as stated for every finite
  non-abelian simple group $S$. In the proof on line 209, the intermediate inequality from Holt and
  Tracey (2026, Lemma 8) is quoted with a strict inequality $2 P(S) > 3 |\mathrm{Out}(S)|$, whereas
  Holt and Tracey establish the non-strict bound $2 P(S) \ge 3 |\mathrm{Out}(S)|$; equality holds
  at $S = A_6$, where $m(A_6) = P(A_6) = 6$ and $|\mathrm{Out}(A_6)| = 4$, so
  $2 m(A_6) = 12 = 3 |\mathrm{Out}(A_6)|$ (verified under standard Lean axioms in
  `not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six`). Because
  $|\mathrm{Out}(S)| \ge 1$, the non-strict bound $3 |\mathrm{Out}(S)| \le 2 m(S)$ still implies
  the strict inequality $|\mathrm{Out}(S)| < m(S)$ of Lemma 2.2 without change.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_35542

open PaperLib

/-! ### 1. Left-Simple Skew Braces, Almost Trivial Skew Braces, and Basic Models -/

section BasicDefinitions

/-- A skew left brace $A$ is **left-simple** if it is nontrivial and its only left ideals are
$\bot$ and $\top$. -/
def IsLeftSimple (A : Type*) [SkewLeftBrace A] : Prop :=
  Nontrivial A ∧ ∀ I : SkewLeftBrace.Subbrace A, I.IsLeftIdeal → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `IsLeftSimple`. -/
theorem isLeftSimple_def (A : Type*) [SkewLeftBrace A] :
    IsLeftSimple A =
      (Nontrivial A ∧ ∀ I : SkewLeftBrace.Subbrace A, I.IsLeftIdeal → I = ⊥ ∨ I = ⊤) := rfl

/-- Characterization of `IsLeftSimple`. -/
@[simp, grind =]
theorem isLeftSimple_iff {A : Type*} [SkewLeftBrace A] :
    IsLeftSimple A ↔
      Nontrivial A ∧ ∀ I : SkewLeftBrace.Subbrace A, I.IsLeftIdeal → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every left-simple skew left brace is nontrivial. -/
theorem IsLeftSimple.nontrivial {A : Type*} [SkewLeftBrace A] (h : IsLeftSimple A) :
    Nontrivial A := h.1

/-- In a left-simple skew left brace, every left ideal equals `⊥` or `⊤`. -/
theorem IsLeftSimple.eq_bot_or_eq_top {A : Type*} [SkewLeftBrace A] (h : IsLeftSimple A)
    {I : SkewLeftBrace.Subbrace A} (hI : I.IsLeftIdeal) : I = ⊥ ∨ I = ⊤ := h.2 I hI

private lemma isLeftSimple_of_equiv {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) (hA : IsLeftSimple A) : IsLeftSimple B := by
  have hNtA : Nontrivial A := hA.1
  refine ⟨e.symm.toAddEquiv.toEquiv.nontrivial, fun J hJ ↦ ?_⟩
  let I : SkewLeftBrace.Subbrace A := J.comap e.toSkewLeftBraceHom
  have hI : I.IsLeftIdeal := fun a x hx ↦ by
    rw [SkewLeftBrace.Subbrace.mem_comap, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply,
      e.map_lambdaFun]
    exact hJ (e a) (e x) hx
  rcases hA.2 I hI with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun b hb ↦ ?_)
    have hmem : e.symm b ∈ I := by
      simpa [I, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply] using hb
    rw [hbot, SkewLeftBrace.Subbrace.mem_bot] at hmem
    rw [SkewLeftBrace.Subbrace.mem_bot, ← e.apply_symm_apply b, hmem, e.map_zero]
  · refine Or.inr (eq_top_iff.mpr fun b _ ↦ ?_)
    have hmem : e.symm b ∈ I := htop ▸ SkewLeftBrace.Subbrace.mem_top (e.symm b)
    simpa [I, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply] using hmem

/-- Skew left brace isomorphisms preserve `IsLeftSimple`. -/
theorem isLeftSimple_congr {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) : IsLeftSimple A ↔ IsLeftSimple B :=
  ⟨isLeftSimple_of_equiv e, isLeftSimple_of_equiv e.symm⟩

private def mulAutMultiplicativeOfAddAut {A : Type*} [AddGroup A] (φ : AddAut A) :
    MulAut (Multiplicative A) where
  toFun x := Multiplicative.ofAdd (φ x.toAdd)
  invFun x := Multiplicative.ofAdd (φ.symm x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (φ (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (φ x.toAdd + φ y.toAdd)
    rw [map_add]

/-- The additive group `Multiplicative A` of any left-simple skew left brace $A$ is
characteristically simple. -/
theorem isCharacteristicallySimple_multiplicative_of_isLeftSimple {A : Type*} [SkewLeftBrace A]
    (hA : IsLeftSimple A) : Group.IsCharacteristicallySimple (Multiplicative A) := by
  have hNtA : Nontrivial A := hA.1
  refine Group.isCharacteristicallySimple_iff.mpr
    ⟨Multiplicative.ofAdd.injective.nontrivial, fun C hC ↦ ?_⟩
  let L : AddSubgroup A := AddSubgroup.toSubgroup.symm C
  have hLchar : L.Characteristic :=
    AddSubgroup.characteristic_iff_comap_le.mpr fun φ x hx ↦
      Subgroup.characteristic_iff_comap_le.mp hC (mulAutMultiplicativeOfAddAut φ) hx
  rcases hA.2 (SkewLeftBrace.Subbrace.ofCharacteristicAddSubgroup L)
      (SkewLeftBrace.Subbrace.isStrongLeftIdeal_ofCharacteristicAddSubgroup L).isLeftIdeal with
    hbot | htop
  · left
    have hLbot : L = ⊥ := by
      rw [← SkewLeftBrace.Subbrace.toAddSubgroup_ofCharacteristicAddSubgroup L, hbot,
        SkewLeftBrace.Subbrace.toAddSubgroup_bot]
    exact AddSubgroup.toSubgroup.symm.injective (hLbot.trans (map_bot _).symm)
  · right
    have hLtop : L = ⊤ := by
      rw [← SkewLeftBrace.Subbrace.toAddSubgroup_ofCharacteristicAddSubgroup L, htop,
        SkewLeftBrace.Subbrace.toAddSubgroup_top]
    exact AddSubgroup.toSubgroup.symm.injective (hLtop.trans (map_top _).symm)

/-- A skew left brace $A$ is **almost trivial** if $a \cdot b = b + a$ for all $a, b \in A$. -/
def IsAlmostTrivial (A : Type*) [SkewLeftBrace A] : Prop := ∀ a b : A, a * b = b + a

/-- Definitional unfolding of `IsAlmostTrivial`. -/
theorem isAlmostTrivial_def (A : Type*) [SkewLeftBrace A] :
    IsAlmostTrivial A = (∀ a b : A, a * b = b + a) := rfl

/-- Characterization of `IsAlmostTrivial`. -/
@[simp, grind =]
theorem isAlmostTrivial_iff {A : Type*} [SkewLeftBrace A] :
    IsAlmostTrivial A ↔ ∀ a b : A, a * b = b + a := Iff.rfl

private lemma isAlmostTrivial_of_equiv {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) (hA : IsAlmostTrivial A) : IsAlmostTrivial B := fun x y ↦
  e.symm.toAddEquiv.injective <| by
    change e.symm (x * y) = e.symm (y + x)
    rw [e.symm.map_mul, e.symm.map_add, hA]

/-- Skew left brace isomorphisms preserve `IsAlmostTrivial`. -/
theorem isAlmostTrivial_congr {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv A B) : IsAlmostTrivial A ↔ IsAlmostTrivial B :=
  ⟨isAlmostTrivial_of_equiv e, isAlmostTrivial_of_equiv e.symm⟩

/-- In an almost trivial skew left brace, $\lambda_a(x) = -a + x + a$ for all $a, x \in A$. -/
theorem lambdaFun_eq_of_isAlmostTrivial {A : Type*} [SkewLeftBrace A] (h : IsAlmostTrivial A)
    (a x : A) : SkewLeftBrace.lambdaFun a x = -a + x + a := by
  rw [SkewLeftBrace.lambdaFun_apply, h a x, ← add_assoc]

/-- In an almost trivial skew left brace, multiplicative and additive inverses coincide
($a^{-1} = -a$). -/
theorem inv_eq_neg_of_isAlmostTrivial {A : Type*} [SkewLeftBrace A] (h : IsAlmostTrivial A)
    (a : A) : a⁻¹ = -a := by
  apply mul_right_cancel (b := a)
  rw [inv_mul_cancel, SkewLeftBrace.one_eq_zero, h (-a) a, add_neg_cancel]

/-- Type wrapper equipping an arbitrary group $G$ with the **almost trivial skew left brace**
structure $\mathrm{aTriv}(G) = (G, \cdot, \cdot^{\mathrm{opp}})$, in which $(x + y) = x \cdot y$
and $(x \cdot_{\mathrm{brace}} y) = y \cdot x$ in $G$. -/
structure AlmostTrivialSkewLeftBrace (G : Type*) where
  /-- Wrap an element of $G$ into `AlmostTrivialSkewLeftBrace G`. -/
  ofMul ::
  /-- Extract the underlying element of $G$ from `AlmostTrivialSkewLeftBrace G`. -/
  toMul : G

namespace AlmostTrivialSkewLeftBrace

variable {G : Type*}

@[ext]
theorem ext {x y : AlmostTrivialSkewLeftBrace G} (h : x.toMul = y.toMul) : x = y := by
  cases x; cases y; cases h; rfl

@[simp] theorem toMul_ofMul (g : G) : (ofMul g).toMul = g := rfl
@[simp] theorem ofMul_toMul (x : AlmostTrivialSkewLeftBrace G) : ofMul x.toMul = x := rfl

variable (G) in
/-- Underlying bijection between `AlmostTrivialSkewLeftBrace G` and $G$. -/
def equiv : AlmostTrivialSkewLeftBrace G ≃ G := ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional unfolding of `AlmostTrivialSkewLeftBrace.equiv`. -/
theorem equiv_def : equiv G = ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : AlmostTrivialSkewLeftBrace G) : equiv G x = x.toMul := rfl
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofMul g := rfl

/-- Additive group structure on `AlmostTrivialSkewLeftBrace G` coinciding with multiplication on
$G$. -/
scoped instance instAddGroup [Group G] : AddGroup (AlmostTrivialSkewLeftBrace G) where
  zero := ofMul 1
  add x y := ofMul (x.toMul * y.toMul)
  neg x := ofMul x.toMul⁻¹
  sub x y := ofMul (x.toMul * y.toMul⁻¹)
  nsmul n x := ofMul (x.toMul ^ n)
  zsmul n x := ofMul (x.toMul ^ n)
  add_assoc x y z := by exact ext (mul_assoc x.toMul y.toMul z.toMul)
  zero_add x := by exact ext (one_mul x.toMul)
  add_zero x := by exact ext (mul_one x.toMul)
  neg_add_cancel x := by exact ext (inv_mul_cancel x.toMul)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := by exact ext (pow_zero x.toMul)
  nsmul_succ n x := by exact ext (pow_succ x.toMul n)
  zsmul_zero' x := by exact ext (DivInvMonoid.zpow_zero' x.toMul)
  zsmul_succ' n x := by exact ext (DivInvMonoid.zpow_succ' n x.toMul)
  zsmul_neg' n x := by exact ext (DivInvMonoid.zpow_neg' n x.toMul)

/-- Multiplicative group structure on `AlmostTrivialSkewLeftBrace G` given by opposite
multiplication $(x \cdot y).toMul = y.toMul \cdot x.toMul$ in $G$. -/
scoped instance instGroup [Group G] : Group (AlmostTrivialSkewLeftBrace G) where
  one := ofMul 1
  mul x y := ofMul (y.toMul * x.toMul)
  inv x := ofMul x.toMul⁻¹
  mul_assoc x y z := by exact ext (mul_assoc z.toMul y.toMul x.toMul).symm
  one_mul x := by exact ext (mul_one x.toMul)
  mul_one x := by exact ext (one_mul x.toMul)
  inv_mul_cancel x := by exact ext (mul_inv_cancel x.toMul)

@[simp, grind =] theorem toMul_zero [Group G] : (0 : AlmostTrivialSkewLeftBrace G).toMul = 1 := rfl
@[grind =] theorem toMul_one [Group G] : (1 : AlmostTrivialSkewLeftBrace G).toMul = 1 := rfl
@[simp, grind =] theorem toMul_add [Group G] (x y : AlmostTrivialSkewLeftBrace G) :
    (x + y).toMul = x.toMul * y.toMul := rfl
@[simp, grind =] theorem toMul_neg [Group G] (x : AlmostTrivialSkewLeftBrace G) :
    (-x).toMul = x.toMul⁻¹ := rfl
@[simp, grind =] theorem toMul_sub [Group G] (x y : AlmostTrivialSkewLeftBrace G) :
    (x - y).toMul = x.toMul * y.toMul⁻¹ := rfl
@[simp, grind =] theorem toMul_mul [Group G] (x y : AlmostTrivialSkewLeftBrace G) :
    (x * y).toMul = y.toMul * x.toMul := rfl
@[simp, grind =] theorem toMul_inv [Group G] (x : AlmostTrivialSkewLeftBrace G) :
    x⁻¹.toMul = x.toMul⁻¹ := rfl

/-- Almost trivial skew left brace instance on `AlmostTrivialSkewLeftBrace G` for any group $G$. -/
scoped instance instSkewLeftBrace [Group G] : SkewLeftBrace (AlmostTrivialSkewLeftBrace G) where
  mul_add a b c := by
    exact ext (by simp only [toMul_mul, toMul_add, toMul_sub, mul_assoc, mul_inv_cancel_left])

/-- `AlmostTrivialSkewLeftBrace G` satisfies `IsAlmostTrivial`. -/
theorem isAlmostTrivial [Group G] : IsAlmostTrivial (AlmostTrivialSkewLeftBrace G) :=
  fun _ _ ↦ ext rfl

/-- In `AlmostTrivialSkewLeftBrace G`, `lambdaFun a x` acts on $G$ as conjugation by $a^{-1}$:
$g \mapsto a^{-1} g a$. -/
@[grind =]
theorem toMul_lambdaFun [Group G] (a x : AlmostTrivialSkewLeftBrace G) :
    (SkewLeftBrace.lambdaFun a x).toMul = a.toMul⁻¹ * x.toMul * a.toMul := by
  rw [SkewLeftBrace.lambdaFun_apply, toMul_add, toMul_neg, toMul_mul, mul_assoc]

/-- `Nontrivial` instance on `AlmostTrivialSkewLeftBrace G`. -/
scoped instance instNontrivial [Nontrivial G] : Nontrivial (AlmostTrivialSkewLeftBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- `Fintype` instance on `AlmostTrivialSkewLeftBrace G`. -/
scoped instance instFintype [Fintype G] : Fintype (AlmostTrivialSkewLeftBrace G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- `Finite` instance on `AlmostTrivialSkewLeftBrace G`. -/
scoped instance instFinite [Finite G] : Finite (AlmostTrivialSkewLeftBrace G) :=
  Finite.of_equiv G (equiv G).symm

variable (G) in
/-- Canonical group isomorphism identifying the additive group
`Multiplicative (AlmostTrivialSkewLeftBrace G)` with $G$. -/
def toAddGroupMulEquiv [Group G] : Multiplicative (AlmostTrivialSkewLeftBrace G) ≃* G where
  toFun x := x.toAdd.toMul
  invFun g := Multiplicative.ofAdd (ofMul g)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toAddGroupMulEquiv_apply [Group G] (x : Multiplicative (AlmostTrivialSkewLeftBrace G)) :
    toAddGroupMulEquiv G x = x.toAdd.toMul := rfl

@[simp, grind =]
theorem toAddGroupMulEquiv_symm_apply [Group G] (g : G) :
    (toAddGroupMulEquiv G).symm g = Multiplicative.ofAdd (ofMul g) := rfl

variable (G) in
/-- Canonical group isomorphism identifying the circle group `AlmostTrivialSkewLeftBrace G` with
$G$ via inversion $x \mapsto x.toMul^{-1}$. -/
def toMulGroupMulEquiv [Group G] : AlmostTrivialSkewLeftBrace G ≃* G where
  toFun x := x.toMul⁻¹
  invFun g := ofMul g⁻¹
  left_inv x := by exact ext (inv_inv x.toMul)
  right_inv g := by exact inv_inv g
  map_mul' x y := by exact mul_inv_rev y.toMul x.toMul

@[simp, grind =]
theorem toMulGroupMulEquiv_apply [Group G] (x : AlmostTrivialSkewLeftBrace G) :
    toMulGroupMulEquiv G x = x.toMul⁻¹ := rfl

@[simp, grind =]
theorem toMulGroupMulEquiv_symm_apply [Group G] (g : G) :
    (toMulGroupMulEquiv G).symm g = ofMul g⁻¹ := rfl

/-- Functorial skew left brace isomorphism induced on `AlmostTrivialSkewLeftBrace` by a group
isomorphism $G_1 \simeq^* G_2$. -/
def congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    SkewLeftBraceEquiv (AlmostTrivialSkewLeftBrace G₁) (AlmostTrivialSkewLeftBrace G₂) where
  toFun x := ofMul (e x.toMul)
  invFun y := ofMul (e.symm y.toMul)
  left_inv x := by exact ext (e.symm_apply_apply x.toMul)
  right_inv y := by exact ext (e.apply_symm_apply y.toMul)
  map_add' x y := by exact ext (e.map_mul x.toMul y.toMul)
  map_mul' x y := by exact ext (e.map_mul y.toMul x.toMul)

@[simp, grind =]
theorem congr_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (x : AlmostTrivialSkewLeftBrace G₁) : congr e x = ofMul (e x.toMul) := rfl

@[simp, grind =]
theorem congr_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (y : AlmostTrivialSkewLeftBrace G₂) : (congr e).symm y = ofMul (e.symm y.toMul) := rfl

/-- Every subgroup $H \le G$ defines a subbrace of `AlmostTrivialSkewLeftBrace G`. -/
def subbraceOfSubgroup [Group G] (H : Subgroup G) :
    SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace G) where
  carrier := {x | x.toMul ∈ H}
  zero_mem' := by exact H.one_mem
  add_mem' hx hy := by exact H.mul_mem hx hy
  neg_mem' hx := by exact H.inv_mem hx
  mul_mem' hx hy := by exact H.mul_mem hy hx
  inv_mem' hx := by exact H.inv_mem hx

@[simp, grind =]
theorem mem_subbraceOfSubgroup [Group G] (H : Subgroup G) {x : AlmostTrivialSkewLeftBrace G} :
    x ∈ subbraceOfSubgroup H ↔ x.toMul ∈ H := Iff.rfl

@[simp, grind =]
theorem subbraceOfSubgroup_bot [Group G] : subbraceOfSubgroup (⊥ : Subgroup G) = ⊥ := by
  ext x; simp [AlmostTrivialSkewLeftBrace.ext_iff]

@[simp, grind =]
theorem subbraceOfSubgroup_top [Group G] : subbraceOfSubgroup (⊤ : Subgroup G) = ⊤ := by
  ext x; simp

theorem subbraceOfSubgroup_injective [Group G] :
    Function.Injective (subbraceOfSubgroup (G := G)) := fun _ _ h ↦ by
  ext g; simpa using SetLike.ext_iff.mp h (ofMul g)

/-- Underlying subgroup of $G$ associated with a subbrace of `AlmostTrivialSkewLeftBrace G`. -/
def subgroupOfSubbrace [Group G]
    (I : SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace G)) : Subgroup G where
  carrier := {g | ofMul g ∈ I}
  one_mem' := by exact I.zero_mem'
  mul_mem' hx hy := by exact I.add_mem' hx hy
  inv_mem' hx := by exact I.neg_mem' hx

@[simp, grind =]
theorem mem_subgroupOfSubbrace [Group G]
    (I : SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace G)) {g : G} :
    g ∈ subgroupOfSubbrace I ↔ ofMul g ∈ I := Iff.rfl

@[simp, grind =]
theorem subbraceOfSubgroup_subgroupOfSubbrace [Group G]
    (I : SkewLeftBrace.Subbrace (AlmostTrivialSkewLeftBrace G)) :
    subbraceOfSubgroup (subgroupOfSubbrace I) = I := by ext x; simp

/-- A subbrace `subbraceOfSubgroup H` of `AlmostTrivialSkewLeftBrace G` is a left ideal if and
only if $H$ is normal in $G$. -/
theorem isLeftIdeal_subbraceOfSubgroup_iff [Group G] (H : Subgroup G) :
    (subbraceOfSubgroup H).IsLeftIdeal ↔ H.Normal := by
  rw [SkewLeftBrace.Subbrace.isLeftIdeal_iff]
  refine ⟨fun h ↦ ⟨fun n hn g ↦ by simpa [mul_assoc] using h (ofMul g⁻¹) (ofMul n) hn⟩,
    fun hN a x hx ↦ ?_⟩
  rw [mem_subbraceOfSubgroup, toMul_lambdaFun]
  simpa [mul_assoc] using hN.conj_mem x.toMul hx a.toMul⁻¹

end AlmostTrivialSkewLeftBrace

open scoped AlmostTrivialSkewLeftBrace

/-- Any almost trivial skew left brace $A$ is canonically isomorphic to
`AlmostTrivialSkewLeftBrace (Multiplicative A)` via $a \mapsto \mathrm{ofMul}(\mathrm{ofAdd}(a))$.
-/
def equivAlmostTrivialAddOfIsAlmostTrivial {A : Type*} [SkewLeftBrace A] (h : IsAlmostTrivial A) :
    SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace (Multiplicative A)) where
  toFun a := AlmostTrivialSkewLeftBrace.ofMul (Multiplicative.ofAdd a)
  invFun x := x.toMul.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' a b := by exact AlmostTrivialSkewLeftBrace.ext (congrArg Multiplicative.ofAdd (h a b))

@[simp, grind =]
theorem equivAlmostTrivialAddOfIsAlmostTrivial_apply {A : Type*} [SkewLeftBrace A]
    (h : IsAlmostTrivial A) (a : A) :
    equivAlmostTrivialAddOfIsAlmostTrivial h a =
      AlmostTrivialSkewLeftBrace.ofMul (Multiplicative.ofAdd a) := rfl

/-- Any almost trivial skew left brace $A$ is canonically isomorphic to
`AlmostTrivialSkewLeftBrace A` (built on the circle group $(A, \cdot)$) via
$a \mapsto \mathrm{ofMul}(a^{-1})$. -/
def equivAlmostTrivialMulOfIsAlmostTrivial {A : Type*} [SkewLeftBrace A] (h : IsAlmostTrivial A) :
    SkewLeftBraceEquiv A (AlmostTrivialSkewLeftBrace A) where
  toFun a := AlmostTrivialSkewLeftBrace.ofMul a⁻¹
  invFun x := x.toMul⁻¹
  left_inv a := by exact inv_inv a
  right_inv x := by exact AlmostTrivialSkewLeftBrace.ext (inv_inv x.toMul)
  map_add' a b := by
    refine AlmostTrivialSkewLeftBrace.ext ?_
    rw [AlmostTrivialSkewLeftBrace.toMul_add, inv_eq_neg_of_isAlmostTrivial h (a + b),
      neg_add_rev, ← inv_eq_neg_of_isAlmostTrivial h a, ← inv_eq_neg_of_isAlmostTrivial h b,
      h a⁻¹ b⁻¹]
  map_mul' a b := by exact AlmostTrivialSkewLeftBrace.ext (mul_inv_rev a b)

@[simp, grind =]
theorem equivAlmostTrivialMulOfIsAlmostTrivial_apply {A : Type*} [SkewLeftBrace A]
    (h : IsAlmostTrivial A) (a : A) :
    equivAlmostTrivialMulOfIsAlmostTrivial h a = AlmostTrivialSkewLeftBrace.ofMul a⁻¹ := rfl

/-- For every prime $p$, the trivial skew left brace `TrivialSkewLeftBrace (ZMod p)` is
left-simple. -/
theorem isLeftSimple_trivialSkewLeftBrace_zmod {p : ℕ} (hp : p.Prime) :
    IsLeftSimple (TrivialSkewLeftBrace (ZMod p)) := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (TrivialSkewLeftBrace (ZMod p)) = p := by
    rw [Nat.card_congr (TrivialSkewLeftBrace.equiv (ZMod p)), Nat.card_zmod]
  have hpCard : (Nat.card (TrivialSkewLeftBrace (ZMod p))).Prime := hcard.symm ▸ hp
  exact ⟨inferInstance, fun I _ ↦ SkewLeftBrace.subbrace_eq_bot_or_eq_top_of_prime_card hpCard I⟩

/-- For every non-abelian simple group $S$, the almost trivial skew left brace
`AlmostTrivialSkewLeftBrace S` is left-simple. -/
theorem isLeftSimple_almostTrivialSkewLeftBrace (S : Type*) [Group S]
    [hS : Group.IsNonabelianSimple S] :
    IsLeftSimple (AlmostTrivialSkewLeftBrace S) := by
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  let H : Subgroup S := AlmostTrivialSkewLeftBrace.subgroupOfSubbrace I
  have hSub : AlmostTrivialSkewLeftBrace.subbraceOfSubgroup H = I :=
    AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_subgroupOfSubbrace I
  have hNorm : H.Normal :=
    (AlmostTrivialSkewLeftBrace.isLeftIdeal_subbraceOfSubgroup_iff H).mp (hSub.symm ▸ hI)
  rcases hS.toIsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
  · exact Or.inl (by rw [← hSub, hbot, AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_bot])
  · exact Or.inr (by rw [← hSub, htop, AlmostTrivialSkewLeftBrace.subbraceOfSubgroup_top])

end BasicDefinitions

/-! ### 2. Canonical Actions, Left Ideals $J_1, J_2$, and Automorphism Transport -/

section CanonicalActionsAndLeftIdeals

/-- Additive conjugation automorphism $x \mapsto a + x - a$ of $(A, +)$. -/
def addConjAddAut {A : Type*} [AddGroup A] (a : A) : AddAut A where
  toFun x := a + x - a
  invFun x := -a + x + a
  left_inv x := by simp [sub_eq_add_neg, add_assoc]
  right_inv x := by simp [sub_eq_add_neg, add_assoc]
  map_add' x y := by simp [sub_eq_add_neg, add_assoc]

@[simp, grind =] theorem addConjAddAut_apply {A : Type*} [AddGroup A] (a x : A) :
    addConjAddAut a x = a + x - a := rfl
@[simp, grind =] theorem addConjAddAut_symm_apply {A : Type*} [AddGroup A] (a x : A) :
    (addConjAddAut a).symm x = -a + x + a := rfl

/-- Group homomorphism `Multiplicative A →* Multiplicative (AddAut A)` sending $a$ to additive
conjugation $x \mapsto a + x - a$. -/
def addConj {A : Type*} [AddGroup A] : Multiplicative A →* Multiplicative (AddAut A) where
  toFun g := Multiplicative.ofAdd (addConjAddAut g.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; ext x; simp [toAdd_one]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective; ext x
    change addConjAddAut (g.toAdd + h.toAdd) x = addConjAddAut g.toAdd (addConjAddAut h.toAdd x)
    simp [addConjAddAut_apply, sub_eq_add_neg, add_assoc]

@[simp, grind =] theorem addConj_apply {A : Type*} [AddGroup A] (g : Multiplicative A) (x : A) :
    (addConj g).toAdd x = g.toAdd + x - g.toAdd := rfl

/-- Conjugating `addConj (ofAdd a)` by $\varphi \in \mathrm{Aut}(A, +)$ yields
`addConj (ofAdd (φ a))`. -/
theorem mul_addConj_mul_inv {A : Type*} [AddGroup A] (φ : Multiplicative (AddAut A)) (a : A) :
    φ * addConj (Multiplicative.ofAdd a) * φ⁻¹ =
      addConj (Multiplicative.ofAdd (φ.toAdd a)) := by
  apply Multiplicative.toAdd.injective; ext x
  change φ.toAdd (a + φ.toAdd.symm x - a) = φ.toAdd a + x - φ.toAdd a
  rw [map_sub, map_add, AddEquiv.apply_symm_apply]

/-- The inner additive automorphism subgroup `(addConj (A := A)).range` is normal in
`Multiplicative (AddAut A)`. -/
scoped instance instNormalRangeAddConj {A : Type*} [AddGroup A] :
    (addConj (A := A)).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ φ
    exact ⟨Multiplicative.ofAdd (φ.toAdd g.toAdd), (mul_addConj_mul_inv φ g.toAdd).symm⟩

/-- For an element $a$ of a skew left brace $A$, `rhoAddAut a` is the additive automorphism
$x \mapsto a \cdot x - a$ of $(A, +)$ with inverse $x \mapsto a^{-1} \cdot x - a^{-1}$. -/
def rhoAddAut {A : Type*} [SkewLeftBrace A] (a : A) : AddAut A where
  toFun x := a * x - a
  invFun x := a⁻¹ * x - a⁻¹
  left_inv x := by
    dsimp only
    rw [SkewLeftBrace.mul_sub, ← mul_assoc, inv_mul_cancel, SkewLeftBrace.one_eq_zero,
      SkewLeftBrace.zero_mul, sub_zero, add_sub_cancel_right]
  right_inv x := by
    dsimp only
    rw [SkewLeftBrace.mul_sub, ← mul_assoc, mul_inv_cancel, SkewLeftBrace.one_eq_zero,
      SkewLeftBrace.zero_mul, sub_zero, add_sub_cancel_right]
  map_add' x y := by rw [SkewLeftBrace.mul_add, add_sub_assoc]

@[simp, grind =] theorem rhoAddAut_apply {A : Type*} [SkewLeftBrace A] (a x : A) :
    rhoAddAut a x = a * x - a := rfl
@[simp, grind =] theorem rhoAddAut_symm_apply {A : Type*} [SkewLeftBrace A] (a x : A) :
    (rhoAddAut a).symm x = a⁻¹ * x - a⁻¹ := rfl

/-- Canonical right-translation action homomorphism $\rho : (A, \cdot) \to \mathrm{Aut}(A, +)$
sending $a \in A$ to $x \mapsto a \cdot x - a$. -/
def rho {A : Type*} [SkewLeftBrace A] : A →* Multiplicative (AddAut A) where
  toFun a := Multiplicative.ofAdd (rhoAddAut a)
  map_one' := by
    apply Multiplicative.toAdd.injective; ext x
    change (1 : A) * x - 1 = x
    rw [SkewLeftBrace.one_eq_zero, SkewLeftBrace.zero_mul, sub_zero]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective; ext x
    change (a * b) * x - a * b = a * (b * x - b) - a
    rw [SkewLeftBrace.mul_sub, add_sub_cancel_right, mul_assoc]

@[simp, grind =] theorem rho_apply {A : Type*} [SkewLeftBrace A] (a x : A) :
    (rho a).toAdd x = a * x - a := rfl

/-- Relation $\rho_a = \mathrm{conj}(a) \circ \lambda_a$ in `Multiplicative (AddAut A)`. -/
theorem rho_eq_addConj_mul_lambda {A : Type*} [SkewLeftBrace A] (a : A) :
    rho a = addConj (Multiplicative.ofAdd a) * SkewLeftBrace.lambda a := by
  apply Multiplicative.toAdd.injective; ext x
  change a * x - a = a + (-a + a * x) - a
  rw [add_neg_cancel_left]

/-- Inverse relation $\lambda_a = \mathrm{conj}(-a) \circ \rho_a$ in `Multiplicative (AddAut A)`. -/
theorem lambda_eq_addConj_neg_mul_rho {A : Type*} [SkewLeftBrace A] (a : A) :
    SkewLeftBrace.lambda a = addConj (Multiplicative.ofAdd (-a)) * rho a := by
  have hinv : addConj (Multiplicative.ofAdd (-a)) = (addConj (Multiplicative.ofAdd a))⁻¹ := by
    rw [← map_inv]; rfl
  rw [rho_eq_addConj_mul_lambda, hinv, inv_mul_cancel_left]

/-- Subgroup join equality $\mathrm{Im}(\lambda) \sqcup \mathrm{Inn}(A, +) =
\mathrm{Im}(\rho) \sqcup \mathrm{Inn}(A, +)$ in `Multiplicative (AddAut A)`. -/
theorem lambda_range_sup_addConj_range_eq_rho_range_sup_addConj_range
    {A : Type*} [SkewLeftBrace A] :
    (SkewLeftBrace.lambda (A := A)).range ⊔ (addConj (A := A)).range =
      (rho (A := A)).range ⊔ (addConj (A := A)).range := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨a, rfl⟩
    rw [lambda_eq_addConj_neg_mul_rho]
    exact mul_mem (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd (-a), rfl⟩)
      (Subgroup.mem_sup_left ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    rw [rho_eq_addConj_mul_lambda]
    exact mul_mem (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd a, rfl⟩)
      (Subgroup.mem_sup_left ⟨a, rfl⟩)

/-- Pointwise product equality $\mathrm{Im}(\lambda) \cdot \mathrm{Inn}(A, +) =
\mathrm{Im}(\rho) \cdot \mathrm{Inn}(A, +)$ in `Multiplicative (AddAut A)`. -/
theorem lambda_range_mul_addConj_range_eq_rho_range_mul_addConj_range
    {A : Type*} [SkewLeftBrace A] :
    ((SkewLeftBrace.lambda (A := A)).range : Set (Multiplicative (AddAut A))) *
        ((addConj (A := A)).range : Set (Multiplicative (AddAut A))) =
      ((rho (A := A)).range : Set (Multiplicative (AddAut A))) *
        ((addConj (A := A)).range : Set (Multiplicative (AddAut A))) := by
  rw [← Subgroup.mul_normal (SkewLeftBrace.lambda (A := A)).range (addConj (A := A)).range,
    ← Subgroup.mul_normal (rho (A := A)).range (addConj (A := A)).range,
    lambda_range_sup_addConj_range_eq_rho_range_sup_addConj_range]

private lemma lambdaFun_mem_preimage_addConj_lambda_range {A : Type*} [SkewLeftBrace A]
    (a : A) {x : A}
    (hx : addConj (Multiplicative.ofAdd x) ∈ (SkewLeftBrace.lambda (A := A)).range) :
    addConj (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) ∈
      (SkewLeftBrace.lambda (A := A)).range := by
  obtain ⟨b, hb⟩ := hx
  have hconj := mul_addConj_mul_inv (SkewLeftBrace.lambda a) x
  change _ = addConj (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) at hconj
  rw [← hconj, ← hb]
  exact ⟨a * b * a⁻¹, by rw [map_mul, map_mul, map_inv]⟩

/-- Tsang's first canonical left ideal $J_1 = \mathrm{conj}^{-1}(\mathrm{Im}(\lambda))$ of a skew
left brace $A$. -/
def tsangFirstLeftIdeal (A : Type*) [SkewLeftBrace A] : SkewLeftBrace.Subbrace A :=
  SkewLeftBrace.Subbrace.ofLambdaInvariant
    (AddSubgroup.toSubgroup.symm ((SkewLeftBrace.lambda (A := A)).range.comap addConj))
    (by intro a x hx; exact lambdaFun_mem_preimage_addConj_lambda_range a hx)

/-- Carrier characterization of `tsangFirstLeftIdeal`. -/
theorem tsangFirstLeftIdeal_def (A : Type*) [SkewLeftBrace A] :
    (tsangFirstLeftIdeal A : Set A) =
      {x : A | addConj (Multiplicative.ofAdd x) ∈ (SkewLeftBrace.lambda (A := A)).range} := rfl

@[simp, grind =]
theorem mem_tsangFirstLeftIdeal {A : Type*} [SkewLeftBrace A] {x : A} :
    x ∈ tsangFirstLeftIdeal A ↔
      addConj (Multiplicative.ofAdd x) ∈ (SkewLeftBrace.lambda (A := A)).range := Iff.rfl

/-- `tsangFirstLeftIdeal A` is a left ideal of $A$. -/
theorem isLeftIdeal_tsangFirstLeftIdeal (A : Type*) [SkewLeftBrace A] :
    (tsangFirstLeftIdeal A).IsLeftIdeal :=
  SkewLeftBrace.Subbrace.isLeftIdeal_ofLambdaInvariant _ _

private lemma mul_eq_add_of_rho_eq_one {A : Type*} [SkewLeftBrace A] {x : A} (hx : rho x = 1)
    (w : A) : x * w = w + x :=
  sub_eq_iff_eq_add.mp (congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd w) hx)

private lemma inv_eq_neg_of_rho_eq_one {A : Type*} [SkewLeftBrace A] {x : A} (hx : rho x = 1) :
    x⁻¹ = -x := by
  apply mul_left_cancel (a := x)
  rw [mul_inv_cancel, SkewLeftBrace.one_eq_zero, mul_eq_add_of_rho_eq_one hx (-x), neg_add_cancel]

private lemma rho_lambdaFun_eq_one_of_rho_eq_one {A : Type*} [SkewLeftBrace A] (a : A) {x : A}
    (hx : rho x = 1) : rho (SkewLeftBrace.lambdaFun a x) = 1 := by
  have hx_inv : rho x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
  let g : A := a * x⁻¹ * a⁻¹
  have hg : rho g = 1 := by
    change rho (a * x⁻¹ * a⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, hx, inv_one, mul_one, mul_inv_cancel]
  have hg_eq : g = -SkewLeftBrace.lambdaFun a x := by
    calc
      g = a * (x⁻¹ * a⁻¹) := mul_assoc a x⁻¹ a⁻¹
      _ = a * (a⁻¹ + x⁻¹) := by rw [mul_eq_add_of_rho_eq_one hx_inv a⁻¹]
      _ = a * (a⁻¹ - x) := by rw [inv_eq_neg_of_rho_eq_one hx, sub_eq_add_neg]
      _ = a * a⁻¹ - a * x + a := SkewLeftBrace.mul_sub a a⁻¹ x
      _ = -(a * x) + a := by rw [mul_inv_cancel, SkewLeftBrace.one_eq_zero, zero_sub]
      _ = -(-a + a * x) := by rw [neg_add_rev, neg_neg]
      _ = -SkewLeftBrace.lambdaFun a x := rfl
  have hlam_eq : SkewLeftBrace.lambdaFun a x = g⁻¹ := by
    rw [inv_eq_neg_of_rho_eq_one hg, hg_eq, neg_neg]
  rw [hlam_eq, map_inv, hg, inv_one]

/-- Tsang's second canonical left ideal $J_2 = \ker(\rho)$ of a skew left brace $A$. -/
def tsangSecondLeftIdeal (A : Type*) [SkewLeftBrace A] : SkewLeftBrace.Subbrace A where
  carrier := {x : A | rho x = 1}
  zero_mem' := by change rho (0 : A) = 1; rw [← SkewLeftBrace.one_eq_zero, map_one]
  add_mem' {x y} hx hy := by
    change rho (x + y) = 1
    rw [← mul_eq_add_of_rho_eq_one hy x, map_mul, hy, hx, mul_one]
  neg_mem' {x} hx := by
    change rho (-x) = 1
    rw [← inv_eq_neg_of_rho_eq_one hx, map_inv, hx, inv_one]
  mul_mem' {x y} hx hy := by
    change rho (x * y) = 1
    rw [map_mul, hx, hy, mul_one]
  inv_mem' {x} hx := by
    change rho x⁻¹ = 1
    rw [map_inv, hx, inv_one]

/-- Carrier characterization of `tsangSecondLeftIdeal`. -/
theorem tsangSecondLeftIdeal_def (A : Type*) [SkewLeftBrace A] :
    (tsangSecondLeftIdeal A : Set A) = {x : A | rho x = 1} := rfl

@[simp, grind =]
theorem mem_tsangSecondLeftIdeal {A : Type*} [SkewLeftBrace A] {x : A} :
    x ∈ tsangSecondLeftIdeal A ↔ rho x = 1 := Iff.rfl

/-- `tsangSecondLeftIdeal A` is a left ideal of $A$. -/
theorem isLeftIdeal_tsangSecondLeftIdeal (A : Type*) [SkewLeftBrace A] :
    (tsangSecondLeftIdeal A).IsLeftIdeal :=
  fun a _ hx ↦ rho_lambdaFun_eq_one_of_rho_eq_one a hx

/-- `tsangSecondLeftIdeal A` equals $\top$ if and only if $A$ is almost trivial. -/
theorem tsangSecondLeftIdeal_eq_top_iff {A : Type*} [SkewLeftBrace A] :
    tsangSecondLeftIdeal A = ⊤ ↔ IsAlmostTrivial A := by
  rw [eq_top_iff, isAlmostTrivial_iff]
  refine ⟨fun h a b ↦ mul_eq_add_of_rho_eq_one
    (mem_tsangSecondLeftIdeal.mp (h (SkewLeftBrace.Subbrace.mem_top a))) b, fun h x _ ↦ ?_⟩
  rw [mem_tsangSecondLeftIdeal]
  apply Multiplicative.toAdd.injective; ext b
  change x * b - x = b
  rw [h x b, add_sub_cancel_right]

/-- `tsangSecondLeftIdeal A` equals $\bot$ if and only if $\rho$ is injective. -/
theorem tsangSecondLeftIdeal_eq_bot_iff {A : Type*} [SkewLeftBrace A] :
    tsangSecondLeftIdeal A = ⊥ ↔ Function.Injective (rho (A := A)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [Subgroup.mem_bot, SkewLeftBrace.one_eq_zero]
    exact SkewLeftBrace.Subbrace.mem_bot.mp (h hx)
  · rw [SkewLeftBrace.Subbrace.mem_bot, ← SkewLeftBrace.one_eq_zero]
    exact Subgroup.mem_bot.mp (h hx)

section TransportAlongMulEquiv

variable {A G : Type*} [SkewLeftBrace A] [Group G]

/-- Automorphism group isomorphism `Multiplicative (AddAut A) ≃* MulAut G` induced by a group
isomorphism `e : Multiplicative A ≃* G`. -/
def autMulEquiv (e : Multiplicative A ≃* G) : Multiplicative (AddAut A) ≃* MulAut G where
  toFun φ :=
    { toFun := fun g ↦ e (Multiplicative.ofAdd (φ.toAdd (e.symm g).toAdd))
      invFun := fun g ↦ e (Multiplicative.ofAdd (φ.toAdd.symm (e.symm g).toAdd))
      left_inv := fun g ↦ by simp
      right_inv := fun g ↦ by simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [map_mul e.symm, toAdd_mul, map_add, ofAdd_add, map_mul e] }
  invFun α := Multiplicative.ofAdd
    { toFun := fun a ↦ (e.symm (α (e (Multiplicative.ofAdd a)))).toAdd
      invFun := fun a ↦ (e.symm (α.symm (e (Multiplicative.ofAdd a)))).toAdd
      left_inv := fun a ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun a₁ a₂ ↦ by rw [ofAdd_add, map_mul e, map_mul α, map_mul e.symm, toAdd_mul] }
  left_inv φ := by apply Multiplicative.toAdd.injective; ext a; simp
  right_inv α := by ext g; simp
  map_mul' φ ψ := by
    ext g
    change e (Multiplicative.ofAdd (φ.toAdd (ψ.toAdd (e.symm g).toAdd))) = _
    simp

@[simp, grind =]
theorem autMulEquiv_apply (e : Multiplicative A ≃* G) (φ : Multiplicative (AddAut A)) (g : G) :
    autMulEquiv e φ g = e (Multiplicative.ofAdd (φ.toAdd (e.symm g).toAdd)) := rfl

/-- `autMulEquiv e` intertwines `addConj` with `MulAut.conj`. -/
@[simp, grind =]
theorem autMulEquiv_addConj (e : Multiplicative A ≃* G) (x : Multiplicative A) :
    autMulEquiv e (addConj x) = MulAut.conj (e x) := by
  ext g
  simp [autMulEquiv_apply, addConj_apply, sub_eq_add_neg, ofAdd_add, MulAut.conj_apply]

/-- `autMulEquiv e` maps `(addConj (A := A)).range` onto `MulAut.innerAut G`. -/
theorem map_autMulEquiv_addConj_range (e : Multiplicative A ≃* G) :
    (addConj (A := A)).range.map (autMulEquiv e).toMonoidHom = MulAut.innerAut G := by
  ext α
  rw [Subgroup.mem_map, MulAut.mem_innerAut_iff]
  exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, (autMulEquiv_addConj e x).symm⟩,
    by rintro ⟨g, rfl⟩; exact ⟨addConj (e.symm g), ⟨e.symm g, rfl⟩, by simp⟩⟩

/-- Transported $\lambda$-homomorphism $A \to \mathrm{Aut}(G)$ along `e : Multiplicative A ≃* G`. -/
def lambdaMulAutHom (e : Multiplicative A ≃* G) : A →* MulAut G :=
  (autMulEquiv e).toMonoidHom.comp SkewLeftBrace.lambda

@[simp, grind =]
theorem lambdaMulAutHom_apply (e : Multiplicative A ≃* G) (a : A) (g : G) :
    lambdaMulAutHom e a g =
      e (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a (e.symm g).toAdd)) := rfl

@[grind =]
theorem lambdaMulAutHom_apply_ofAdd (e : Multiplicative A ≃* G) (a x : A) :
    lambdaMulAutHom e a (e (Multiplicative.ofAdd x)) =
      e (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) := by simp

/-- Transported $\rho$-homomorphism $A \to \mathrm{Aut}(G)$ along `e : Multiplicative A ≃* G`. -/
def rhoMulAutHom (e : Multiplicative A ≃* G) : A →* MulAut G :=
  (autMulEquiv e).toMonoidHom.comp rho

@[simp, grind =]
theorem rhoMulAutHom_apply (e : Multiplicative A ≃* G) (a : A) (g : G) :
    rhoMulAutHom e a g = e (Multiplicative.ofAdd (a * (e.symm g).toAdd - a)) := rfl

@[grind =]
theorem rhoMulAutHom_apply_ofAdd (e : Multiplicative A ≃* G) (a x : A) :
    rhoMulAutHom e a (e (Multiplicative.ofAdd x)) = e (Multiplicative.ofAdd (a * x - a)) := by simp

/-- Transported relation $\rho_a = \mathrm{conj}(e(a)) \cdot \lambda_a$ in `MulAut G`. -/
theorem rhoMulAutHom_eq_conj_mul_lambdaMulAutHom (e : Multiplicative A ≃* G) (a : A) :
    rhoMulAutHom e a = MulAut.conj (e (Multiplicative.ofAdd a)) * lambdaMulAutHom e a := by
  change autMulEquiv e (rho a) = _
  rw [rho_eq_addConj_mul_lambda, map_mul, autMulEquiv_addConj]; rfl

/-- Transported relation $\lambda_a = \mathrm{conj}(e(a))^{-1} \cdot \rho_a$ in `MulAut G`. -/
theorem lambdaMulAutHom_eq_conj_inv_mul_rhoMulAutHom (e : Multiplicative A ≃* G) (a : A) :
    lambdaMulAutHom e a = (MulAut.conj (e (Multiplicative.ofAdd a)))⁻¹ * rhoMulAutHom e a := by
  rw [rhoMulAutHom_eq_conj_mul_lambdaMulAutHom, inv_mul_cancel_left]

end TransportAlongMulEquiv

end CanonicalActionsAndLeftIdeals

/-! ### 3. Tsang's Setup for Left-Simple Skew Braces with Direct-Power Additive Group -/

section TsangSetup

private def coordSubsetSubgroup (S : Type*) [Group S] {n : ℕ} (Ω : Set (Fin n)) :
    Subgroup (Fin n → S) where
  carrier := {f : Fin n → S | ∀ i : Fin n, i ∉ Ω → f i = 1}
  one_mem' _ _ := rfl
  mul_mem' {f₁ f₂} h₁ h₂ i hi := by simp [h₁ i hi, h₂ i hi]
  inv_mem' {f} hf i hi := by simp [hf i hi]

private lemma coordSubsetSubgroup_ne_bot {S : Type*} [Group S] [Nontrivial S] {n : ℕ}
    {Ω : Set (Fin n)} (hΩ : Ω.Nonempty) : coordSubsetSubgroup S Ω ≠ ⊥ := by
  obtain ⟨i₀, hi₀⟩ := hΩ
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  intro hbot
  have hmem : MonoidHom.mulSingle (fun _ : Fin n ↦ S) i₀ s ∈ coordSubsetSubgroup S Ω :=
    fun j hj ↦ by
      have hji : j ≠ i₀ := fun h ↦ hj (h ▸ hi₀)
      simp [hji]
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hs (by simpa using congrFun hmem i₀)

private lemma coordSubsetSubgroup_ne_top {S : Type*} [Group S] [Nontrivial S] {n : ℕ}
    {Ω : Set (Fin n)} (hΩ : Ω ≠ Set.univ) : coordSubsetSubgroup S Ω ≠ ⊤ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ Ω := by
    by_contra hall; push Not at hall; exact hΩ (Set.eq_univ_of_forall hall)
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  intro htop
  exact hs ((htop ▸ Subgroup.mem_top (fun _ : Fin n ↦ s) :
    (fun _ : Fin n ↦ s) ∈ coordSubsetSubgroup S Ω) j₀ hj₀)

private def coordSubsetLeftIdeal {A S : Type*} [SkewLeftBrace A] [Group S]
    [Group.IsNonabelianSimple S] {n : ℕ} (e : Multiplicative A ≃* (Fin n → S))
    (Ω : Set (Fin n))
    (hinv : ∀ (a : A) (j : Fin n), j ∉ Ω → (MulAut.coordPermHom (lambdaMulAutHom e a))⁻¹ j ∉ Ω) :
    SkewLeftBrace.Subbrace A :=
  SkewLeftBrace.Subbrace.ofLambdaInvariant
    (AddSubgroup.toSubgroup.symm ((coordSubsetSubgroup S Ω).comap e.toMonoidHom))
    fun a x hx j hj ↦ by
      have hx' : ∀ i : Fin n, i ∉ Ω → e (Multiplicative.ofAdd x) i = 1 := hx
      have heval : e (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) =
          lambdaMulAutHom e a (e (Multiplicative.ofAdd x)) :=
        (lambdaMulAutHom_apply_ofAdd e a x).symm
      change e (Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a x)) j = 1
      rw [heval, MulAut.apply_eq_coordAut, hx' _ (hinv a j hj), map_one]

private lemma not_lambdaMulAutHom_range_le_innerAut {A S : Type*} [SkewLeftBrace A] [Group S]
    [hS : Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n) (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* (Fin n → S)) :
    ¬ ((lambdaMulAutHom e).range ≤ MulAut.innerAut (Fin n → S)) := by
  intro hle
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let Ω : Set (Fin n) := {i₀}
  have hinv : ∀ (a : A) (j : Fin n), j ∉ Ω →
      (MulAut.coordPermHom (lambdaMulAutHom e a))⁻¹ j ∉ Ω := fun a j hj ↦ by
    have hker : MulAut.coordPermHom (lambdaMulAutHom e a) = 1 :=
      MulAut.innerAut_finPi_le_ker_coordPermHom S n (hle ⟨a, rfl⟩)
    simpa [hker] using hj
  let I : SkewLeftBrace.Subbrace A := coordSubsetLeftIdeal e Ω hinv
  have hI : I.IsLeftIdeal := SkewLeftBrace.Subbrace.isLeftIdeal_ofLambdaInvariant _ _
  have hSubEq : AddSubgroup.toSubgroup I.toAddSubgroup =
      (coordSubsetSubgroup S Ω).comap e.toMonoidHom := by
    change AddSubgroup.toSubgroup (AddSubgroup.toSubgroup.symm _) = _
    exact AddSubgroup.toSubgroup.apply_symm_apply _
  rcases hA.2 I hI with hbot | htop
  · have hcomap_bot : (coordSubsetSubgroup S Ω).comap e.toMonoidHom = ⊥ := by
      rw [← hSubEq, hbot, SkewLeftBrace.Subbrace.toAddSubgroup_bot, map_bot]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective
      (coordSubsetSubgroup S Ω)
    rw [hcomap_bot, Subgroup.map_bot] at hmap
    exact coordSubsetSubgroup_ne_bot ⟨i₀, Set.mem_singleton i₀⟩ hmap.symm
  · have hcomap_top : (coordSubsetSubgroup S Ω).comap e.toMonoidHom = ⊤ := by
      rw [← hSubEq, htop, SkewLeftBrace.Subbrace.toAddSubgroup_top, map_top]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective
      (coordSubsetSubgroup S Ω)
    rw [hcomap_top, Subgroup.map_top_of_surjective _ e.surjective] at hmap
    have hne_univ : Ω ≠ Set.univ := fun huniv ↦
      Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
        (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ i₁))
    exact coordSubsetSubgroup_ne_top hne_univ hmap.symm

/-- For a finite left-simple skew left brace $A$ with `Multiplicative A ≃* (Fin n → S)` ($S$
finite non-abelian simple, $n \ge 2$), the images of $\lambda$ and inner automorphisms in
`MulAut (Fin n → S)` intersect trivially. -/
theorem lambdaMulAutHom_range_inf_innerAut_eq_bot {A S : Type*} [SkewLeftBrace A] [Finite A]
    [Group S] [Finite S] [Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n) (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* (Fin n → S)) :
    (lambdaMulAutHom e).range ⊓ MulAut.innerAut (Fin n → S) = ⊥ := by
  have hnot_le := not_lambdaMulAutHom_range_le_innerAut hn hA e
  have hcardA : Nat.card A = Nat.card S ^ n := by
    rw [Nat.card_congr Multiplicative.ofAdd, Nat.card_congr e.toEquiv, Nat.card_pi]
    simp [Finset.prod_const]
  have hJ₁_bot : tsangFirstLeftIdeal A = ⊥ := by
    rcases hA.2 (tsangFirstLeftIdeal A) (isLeftIdeal_tsangFirstLeftIdeal A) with hbot | htop
    · exact hbot
    · exfalso
      have hInn_le : MulAut.innerAut (Fin n → S) ≤ (lambdaMulAutHom e).range := by
        rw [← map_autMulEquiv_addConj_range e]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx : x.toAdd ∈ tsangFirstLeftIdeal A :=
          htop ▸ SkewLeftBrace.Subbrace.mem_top x.toAdd
        obtain ⟨b, hb⟩ := mem_tsangFirstLeftIdeal.mp hx
        exact ⟨b, by change autMulEquiv e (SkewLeftBrace.lambda b) = _; rw [hb]; rfl⟩
      have hrange_le : Nat.card (lambdaMulAutHom e).range ≤ Nat.card A :=
        Nat.card_le_card_of_surjective (lambdaMulAutHom e).rangeRestrict
          (lambdaMulAutHom e).rangeRestrict_surjective
      have hcard_ge : Nat.card (lambdaMulAutHom e).range ≤
          Nat.card (MulAut.innerAut (Fin n → S)) := by
        rw [MulAut.natCard_innerAut_finPi S n, ← hcardA]; exact hrange_le
      exact hnot_le (Subgroup.eq_of_le_of_card_ge hInn_le hcard_ge).symm.le
  rw [eq_bot_iff]
  rintro α ⟨hα_lam, hα_inn⟩
  rw [← map_autMulEquiv_addConj_range e] at hα_inn
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hα_inn
  obtain ⟨b, hb⟩ := hα_lam
  have hx_mem : x.toAdd ∈ tsangFirstLeftIdeal A :=
    mem_tsangFirstLeftIdeal.mpr ⟨b, (autMulEquiv e).injective hb⟩
  rw [hJ₁_bot, SkewLeftBrace.Subbrace.mem_bot] at hx_mem
  have hx1 : x = 1 := Multiplicative.toAdd.injective hx_mem
  rw [hx1, map_one, map_one]
  exact Subgroup.one_mem ⊥

/-- For a finite left-simple skew left brace $A$ with `Multiplicative A ≃* (Fin n → S)` ($S$
finite non-abelian simple, $n \ge 2$), the transported right action `rhoMulAutHom e` is injective
and satisfies $|\mathrm{Im}(\rho)| = |A| = |S|^n = |\mathrm{Inn}(S^n)|$. -/
theorem rhoMulAutHom_injective_and_card_eq {A S : Type*} [SkewLeftBrace A] [Group S]
    [Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n) (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* (Fin n → S)) :
    Function.Injective (rhoMulAutHom e) ∧
      Nat.card (rhoMulAutHom e).range = Nat.card A ∧
      Nat.card A = Nat.card S ^ n ∧
      Nat.card S ^ n = Nat.card (MulAut.innerAut (Fin n → S)) := by
  have hnot_le := not_lambdaMulAutHom_range_le_innerAut hn hA e
  have hJ₂_bot : tsangSecondLeftIdeal A = ⊥ := by
    rcases hA.2 (tsangSecondLeftIdeal A) (isLeftIdeal_tsangSecondLeftIdeal A) with hbot | htop
    · exact hbot
    · exfalso; apply hnot_le
      rintro _ ⟨a, rfl⟩
      have ha : rho a = 1 :=
        mem_tsangSecondLeftIdeal.mp (htop ▸ SkewLeftBrace.Subbrace.mem_top a)
      have hrho1 : rhoMulAutHom e a = 1 := by change autMulEquiv e (rho a) = 1; rw [ha, map_one]
      rw [lambdaMulAutHom_eq_conj_inv_mul_rhoMulAutHom, hrho1, mul_one, ← map_inv]
      exact ⟨(e (Multiplicative.ofAdd a))⁻¹, rfl⟩
  have hinj : Function.Injective (rhoMulAutHom e) :=
    (autMulEquiv e).injective.comp (tsangSecondLeftIdeal_eq_bot_iff.mp hJ₂_bot)
  have hcard_range : Nat.card (rhoMulAutHom e).range = Nat.card A := by
    let eR : A ≃ (rhoMulAutHom e).range :=
      Equiv.ofBijective (rhoMulAutHom e).rangeRestrict
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), (rhoMulAutHom e).rangeRestrict_surjective⟩
    exact (Nat.card_congr eR).symm
  have hcardA : Nat.card A = Nat.card S ^ n := by
    rw [Nat.card_congr Multiplicative.ofAdd, Nat.card_congr e.toEquiv, Nat.card_pi]
    simp [Finset.prod_const]
  exact ⟨hinj, hcard_range, hcardA, (MulAut.natCard_innerAut_finPi S n).symm⟩

/-- Transported subgroup join equality `(lambdaMulAutHom e).range ⊔ MulAut.innerAut G =
(rhoMulAutHom e).range ⊔ MulAut.innerAut G`. -/
theorem lambdaMulAutHom_range_sup_innerAut_eq_rhoMulAutHom_range_sup_innerAut
    {A G : Type*} [SkewLeftBrace A] [Group G] (e : Multiplicative A ≃* G) :
    (lambdaMulAutHom e).range ⊔ MulAut.innerAut G =
      (rhoMulAutHom e).range ⊔ MulAut.innerAut G := by
  have hlam : (lambdaMulAutHom e).range =
      (SkewLeftBrace.lambda (A := A)).range.map (autMulEquiv e).toMonoidHom :=
    MonoidHom.range_comp _ _
  have hrho : (rhoMulAutHom e).range = (rho (A := A)).range.map (autMulEquiv e).toMonoidHom :=
    MonoidHom.range_comp _ _
  rw [hlam, hrho, ← map_autMulEquiv_addConj_range e, ← Subgroup.map_sup, ← Subgroup.map_sup,
    lambda_range_sup_addConj_range_eq_rho_range_sup_addConj_range]

/-- Transported pointwise set-product equality
`(lambdaMulAutHom e).range * MulAut.innerAut G = (rhoMulAutHom e).range * MulAut.innerAut G`. -/
theorem lambdaMulAutHom_range_mul_innerAut_eq_rhoMulAutHom_range_mul_innerAut
    {A G : Type*} [SkewLeftBrace A] [Group G] (e : Multiplicative A ≃* G) :
    ((lambdaMulAutHom e).range : Set (MulAut G)) * (MulAut.innerAut G : Set (MulAut G)) =
      ((rhoMulAutHom e).range : Set (MulAut G)) * (MulAut.innerAut G : Set (MulAut G)) := by
  rw [← Subgroup.mul_normal (lambdaMulAutHom e).range (MulAut.innerAut G),
    ← Subgroup.mul_normal (rhoMulAutHom e).range (MulAut.innerAut G),
    lambdaMulAutHom_range_sup_innerAut_eq_rhoMulAutHom_range_sup_innerAut e]

/-- For a left-simple skew left brace $A$ with `Multiplicative A ≃* (Fin n → S)` ($S$ non-abelian
simple), the images of $\lambda$ and $\rho$ induce the same subgroup of coordinate permutations in
`Equiv.Perm (Fin n)`, and this common permutation subgroup acts transitively on `Fin n`. -/
theorem map_coordPermHom_lambdaMulAutHom_eq_and_isPretransitive {A S : Type*} [SkewLeftBrace A]
    [Group S] [hS : Group.IsNonabelianSimple S] {n : ℕ} (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* (Fin n → S)) :
    (lambdaMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n)) =
        (rhoMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n)) ∧
      MulAction.IsPretransitive
        ((rhoMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n))) (Fin n) := by
  let φ := MulAut.coordPermHom (T := S) (k := n)
  have hInn_map : (MulAut.innerAut (Fin n → S)).map φ = ⊥ :=
    eq_bot_iff.mpr (Subgroup.map_le_iff_le_comap.mpr
      (MulAut.innerAut_finPi_le_ker_coordPermHom S n))
  have heq_perm : (lambdaMulAutHom e).range.map φ = (rhoMulAutHom e).range.map φ := by
    have hsup := congrArg (Subgroup.map φ)
      (lambdaMulAutHom_range_sup_innerAut_eq_rhoMulAutHom_range_sup_innerAut e)
    rwa [Subgroup.map_sup, Subgroup.map_sup, hInn_map, sup_bot_eq, sup_bot_eq] at hsup
  refine ⟨heq_perm, ⟨fun i₀ j₀ ↦ ?_⟩⟩
  rw [← heq_perm]
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  let P := (lambdaMulAutHom e).range.map φ
  let Ω : Set (Fin n) := MulAction.orbit P i₀
  have hΩ_ne : Ω.Nonempty := ⟨i₀, MulAction.mem_orbit_self i₀⟩
  have hinv : ∀ (a : A) (j : Fin n), j ∉ Ω → (φ (lambdaMulAutHom e a))⁻¹ j ∉ Ω := by
    intro a j hj ⟨p, hp⟩
    apply hj
    let q : P := ⟨φ (lambdaMulAutHom e a), ⟨lambdaMulAutHom e a, ⟨a, rfl⟩, rfl⟩⟩
    refine ⟨q * p, ?_⟩
    change (q.1 * p.1) i₀ = j
    have hp' : p.1 i₀ = (φ (lambdaMulAutHom e a))⁻¹ j := hp
    rw [Equiv.Perm.mul_apply, hp']
    exact Equiv.apply_symm_apply (φ (lambdaMulAutHom e a)) j
  let I : SkewLeftBrace.Subbrace A := coordSubsetLeftIdeal e Ω hinv
  have hI : I.IsLeftIdeal := SkewLeftBrace.Subbrace.isLeftIdeal_ofLambdaInvariant _ _
  have hSubEq : AddSubgroup.toSubgroup I.toAddSubgroup =
      (coordSubsetSubgroup S Ω).comap e.toMonoidHom := by
    change AddSubgroup.toSubgroup (AddSubgroup.toSubgroup.symm _) = _
    exact AddSubgroup.toSubgroup.apply_symm_apply _
  rcases hA.2 I hI with hbot | htop
  · exfalso
    have hcomap_bot : (coordSubsetSubgroup S Ω).comap e.toMonoidHom = ⊥ := by
      rw [← hSubEq, hbot, SkewLeftBrace.Subbrace.toAddSubgroup_bot, map_bot]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective
      (coordSubsetSubgroup S Ω)
    rw [hcomap_bot, Subgroup.map_bot] at hmap
    exact coordSubsetSubgroup_ne_bot hΩ_ne hmap.symm
  · have hcomap_top : (coordSubsetSubgroup S Ω).comap e.toMonoidHom = ⊤ := by
      rw [← hSubEq, htop, SkewLeftBrace.Subbrace.toAddSubgroup_top, map_top]
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective
      (coordSubsetSubgroup S Ω)
    rw [hcomap_top, Subgroup.map_top_of_surjective _ e.surjective] at hmap
    by_contra hj₀
    have hne_univ : Ω ≠ Set.univ := fun huniv ↦ by
      have hj_mem : j₀ ∈ Ω := huniv.symm ▸ Set.mem_univ j₀
      exact hj₀ hj_mem
    exact coordSubsetSubgroup_ne_top hne_univ hmap.symm

/-- Combined structural setup for a finite left-simple skew left brace $A$ whose additive group is
isomorphic to a direct power $S^n$ ($n \ge 2$) of a finite non-abelian simple group $S$. -/
theorem tsang_setup {A S : Type*} [SkewLeftBrace A] [Finite A] [Group S] [Finite S]
    [Group.IsNonabelianSimple S] {n : ℕ} (hn : 2 ≤ n) (hA : IsLeftSimple A)
    (e : Multiplicative A ≃* (Fin n → S)) :
    (lambdaMulAutHom e).range ⊓ MulAut.innerAut (Fin n → S) = ⊥ ∧
      (Function.Injective (rhoMulAutHom e) ∧
        Nat.card (rhoMulAutHom e).range = Nat.card A ∧
        Nat.card A = Nat.card S ^ n ∧
        Nat.card S ^ n = Nat.card (MulAut.innerAut (Fin n → S))) ∧
      ((lambdaMulAutHom e).range ⊔ MulAut.innerAut (Fin n → S) =
          (rhoMulAutHom e).range ⊔ MulAut.innerAut (Fin n → S) ∧
        ((lambdaMulAutHom e).range : Set (MulAut (Fin n → S))) *
            (MulAut.innerAut (Fin n → S) : Set (MulAut (Fin n → S))) =
          ((rhoMulAutHom e).range : Set (MulAut (Fin n → S))) *
            (MulAut.innerAut (Fin n → S) : Set (MulAut (Fin n → S)))) ∧
      ((lambdaMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n)) =
          (rhoMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n)) ∧
        MulAction.IsPretransitive
          ((rhoMulAutHom e).range.map (MulAut.coordPermHom (T := S) (k := n))) (Fin n)) :=
  ⟨lambdaMulAutHom_range_inf_innerAut_eq_bot hn hA e,
    rhoMulAutHom_injective_and_card_eq hn hA e,
    ⟨lambdaMulAutHom_range_sup_innerAut_eq_rhoMulAutHom_range_sup_innerAut e,
      lambdaMulAutHom_range_mul_innerAut_eq_rhoMulAutHom_range_mul_innerAut e⟩,
    map_coordPermHom_lambdaMulAutHom_eq_and_isPretransitive hA e⟩

end TsangSetup

/-! ### 4. Outer Automorphism Bounds and $A_6$ Equality Witness -/

section OuterAutomorphismBounds

/-- For every finite non-abelian simple group $S$, $|\mathrm{Out}(S)| < m(S)$ and
$|\mathrm{Out}(S)|^3 < |S|$, where $m(S)$ is the minimal proper subgroup index
`Group.minimalProperIndex S`. -/
theorem outAut_card_lt_minimalProperIndex_and_cubed_lt_card (S : Type*) [Group S] [Finite S]
    [Group.IsNonabelianSimple S] :
    Nat.card (MulAut.OutAut S) < Group.minimalProperIndex S ∧
      Nat.card (MulAut.OutAut S) ^ 3 < Nat.card S :=
  ⟨Group.card_outAut_lt_minimalProperIndex S, Group.card_outAut_cubed_lt_card S⟩

/-- Unconditional witness under standard Lean axioms showing that the alternating group $A_6$ is
a finite non-abelian simple group at which the strict inequality
$2 m(S) > 3 |\mathrm{Out}(S)|$ does not hold ($2 m(A_6) = 12 = 3 |\mathrm{Out}(A_6)|$). -/
theorem not_two_mul_minimalProperIndex_gt_three_mul_card_outAut_alternating_six :
    Finite (alternatingGroup (Fin 6)) ∧
      Group.IsNonabelianSimple (alternatingGroup (Fin 6)) ∧
      ¬ (2 * Group.minimalProperIndex (alternatingGroup (Fin 6)) >
        3 * Nat.card (MulAut.OutAut (alternatingGroup (Fin 6)))) :=
  ⟨inferInstance, inferInstance,
    alternatingGroup.not_three_mul_card_outAut_lt_two_mul_minimalProperIndex_fin_six⟩

end OuterAutomorphismBounds

/-! ### 5. Scott's Subdirect Diagonal Decomposition and Minimal-Normal Support Helpers -/

section ScottSubdirectDecomposition

/-- A subgroup $D \le \prod_{i : \mathrm{Fin}\, n} S$ is a **full diagonal subgroup** supported on
$\Omega \subseteq \mathrm{Fin}\, n$ if every element of $D$ is trivial outside $\Omega$ and, for
every $i \in \Omega$, evaluation at coordinate $i$ is a bijection $D \to S$. -/
def IsFullDiagonalOn {S : Type*} [Group S] {n : ℕ} (Ω : Finset (Fin n))
    (D : Subgroup (Fin n → S)) : Prop :=
  (∀ d ∈ D, ∀ i : Fin n, i ∉ Ω → d i = 1) ∧ ∀ i ∈ Ω, Function.Bijective (fun d : D ↦ d.1 i)

/-- Definitional unfolding of `IsFullDiagonalOn`. -/
theorem isFullDiagonalOn_def {S : Type*} [Group S] {n : ℕ} (Ω : Finset (Fin n))
    (D : Subgroup (Fin n → S)) :
    IsFullDiagonalOn Ω D =
      ((∀ d ∈ D, ∀ i : Fin n, i ∉ Ω → d i = 1) ∧
        ∀ i ∈ Ω, Function.Bijective (fun d : D ↦ d.1 i)) := rfl

@[simp, grind =]
theorem isFullDiagonalOn_iff {S : Type*} [Group S] {n : ℕ} {Ω : Finset (Fin n)}
    {D : Subgroup (Fin n → S)} :
    IsFullDiagonalOn Ω D ↔
      (∀ d ∈ D, ∀ i : Fin n, i ∉ Ω → d i = 1) ∧
        ∀ i ∈ Ω, Function.Bijective (fun d : D ↦ d.1 i) := Iff.rfl

/-- Group isomorphism $D \simeq^* S$ induced by coordinate evaluation at $i \in \Omega$ on a full
diagonal subgroup $D$. -/
noncomputable def IsFullDiagonalOn.evalMulEquiv {S : Type*} [Group S] {n : ℕ}
    {Ω : Finset (Fin n)} {D : Subgroup (Fin n → S)} (hD : IsFullDiagonalOn Ω D) {i : Fin n}
    (hi : i ∈ Ω) : D ≃* S :=
  MulEquiv.ofBijective ((Pi.evalMonoidHom (fun _ : Fin n ↦ S) i).comp D.subtype) (hD.2 i hi)

@[simp, grind =]
theorem IsFullDiagonalOn.evalMulEquiv_apply {S : Type*} [Group S] {n : ℕ}
    {Ω : Finset (Fin n)} {D : Subgroup (Fin n → S)} (hD : IsFullDiagonalOn Ω D) {i : Fin n}
    (hi : i ∈ Ω) (d : D) : hD.evalMulEquiv hi d = d.1 i := rfl

/-- The **coordinate support** of a subgroup $K \le \prod_{i : \mathrm{Fin}\, n} S$ is the set of
indices $i$ at which some element of $K$ has non-identity $i$-th coordinate. -/
def coordSupport {S : Type*} [Group S] {n : ℕ} (K : Subgroup (Fin n → S)) : Set (Fin n) :=
  {i : Fin n | ∃ x ∈ K, x i ≠ 1}

/-- Definitional unfolding of `coordSupport`. -/
theorem coordSupport_def {S : Type*} [Group S] {n : ℕ} (K : Subgroup (Fin n → S)) :
    coordSupport K = {i : Fin n | ∃ x ∈ K, x i ≠ 1} := rfl

@[simp, grind =]
theorem mem_coordSupport {S : Type*} [Group S] {n : ℕ} {K : Subgroup (Fin n → S)} {i : Fin n} :
    i ∈ coordSupport K ↔ ∃ x ∈ K, x i ≠ 1 := Iff.rfl

/-- For a nontrivial group $S$, the coordinate support of a full diagonal subgroup $D$ on $\Omega$
is precisely $\Omega$. -/
theorem IsFullDiagonalOn.coordSupport_eq {S : Type*} [Group S] [Nontrivial S] {n : ℕ}
    {Ω : Finset (Fin n)} {D : Subgroup (Fin n → S)} (hD : IsFullDiagonalOn Ω D) :
    coordSupport D = (Ω : Set (Fin n)) := by
  ext i
  rw [mem_coordSupport, Finset.mem_coe]
  refine ⟨fun ⟨x, hxD, hxi⟩ ↦ by by_contra hi; exact hxi (hD.1 x hxD i hi), fun hi ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨d, hd⟩ := (hD.2 i hi).2 s
  dsimp only at hd
  exact ⟨d.1, d.2, hd.symm ▸ hs⟩

/-- An automorphism $\alpha \in \mathrm{Aut}(S^n)$ ($S$ non-abelian simple) maps the coordinate
support of $K \le S^n$ to its image under `MulAut.coordPermHom α`. -/
theorem coordSupport_map_mulAut {S : Type*} [Group S] [Group.IsNonabelianSimple S] {n : ℕ}
    (α : MulAut (Fin n → S)) (K : Subgroup (Fin n → S)) :
    coordSupport (K.map α.toMonoidHom) = (MulAut.coordPermHom α) '' coordSupport K := by
  ext j
  rw [mem_coordSupport, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hxK, rfl⟩, hne⟩
    let i : Fin n := (MulAut.coordPermHom α)⁻¹ j
    have hij : MulAut.coordPermHom α i = j := Equiv.apply_symm_apply (MulAut.coordPermHom α) j
    refine ⟨i, mem_coordSupport.mpr ⟨x, hxK, fun hxi ↦ hne ?_⟩, hij⟩
    change α x j = 1
    rw [← hij, MulAut.apply_coordPermHom, hxi, map_one]
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨x, hxK, hxi⟩ := mem_coordSupport.mp hi
    refine ⟨α x, ⟨x, hxK, rfl⟩, fun h1 ↦ ?_⟩
    rw [MulAut.apply_coordPermHom] at h1
    exact hxi ((MulAut.coordAut α i).injective (h1.trans (map_one _).symm))

/-- **Scott's subdirect diagonal decomposition**: if $S$ is a non-abelian simple group and
$L \le \prod_{i : \mathrm{Fin}\, n} S$ is a subdirect subgroup (every coordinate projection
$L \to S$ is surjective), then there exist $r \in \mathbb{N}$, a partition of `Fin n` into $r$
nonempty pairwise disjoint blocks $\Omega_j$, full diagonal subgroups $D_j \le S^n$ on $\Omega_j$,
and a group isomorphism `eL : (Fin r → S) ≃* L` identifying each direct factor of `Fin r → S` with
$D_j$. -/
theorem scott_subdirect_diagonal_decomposition {S : Type*} [Group S] [Group.IsNonabelianSimple S]
    {n : ℕ} (L : Subgroup (Fin n → S))
    (hL : ∀ i : Fin n, Function.Surjective (fun x : L ↦ x.1 i)) :
    ∃ (r : ℕ) (Ω : Fin r → Finset (Fin n)) (D : Fin r → Subgroup (Fin n → S))
      (eL : (Fin r → S) ≃* L),
      (∀ j : Fin r, (Ω j).Nonempty) ∧
        Pairwise (fun j₁ j₂ : Fin r ↦ Disjoint (Ω j₁) (Ω j₂)) ∧
        Finset.univ.biUnion Ω = Finset.univ ∧
        ∀ j : Fin r,
          IsFullDiagonalOn (Ω j) (D j) ∧
            D j ≤ L ∧
            ((MonoidHom.mulSingle (fun _ : Fin r ↦ S) j).range.map eL.toMonoidHom).map L.subtype =
              D j := by
  classical
  obtain ⟨s, α, _, hmem⟩ := Subgroup.exists_setoid_diagonal_of_surjective_eval L hL
  let Q := Quotient s
  let r : ℕ := Fintype.card Q
  let eQ : Fin r ≃ Q := (Fintype.equivFin Q).symm
  let Ω : Fin r → Finset (Fin n) :=
    fun j ↦ Finset.univ.filter fun i : Fin n ↦ Quotient.mk s i = eQ j
  have hmem_Ω : ∀ (j : Fin r) (i : Fin n), i ∈ Ω j ↔ Quotient.mk s i = eQ j := fun j i ↦ by
    simp [Ω]
  have hΩ_ne : ∀ j : Fin r, (Ω j).Nonempty := fun j ↦
    ⟨(eQ j).out, (hmem_Ω j (eQ j).out).mpr (Quotient.out_eq (eQ j))⟩
  have hΩ_disj : Pairwise fun j₁ j₂ : Fin r ↦ Disjoint (Ω j₁) (Ω j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun i h₁ h₂ ↦
      hne (eQ.injective (((hmem_Ω j₁ i).mp h₁).symm.trans ((hmem_Ω j₂ i).mp h₂)))
  have hΩ_biUnion : Finset.univ.biUnion Ω = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨eQ.symm (Quotient.mk s i), (hmem_Ω _ i).mpr (eQ.apply_symm_apply _).symm⟩
  let emb : (Fin r → S) →* (Fin n → S) :=
    { toFun := fun g i ↦ α i (g (eQ.symm (Quotient.mk s i)))
      map_one' := funext fun i ↦ map_one (α i)
      map_mul' := fun g₁ g₂ ↦ funext fun i ↦ map_mul (α i) _ _ }
  have hemb_mem : ∀ g : Fin r → S, emb g ∈ L := fun g ↦
    (hmem (emb g)).mpr fun i₁ i₂ h₁₂ ↦ by
      have hq : Quotient.mk s i₁ = Quotient.mk s i₂ := Quotient.sound h₁₂
      change (α i₁).symm (α i₁ (g (eQ.symm (Quotient.mk s i₁)))) =
        (α i₂).symm (α i₂ (g (eQ.symm (Quotient.mk s i₂))))
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hq]
  let toL : (Fin r → S) →* L := emb.codRestrict L hemb_mem
  have htoL_inj : Function.Injective toL := fun g₁ g₂ hg ↦ funext fun j ↦ by
    let i : Fin n := (eQ j).out
    have hi : eQ.symm (Quotient.mk s i) = j := by rw [Quotient.out_eq (eQ j), eQ.symm_apply_apply]
    have heval := congrFun (congrArg Subtype.val hg) i
    change α i (g₁ (eQ.symm (Quotient.mk s i))) = α i (g₂ (eQ.symm (Quotient.mk s i))) at heval
    rw [hi] at heval
    exact (α i).injective heval
  have htoL_surj : Function.Surjective toL := fun ⟨f, hf⟩ ↦ by
    refine ⟨fun j ↦ (α (eQ j).out).symm (f (eQ j).out), Subtype.ext <| funext fun i ↦ ?_⟩
    let j : Fin r := eQ.symm (Quotient.mk s i)
    have hrel : s.r (eQ j).out i :=
      Quotient.exact (by rw [Quotient.out_eq (eQ j), eQ.apply_symm_apply])
    change α i ((α (eQ j).out).symm (f (eQ j).out)) = f i
    rw [(hmem f).mp hf (eQ j).out i hrel, MulEquiv.apply_symm_apply]
  let eL : (Fin r → S) ≃* L := MulEquiv.ofBijective toL ⟨htoL_inj, htoL_surj⟩
  let D : Fin r → Subgroup (Fin n → S) :=
    fun j ↦ ((MonoidHom.mulSingle (fun _ : Fin r ↦ S) j).range.map eL.toMonoidHom).map L.subtype
  have hD_eq : ∀ (j : Fin r) (x : Fin n → S),
      x ∈ D j ↔ ∃ t : S, emb (MonoidHom.mulSingle (fun _ : Fin r ↦ S) j t) = x := fun j x ↦ by
    simp only [D, Subgroup.mem_map, MonoidHom.mem_range]
    exact ⟨by rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, rfl⟩,
      by rintro ⟨t, rfl⟩; exact ⟨eL (MonoidHom.mulSingle (fun _ : Fin r ↦ S) j t),
        ⟨MonoidHom.mulSingle (fun _ : Fin r ↦ S) j t, ⟨t, rfl⟩, rfl⟩, rfl⟩⟩
  refine ⟨r, Ω, D, eL, hΩ_ne, hΩ_disj, hΩ_biUnion, fun j ↦ ⟨⟨?_, ?_⟩, ?_, rfl⟩⟩
  · intro d hd i hi
    obtain ⟨t, rfl⟩ := (hD_eq j d).mp hd
    have hne : eQ.symm (Quotient.mk s i) ≠ j := fun heq ↦
      hi ((hmem_Ω j i).mpr (by rw [← heq, eQ.apply_symm_apply]))
    change α i (Pi.mulSingle (M := fun _ : Fin r ↦ S) j t (eQ.symm (Quotient.mk s i))) = 1
    rw [Pi.mulSingle_eq_of_ne hne, map_one]
  · intro i hi
    have hij : eQ.symm (Quotient.mk s i) = j := by rw [(hmem_Ω j i).mp hi, eQ.symm_apply_apply]
    refine ⟨fun d₁ d₂ hd ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨t₁, ht₁⟩ := (hD_eq j d₁.1).mp d₁.2
      obtain ⟨t₂, ht₂⟩ := (hD_eq j d₂.1).mp d₂.2
      have h1 : d₁.1 i = α i t₁ := by
        rw [← ht₁]
        change α i (Pi.mulSingle (M := fun _ : Fin r ↦ S) j t₁ (eQ.symm (Quotient.mk s i))) = _
        rw [hij, Pi.mulSingle_eq_same]
      have h2 : d₂.1 i = α i t₂ := by
        rw [← ht₂]
        change α i (Pi.mulSingle (M := fun _ : Fin r ↦ S) j t₂ (eQ.symm (Quotient.mk s i))) = _
        rw [hij, Pi.mulSingle_eq_same]
      have ht : t₁ = t₂ := (α i).injective (h1.symm.trans (hd.trans h2))
      exact Subtype.ext (ht₁.symm.trans (ht ▸ ht₂))
    · let x := emb (MonoidHom.mulSingle (fun _ : Fin r ↦ S) j ((α i).symm u))
      refine ⟨⟨x, (hD_eq j x).mpr ⟨(α i).symm u, rfl⟩⟩, ?_⟩
      change α i (Pi.mulSingle (M := fun _ : Fin r ↦ S) j ((α i).symm u)
        (eQ.symm (Quotient.mk s i))) = u
      rw [hij, Pi.mulSingle_eq_same, MulEquiv.apply_symm_apply]
  · rintro _ ⟨y, _, rfl⟩; exact y.2

/-- Cardinality of a group isomorphic to `Fin r → S` for finite $S$. -/
theorem natCard_of_mulEquiv_finPi {S L : Type*} [Group S] [Group L] {r : ℕ}
    (eL : (Fin r → S) ≃* L) : Nat.card L = Nat.card S ^ r := by
  rw [← Nat.card_congr eL.toEquiv, Nat.card_pi]; simp [Finset.prod_const]

/-- In a Scott direct-product decomposition `eL : (Fin r → S) ≃* L` with
`D j = ((MonoidHom.mulSingle _ j).range.map eL).map L.subtype`, each `(D j).subgroupOf L` is a
minimal normal subgroup of $L$, and every minimal normal subgroup of $L$ is of the form
`(D j).subgroupOf L` for some `j : Fin r`. -/
theorem isMinimalNormal_iff_exists_scott_factor {S : Type*} [Group S] [Group.IsNonabelianSimple S]
    {n r : ℕ} {L : Subgroup (Fin n → S)} {D : Fin r → Subgroup (Fin n → S)}
    (eL : (Fin r → S) ≃* L)
    (hD : ∀ j : Fin r,
      ((MonoidHom.mulSingle (fun _ : Fin r ↦ S) j).range.map eL.toMonoidHom).map L.subtype = D j)
    (K : Subgroup L) :
    PaperLib.Subgroup.IsMinimalNormal K ↔ ∃ j : Fin r, K = (D j).subgroupOf L := by
  have hsub : ∀ j : Fin r,
      (D j).subgroupOf L = (MonoidHom.mulSingle (fun _ : Fin r ↦ S) j).range.map eL.toMonoidHom :=
    fun j ↦ by
      ext x; rw [← hD j, Subgroup.mem_subgroupOf, Subgroup.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx : y = x) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  constructor
  · intro hK
    obtain ⟨j, hj⟩ := Subgroup.eq_coordFactor_of_isMinimalNormal_finPi (hK.map_mulEquiv eL.symm)
    refine ⟨j, ?_⟩
    rw [hsub j, ← hj]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨fun hx ↦ ⟨eL.symm x, ⟨x, hx, rfl⟩, eL.apply_symm_apply x⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    change eL (eL.symm y) = x at hyx
    rw [eL.apply_symm_apply] at hyx
    exact hyx ▸ hy
  · rintro ⟨j, rfl⟩
    rw [hsub j]
    exact (Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv eL

/-- If an automorphism $\alpha \in \mathrm{Aut}(S^n)$ stabilizes a subdirect subgroup $L \le S^n$
decomposed via Scott's lemma into full diagonals $D_j$ on $\Omega_j$, then $\alpha$ permutes the
factors $D_j$ and `MulAut.coordPermHom α` permutes the support blocks $\Omega_j$. -/
theorem exists_scott_factor_eq_of_map_eq_self {S : Type*} [Group S]
    [hS : Group.IsNonabelianSimple S] {n r : ℕ} {L : Subgroup (Fin n → S)}
    {Ω : Fin r → Finset (Fin n)} {D : Fin r → Subgroup (Fin n → S)}
    (eL : (Fin r → S) ≃* L)
    (hDiag : ∀ j : Fin r, IsFullDiagonalOn (Ω j) (D j))
    (hD_le : ∀ j : Fin r, D j ≤ L)
    (hD : ∀ j : Fin r,
      ((MonoidHom.mulSingle (fun _ : Fin r ↦ S) j).range.map eL.toMonoidHom).map L.subtype = D j)
    (α : MulAut (Fin n → S)) (hLα : L.map α.toMonoidHom = L) (j : Fin r) :
    ∃ l : Fin r,
      (D j).map α.toMonoidHom = D l ∧
        Finset.image (MulAut.coordPermHom α) (Ω j) = Ω l := by
  have hNtS : Nontrivial S := hS.toIsSimpleGroup.toNontrivial
  let αL : MulAut L := (α.subgroupMap L).trans (MulEquiv.subgroupCongr hLα)
  have hDj_min : PaperLib.Subgroup.IsMinimalNormal ((D j).subgroupOf L) :=
    (isMinimalNormal_iff_exists_scott_factor eL hD ((D j).subgroupOf L)).mpr ⟨j, rfl⟩
  obtain ⟨l, hl⟩ :=
    (isMinimalNormal_iff_exists_scott_factor eL hD _).mp (hDj_min.map_mulEquiv αL)
  have hmap_eq : (D j).map α.toMonoidHom = D l := by
    have h1 := congrArg (Subgroup.map L.subtype) hl
    rw [Subgroup.map_subgroupOf_eq_of_le (hD_le l)] at h1
    rw [← h1]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
      Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, hxDj, hxy⟩
      refine ⟨αL ⟨x, hD_le j hxDj⟩, ⟨⟨x, hD_le j hxDj⟩, hxDj, rfl⟩, ?_⟩
      exact hxy
    · rintro ⟨_, ⟨⟨x, hxL⟩, hxDj, rfl⟩, hwy⟩
      exact ⟨x, hxDj, hwy⟩
  refine ⟨l, hmap_eq, Finset.coe_injective ?_⟩
  rw [Finset.coe_image, ← (hDiag j).coordSupport_eq, ← (hDiag l).coordSupport_eq,
    ← coordSupport_map_mulAut, hmap_eq]

end ScottSubdirectDecomposition

/-! ### 6. Legendre's $p$-adic Valuation Bounds for Factorials -/

section PadicFactorialBounds

/-- Additivity of `padicValNat` on nonzero natural numbers for a prime $p$. -/
theorem padicValNat_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

/-- Power rule for `padicValNat` at a prime $p$. -/
theorem padicValNat_pow {p a k : ℕ} (hp : p.Prime) :
    padicValNat p (a ^ k) = k * padicValNat p a := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def, Nat.multiplicity_pow]

/-- Strict real upper bound $v_p(n!) < \frac{n}{p - 1}$ for every prime $p$ and integer $n \ge 1$.
-/
theorem padicValNat_factorial_lt_div {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (padicValNat p n.factorial : ℝ) < (n : ℝ) / ((p : ℝ) - 1) := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hnat : (p - 1) * padicValNat p n.factorial < n := by
    rw [Nat.padicValNat_def]
    exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hreal : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) < (n : ℝ) := by
    have hcast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnat
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at hcast
  rw [lt_div_iff₀ hp_pos, mul_comm]
  exact hreal

/-- Strict natural-number upper bound $v_p(n!) < n$ for every prime $p$ and integer $n \ge 1$. -/
theorem padicValNat_factorial_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValNat p n.factorial < n := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_factorial_lt_of_ne_zero p (by omega)

end PadicFactorialBounds

end Papers.arxiv_2609_35542

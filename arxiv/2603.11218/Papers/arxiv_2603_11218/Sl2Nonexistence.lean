module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2603_11218.AntiFlexible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Left- and Right-Symmetric Structures on $\mathfrak{sl}(2, \mathbb{C})$

Formalization of the non-existence argument in Section 5.1 (Example 5.1, lines 791–808) of
Xerxes D. Arsiwalla and Fernando Olivie Méndez Méndez, *Pre-Lie Structures for Semisimple Lie
Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `not_admitsLeftSymmetricStructure_sl2`: `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` admits no
  left-symmetric structure, proved by representation-theoretic weight analysis of the left
  multiplication representation `x ↦ leftMul mul x` of `sl (Fin 2) ℂ` on its 3-dimensional
  underlying space.
- `not_admitsRightSymmetricStructure_sl2`: `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` admits no
  right-symmetric structure, deduced via the opposite-product anti-automorphism `-mul.flip`.

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`, Section 5.1, Example 5.1):
  `not_admitsLeftSymmetricStructure_sl2`, `not_admitsRightSymmetricStructure_sl2`.
-/

public section

namespace Papers.arxiv_2603_11218

open LinearMap LieAlgebra

section Sl2Nonexistence

/-- Shared invariant-subspace contradiction for `not_admitsLeftSymmetricStructure_sl2`: if a proper
subspace `W` of `sl (Fin 2) ℂ` is preserved by `leftMul mul E` and `leftMul mul F` and contains
the entire image of `leftMul mul H`, then `W = ⊤`. -/
private theorem absurd_of_invariant_proper_subspace
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ}
    (hpre : IsPreAlgebraicStructure mul)
    (hHE : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 0) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 0) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 0))
    (hHF : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 1) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 1) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (-2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 1))
    {W : Submodule ℂ (SpecialLinear.sl (Fin 2) ℂ)}
    (hW_ne : W ≠ ⊤)
    (hEW : ∀ y ∈ W, leftMul mul (TauCeti.slFinTwoBasis ℂ 0) y ∈ W)
    (hFW : ∀ y ∈ W, leftMul mul (TauCeti.slFinTwoBasis ℂ 1) y ∈ W)
    (hHW : ∀ z : SpecialLinear.sl (Fin 2) ℂ, leftMul mul (TauCeti.slFinTwoBasis ℂ 2) z ∈ W) :
    False := by
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  let H := TauCeti.slFinTwoBasis ℂ 2
  have hE_all : ∀ z, leftMul mul E z ∈ W := by
    intro z
    have h1 := LinearMap.congr_fun hHE z
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    have h2 : (2 : ℂ) • leftMul mul E z ∈ W := by
      rw [← h1]
      exact W.sub_mem (hHW _) (hEW _ (hHW z))
    have h3 : leftMul mul E z = (1 / 2 : ℂ) • ((2 : ℂ) • leftMul mul E z) := by module
    rw [h3]
    exact W.smul_mem _ h2
  have hF_all : ∀ z, leftMul mul F z ∈ W := by
    intro z
    have h1 := LinearMap.congr_fun hHF z
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    have h2 : (-2 : ℂ) • leftMul mul F z ∈ W := by
      rw [← h1]
      exact W.sub_mem (hHW _) (hFW _ (hHW z))
    have h3 : leftMul mul F z = (-1 / 2 : ℂ) • ((-2 : ℂ) • leftMul mul F z) := by module
    rw [h3]
    exact W.smul_mem _ h2
  have hmul_all : ∀ x y, mul x y ∈ W := by
    intro x y
    have hx := (TauCeti.slFinTwoBasis ℂ).sum_repr x
    rw [Fin.sum_univ_three] at hx
    rw [← hx, map_add, map_add, map_smul, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    exact W.add_mem (W.add_mem (W.smul_mem _ (hE_all y)) (W.smul_mem _ (hF_all y)))
      (W.smul_mem _ (hHW y))
  have hlie_all : ∀ x y : SpecialLinear.sl (Fin 2) ℂ, ⁅x, y⁆ ∈ W := by
    intro x y
    have hbr : mul x y - mul y x = ⁅x, y⁆ := hpre x y
    rw [← hbr]
    exact W.sub_mem (hmul_all x y) (hmul_all y x)
  have hHin : H ∈ W := by
    dsimp only [E, F, H]
    rw [← TauCeti.lie_slFinTwoBasis_zero_one ℂ]
    exact hlie_all _ _
  have hEin : E ∈ W := by
    dsimp only [E, H]
    have h1 : TauCeti.slFinTwoBasis ℂ 0 =
        (1 / 2 : ℂ) • ⁅TauCeti.slFinTwoBasis ℂ 2, TauCeti.slFinTwoBasis ℂ 0⁆ := by
      rw [TauCeti.lie_slFinTwoBasis_two_zero ℂ]; module
    rw [h1]
    exact W.smul_mem _ (hlie_all _ _)
  have hFin : F ∈ W := by
    dsimp only [F, H]
    have h1 : TauCeti.slFinTwoBasis ℂ 1 =
        (-1 / 2 : ℂ) • ⁅TauCeti.slFinTwoBasis ℂ 2, TauCeti.slFinTwoBasis ℂ 1⁆ := by
      rw [TauCeti.lie_slFinTwoBasis_two_one ℂ]; module
    rw [h1]
    exact W.smul_mem _ (hlie_all _ _)
  apply hW_ne
  rw [eq_top_iff]
  intro z _
  have hz := (TauCeti.slFinTwoBasis ℂ).sum_repr z
  rw [Fin.sum_univ_three] at hz
  rw [← hz]
  exact W.add_mem (W.add_mem (W.smul_mem _ hEin) (W.smul_mem _ hFin)) (W.smul_mem _ hHin)

/-- Helper closing Subcase 2a (`lam = 1`, `w1 ≠ 0`, `w2 = 0`) using `LinearMap.trace` and
`absurd_of_invariant_proper_subspace`. -/
private theorem absurd_of_hw_one
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ}
    (hpre : IsPreAlgebraicStructure mul)
    (hcurv : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
      leftMul mul x * leftMul mul y - leftMul mul y * leftMul mul x = leftMul mul ⁅x, y⁆)
    (hHE : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 0) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 0) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 0))
    (hHF : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 1) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 1) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (-2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 1))
    {w : SpecialLinear.sl (Fin 2) ℂ}
    (hw0 : w ≠ 0)
    (hwH : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) w = (1 : ℂ) • w)
    (hwE : leftMul mul (TauCeti.slFinTwoBasis ℂ 0) w = 0)
    (hw1_ne : leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w ≠ 0)
    (hw1H : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) (leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w) =
      (-1 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w)
    (hw1E : leftMul mul (TauCeti.slFinTwoBasis ℂ 0) (leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w) =
      (1 : ℂ) • w)
    (hw2 : leftMul mul (TauCeti.slFinTwoBasis ℂ 1) (leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w) =
      0) : False := by
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  let H := TauCeti.slFinTwoBasis ℂ 2
  let w1 := leftMul mul F w
  have htr : LinearMap.trace ℂ (SpecialLinear.sl (Fin 2) ℂ) (leftMul mul H) = 0 := by
    dsimp only [E, F, H]
    rw [← TauCeti.lie_slFinTwoBasis_zero_one ℂ, ← hcurv E F, map_sub, sub_eq_zero]
    exact LinearMap.trace_mul_comm ℂ (leftMul mul E) (leftMul mul F)
  have hli2 := (leftMul mul H).eigenvectors_linearIndependent'
    ![(1 : ℂ), -1]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij)
    ![w, w1]
    (fun i ↦ by
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hwH, hw0⟩
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hw1H, hw1_ne⟩)
  let W : Submodule ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    Submodule.span ℂ ({w, w1} : Set (SpecialLinear.sl (Fin 2) ℂ))
  have hwW : w ∈ W := by
    change w ∈ Submodule.span ℂ ({w, w1} : Set (SpecialLinear.sl (Fin 2) ℂ))
    exact Submodule.subset_span (Set.mem_insert w _)
  have hw1W : w1 ∈ W := by
    change w1 ∈ Submodule.span ℂ ({w, w1} : Set (SpecialLinear.sl (Fin 2) ℂ))
    exact Submodule.subset_span (Set.mem_insert_of_mem w (Set.mem_singleton w1))
  have hW_ne : W ≠ ⊤ := by
    intro hW
    have hfinW : Module.finrank ℂ W = 2 := by
      have hrange : ({w, w1} : Set (SpecialLinear.sl (Fin 2) ℂ)) = Set.range ![w, w1] := by
        ext x
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
      rw [show W = Submodule.span ℂ (Set.range ![w, w1]) by rw [← hrange],
        finrank_span_eq_card hli2, Fintype.card_fin]
    have htop : Module.finrank ℂ W = 3 := by
      rw [hW, finrank_top, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun]
    omega
  obtain ⟨v3, hv3⟩ : ∃ v3, v3 ∉ W := by
    by_contra h; push Not at h; exact hW_ne (eq_top_iff.mpr fun x _ ↦ h x)
  have hli3 : LinearIndependent ℂ ![w, w1, v3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg2 : g 2 = 0 := by
      by_contra hg2_ne
      apply hv3
      have hv3_eq : v3 = (-((g 2)⁻¹ * g 0)) • w + (-((g 2)⁻¹ * g 1)) • w1 := by
        have h1 : g 2 • v3 = -(g 0 • w + g 1 • w1) := eq_neg_of_add_eq_zero_right hg
        calc
          v3 = (g 2)⁻¹ • (g 2 • v3) := by rw [smul_smul, inv_mul_cancel₀ hg2_ne, one_smul]
          _ = (g 2)⁻¹ • (-(g 0 • w + g 1 • w1)) := by rw [h1]
          _ = (-((g 2)⁻¹ * g 0)) • w + (-((g 2)⁻¹ * g 1)) • w1 := by module
      rw [hv3_eq]
      exact W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hw1W)
    have hg01 : ∑ i : Fin 2, ![g 0, g 1] i • ![w, w1] i = 0 := by
      rw [Fin.sum_univ_two]
      simpa [hg2] using hg
    have h01 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] hg01
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  let b' : Module.Basis (Fin 3) ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank (b := ![w, w1, v3]) hli3
      (by rw [Fintype.card_fin, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun])
  have hb'0 : b' 0 = w := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb'1 : b' 1 = w1 := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb'2 : b' 2 = v3 := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
  have hc2 : b'.repr (leftMul mul H v3) 2 = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b' (leftMul mul H)] at htr
    change ∑ i : Fin 3, LinearMap.toMatrix b' b' (leftMul mul H) i i = 0 at htr
    rw [Fin.sum_univ_three, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, hb'0, hb'1, hb'2, hwH, hw1H, map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply] at htr
    change (1 : ℂ) • (b'.repr w) 0 + (-1 : ℂ) • (b'.repr w1) 1 +
      (b'.repr (leftMul mul H v3)) 2 = 0 at htr
    rw [← hb'0, ← hb'1, b'.repr_self, b'.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at htr
    linear_combination htr
  have hHv3 : leftMul mul H v3 ∈ W := by
    have hsum := b'.sum_repr (leftMul mul H v3)
    rw [Fin.sum_univ_three, hb'0, hb'1, hb'2, hc2, zero_smul, add_zero] at hsum
    rw [← hsum]
    exact W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hw1W)
  have hEW : ∀ y ∈ W, leftMul mul E y ∈ W := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [map_add, map_smul, map_smul, hwE, hw1E, smul_zero, zero_add, one_smul]
    exact W.smul_mem _ hwW
  have hFW : ∀ y ∈ W, leftMul mul F y ∈ W := by
    intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hFw : leftMul mul F w = w1 := rfl
    rw [map_add, map_smul, map_smul, hFw, hw2, smul_zero, add_zero]
    exact W.smul_mem _ hw1W
  have hHW : ∀ z, leftMul mul H z ∈ W := by
    intro z
    have hz := b'.sum_repr z
    rw [Fin.sum_univ_three, hb'0, hb'1, hb'2] at hz
    rw [← hz, map_add, map_add, map_smul, map_smul, map_smul, hwH, hw1H]
    exact W.add_mem (W.add_mem (W.smul_mem _ (W.smul_mem _ hwW))
      (W.smul_mem _ (W.smul_mem _ hw1W))) (W.smul_mem _ hHv3)
  exact absurd_of_invariant_proper_subspace hpre hHE hHF hW_ne hEW hFW hHW

/-- Helper closing Subcase 2b (`leftMul mul E w = 0`, `leftMul mul F w = 0`,
`leftMul mul H w = 0` for some `w ≠ 0`) by passing to the 2-dimensional quotient
`(sl (Fin 2) ℂ) ⧸ (ℂ ∙ w)`. -/
private theorem absurd_of_common_kernel
    {mul : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 2) ℂ}
    (hpre : IsPreAlgebraicStructure mul)
    (hcurv : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
      leftMul mul x * leftMul mul y - leftMul mul y * leftMul mul x = leftMul mul ⁅x, y⁆)
    (hHE : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 0) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 0) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 0))
    (hHF : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) * leftMul mul (TauCeti.slFinTwoBasis ℂ 1) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 1) * leftMul mul (TauCeti.slFinTwoBasis ℂ 2) =
      (-2 : ℂ) • leftMul mul (TauCeti.slFinTwoBasis ℂ 1))
    (hEF : leftMul mul (TauCeti.slFinTwoBasis ℂ 0) * leftMul mul (TauCeti.slFinTwoBasis ℂ 1) -
        leftMul mul (TauCeti.slFinTwoBasis ℂ 1) * leftMul mul (TauCeti.slFinTwoBasis ℂ 0) =
      leftMul mul (TauCeti.slFinTwoBasis ℂ 2))
    {w : SpecialLinear.sl (Fin 2) ℂ}
    (hw0 : w ≠ 0)
    (hwH : leftMul mul (TauCeti.slFinTwoBasis ℂ 2) w = 0)
    (hwE : leftMul mul (TauCeti.slFinTwoBasis ℂ 0) w = 0)
    (hwF : leftMul mul (TauCeti.slFinTwoBasis ℂ 1) w = 0) : False := by
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  let H := TauCeti.slFinTwoBasis ℂ 2
  let W1 : Submodule ℂ (SpecialLinear.sl (Fin 2) ℂ) := ℂ ∙ w
  let Q := (SpecialLinear.sl (Fin 2) ℂ) ⧸ W1
  let π : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Q := Submodule.mkQ W1
  have hfinW1 : Module.finrank ℂ W1 = 1 := finrank_span_singleton hw0
  have hfinQ : Module.finrank ℂ Q = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank W1
    rw [hfinW1, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun ℂ] at hsum
    have hQ : Module.finrank ℂ Q = Module.finrank ℂ ((SpecialLinear.sl (Fin 2) ℂ) ⧸ W1) := rfl
    rw [← hQ] at hsum
    omega
  have : Nontrivial Q :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (M := Q) (by rw [hfinQ]; norm_num)
  let descend : Module.End ℂ (SpecialLinear.sl (Fin 2) ℂ) → Module.End ℂ Q := fun T ↦
    if hT : T w = 0 then
      Submodule.liftQ W1 (π.comp T) (by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply,
          hT, map_zero])
    else 0
  have hdesc : ∀ (T : Module.End ℂ (SpecialLinear.sl (Fin 2) ℂ)) (hT : T w = 0) (x),
      descend T (π x) = π (T x) := by
    intro T hT x
    dsimp only [descend]
    split_ifs
    rfl
  let TE := descend (leftMul mul E)
  let TF := descend (leftMul mul F)
  let TH := descend (leftMul mul H)
  have hTE : ∀ x, TE (π x) = π (leftMul mul E x) := hdesc _ hwE
  have hTF : ∀ x, TF (π x) = π (leftMul mul F x) := hdesc _ hwF
  have hTH : ∀ x, TH (π x) = π (leftMul mul H x) := hdesc _ hwH
  have hTHE : TH * TE - TE * TH = (2 : ℂ) • TE := by
    refine LinearMap.ext fun (q : Q) ↦ ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective W1 q
    change TH (TE q) - TE (TH q) = (2 : ℂ) • TE q
    rw [← hx]
    change TH (TE (π x)) - TE (TH (π x)) = (2 : ℂ) • TE (π x)
    rw [hTE, hTH, hTH, hTE, ← map_sub, ← map_smul]
    congr 1
    have h1 := LinearMap.congr_fun hHE x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    exact h1
  have hTHF : TH * TF - TF * TH = (-2 : ℂ) • TF := by
    refine LinearMap.ext fun (q : Q) ↦ ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective W1 q
    change TH (TF q) - TF (TH q) = (-2 : ℂ) • TF q
    rw [← hx]
    change TH (TF (π x)) - TF (TH (π x)) = (-2 : ℂ) • TF (π x)
    rw [hTF, hTH, hTH, hTF, ← map_sub, ← map_smul]
    congr 1
    have h1 := LinearMap.congr_fun hHF x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    exact h1
  have hTEF : TE * TF - TF * TE = TH := by
    refine LinearMap.ext fun (q : Q) ↦ ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective W1 q
    change TE (TF q) - TF (TE q) = TH q
    rw [← hx]
    change TE (TF (π x)) - TF (TE (π x)) = TH (π x)
    rw [hTF, hTE, hTE, hTF, hTH, ← map_sub]
    congr 1
    have h1 := LinearMap.congr_fun hEF x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    exact h1
  have hTE_raise : ∀ (k : ℂ) (q : Q), TH q = k • q → TH (TE q) = (k + 2) • (TE q) := by
    intro k q hq
    have h1 := LinearMap.congr_fun hTHE q
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    calc
      TH (TE q) = (2 : ℂ) • TE q + TE (TH q) := sub_eq_iff_eq_add.mp h1
      _ = (2 : ℂ) • TE q + TE (k • q) := by rw [hq]
      _ = (k + 2) • TE q := by rw [map_smul, ← add_smul, add_comm]
  have hTF_lower : ∀ (k : ℂ) (q : Q), TH q = k • q → TH (TF q) = (k - 2) • (TF q) := by
    intro k q hq
    have h1 := LinearMap.congr_fun hTHF q
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    calc
      TH (TF q) = (-2 : ℂ) • TF q + TF (TH q) := sub_eq_iff_eq_add.mp h1
      _ = (-2 : ℂ) • TF q + TF (k • q) := by rw [hq]
      _ = (k - 2) • TF q := by rw [map_smul, ← add_smul, sub_eq_add_neg, add_comm]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue TH
  obtain ⟨q_init, hq_eig, hq_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hq_eig
  have hexists_q : ∃ (ν : ℂ) (q : Q), q ≠ 0 ∧ TH q = ν • q ∧ TE q = 0 := by
    by_cases h1 : TE q_init = 0
    · exact ⟨μ, q_init, hq_ne, hq_eig, h1⟩
    · by_cases h2 : TE (TE q_init) = 0
      · exact ⟨μ + 2, TE q_init, h1, hTE_raise μ q_init hq_eig, h2⟩
      · exfalso
        have hli := TH.eigenvectors_linearIndependent'
          ![μ, μ + 2, μ + 4]
          (by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢)
          ![q_init, TE q_init, TE (TE q_init)]
          (fun i ↦ by
            fin_cases i
            · exact ⟨Module.End.mem_eigenspace_iff.mpr hq_eig, hq_ne⟩
            · exact ⟨Module.End.mem_eigenspace_iff.mpr (hTE_raise μ q_init hq_eig), h1⟩
            · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, h2⟩
              change TH (TE (TE q_init)) = (μ + 4) • TE (TE q_init)
              have hstep := hTE_raise (μ + 2) (TE q_init) (hTE_raise μ q_init hq_eig)
              rw [hstep]
              module)
        have hcard := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, hfinQ] at hcard
        omega
  obtain ⟨ν, q, hq0, hqH, hqE⟩ := hexists_q
  let q1 := TF q
  let q2 := TF q1
  have hq1H : TH q1 = (ν - 2) • q1 := hTF_lower ν q hqH
  have hq2H : TH q2 = (ν - 4) • q2 := by
    have := hTF_lower (ν - 2) q1 hq1H
    convert this using 2; ring
  have hq2 : q2 = 0 := by
    by_contra hq2_ne
    have hq1_ne : q1 ≠ 0 := fun h ↦ hq2_ne (by simp [q2, h])
    have hli := TH.eigenvectors_linearIndependent'
      ![ν, ν - 2, ν - 4]
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg] at hij ⊢)
      ![q, q1, q2]
      (fun i ↦ by
        fin_cases i
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hqH, hq0⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hq1H, hq1_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hq2H, hq2_ne⟩)
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfinQ] at hcard
    omega
  have hq1E : TE q1 = ν • q := by
    have h1 := LinearMap.congr_fun hTEF q
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hqE, map_zero, sub_zero] at h1
    exact h1.trans hqH
  have hq2E : TE q2 = (2 * ν - 2) • q1 := by
    have h1 := LinearMap.congr_fun hTEF q1
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    calc
      TE q2 = TH q1 + TF (TE q1) := sub_eq_iff_eq_add.mp h1
      _ = (ν - 2) • q1 + TF (ν • q) := by rw [hq1H, hq1E]
      _ = (2 * ν - 2) • q1 := by
        rw [map_smul]
        change (ν - 2) • q1 + ν • q1 = (2 * ν - 2) • q1
        module
  have hν2 : (2 * ν - 2) • q1 = 0 := by rw [← hq2E, hq2, map_zero]
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W1 (q : (SpecialLinear.sl (Fin 2) ℂ) ⧸ W1)
  have hq_eq : Submodule.Quotient.mk v = π v := rfl
  rw [hq_eq] at hq0 hqH hqE
  rcases smul_eq_zero.mp hν2 with hν1 | hq1_zero
  · -- Lift `ν = 1` back to an eigenvector of `leftMul mul H` with eigenvalue `1`
    have hν_eq : ν = 1 := by linear_combination hν1 / 2
    have hq1_ne : q1 ≠ 0 := by
      intro h0
      have h10 : ν • π v = 0 := by rw [← hq_eq, ← hq1E, h0, map_zero]
      exact hq0 ((smul_eq_zero.mp h10).resolve_left (by rw [hν_eq]; norm_num))
    have hHv_mem : leftMul mul H v - v ∈ W1 := by
      rw [← Submodule.Quotient.eq W1]
      change π (leftMul mul H v) = π v
      rw [← hTH, hqH, hν_eq, one_smul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hHv_mem
    let v' := v + c • w
    have hπ : π v' = π v := by
      dsimp only [v']
      rw [map_add, map_smul]
      have hπw : π w = 0 :=
        (Submodule.Quotient.mk_eq_zero W1).mpr (Submodule.mem_span_singleton_self w)
      rw [hπw, smul_zero, add_zero]
    have hv'H : leftMul mul H v' = (1 : ℂ) • v' := by
      have h1 : leftMul mul H v = c • w + v := sub_eq_iff_eq_add.mp hc.symm
      dsimp only [v']
      rw [map_add, map_smul, hwH, h1, smul_zero, add_zero, one_smul, add_comm]
    have hv'0 : v' ≠ 0 := by
      intro h0
      apply hq0
      rw [← hπ, h0, map_zero]
    have hv'E : leftMul mul E v' = 0 := by
      have hEv'_mem : leftMul mul E v' ∈ W1 := by
        rw [← Submodule.Quotient.mk_eq_zero W1]
        change π (leftMul mul E v') = 0
        rw [← hTE, hπ]
        exact hqE
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hEv'_mem
      dsimp only [E, H]
      have h1 := LinearMap.congr_fun hHE v'
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
      change leftMul mul H (leftMul mul E v') - leftMul mul E (leftMul mul H v') =
        (2 : ℂ) • leftMul mul E v' at h1
      rw [hv'H, one_smul, ← hd, map_smul, hwH, smul_zero, zero_sub] at h1
      have hd0 : d = 0 := by
        have h3 : (3 * d) • w = 0 := by
          calc
            (3 * d) • w = (2 : ℂ) • (d • w) + d • w := by module
            _ = -(d • w) + d • w := by rw [← h1]
            _ = 0 := by module
        exact (smul_eq_zero.mp h3).resolve_right hw0 |> fun h ↦ by linear_combination h / 3
      rw [← hd, hd0, zero_smul]
    have hv'1_ne : leftMul mul F v' ≠ 0 := by
      intro h0
      apply hq1_ne
      change TF (π v) = 0
      rw [← hπ, hTF, h0, map_zero]
    have hv'1H : leftMul mul H (leftMul mul F v') = (-1 : ℂ) • leftMul mul F v' := by
      dsimp only [F, H]
      have h1 := LinearMap.congr_fun hHF v'
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
      change leftMul mul H (leftMul mul F v') - leftMul mul F (leftMul mul H v') =
        (-2 : ℂ) • leftMul mul F v' at h1
      rw [hv'H, one_smul] at h1
      calc
        leftMul mul H (leftMul mul F v') =
            (-2 : ℂ) • leftMul mul F v' + leftMul mul F v' := sub_eq_iff_eq_add.mp h1
        _ = (-1 : ℂ) • leftMul mul F v' := by module
    have hv'1E : leftMul mul E (leftMul mul F v') = (1 : ℂ) • v' := by
      dsimp only [E, F, H]
      have h1 := LinearMap.congr_fun hEF v'
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
      change leftMul mul E (leftMul mul F v') - leftMul mul F (leftMul mul E v') =
        leftMul mul H v' at h1
      rw [hv'E, map_zero, sub_zero] at h1
      exact h1.trans hv'H
    have hv'2 : leftMul mul F (leftMul mul F v') = 0 := by
      have hFv'2_mem : leftMul mul F (leftMul mul F v') ∈ W1 := by
        rw [← Submodule.Quotient.mk_eq_zero W1]
        change π (leftMul mul F (leftMul mul F v')) = 0
        rw [← hTF, ← hTF, hπ]
        exact hq2
      obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hFv'2_mem
      dsimp only [F, H]
      have h1 := LinearMap.congr_fun hHF (leftMul mul F v')
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
      change leftMul mul H (leftMul mul F (leftMul mul F v')) -
        leftMul mul F (leftMul mul H (leftMul mul F v')) =
        (-2 : ℂ) • leftMul mul F (leftMul mul F v') at h1
      rw [hv'1H, ← he, map_smul, hwH, smul_zero, zero_sub] at h1
      have he0 : e = 0 := by
        have h3 : (3 * e) • w = 0 := by
          calc
            (3 * e) • w = e • w - (-2 : ℂ) • (e • w) := by module
            _ = e • w - -(leftMul mul F ((-1 : ℂ) • leftMul mul F v')) := by rw [← h1]
            _ = e • w + leftMul mul F ((-1 : ℂ) • leftMul mul F v') := by rw [sub_neg_eq_add]
            _ = e • w - leftMul mul F (leftMul mul F v') := by
              rw [map_smul, neg_one_smul, sub_eq_add_neg]
            _ = 0 := by rw [← he, sub_self]
        exact (smul_eq_zero.mp h3).resolve_right hw0 |> fun h ↦ by linear_combination h / 3
      rw [← he, he0, zero_smul]
    exact absurd_of_hw_one hpre hcurv hHE hHF hv'0 hv'H hv'E hv'1_ne hv'1H hv'1E hv'2
  · -- `q1 = 0`, so `v ∉ ℂ ∙ w` and `E, F, H` map `v` into `ℂ ∙ w`
    have hv_not_W1 : v ∉ W1 := by
      intro hvW1
      apply hq0
      exact (Submodule.Quotient.mk_eq_zero W1).mpr hvW1
    let W2 : Submodule ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
      Submodule.span ℂ ({w, v} : Set (SpecialLinear.sl (Fin 2) ℂ))
    have hwW2 : w ∈ W2 := by
      change w ∈ Submodule.span ℂ ({w, v} : Set (SpecialLinear.sl (Fin 2) ℂ))
      exact Submodule.subset_span (Set.mem_insert w _)
    have hvW2 : v ∈ W2 := by
      change v ∈ Submodule.span ℂ ({w, v} : Set (SpecialLinear.sl (Fin 2) ℂ))
      exact Submodule.subset_span (Set.mem_insert_of_mem w (Set.mem_singleton v))
    have hli2 : LinearIndependent ℂ ![w, v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      have hg1 : g 1 = 0 := by
        by_contra hg1_ne
        apply hv_not_W1
        rw [Submodule.mem_span_singleton]
        refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
        have h1 : g 1 • v = -(g 0 • w) := eq_neg_of_add_eq_zero_right hg
        calc
          (-((g 1)⁻¹ * g 0)) • w = (g 1)⁻¹ • (-(g 0 • w)) := by module
          _ = (g 1)⁻¹ • (g 1 • v) := by rw [← h1]
          _ = v := by rw [smul_smul, inv_mul_cancel₀ hg1_ne, one_smul]
      have hg0 : g 0 = 0 := by
        have h0 : g 0 • w = 0 := by simpa [hg1] using hg
        exact (smul_eq_zero.mp h0).resolve_right hw0
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hW2_ne : W2 ≠ ⊤ := by
      intro hW2
      have hfinW2 : Module.finrank ℂ W2 = 2 := by
        have hrange : ({w, v} : Set (SpecialLinear.sl (Fin 2) ℂ)) = Set.range ![w, v] := by
          ext x
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i <;> simp
        rw [show W2 = Submodule.span ℂ (Set.range ![w, v]) by rw [← hrange],
          finrank_span_eq_card hli2, Fintype.card_fin]
      have htop : Module.finrank ℂ W2 = 3 := by
        rw [hW2, finrank_top, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun]
      omega
    obtain ⟨v3, hv3⟩ : ∃ v3, v3 ∉ W2 := by
      by_contra h; push Not at h; exact hW2_ne (eq_top_iff.mpr fun x _ ↦ h x)
    have hli3 : LinearIndependent ℂ ![w, v, v3] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have hg2 : g 2 = 0 := by
        by_contra hg2_ne
        apply hv3
        have hv3_eq : v3 = (-((g 2)⁻¹ * g 0)) • w + (-((g 2)⁻¹ * g 1)) • v := by
          have h1 : g 2 • v3 = -(g 0 • w + g 1 • v) := eq_neg_of_add_eq_zero_right hg
          calc
            v3 = (g 2)⁻¹ • (g 2 • v3) := by rw [smul_smul, inv_mul_cancel₀ hg2_ne, one_smul]
            _ = (g 2)⁻¹ • (-(g 0 • w + g 1 • v)) := by rw [h1]
            _ = (-((g 2)⁻¹ * g 0)) • w + (-((g 2)⁻¹ * g 1)) • v := by module
        rw [hv3_eq]
        exact W2.add_mem (W2.smul_mem _ hwW2) (W2.smul_mem _ hvW2)
      have hg01 : ∑ i : Fin 2, ![g 0, g 1] i • ![w, v] i = 0 := by
        rw [Fin.sum_univ_two]
        simpa [hg2] using hg
      have h01 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] hg01
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    let b' : Module.Basis (Fin 3) ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank (b := ![w, v, v3]) hli3
        (by rw [Fintype.card_fin, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun])
    have hb'0 : b' 0 = w := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb'1 : b' 1 = v := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb'2 : b' 2 = v3 := by simp [b', coe_basisOfLinearIndependentOfCardEqFinrank]
    have hEv_W1 : leftMul mul E v ∈ W1 := by
      rw [← Submodule.Quotient.mk_eq_zero W1]
      change π (leftMul mul E v) = 0
      rw [← hTE]; exact hqE
    have hFv_W1 : leftMul mul F v ∈ W1 := by
      rw [← Submodule.Quotient.mk_eq_zero W1]
      change π (leftMul mul F v) = 0
      rw [← hTF]; exact hq1_zero
    have hHv_W1 : leftMul mul H v ∈ W1 := by
      have hν0 : ν = 0 := by
        have h10 : ν • π v = 0 := by rw [← hq_eq, ← hq1E, hq1_zero, map_zero]
        exact (smul_eq_zero.mp h10).resolve_right hq0
      rw [← Submodule.Quotient.mk_eq_zero W1]
      change π (leftMul mul H v) = 0
      rw [← hTH, hqH, hν0, zero_smul]
    obtain ⟨cE, hcE⟩ := Submodule.mem_span_singleton.mp hEv_W1
    obtain ⟨cF, hcF⟩ := Submodule.mem_span_singleton.mp hFv_W1
    obtain ⟨cH, hcH⟩ := Submodule.mem_span_singleton.mp hHv_W1
    have htr : LinearMap.trace ℂ (SpecialLinear.sl (Fin 2) ℂ) (leftMul mul H) = 0 := by
      dsimp only [E, F, H]
      rw [← TauCeti.lie_slFinTwoBasis_zero_one ℂ, ← hcurv E F, map_sub, sub_eq_zero]
      exact LinearMap.trace_mul_comm ℂ (leftMul mul E) (leftMul mul F)
    have hc2 : b'.repr (leftMul mul H v3) 2 = 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b' (leftMul mul H)] at htr
      change ∑ i : Fin 3, LinearMap.toMatrix b' b' (leftMul mul H) i i = 0 at htr
      rw [Fin.sum_univ_three, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, hb'0, hb'1, hb'2, hwH, ← hcH, b'.repr.map_zero,
        Finsupp.zero_apply, map_smul, Finsupp.smul_apply, ← hb'0, b'.repr_self,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), smul_zero, zero_add,
        zero_add] at htr
      exact htr
    have hHv3 : leftMul mul H v3 ∈ W2 := by
      have hsum := b'.sum_repr (leftMul mul H v3)
      rw [Fin.sum_univ_three, hb'0, hb'1, hb'2, hc2, zero_smul, add_zero] at hsum
      rw [← hsum]
      exact W2.add_mem (W2.smul_mem _ hwW2) (W2.smul_mem _ hvW2)
    have hEW2 : ∀ y ∈ W2, leftMul mul E y ∈ W2 := by
      intro y hy
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      rw [map_add, map_smul, map_smul, hwE, ← hcE, smul_zero, zero_add]
      exact W2.smul_mem _ (W2.smul_mem _ hwW2)
    have hFW2 : ∀ y ∈ W2, leftMul mul F y ∈ W2 := by
      intro y hy
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      rw [map_add, map_smul, map_smul, hwF, ← hcF, smul_zero, zero_add]
      exact W2.smul_mem _ (W2.smul_mem _ hwW2)
    have hHW2 : ∀ z, leftMul mul H z ∈ W2 := by
      intro z
      have hz := b'.sum_repr z
      rw [Fin.sum_univ_three, hb'0, hb'1, hb'2] at hz
      rw [← hz, map_add, map_add, map_smul, map_smul, map_smul, hwH, ← hcH, smul_zero, zero_add]
      exact W2.add_mem (W2.smul_mem _ (W2.smul_mem _ hwW2)) (W2.smul_mem _ hHv3)
    exact absurd_of_invariant_proper_subspace hpre hHE hHF hW2_ne hEW2 hFW2 hHW2

/-- The simple Lie algebra `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` does not admit a
left-symmetric structure. -/
theorem not_admitsLeftSymmetricStructure_sl2 :
    ¬ AdmitsLeftSymmetricStructure ℂ (SpecialLinear.sl (Fin 2) ℂ) := by
  rintro ⟨mul, hlsa, hpre⟩
  let E := TauCeti.slFinTwoBasis ℂ 0
  let F := TauCeti.slFinTwoBasis ℂ 1
  let H := TauCeti.slFinTwoBasis ℂ 2
  have hcurv : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
      leftMul mul x * leftMul mul y - leftMul mul y * leftMul mul x = leftMul mul ⁅x, y⁆ := by
    intro x y
    refine LinearMap.ext fun z ↦ ?_
    have h0 := LinearMap.congr_fun ((isLeftSymmetric_iff_algCurvature_eq_zero mul).mp hlsa x y) z
    have hbr : mul x y - mul y x = ⁅x, y⁆ := hpre x y
    simpa [algCurvature_apply, leftMul_apply, hbr, sub_eq_zero] using h0
  have hHE : leftMul mul H * leftMul mul E - leftMul mul E * leftMul mul H =
      (2 : ℂ) • leftMul mul E := by
    dsimp only [E, F, H]
    rw [hcurv, TauCeti.lie_slFinTwoBasis_two_zero]
    simp
  have hHF : leftMul mul H * leftMul mul F - leftMul mul F * leftMul mul H =
      (-2 : ℂ) • leftMul mul F := by
    dsimp only [E, F, H]
    rw [hcurv, TauCeti.lie_slFinTwoBasis_two_one]
    ext z
    simp [leftMul_apply]
  have hEF : leftMul mul E * leftMul mul F - leftMul mul F * leftMul mul E = leftMul mul H := by
    dsimp only [E, F, H]
    rw [hcurv, TauCeti.lie_slFinTwoBasis_zero_one]
  have hfin : 0 < Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) := by
    rw [(TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun]
    norm_num
  have : Nontrivial (SpecialLinear.sl (Fin 2) ℂ) :=
    Module.nontrivial_of_finrank_pos hfin
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (leftMul mul H)
  obtain ⟨v, hv_eig, hv0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  have hE_raise : ∀ (k : ℂ) (u : SpecialLinear.sl (Fin 2) ℂ),
      leftMul mul H u = k • u → leftMul mul H (leftMul mul E u) = (k + 2) • (leftMul mul E u) := by
    intro k u hu
    have h1 := LinearMap.congr_fun hHE u
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    calc
      leftMul mul H (leftMul mul E u) =
          (2 : ℂ) • leftMul mul E u + leftMul mul E (leftMul mul H u) :=
        sub_eq_iff_eq_add.mp h1
      _ = (2 : ℂ) • leftMul mul E u + leftMul mul E (k • u) := by rw [hu]
      _ = (k + 2) • leftMul mul E u := by rw [map_smul, ← add_smul, add_comm]
  have hF_lower : ∀ (k : ℂ) (u : SpecialLinear.sl (Fin 2) ℂ),
      leftMul mul H u = k • u → leftMul mul H (leftMul mul F u) = (k - 2) • (leftMul mul F u) := by
    intro k u hu
    have h1 := LinearMap.congr_fun hHF u
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
    calc
      leftMul mul H (leftMul mul F u) =
          (-2 : ℂ) • leftMul mul F u + leftMul mul F (leftMul mul H u) :=
        sub_eq_iff_eq_add.mp h1
      _ = (-2 : ℂ) • leftMul mul F u + leftMul mul F (k • u) := by rw [hu]
      _ = (k - 2) • leftMul mul F u := by rw [map_smul, ← add_smul, sub_eq_add_neg, add_comm]
  have hexists_hw : ∃ (lam : ℂ) (w : SpecialLinear.sl (Fin 2) ℂ),
      w ≠ 0 ∧ leftMul mul H w = lam • w ∧ leftMul mul E w = 0 := by
    by_cases h1 : leftMul mul E v = 0
    · exact ⟨μ, v, hv0, hv_eig, h1⟩
    · by_cases h2 : leftMul mul E (leftMul mul E v) = 0
      · exact ⟨μ + 2, leftMul mul E v, h1, hE_raise μ v hv_eig, h2⟩
      · by_cases h3 : leftMul mul E (leftMul mul E (leftMul mul E v)) = 0
        · refine ⟨μ + 4, leftMul mul E (leftMul mul E v), h2, ?_, h3⟩
          convert hE_raise (μ + 2) _ (hE_raise μ v hv_eig) using 2
          ring
        · exfalso
          have hli := (leftMul mul H).eigenvectors_linearIndependent'
            ![μ, μ + 2, μ + 4, μ + 6]
            (by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp at hij ⊢)
            ![v, leftMul mul E v, leftMul mul E (leftMul mul E v),
              leftMul mul E (leftMul mul E (leftMul mul E v))]
            (fun i ↦ by
              fin_cases i
              · exact ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv0⟩
              · exact ⟨Module.End.mem_eigenspace_iff.mpr (hE_raise μ v hv_eig), h1⟩
              · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, h2⟩
                change leftMul mul H (leftMul mul E (leftMul mul E v)) =
                  (μ + 4) • (leftMul mul E (leftMul mul E v))
                have hstep := hE_raise (μ + 2) (leftMul mul E v) (hE_raise μ v hv_eig)
                rw [hstep]
                module
              · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, h3⟩
                change leftMul mul H (leftMul mul E (leftMul mul E (leftMul mul E v))) =
                  (μ + 6) • (leftMul mul E (leftMul mul E (leftMul mul E v)))
                have hstep := hE_raise (μ + 4) (leftMul mul E (leftMul mul E v))
                  (by
                    convert hE_raise (μ + 2) (leftMul mul E v) (hE_raise μ v hv_eig) using 2
                    ring)
                rw [hstep]
                module)
          have hcard := hli.fintype_card_le_finrank
          rw [Fintype.card_fin, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq,
            Module.finrank_fin_fun] at hcard
          omega
  obtain ⟨lam, w, hw0, hwH, hwE⟩ := hexists_hw
  let w1 := leftMul mul F w
  let w2 := leftMul mul F w1
  let w3 := leftMul mul F w2
  have hw1H : leftMul mul H w1 = (lam - 2) • w1 := hF_lower lam w hwH
  have hw2H : leftMul mul H w2 = (lam - 4) • w2 := by
    have := hF_lower (lam - 2) w1 hw1H
    convert this using 2; ring
  have hw3H : leftMul mul H w3 = (lam - 6) • w3 := by
    have := hF_lower (lam - 4) w2 hw2H
    convert this using 2; ring
  have hw3 : w3 = 0 := by
    by_contra hw3_ne
    have hw2_ne : w2 ≠ 0 := fun h ↦ hw3_ne (by simp [w3, h])
    have hw1_ne : w1 ≠ 0 := fun h ↦ hw2_ne (by simp [w2, h])
    have hli := (leftMul mul H).eigenvectors_linearIndependent'
      ![lam, lam - 2, lam - 4, lam - 6]
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg] at hij ⊢)
      ![w, w1, w2, w3]
      (fun i ↦ by
        fin_cases i
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hwH, hw0⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hw1H, hw1_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hw2H, hw2_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hw3H, hw3_ne⟩)
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, (TauCeti.slFinTwoEquivFun ℂ).finrank_eq, Module.finrank_fin_fun] at hcard
    omega
  have hw1E : leftMul mul E w1 = lam • w := by
    have h1 := LinearMap.congr_fun hEF w
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hwE, map_zero, sub_zero] at h1
    exact h1.trans hwH
  have hw2E : leftMul mul E w2 = (2 * lam - 2) • w1 := by
    have h1 := LinearMap.congr_fun hEF w1
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    calc
      leftMul mul E w2 = leftMul mul H w1 + leftMul mul F (leftMul mul E w1) :=
        sub_eq_iff_eq_add.mp h1
      _ = (lam - 2) • w1 + leftMul mul F (lam • w) := by rw [hw1H, hw1E]
      _ = (2 * lam - 2) • w1 := by
        rw [map_smul]
        change (lam - 2) • w1 + lam • w1 = (2 * lam - 2) • w1
        module
  have hw3E : leftMul mul E w3 = (3 * lam - 6) • w2 := by
    have h1 := LinearMap.congr_fun hEF w2
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h1
    calc
      leftMul mul E w3 = leftMul mul H w2 + leftMul mul F (leftMul mul E w2) :=
        sub_eq_iff_eq_add.mp h1
      _ = (lam - 4) • w2 + leftMul mul F ((2 * lam - 2) • w1) := by rw [hw2H, hw2E]
      _ = (3 * lam - 6) • w2 := by
        rw [map_smul]
        change (lam - 4) • w2 + (2 * lam - 2) • w2 = (3 * lam - 6) • w2
        module
  have hlam3 : (3 * lam - 6) • w2 = 0 := by rw [← hw3E, hw3, map_zero]
  rcases smul_eq_zero.mp hlam3 with hlam2 | hw2_zero
  · -- Case 1: `lam = 2`, so `w, w1, w2` is a basis intertwining `leftMul mul` with `ad`
    have hlam_eq : lam = 2 := by linear_combination hlam2 / 3
    have hw2_ne : w2 ≠ 0 := by
      intro h0
      have h20 : (2 * lam - 2) • w1 = 0 := by rw [← hw2E, h0, map_zero]
      have hw1_zero : w1 = 0 := (smul_eq_zero.mp h20).resolve_left (by rw [hlam_eq]; norm_num)
      have h10 : lam • w = 0 := by rw [← hw1E, hw1_zero, map_zero]
      exact hw0 ((smul_eq_zero.mp h10).resolve_left (by rw [hlam_eq]; norm_num))
    have hw1_ne : w1 ≠ 0 := fun h ↦ hw2_ne (by simp [w2, h])
    have hli3 := (leftMul mul H).eigenvectors_linearIndependent'
      ![(2 : ℂ), 0, -2]
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij)
      ![w, w1, w2]
      (fun i ↦ by
        fin_cases i
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw0⟩
          change leftMul mul H w = (2 : ℂ) • w
          rw [hlam_eq] at hwH; exact hwH
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw1_ne⟩
          change leftMul mul H w1 = (0 : ℂ) • w1
          rw [hlam_eq, sub_self] at hw1H; exact hw1H
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw2_ne⟩
          change leftMul mul H w2 = (-2 : ℂ) • w2
          rw [hlam_eq] at hw2H
          convert hw2H using 2
          norm_num)
    let φ : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
      (TauCeti.slFinTwoBasis ℂ).constr ℂ ![w, -(1 / 2 : ℂ) • w2, -w1]
    have hφ_ker : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx_exp := (TauCeti.slFinTwoBasis ℂ).sum_repr x
      rw [Fin.sum_univ_three] at hx_exp
      rw [← hx_exp, map_add, map_add, map_smul, map_smul, map_smul] at hx
      simp only [φ, Module.Basis.constr_basis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx
      have hlin : ((TauCeti.slFinTwoBasis ℂ).repr x 0) • w +
          (-(1 / 2 : ℂ) * (TauCeti.slFinTwoBasis ℂ).repr x 1) • w2 +
          (-(TauCeti.slFinTwoBasis ℂ).repr x 2) • w1 = 0 := by
        simpa [smul_smul, neg_smul, mul_comm] using hx
      have hsum3 : ∑ i : Fin 3,
          ![(TauCeti.slFinTwoBasis ℂ).repr x 0, -(TauCeti.slFinTwoBasis ℂ).repr x 2,
            -(1 / 2 : ℂ) * (TauCeti.slFinTwoBasis ℂ).repr x 1] i • ![w, w1, w2] i = 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        rw [← hlin]
        module
      have hcomb := Fintype.linearIndependent_iff.mp hli3 _ hsum3
      have hc0 : (TauCeti.slFinTwoBasis ℂ).repr x 0 = 0 := hcomb 0
      have hc2 : (TauCeti.slFinTwoBasis ℂ).repr x 2 = 0 := by
        simpa using hcomb 1
      have hc1 : (TauCeti.slFinTwoBasis ℂ).repr x 1 = 0 := by
        simpa using hcomb 2
      rw [Submodule.mem_bot, ← hx_exp, hc0, hc1, hc2]
      simp
    have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp hφ_ker
    have hφ_surj : Function.Surjective φ :=
      LinearMap.injective_iff_surjective.mp hφ_inj
    obtain ⟨ψ, hψL, hψR⟩ := Function.bijective_iff_has_inverse.mp ⟨hφ_inj, hφ_surj⟩
    have hφ_intertwine : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
        leftMul mul x (φ y) = φ ⁅x, y⁆ := by
      have hbasis : ∀ i j : Fin 3,
          leftMul mul (TauCeti.slFinTwoBasis ℂ i) (φ (TauCeti.slFinTwoBasis ℂ j)) =
            φ ⁅TauCeti.slFinTwoBasis ℂ i, TauCeti.slFinTwoBasis ℂ j⁆ := by
        intro i j
        have hEw1 : leftMul mul E w1 = (2 : ℂ) • w := by rw [hlam_eq] at hw1E; exact hw1E
        have hEw2 : leftMul mul E w2 = (2 : ℂ) • w1 := by
          rw [hlam_eq] at hw2E; convert hw2E using 2; norm_num
        have hHw : leftMul mul H w = (2 : ℂ) • w := by rw [hlam_eq] at hwH; exact hwH
        have hHw1 : leftMul mul H w1 = 0 := by rw [hlam_eq, sub_self, zero_smul] at hw1H; exact hw1H
        have hHw2 : leftMul mul H w2 = (-2 : ℂ) • w2 := by
          rw [hlam_eq] at hw2H; convert hw2H using 2; norm_num
        have hFw : leftMul mul F w = w1 := rfl
        have hFw1 : leftMul mul F w1 = w2 := rfl
        have hFw2 : leftMul mul F w2 = 0 := hw3
        have hEF_br : ⁅E, F⁆ = H := TauCeti.lie_slFinTwoBasis_zero_one ℂ
        have hFE_br : ⁅F, E⁆ = -H := by rw [← lie_skew, hEF_br]
        have hHE_br : ⁅H, E⁆ = (2 : ℂ) • E := TauCeti.lie_slFinTwoBasis_two_zero ℂ
        have hEH_br : ⁅E, H⁆ = -((2 : ℂ) • E) := by rw [← lie_skew, hHE_br]
        have hHF_br : ⁅H, F⁆ = -((2 : ℂ) • F) := TauCeti.lie_slFinTwoBasis_two_one ℂ
        have hFH_br : ⁅F, H⁆ = (2 : ℂ) • F := by
          rw [← lie_skew, hHF_br, neg_neg]
        fin_cases i <;> fin_cases j
        · change leftMul mul E (φ (TauCeti.slFinTwoBasis ℂ 0)) = φ ⁅E, E⁆
          rw [Module.Basis.constr_basis]; simp [hwE]
        · change leftMul mul E (φ (TauCeti.slFinTwoBasis ℂ 1)) = φ ⁅E, F⁆
          rw [Module.Basis.constr_basis, hEF_br, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, map_smul, hEw2]
          module
        · change leftMul mul E (φ (TauCeti.slFinTwoBasis ℂ 2)) = φ ⁅E, H⁆
          rw [Module.Basis.constr_basis, hEH_br, map_neg, map_smul, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, map_neg, hEw1]
        · change leftMul mul F (φ (TauCeti.slFinTwoBasis ℂ 0)) = φ ⁅F, E⁆
          rw [Module.Basis.constr_basis, hFE_br, map_neg, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, hFw, neg_neg]
        · change leftMul mul F (φ (TauCeti.slFinTwoBasis ℂ 1)) = φ ⁅F, F⁆
          rw [Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            map_smul, lie_self, map_zero, smul_zero, hFw2]
        · change leftMul mul F (φ (TauCeti.slFinTwoBasis ℂ 2)) = φ ⁅F, H⁆
          rw [Module.Basis.constr_basis, hFH_br, map_smul, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, map_neg, hFw1]
          module
        · change leftMul mul H (φ (TauCeti.slFinTwoBasis ℂ 0)) = φ ⁅H, E⁆
          rw [Module.Basis.constr_basis, hHE_br, map_smul, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, hHw]
        · change leftMul mul H (φ (TauCeti.slFinTwoBasis ℂ 1)) = φ ⁅H, F⁆
          rw [Module.Basis.constr_basis, hHF_br, map_neg, map_smul, Module.Basis.constr_basis]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            map_smul, hHw2]
          module
        · change leftMul mul H (φ (TauCeti.slFinTwoBasis ℂ 2)) = φ ⁅H, H⁆
          rw [Module.Basis.constr_basis]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            map_neg, lie_self, map_zero, neg_zero, hHw1]
      intro x y
      have hx := (TauCeti.slFinTwoBasis ℂ).sum_repr x
      have hy := (TauCeti.slFinTwoBasis ℂ).sum_repr y
      rw [← hx, ← hy]
      simp only [map_sum, map_smul, sum_lie, lie_sum, smul_lie, lie_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leftMul_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_comm]
      have hbi := hbasis i j
      simp only [leftMul_apply] at hbi
      rw [hbi]
      exact smul_comm _ _ _
    have hψ_eq : ∀ x y : SpecialLinear.sl (Fin 2) ℂ,
        ψ ⁅x, y⁆ = ⁅x, ψ y⁆ - ⁅y, ψ x⁆ := by
      intro x y
      apply hφ_inj
      rw [hψR, map_sub, ← hφ_intertwine, ← hφ_intertwine, hψR, hψR]
      simp only [leftMul_apply]
      exact (hpre x y).symm
    have hψ_smul : ∀ (c : ℂ) (x : SpecialLinear.sl (Fin 2) ℂ), ψ (c • x) = c • ψ x := by
      intro c x
      apply hφ_inj
      rw [hψR, map_smul, hψR]
    have hψ_neg : ∀ (x : SpecialLinear.sl (Fin 2) ℂ), ψ (-x) = -ψ x := by
      intro x
      apply hφ_inj
      rw [hψR, map_neg, hψR]
    let b := TauCeti.slFinTwoBasis ℂ
    have hψE := b.sum_repr (ψ E)
    have hψF := b.sum_repr (ψ F)
    have hψH := b.sum_repr (ψ H)
    rw [Fin.sum_univ_three] at hψE hψF hψH
    set a1 := b.repr (ψ E) 0
    set b1 := b.repr (ψ E) 1
    set c1 := b.repr (ψ E) 2
    set a2 := b.repr (ψ F) 0
    set b2 := b.repr (ψ F) 1
    set c2 := b.repr (ψ F) 2
    set a3 := b.repr (ψ H) 0
    set b3 := b.repr (ψ H) 1
    set c3 := b.repr (ψ H) 2
    have h1 := hψ_eq H E
    have h2 := hψ_eq H F
    have h3 := hψ_eq E F
    rw [TauCeti.lie_slFinTwoBasis_two_zero, hψ_smul] at h1
    rw [TauCeti.lie_slFinTwoBasis_two_one, hψ_neg, hψ_smul] at h2
    rw [TauCeti.lie_slFinTwoBasis_zero_one] at h3
    have hEF_br : ⁅E, F⁆ = H := TauCeti.lie_slFinTwoBasis_zero_one ℂ
    have hFE_br : ⁅F, E⁆ = -H := by rw [← lie_skew, hEF_br]
    have hHE_br : ⁅H, E⁆ = (2 : ℂ) • E := TauCeti.lie_slFinTwoBasis_two_zero ℂ
    have hEH_br : ⁅E, H⁆ = -((2 : ℂ) • E) := by rw [← lie_skew, hHE_br]
    have hHF_br : ⁅H, F⁆ = -((2 : ℂ) • F) := TauCeti.lie_slFinTwoBasis_two_one ℂ
    have hFH_br : ⁅F, H⁆ = (2 : ℂ) • F := by rw [← lie_skew, hHF_br, neg_neg]
    have hc1 := congrArg (b.repr · 0) h1
    have hc2 := congrArg (b.repr · 1) h1
    have hc3 := congrArg (b.repr · 2) h1
    have hd1 := congrArg (b.repr · 0) h2
    have hd2 := congrArg (b.repr · 1) h2
    have hd3 := congrArg (b.repr · 2) h2
    have he1 := congrArg (b.repr · 0) h3
    have he2 := congrArg (b.repr · 1) h3
    have he3 := congrArg (b.repr · 2) h3
    rw [← hψE, ← hψH] at hc1 hc2 hc3
    rw [← hψF, ← hψH] at hd1 hd2 hd3
    rw [← hψE, ← hψF, ← hψH] at he1 he2 he3
    simp only [b, E, F, H, map_add, map_sub, map_neg, map_smul, map_zero, lie_add,
      lie_smul, lie_self, hEF_br, hFE_br, hHE_br, hEH_br, hHF_br, hFH_br,
      Module.Basis.repr_self, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      smul_eq_mul] at hc1 hc2 hc3 hd1 hd2 hd3 he1 he2 he3
    have h_b1 : b1 = 0 := by linear_combination hc2 / 4
    have h_c3 : c3 = 0 := by linear_combination -hc1 / 2
    have h_a2 : a2 = 0 := by linear_combination -hd1 / 4
    have h_b3 : b3 = -2 * c1 := by linear_combination hc3
    have h_a3 : a3 = -2 * c2 := by linear_combination -hd3
    have h_b2 : b2 = -a1 := by
      rw [h_c3] at he3
      linear_combination -he3
    have hψ_comb : ψ ((2 * c2) • E + (-2 * c1) • F + a1 • H) = 0 := by
      have hlin : ψ ((2 * c2) • E + (-2 * c1) • F + a1 • H) =
          (2 * c2) • ψ E + (-2 * c1) • ψ F + a1 • ψ H := by
        apply hφ_inj
        rw [hψR, map_add, map_add, map_smul, map_smul, map_smul, hψR, hψR, hψR]
      rw [hlin, ← hψE, ← hψF, ← hψH, h_b1, h_c3, h_a2, h_b3, h_a3, h_b2]
      module
    have hv_zero : (2 * c2) • E + (-2 * c1) • F + a1 • H = 0 := by
      have := congrArg φ hψ_comb
      rwa [hψR, map_zero] at this
    have hcoeff : ∀ i : Fin 3, ![2 * c2, -2 * c1, a1] i = 0 :=
      Fintype.linearIndependent_iff.mp (TauCeti.slFinTwoBasis ℂ).linearIndependent
        ![2 * c2, -2 * c1, a1] (by
          rw [Fin.sum_univ_three]
          simpa [E, F, H] using hv_zero)
    have hc_c2 : c2 = 0 := by
      have h0 : 2 * c2 = 0 := hcoeff 0
      linear_combination h0 / 2
    have hc_c1 : c1 = 0 := by
      have h1 : -2 * c1 = 0 := hcoeff 1
      linear_combination -h1 / 2
    have hc_a1 : a1 = 0 := hcoeff 2
    have hψE0 : ψ E = 0 := by
      rw [← hψE, hc_a1, h_b1, hc_c1]
      simp
    have hE0 : E = 0 := by
      have := congrArg φ hψE0
      rwa [hψR, map_zero] at this
    exact (TauCeti.slFinTwoBasis ℂ).ne_zero 0 hE0
  · -- Case 2: `w2 = 0`
    have hlam2 : (2 * lam - 2) • w1 = 0 := by rw [← hw2E, hw2_zero, map_zero]
    rcases smul_eq_zero.mp hlam2 with hlam1 | hw1_zero
    · -- Subcase 2a: `lam = 1`, `w1 ≠ 0`, `w2 = 0`
      have hlam_eq : lam = 1 := by linear_combination hlam1 / 2
      have hw1_ne : w1 ≠ 0 := by
        intro h0
        have h10 : lam • w = 0 := by rw [← hw1E, h0, map_zero]
        exact hw0 ((smul_eq_zero.mp h10).resolve_left (by rw [hlam_eq]; norm_num))
      exact absurd_of_hw_one hpre hcurv hHE hHF hw0
        (by rw [hlam_eq] at hwH; exact hwH) hwE hw1_ne
        (by rw [hlam_eq] at hw1H; convert hw1H using 2; norm_num)
        (by rw [hlam_eq] at hw1E; exact hw1E) hw2_zero
    · -- Subcase 2b: `w1 = 0`, so `lam = 0`
      have hlam_eq : lam = 0 := by
        have h10 : lam • w = 0 := by rw [← hw1E, hw1_zero, map_zero]
        exact (smul_eq_zero.mp h10).resolve_right hw0
      exact absurd_of_common_kernel hpre hcurv hHE hHF hEF hw0
        (by rw [hlam_eq, zero_smul] at hwH; exact hwH) hwE hw1_zero

/-- The simple Lie algebra `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` does not admit a
right-symmetric structure. -/
theorem not_admitsRightSymmetricStructure_sl2 :
    ¬ AdmitsRightSymmetricStructure ℂ (SpecialLinear.sl (Fin 2) ℂ) := by
  rintro ⟨mul, hrsa, hpre⟩
  apply not_admitsLeftSymmetricStructure_sl2
  refine ⟨-mul.flip, ?_, ?_⟩
  · intro x y z
    have h1 := hrsa z y x
    rw [mulAssociator_apply, mulAssociator_apply] at h1 ⊢
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, map_neg, neg_neg]
    calc
      mul z (mul y x) - mul (mul z y) x =
          -(mul (mul z y) x - mul z (mul y x)) := by abel
      _ = -(mul (mul z x) y - mul z (mul x y)) := by rw [h1]
      _ = mul z (mul x y) - mul (mul z x) y := by abel
  · intro x y
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, neg_sub_neg]
    exact hpre x y

end Sl2Nonexistence

end Papers.arxiv_2603_11218

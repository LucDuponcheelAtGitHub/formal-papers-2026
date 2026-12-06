module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2605_23120.BilinearStructure

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23120.SymplecticCounting
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Even-Characteristic LCD Code Mass Formulas

This module formalizes the boundary identities and exact closed-form mass formulas for linear
complementary dual (LCD) codes over finite fields of characteristic `2` from Appendix A.3 of
Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.lcdCount_zero`, `Papers.arxiv_2605_23120.lcdCount_self`,
  `Papers.arxiv_2605_23120.lcdCount_eq_zero_of_gt`, `Papers.arxiv_2605_23120.lcdCount_symm`:
  characteristic-free boundary and Euclidean-duality symmetry formulas for `lcdCount`.
* `Papers.arxiv_2605_23120.lcdCount_even_eq`: closed-form enumeration of `[n, k]_q` LCD codes
  over any finite field of characteristic `2` across all four parities of `(n, k)`.
* `Papers.arxiv_2605_23120.lcdCount_zmod2_four_two`: concrete benchmark evaluation
  `lcdCount (ZMod 2) 4 2 = 20`.

## Source correspondence

* Appendix A.3: `lcdCount_zero`, `lcdCount_self`,
  `lcdCount_eq_zero_of_gt`, `lcdCount_symm`, `lcdCount_even_eq`, `lcdCount_zmod2_four_two`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule TauCeti
open scoped Matrix

section BoundaryAndDuality

/-- The zero code `⊥` is the unique `0`-dimensional LCD code in `Fin n → F`. -/
@[simp]
theorem lcdCount_zero (F : Type*) [Field F] (n : ℕ) : lcdCount F n 0 = 1 := by
  rw [lcdCount_def]
  have _ : Unique {C : LinearCode F (Fin n) // Module.finrank F C = 0 ∧ C.IsLCD} :=
    { default := ⟨⊥, finrank_bot F (Fin n → F), Submodule.isLCD_bot⟩
      uniq := fun ⟨C, hdim, _⟩ => Subtype.ext (Submodule.finrank_eq_zero.mp hdim) }
  exact Nat.card_unique

/-- The full ambient space `⊤` is the unique `n`-dimensional LCD code in `Fin n → F`. -/
@[simp]
theorem lcdCount_self (F : Type*) [Field F] (n : ℕ) : lcdCount F n n = 1 := by
  rw [lcdCount_def]
  have htop : Module.finrank F (⊤ : LinearCode F (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  have _ : Unique {C : LinearCode F (Fin n) // Module.finrank F C = n ∧ C.IsLCD} :=
    { default := ⟨⊤, htop, Submodule.isLCD_top⟩
      uniq := fun ⟨C, hdim, _⟩ =>
        Subtype.ext (Submodule.eq_top_of_finrank_eq (hdim.trans (Module.finrank_fin_fun F).symm)) }
  exact Nat.card_unique

/-- No `k`-dimensional LCD code exists in `Fin n → F` when `n < k`. -/
theorem lcdCount_eq_zero_of_gt (F : Type*) [Field F] {n k : ℕ} (h : n < k) :
    lcdCount F n k = 0 := by
  rw [lcdCount_def]
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun ⟨C, hdim, _⟩ => ?_⟩
  have hle : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
  omega

/-- Euclidean duality induces a bijection between `k`-dimensional and `(n - k)`-dimensional LCD
codes in `Fin n → F`. -/
theorem lcdCount_symm (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    lcdCount F n (n - k) = lcdCount F n k := by
  rw [lcdCount_def, lcdCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨C, hdim, hLCD⟩ =>
        ⟨C.euclideanDual, by
          have hsum := Submodule.finrank_add_finrank_euclideanDual C
          rw [Fintype.card_fin, hdim] at hsum; omega, hLCD.euclideanDual⟩
      invFun := fun ⟨C, hdim, hLCD⟩ =>
        ⟨C.euclideanDual, by
          have hsum := Submodule.finrank_add_finrank_euclideanDual C
          rw [Fintype.card_fin, hdim] at hsum; omega, hLCD.euclideanDual⟩
      left_inv := fun ⟨C, _, _⟩ => Subtype.ext (Submodule.euclideanDual_euclideanDual C)
      right_inv := fun ⟨C, _, _⟩ => Subtype.ext (Submodule.euclideanDual_euclideanDual C) }

end BoundaryAndDuality

section CharTwoGeometry

private def dotBilin (F : Type*) [Field F] (n : ℕ) : LinearMap.BilinForm F (Fin n → F) :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)

private theorem dotBilin_apply {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) :
    dotBilin F n x y = x ⬝ᵥ y := by
  simp [dotBilin, Matrix.toBilin'_apply']

private theorem isSymm_dotBilin (F : Type*) [Field F] (n : ℕ) : (dotBilin F n).IsSymm :=
  ⟨fun x y => by rw [dotBilin_apply, dotBilin_apply, dotProduct_comm]⟩

private theorem nondegenerate_dotBilin (F : Type*) [Field F] (n : ℕ) :
    (dotBilin F n).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext i
  simpa [dotBilin_apply] using LinearMap.congr_fun hx (Pi.single i 1)

private theorem orthogonal_dotBilin_eq_euclideanDual {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    (dotBilin F n).orthogonal C = C.euclideanDual := by
  simpa [dotBilin, mDual_def] using mDual_one C

private theorem nondegenerate_restrict_dotBilin_iff_isLCD {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    ((dotBilin F n).restrict C).Nondegenerate ↔ C.IsLCD := by
  rw [(dotBilin F n).restrict_nondegenerate_iff_disjoint_orthogonal (isSymm_dotBilin F n).isRefl,
    orthogonal_dotBilin_eq_euclideanDual, Submodule.isLCD_def]

private def charTwoHyperplane (F : Type*) [Field F] (n : ℕ) : LinearCode F (Fin n) :=
  (F ∙ (1 : Fin n → F)).euclideanDual

private theorem mem_charTwoHyperplane_iff {F : Type*} [Field F] {n : ℕ} {x : Fin n → F} :
    x ∈ charTwoHyperplane F n ↔ x ⬝ᵥ 1 = 0 := by
  rw [charTwoHyperplane, Submodule.mem_euclideanDual]
  constructor
  · intro h
    simpa [dotProduct_comm] using h 1 (Submodule.mem_span_singleton_self 1)
  · intro hx y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_dotProduct, dotProduct_comm, hx, smul_eq_mul, mul_zero]

private theorem dotProduct_self_eq_sq_dotProduct_one {F : Type*} [Field F]
    (hchar : ringChar F = 2) {n : ℕ} (x : Fin n → F) :
    x ⬝ᵥ x = (x ⬝ᵥ 1) ^ 2 := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  simp only [dotProduct, Pi.one_apply, mul_one, ← sq]
  exact (map_sum (frobenius F 2) x Finset.univ).symm

private theorem mem_charTwoHyperplane_iff_self {F : Type*} [Field F]
    (hchar : ringChar F = 2) {n : ℕ} {x : Fin n → F} :
    x ∈ charTwoHyperplane F n ↔ x ⬝ᵥ x = 0 := by
  rw [mem_charTwoHyperplane_iff, dotProduct_self_eq_sq_dotProduct_one hchar, sq_eq_zero_iff]

private theorem isAlt_restrict_charTwoHyperplane {F : Type*} [Field F]
    (hchar : ringChar F = 2) (n : ℕ) :
    ((dotBilin F n).restrict (charTwoHyperplane F n)).IsAlt := by
  intro ⟨x, hx⟩
  change dotBilin F n x x = 0
  rw [dotBilin_apply]
  exact (mem_charTwoHyperplane_iff_self hchar).mp hx

private theorem allOnes_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (1 : Fin n → F) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)

private theorem finrank_charTwoHyperplane (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank F (charTwoHyperplane F n) = n - 1 := by
  have h1 : Module.finrank F (F ∙ (1 : Fin n → F)) = 1 :=
    finrank_span_singleton (allOnes_ne_zero hn)
  have hsum := Submodule.finrank_add_finrank_euclideanDual (F ∙ (1 : Fin n → F))
  rw [h1, Fintype.card_fin] at hsum
  change Module.finrank F (F ∙ (1 : Fin n → F)).euclideanDual = n - 1
  omega

private theorem finrank_inf_charTwoHyperplane {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {C : LinearCode F (Fin n)} (hnle : ¬ C ≤ charTwoHyperplane F n) :
    Module.finrank F ↥(C ⊓ charTwoHyperplane F n) = Module.finrank F C - 1 := by
  have hH : Module.finrank F (charTwoHyperplane F n) = n - 1 := finrank_charTwoHyperplane F hn
  have hlt : charTwoHyperplane F n < C ⊔ charTwoHyperplane F n :=
    lt_of_le_of_ne le_sup_right fun heq => hnle (le_sup_left.trans heq.symm.le)
  have hgt := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank F ↥(C ⊔ charTwoHyperplane F n) ≤ n := by
    simpa using Submodule.finrank_le (C ⊔ charTwoHyperplane F n)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (charTwoHyperplane F n)
  have hpos : 1 ≤ Module.finrank F C := by
    by_contra h0
    have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hnle (hbot ▸ bot_le)
  omega

private theorem natCard_lines_not_le_hyperplane {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {a : Submodule F V} {m : ℕ} (hV : Module.finrank F V = m + 1)
    (ha : Module.finrank F a = m) :
    Nat.card {L : Submodule F V // Module.finrank F L = 1 ∧ ¬ L ≤ a} =
      Fintype.card F ^ m := by
  have heq : {L : Submodule F V // Module.finrank F L = 1 ∧ ¬ L ≤ a} ≃
      {L : Submodule F V //
        Module.finrank F L = Module.finrank F (⊥ : Submodule F V) + 1 ∧ L ⊓ a = ⊥} :=
    { toFun := fun ⟨L, hL, hnle⟩ =>
        ⟨L, by simpa using hL, by
          have hlt : L ⊓ a < L := lt_of_le_of_ne inf_le_left fun h => hnle (inf_eq_left.mp h)
          have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
          exact Submodule.finrank_eq_zero.mp (by omega)⟩
      invFun := fun ⟨L, hL, hinf⟩ =>
        ⟨L, by simpa using hL, fun hle => by
          rw [inf_eq_left.mpr hle] at hinf
          rw [hinf, finrank_bot, zero_add] at hL
          exact zero_ne_one hL⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr heq, Submodule.natCard_finrank_eq_add_and_inf_eq a ⊥ bot_le 1]
  rw [hV, ha, finrank_bot, Nat.add_sub_cancel_left, tsub_zero, mul_one, qBinom_self, one_mul,
    Nat.card_eq_fintype_card]

private theorem natCard_nondegenerate_restrict_eq_lcdCount_of_toMatrix_eq_one {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V}
    {m : ℕ} (b : Module.Basis (Fin m) F V) (hb : B.toMatrix b = 1) (d : ℕ) :
    Nat.card {W : Submodule F V // Module.finrank F W = d ∧ (B.restrict W).Nondegenerate} =
      lcdCount F m d := by
  rw [lcdCount_def]
  let e : V ≃ₗ[F] (Fin m → F) := b.equivFun
  have hbij : ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hb i) j
    simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply] using h
  have hB_dot : ∀ x y : V, B x y = e x ⬝ᵥ e y := fun x y => by
    calc
      B x y = B (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j) := by
        rw [b.sum_repr, b.sum_repr]
      _ = e x ⬝ᵥ e y := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbij]
        simp [dotProduct, e, mul_comm]
  have hB_refl : B.IsRefl := fun x y h => by rwa [hB_dot, dotProduct_comm, ← hB_dot]
  have hnd_iff : ∀ W : Submodule F V,
      (B.restrict W).Nondegenerate ↔ (W.map e.toLinearMap).IsLCD := by
    intro W
    rw [B.restrict_nondegenerate_iff_disjoint_orthogonal hB_refl, disjoint_iff,
      Submodule.eq_bot_iff, Submodule.isLCD_iff_forall]
    constructor
    · rintro h _ ⟨x, hxW, rfl⟩ hz
      have hxOrth : x ∈ B.orthogonal W :=
        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => by
          rw [hB_dot]
          exact hz (e y) (Submodule.mem_map_of_mem hy)
      have hx0 : x = 0 := h x ⟨hxW, hxOrth⟩
      simp [hx0]
    · intro h x ⟨hxW, hxOrth⟩
      have he0 : e x = 0 := h (e x) (Submodule.mem_map_of_mem hxW) (by
        rintro _ ⟨y, hyW, rfl⟩
        change e y ⬝ᵥ e x = 0
        rw [← hB_dot]
        exact LinearMap.BilinForm.mem_orthogonal_iff.mp hxOrth y hyW)
      exact e.injective (he0.trans (map_zero e).symm)
  exact Nat.card_congr
    { toFun := fun ⟨W, hWdim, hWnd⟩ =>
        ⟨W.map e.toLinearMap, (e.finrank_map_eq W).trans hWdim, (hnd_iff W).mp hWnd⟩
      invFun := fun ⟨C, hCdim, hCLCD⟩ =>
        ⟨C.map e.symm.toLinearMap, (e.symm.finrank_map_eq C).trans hCdim, by
          rw [hnd_iff]
          have hmap : (C.map e.symm.toLinearMap).map e.toLinearMap = C := by ext z; simp
          rwa [hmap]⟩
      left_inv := fun ⟨W, _, _⟩ => by apply Subtype.ext; ext x; simp
      right_inv := fun ⟨C, _, _⟩ => by apply Subtype.ext; ext z; simp }

end CharTwoGeometry

section OddLengthMass

private theorem lcdCount_odd_odd {F : Type*} [Field F] [Fintype F] (hchar : ringChar F = 2)
    {n k : ℕ} (hn : Odd n) (hk : Odd k) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lcdCount F n k =
      Fintype.card F ^ (((n - k) * (k + 1)) / 2) *
        qBinom (Fintype.card F ^ 2) ((n - 1) / 2) ((k - 1) / 2) := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have hn1 : 1 ≤ n := hk1.trans hkn
  let H := charTwoHyperplane F n
  have : Finite H := Module.finite_of_finite F
  let ωH := (dotBilin F n).restrict H
  have hHdim : Module.finrank F H = 2 * ((n - 1) / 2) := by
    rw [finrank_charTwoHyperplane F hn1]
    obtain ⟨a, rfl⟩ := hn
    omega
  have h1_dot_ne : (1 : Fin n → F) ⬝ᵥ 1 ≠ 0 := by
    have hdot : (1 : Fin n → F) ⬝ᵥ 1 = (n : F) := by simp [dotProduct]
    rw [hdot]
    intro h0
    have hdvd : 2 ∣ n := (CharP.cast_eq_zero_iff F 2 n).mp h0
    obtain ⟨a, rfl⟩ := hn
    omega
  have hL1_lcd : (F ∙ (1 : Fin n → F)).IsLCD := by
    rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.eq_bot_iff]
    intro x ⟨hx1, hxH⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have hc0 : (c • (1 : Fin n → F)) ⬝ᵥ 1 = 0 := mem_charTwoHyperplane_iff.mp hxH
    rw [smul_dotProduct, smul_eq_mul] at hc0
    rcases mul_eq_zero.mp hc0 with rfl | hbad
    · simp
    · exact absurd hbad h1_dot_ne
  have hωH_alt : ωH.IsAlt := isAlt_restrict_charTwoHyperplane hchar n
  have hωH_nd : ωH.Nondegenerate := by
    have hcomplB : IsCompl (F ∙ (1 : Fin n → F))
        ((dotBilin F n).orthogonal (F ∙ (1 : Fin n → F))) := by
      rw [orthogonal_dotBilin_eq_euclideanDual]
      exact hL1_lcd.isCompl
    have hnd := LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
      (isSymm_dotBilin F n).isRefl (nondegenerate_dotBilin F n) hcomplB
    rwa [orthogonal_dotBilin_eq_euclideanDual] at hnd
  have hnot_le_H : ∀ {C : LinearCode F (Fin n)},
      Module.finrank F C = k → C.IsLCD → ¬ C ≤ H := by
    intro C hCdim hCLCD hCH
    let U : Submodule F H := C.comap H.subtype
    have hUdim : Module.finrank F U = k := (finrank_comap_subtype_of_le hCH).trans hCdim
    have hndU : (ωH.restrict U).Nondegenerate := by
      rw [ωH.restrict_nondegenerate_iff_disjoint_orthogonal hωH_alt.isRefl, disjoint_iff,
        Submodule.eq_bot_iff]
      intro u ⟨huU, huOrth⟩
      have hu0 : (u : Fin n → F) = 0 := by
        apply hCLCD.eq_zero_of_mem_of_mem_euclideanDual huU
        rw [Submodule.mem_euclideanDual]
        intro y hyC
        simpa [ωH, dotBilin_apply] using
          LinearMap.BilinForm.mem_orthogonal_iff.mp huOrth ⟨y, hCH hyC⟩ hyC
      exact Subtype.ext hu0
    have haltU : (ωH.restrict U).IsAlt := fun x => hωH_alt x
    exact (Nat.not_even_iff_odd.mpr hk) (hUdim ▸ haltU.even_finrank hndU)
  have hlcd_iff_inf : ∀ {C : LinearCode F (Fin n)},
      Module.finrank F C = k → ¬ C ≤ H →
      (C.IsLCD ↔ (ωH.restrict ((C ⊓ H).comap H.subtype)).Nondegenerate) := by
    intro C hCdim hnCH
    let U_H : Submodule F H := (C ⊓ H).comap H.subtype
    have hinf_dim : Module.finrank F ↥(C ⊓ H) = k - 1 := by
      rw [finrank_inf_charTwoHyperplane hn1 hnCH, hCdim]
    have hU_H_dim : Module.finrank F U_H = k - 1 :=
      (finrank_comap_subtype_of_le inf_le_right).trans hinf_dim
    constructor
    · intro hCLCD
      by_contra hnsymp
      let R : Submodule F H := U_H ⊓ ωH.orthogonal U_H
      have hR_ne : R ≠ ⊥ := by
        rw [ωH.restrict_nondegenerate_iff_disjoint_orthogonal hωH_alt.isRefl, disjoint_iff]
          at hnsymp
        exact hnsymp
      have hR_pos : 1 ≤ Module.finrank F R :=
        Nat.one_le_iff_ne_zero.mpr fun h0 => hR_ne (Submodule.finrank_eq_zero.mp h0)
      have hk1_even : Even (k - 1) := by obtain ⟨b, rfl⟩ := hk; exact ⟨b, by omega⟩
      have hR_even : Even (Module.finrank F R) :=
        even_finrank_inf_orthogonal_of_even hωH_alt (hU_H_dim ▸ hk1_even)
      have hR_ge2 : 2 ≤ Module.finrank F R := by obtain ⟨d, hd⟩ := hR_even; omega
      have hex_v : ∃ v ∈ C, v ∉ H := by by_contra! hall; exact hnCH hall
      obtain ⟨v, hvC, hvH⟩ := hex_v
      have hvCH : v ∉ C ⊓ H := fun h => hvH h.2
      have hCsup : (C ⊓ H) ⊔ (F ∙ v) = C :=
        Submodule.sup_span_singleton_eq_of_le_of_finrank_eq inf_le_left hvC hvCH (by omega)
      let φ : R →ₗ[F] F := (dotBilin F n v).comp (H.subtype.comp R.subtype)
      have hker_dim : 1 ≤ Module.finrank F (LinearMap.ker φ) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        have hrle : Module.finrank F (LinearMap.range φ) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range φ)
        omega
      have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hker_dim; omega
      obtain ⟨r, hrker, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hzC : ((r : H) : Fin n → F) ∈ C := r.2.1.1
      have hzDual : ((r : H) : Fin n → F) ∈ C.euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro y hyC
        rw [← hCsup, Submodule.mem_sup] at hyC
        obtain ⟨u, huCH, w, hw, rfl⟩ := hyC
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hu0 : u ⬝ᵥ ((r : H) : Fin n → F) = 0 := by
          simpa [ωH, dotBilin_apply] using
            LinearMap.BilinForm.mem_orthogonal_iff.mp r.2.2 ⟨u, huCH.2⟩ huCH
        have hv0 : v ⬝ᵥ ((r : H) : Fin n → F) = 0 := by
          simpa [φ, dotBilin_apply] using LinearMap.mem_ker.mp hrker
        rw [add_dotProduct, smul_dotProduct, hu0, hv0, smul_eq_mul, mul_zero, add_zero]
      exact hr0 (Subtype.ext (Subtype.ext (hCLCD.eq_zero_of_mem_of_mem_euclideanDual hzC hzDual)))
    · intro hUnd
      rw [Submodule.isLCD_iff_forall]
      intro z hzC hzDual
      have hzH : z ∈ H := (mem_charTwoHyperplane_iff_self hchar).mpr (hzDual z hzC)
      have hzOrth : (⟨z, hzH⟩ : H) ∈ ωH.orthogonal U_H :=
        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => by
          simpa [ωH, dotBilin_apply] using hzDual (y : Fin n → F) hy.1
      have hUdisj := ωH.disjoint_orthogonal_of_restrict_nondegenerate hUnd
      exact congrArg Subtype.val
        ((Submodule.mem_bot F).mp (hUdisj.le_bot ⟨⟨hzC, hzH⟩, hzOrth⟩))
  rw [lcdCount_def]
  let Base := {U : Submodule F H // Module.finrank F U = k - 1 ∧ (ωH.restrict U).Nondegenerate}
  let LCDCodes := {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD}
  let proj : LCDCodes → Base := fun ⟨C, hCdim, hCLCD⟩ =>
    let hnCH := hnot_le_H hCdim hCLCD
    ⟨(C ⊓ H).comap H.subtype, by
      rw [finrank_comap_subtype_of_le inf_le_right, finrank_inf_charTwoHyperplane hn1 hnCH, hCdim],
      (hlcd_iff_inf hCdim hnCH).mp hCLCD⟩
  let q := Fintype.card F
  have hcard := natCard_eq_mul_of_fiber proj (q ^ (n - k)) (fun ⟨U_H, hUdim, hUsymp⟩ => by
    let U : LinearCode F (Fin n) := U_H.map H.subtype
    have hUH : U ≤ H := Submodule.map_subtype_le H U_H
    have hUdim' : Module.finrank F U = k - 1 := (finrank_map_subtype H U_H).trans hUdim
    have heq : {x : LCDCodes // proj x = ⟨U_H, hUdim, hUsymp⟩} ≃
        {C : LinearCode F (Fin n) //
          Module.finrank F C = Module.finrank F U + 1 ∧ C ⊓ H = U} :=
      { toFun := fun ⟨⟨C, hCdim, _⟩, hproj⟩ =>
          ⟨C, by omega, by
            have hcomap : (C ⊓ H).comap H.subtype = U_H := congrArg Subtype.val hproj
            calc
              C ⊓ H = ((C ⊓ H).comap H.subtype).map H.subtype := by
                rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
              _ = U := congrArg (Submodule.map H.subtype) hcomap⟩
        invFun := fun ⟨C, hCdim, hCinf⟩ => by
          have hCdim' : Module.finrank F C = k := by omega
          have hnCH : ¬ C ≤ H := fun hle => by
            rw [inf_eq_left.mpr hle] at hCinf; rw [hCinf] at hCdim'; omega
          have hcomap : (C ⊓ H).comap H.subtype = U_H := by
            rw [hCinf]
            exact Submodule.comap_map_eq_of_injective H.injective_subtype U_H
          exact ⟨⟨C, hCdim', (hlcd_iff_inf hCdim' hnCH).mpr (hcomap ▸ hUsymp)⟩, Subtype.ext hcomap⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_congr heq, Submodule.natCard_finrank_eq_add_and_inf_eq H U hUH 1]
    rw [Module.finrank_fin_fun, finrank_charTwoHyperplane F hn1, hUdim', Nat.card_eq_fintype_card]
    have h1 : n - (n - 1) = 1 := by omega
    have h2 : (n - 1 - (k - 1)) * 1 = n - k := by omega
    rw [h1, h2, qBinom_self, one_mul])
  change Nat.card LCDCodes = _
  rw [hcard]
  have hk_two : k - 1 = 2 * ((k - 1) / 2) := by obtain ⟨b, rfl⟩ := hk; omega
  have hBase : Nat.card Base =
      q ^ (2 * ((k - 1) / 2) * ((n - 1) / 2 - (k - 1) / 2)) *
        qBinom (q ^ 2) ((n - 1) / 2) ((k - 1) / 2) := by
    dsimp only [Base]
    rw [← symplecticCount_def]
    conv_lhs => rw [hk_two]
    exact symplecticCount_two_mul ((k - 1) / 2) hωH_alt hωH_nd hHdim
  rw [hBase]
  have hexp : 2 * ((k - 1) / 2) * ((n - 1) / 2 - (k - 1) / 2) + (n - k) =
      ((n - k) * (k + 1)) / 2 := by
    obtain ⟨a, rfl⟩ := hn
    obtain ⟨b, rfl⟩ := hk
    have hba : b ≤ a := by omega
    have hdiv1 : (2 * a + 1 - 1) / 2 = a := by omega
    have hdiv2 : (2 * b + 1 - 1) / 2 = b := by omega
    have hsub : 2 * a + 1 - (2 * b + 1) = 2 * (a - b) := by omega
    have hdiv3 : (2 * (a - b) * (2 * b + 1 + 1)) / 2 = (a - b) * (2 * b + 2) := by
      have : 2 * (a - b) * (2 * b + 1 + 1) = 2 * ((a - b) * (2 * b + 2)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv1, hdiv2, hsub, hdiv3]
    ring
  calc
    q ^ (2 * ((k - 1) / 2) * ((n - 1) / 2 - (k - 1) / 2)) *
        qBinom (q ^ 2) ((n - 1) / 2) ((k - 1) / 2) * q ^ (n - k)
      = (q ^ (2 * ((k - 1) / 2) * ((n - 1) / 2 - (k - 1) / 2)) * q ^ (n - k)) *
          qBinom (q ^ 2) ((n - 1) / 2) ((k - 1) / 2) := by ring
    _ = q ^ (((n - k) * (k + 1)) / 2) *
          qBinom (q ^ 2) ((n - 1) / 2) ((k - 1) / 2) := by rw [← pow_add, hexp]

private theorem lcdCount_odd_even {F : Type*} [Field F] [Fintype F] (hchar : ringChar F = 2)
    {n k : ℕ} (hn : Odd n) (hk : Even k) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lcdCount F n k =
      Fintype.card F ^ ((k * (n - k + 1)) / 2) *
        qBinom (Fintype.card F ^ 2) ((n - 1) / 2) (k / 2) := by
  have hklt : k < n := by obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk; omega
  have hnk_odd : Odd (n - k) := by
    obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk; exact ⟨a - b, by omega⟩
  rw [← lcdCount_symm F hkn, lcdCount_odd_odd hchar hn hnk_odd (by omega) (by omega)]
  have hexp : ((n - (n - k)) * (n - k + 1)) / 2 = (k * (n - k + 1)) / 2 := by
    rw [Nat.sub_sub_self hkn]
  have hqb : qBinom (Fintype.card F ^ 2) ((n - 1) / 2) ((n - k - 1) / 2) =
      qBinom (Fintype.card F ^ 2) ((n - 1) / 2) (k / 2) := by
    obtain ⟨a, rfl⟩ := hn
    obtain ⟨b, rfl⟩ := hk
    have hba : b ≤ a := by omega
    have h1 : (2 * a + 1 - 1) / 2 = a := by omega
    have h2 : (2 * a + 1 - (b + b) - 1) / 2 = a - b := by omega
    have h3 : (b + b) / 2 = b := by omega
    rw [h1, h2, h3, qBinom_symm _ hba]
  rw [hexp, hqb]

end OddLengthMass

section EvenLengthMass

private theorem natCard_lcd_not_le_hyperplane_even {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {n k : ℕ} (hn : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Nat.card {C : LinearCode F (Fin n) //
      Module.finrank F C = k ∧ C.IsLCD ∧ ¬ C ≤ charTwoHyperplane F n} =
      Fintype.card F ^ (n - k) * lcdCount F (n - 1) (k - 1) := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have hn2 : 2 ≤ n := by obtain ⟨a, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := by omega
  let H := charTwoHyperplane F n
  let q := Fintype.card F
  have h1H : (1 : Fin n → F) ∈ H := by
    rw [mem_charTwoHyperplane_iff]
    have hdot : (1 : Fin n → F) ⬝ᵥ 1 = (n : F) := by simp [dotProduct]
    rw [hdot, CharP.cast_eq_zero_iff F 2 n]
    obtain ⟨a, rfl⟩ := hn
    exact ⟨a, by ring⟩
  let Lines := {L : LinearCode F (Fin n) // Module.finrank F L = 1 ∧ ¬ L ≤ H}
  let Codes := {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD ∧ ¬ C ≤ H}
  have hLines_card : Nat.card Lines = q ^ (n - 1) := by
    refine natCard_lines_not_le_hyperplane (m := n - 1) ?_ (finrank_charTwoHyperplane F hn1)
    rw [Module.finrank_fin_fun]; omega
  have heq_rel : Nat.card Codes * q ^ (k - 1) =
      Nat.card Lines * lcdCount F (n - 1) (k - 1) := by
    refine natCard_mul_eq_mul_of_rel (A := Lines) (B := Codes) (fun L C => L.1 ≤ C.1)
      (lcdCount F (n - 1) (k - 1)) (q ^ (k - 1)) ?_ ?_
    · rintro ⟨L, hLdim, hnLH⟩
      have hLLCD : L.IsLCD := by
        rw [Submodule.isLCD_iff_forall]
        intro z hzL hzDual
        by_contra hz0
        have hspan : F ∙ z = L := by
          apply Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzL))
          rw [finrank_span_singleton hz0, hLdim]
        have hzH : z ∈ H := (mem_charTwoHyperplane_iff_self hchar).mpr (hzDual z hzL)
        exact hnLH (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzH))
      have hLnd : ((dotBilin F n).restrict L).Nondegenerate :=
        (nondegenerate_restrict_dotBilin_iff_isLCD L).mpr hLLCD
      have heq1 : {C : Codes // L ≤ C.1} ≃
          {C : LinearCode F (Fin n) //
            Module.finrank F C = Module.finrank F L + (k - 1) ∧
              ((dotBilin F n).restrict C).Nondegenerate ∧ L ≤ C} :=
        { toFun := fun ⟨⟨C, hCdim, hCLCD, _⟩, hLC⟩ =>
            ⟨C, by omega, (nondegenerate_restrict_dotBilin_iff_isLCD C).mpr hCLCD, hLC⟩
          invFun := fun ⟨C, hCdim, hCnd, hLC⟩ =>
            ⟨⟨C, by omega, (nondegenerate_restrict_dotBilin_iff_isLCD C).mp hCnd,
              fun hCH => hnLH (hLC.trans hCH)⟩, hLC⟩
          left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Nat.card_congr
        (heq1.trans (symplecticOverEquiv (isSymm_dotBilin F n).isRefl hLnd (k - 1)))]
      let V' := (dotBilin F n).orthogonal L
      have hV'_eq : V' = L.euclideanDual := orthogonal_dotBilin_eq_euclideanDual L
      have hV'dim : Module.finrank F V' = n - 1 := by
        rw [hV'_eq]
        have hsum := Submodule.finrank_add_finrank_euclideanDual L
        rw [hLdim, Fintype.card_fin] at hsum
        omega
      have hB'symm : ((dotBilin F n).restrict V').IsSymm :=
        ⟨fun x y => (isSymm_dotBilin F n).eq x y⟩
      have hcomplL :=
        ((dotBilin F n).restrict_nondegenerate_iff_isCompl_orthogonal
          (isSymm_dotBilin F n).isRefl).mp hLnd
      have hB'nd := LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
        (isSymm_dotBilin F n).isRefl (nondegenerate_dotBilin F n) hcomplL
      have hB'nalt : ¬ ((dotBilin F n).restrict V').IsAlt := by
        intro halt
        have hle : V' ≤ H := fun u hu => by
          have hu0 : dotBilin F n u u = 0 := halt ⟨u, hu⟩
          rw [dotBilin_apply] at hu0
          exact (mem_charTwoHyperplane_iff_self hchar).mpr hu0
        have heqVH : V' = H :=
          Submodule.eq_of_le_of_finrank_eq hle
            (hV'dim.trans (finrank_charTwoHyperplane F hn1).symm)
        have h1V : (1 : Fin n → F) ∈ L.euclideanDual := hV'_eq ▸ heqVH ▸ h1H
        exact hnLH fun x hxL => mem_charTwoHyperplane_iff.mpr
          (Submodule.mem_euclideanDual.mp h1V x hxL)
      have hsq : ∀ a : F, IsSquare a := FiniteField.isSquare_of_char_two hchar
      obtain ⟨b₀, hb₀⟩ :=
        hB'symm.exists_basis_toMatrix_eq_one hsq hB'nd (fun h => absurd h hB'nalt)
      let b : Module.Basis (Fin (n - 1)) F V' := b₀.reindex (finCongr hV'dim)
      have hb : ((dotBilin F n).restrict V').toMatrix b = 1 := by
        rw [LinearMap.BilinForm.toMatrix_reindex, hb₀]
        ext i j
        simp [Matrix.submatrix_apply, Matrix.one_apply]
      exact natCard_nondegenerate_restrict_eq_lcdCount_of_toMatrix_eq_one b hb (k - 1)
    · rintro ⟨C, hCdim, _, hnCH⟩
      let HC : Submodule F C := H.comap C.subtype
      have hHCdim : Module.finrank F HC = k - 1 := by
        have hmap : HC.map C.subtype = C ⊓ H := by rw [Submodule.map_comap_subtype, inf_comm]
        rw [← finrank_map_subtype C HC, hmap, finrank_inf_charTwoHyperplane hn1 hnCH, hCdim]
      have heq2 : {L : Lines // L.1 ≤ C} ≃
          {L' : Submodule F C // Module.finrank F L' = 1 ∧ ¬ L' ≤ HC} :=
        { toFun := fun ⟨⟨L, hLdim, hnLH⟩, hLC⟩ =>
            ⟨L.comap C.subtype, (finrank_comap_subtype_of_le hLC).trans hLdim, fun hle =>
              hnLH fun x hxL => hle (show (⟨x, hLC hxL⟩ : C) ∈ L.comap C.subtype from hxL)⟩
          invFun := fun ⟨L', hL'dim, hnL'HC⟩ =>
            ⟨⟨L'.map C.subtype, (finrank_map_subtype C L').trans hL'dim,
              fun hle => hnL'HC fun x hx => hle (Submodule.mem_map_of_mem hx)⟩,
              Submodule.map_subtype_le C L'⟩
          left_inv := fun ⟨⟨L, _, _⟩, hLC⟩ => by
            apply Subtype.ext; apply Subtype.ext
            dsimp only
            rw [Submodule.map_comap_subtype, inf_of_le_right hLC]
          right_inv := fun ⟨L', _, _⟩ => by
            apply Subtype.ext
            exact Submodule.comap_map_eq_of_injective C.injective_subtype L' }
      rw [Nat.card_congr heq2]
      exact natCard_lines_not_le_hyperplane (by omega) hHCdim
  rw [hLines_card] at heq_rel
  have hpos : 0 < q ^ (k - 1) := Nat.pow_pos Fintype.card_pos
  apply Nat.mul_right_cancel hpos
  change Nat.card Codes * q ^ (k - 1) = _
  rw [heq_rel]
  have hexp : n - 1 = (n - k) + (k - 1) := by omega
  calc
    q ^ (n - 1) * lcdCount F (n - 1) (k - 1)
      = q ^ ((n - k) + (k - 1)) * lcdCount F (n - 1) (k - 1) := by rw [hexp]
    _ = q ^ (n - k) * lcdCount F (n - 1) (k - 1) * q ^ (k - 1) := by rw [pow_add]; ring

private theorem natCard_lcd_le_hyperplane_even {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F = 2) {n k : ℕ} (hn : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Nat.card {C : LinearCode F (Fin n) //
      Module.finrank F C = k ∧ C.IsLCD ∧ C ≤ charTwoHyperplane F n} =
      if Odd k then 0
      else
        Fintype.card F ^ ((k * (n - k)) / 2) *
          qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2) := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have hn2 : 2 ≤ n := by obtain ⟨a, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := by omega
  let H := charTwoHyperplane F n
  have : Finite H := Module.finite_of_finite F
  let ωH := (dotBilin F n).restrict H
  have hωH_alt : ωH.IsAlt := isAlt_restrict_charTwoHyperplane hchar n
  let K₀ : Submodule F H := LinearMap.ker ωH
  let Hbar := H ⧸ K₀
  have : Finite Hbar := Module.finite_of_finite F
  let ωbar : LinearMap.BilinForm F Hbar := hωH_alt.isRefl.quotientKer
  have hωbar_nd : ωbar.Nondegenerate := hωH_alt.isRefl.nondegenerate_quotientKer
  have hωbar_alt : ωbar.IsAlt := (hωH_alt.isRefl.isAlt_quotientKer_iff).mpr hωH_alt
  have h1H : (1 : Fin n → F) ∈ H := by
    rw [mem_charTwoHyperplane_iff]
    have hdot : (1 : Fin n → F) ⬝ᵥ 1 = (n : F) := by simp [dotProduct]
    rw [hdot, CharP.cast_eq_zero_iff F 2 n]
    obtain ⟨a, rfl⟩ := hn
    exact ⟨a, by ring⟩
  have hK₀_eq : K₀ = F ∙ (⟨1, h1H⟩ : H) := by
    ext ⟨x, hxH⟩
    rw [LinearMap.mem_ker, LinearMap.ext_iff]
    have hdual : H.euclideanDual = F ∙ (1 : Fin n → F) :=
      Submodule.euclideanDual_euclideanDual (F ∙ (1 : Fin n → F))
    constructor
    · intro hx
      have hxD : x ∈ H.euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro y hyH
        have hyx := hx ⟨y, hyH⟩
        simp only [LinearMap.zero_apply, ωH, LinearMap.BilinForm.restrict_apply,
          LinearMap.domRestrict_apply, dotBilin_apply] at hyx
        rwa [dotProduct_comm]
      rw [hdual] at hxD
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxD
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · intro hx ⟨y, hyH⟩
      obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.mp hx
      have hcx' : c • (1 : Fin n → F) = x := congrArg Subtype.val hcx
      simp only [LinearMap.zero_apply, ωH, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, dotBilin_apply]
      rw [← hcx', smul_dotProduct, dotProduct_comm, mem_charTwoHyperplane_iff.mp hyH,
        smul_eq_mul, mul_zero]
  have hK₀_dim : Module.finrank F K₀ = 1 := by
    rw [hK₀_eq]
    exact finrank_span_singleton fun h0 => allOnes_ne_zero hn1 (congrArg Subtype.val h0)
  have hHbar_dim : Module.finrank F Hbar = 2 * (n / 2 - 1) := by
    have hq := Submodule.finrank_quotient_add_finrank K₀
    rw [hK₀_dim, finrank_charTwoHyperplane F hn1] at hq
    change Module.finrank F (H ⧸ K₀) = 2 * (n / 2 - 1)
    obtain ⟨a, rfl⟩ := hn
    omega
  have hlcd_sub_iff : ∀ {C : LinearCode F (Fin n)} (hCH : C ≤ H),
      C.IsLCD ↔
        Disjoint (C.comap H.subtype) K₀ ∧
          (ωbar.restrict ((C.comap H.subtype).map K₀.mkQ)).Nondegenerate := by
    intro C hCH
    let CH := C.comap H.subtype
    constructor
    · intro hCLCD
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        intro x ⟨hxC, hxK⟩
        have hxDual : (x : Fin n → F) ∈ C.euclideanDual := by
          rw [Submodule.mem_euclideanDual]
          intro y hyC
          have hyx := LinearMap.congr_fun (LinearMap.mem_ker.mp hxK) ⟨y, hCH hyC⟩
          simp only [LinearMap.zero_apply, ωH, LinearMap.BilinForm.restrict_apply,
            LinearMap.domRestrict_apply, dotBilin_apply] at hyx
          rwa [dotProduct_comm]
        exact Subtype.ext (hCLCD.eq_zero_of_mem_of_mem_euclideanDual hxC hxDual)
      · rw [ωbar.restrict_nondegenerate_iff_disjoint_orthogonal hωbar_alt.isRefl,
          disjoint_iff, Submodule.eq_bot_iff]
        rintro _ ⟨⟨x, hxC, rfl⟩, hxOrth⟩
        have hxDual : (x : Fin n → F) ∈ C.euclideanDual := by
          rw [Submodule.mem_euclideanDual]
          intro y hyC
          have hybar := LinearMap.BilinForm.mem_orthogonal_iff.mp hxOrth
            (K₀.mkQ ⟨y, hCH hyC⟩) (Submodule.mem_map_of_mem hyC)
          change ωbar (Submodule.Quotient.mk ⟨y, hCH hyC⟩) (Submodule.Quotient.mk x) = 0 at hybar
          rw [LinearMap.BilinForm.IsRefl.quotientKer_mk_mk] at hybar
          simpa [ωH, dotBilin_apply] using hybar
        have hx0 : x = 0 :=
          Subtype.ext (hCLCD.eq_zero_of_mem_of_mem_euclideanDual hxC hxDual)
        simp [hx0]
    · rintro ⟨hdisj, hndbar⟩
      rw [Submodule.isLCD_iff_forall]
      intro z hzC hzDual
      let zH : H := ⟨z, hCH hzC⟩
      have hzbar : K₀.mkQ zH ∈ (CH.map K₀.mkQ) ⊓ ωbar.orthogonal (CH.map K₀.mkQ) := by
        refine ⟨Submodule.mem_map_of_mem hzC, LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_⟩
        rintro _ ⟨y, hyC, rfl⟩
        change ωbar (Submodule.Quotient.mk y) (Submodule.Quotient.mk zH) = 0
        rw [LinearMap.BilinForm.IsRefl.quotientKer_mk_mk]
        simpa [ωH, dotBilin_apply] using hzDual (y : Fin n → F) hyC
      have hdisj_bar := ωbar.disjoint_orthogonal_of_restrict_nondegenerate hndbar
      have hmk0 : K₀.mkQ zH = 0 := (Submodule.mem_bot F).mp (hdisj_bar.le_bot hzbar)
      have hzK : zH ∈ K₀ := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hmk0
      exact congrArg Subtype.val ((Submodule.mem_bot F).mp (hdisj.le_bot ⟨hzC, hzK⟩))
  have hmap_dim_of_disj : ∀ {CH : Submodule F H}, Disjoint CH K₀ →
      Module.finrank F (CH.map K₀.mkQ) = Module.finrank F CH := by
    intro CH hdisj
    let f : CH →ₗ[F] Hbar := K₀.mkQ.comp CH.subtype
    have hrange : LinearMap.range f = CH.map K₀.mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hxK : (x : H) ∈ K₀ := by
        rw [← Submodule.ker_mkQ K₀, LinearMap.mem_ker]
        exact hx
      exact Subtype.ext ((Submodule.mem_bot F).mp (hdisj.le_bot ⟨x.2, hxK⟩))
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_bot, add_zero] at hrk
    exact hrk
  let SubH := {CH : Submodule F H //
    Module.finrank F CH = k ∧ Disjoint CH K₀ ∧ (ωbar.restrict (CH.map K₀.mkQ)).Nondegenerate}
  have heqSubH : {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD ∧ C ≤ H} ≃ SubH :=
    { toFun := fun ⟨C, hCdim, hCLCD, hCH⟩ =>
        ⟨C.comap H.subtype, (finrank_comap_subtype_of_le hCH).trans hCdim,
          ((hlcd_sub_iff hCH).mp hCLCD).1, ((hlcd_sub_iff hCH).mp hCLCD).2⟩
      invFun := fun ⟨CH, hCHdim, hdisj, hsymp⟩ =>
        ⟨CH.map H.subtype, (finrank_map_subtype H CH).trans hCHdim, by
          apply (hlcd_sub_iff (Submodule.map_subtype_le H CH)).mpr
          rw [Submodule.comap_map_eq_of_injective H.injective_subtype CH]
          exact ⟨hdisj, hsymp⟩, Submodule.map_subtype_le H CH⟩
      left_inv := fun ⟨C, _, _, hCH⟩ => by
        apply Subtype.ext; dsimp only
        rw [Submodule.map_comap_subtype, inf_of_le_right hCH]
      right_inv := fun ⟨CH, _, _, _⟩ => by
        apply Subtype.ext
        exact Submodule.comap_map_eq_of_injective H.injective_subtype CH }
  change Nat.card {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD ∧ C ≤ H} = _
  rw [Nat.card_congr heqSubH]
  split_ifs with hk_odd
  · apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun ⟨CH, hCHdim, hdisj, hndC⟩ => ?_⟩
    have hdimbar := (hmap_dim_of_disj hdisj).trans hCHdim
    have haltC : (ωbar.restrict (CH.map K₀.mkQ)).IsAlt := fun x => hωbar_alt x
    exact (Nat.not_even_iff_odd.mpr hk_odd) (hdimbar ▸ haltC.even_finrank hndC)
  · have hk_even : Even k := Nat.not_odd_iff_even.mp hk_odd
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hgt : k / 2 - 1 < k / 2 := by obtain ⟨b, rfl⟩ := hk_even; omega
      rw [qBinom_eq_zero_of_lt _ hgt, mul_zero]
      apply Nat.card_eq_zero.mpr
      left
      exact ⟨fun ⟨CH, hCHdim, _, _⟩ => by
        have hle := Submodule.finrank_le CH
        rw [finrank_charTwoHyperplane F hn1] at hle; omega⟩
    · let q := Fintype.card F
      let Base := {Cbar : Submodule F Hbar //
        Module.finrank F Cbar = k ∧ (ωbar.restrict Cbar).Nondegenerate}
      let proj : SubH → Base := fun ⟨CH, hCHdim, hdisj, hsymp⟩ =>
        ⟨CH.map K₀.mkQ, (hmap_dim_of_disj hdisj).trans hCHdim, hsymp⟩
      have hfib_card := natCard_eq_mul_of_fiber proj (q ^ k) (fun ⟨Cbar, hCdim, hCsymp⟩ => by
        let P : Submodule F H := Cbar.comap K₀.mkQ
        have hKP : K₀ ≤ P := fun x hx => by
          change K₀.mkQ x ∈ Cbar
          have hx0 : K₀.mkQ x = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
          rw [hx0]
          exact Cbar.zero_mem
        have hPmap : P.map K₀.mkQ = Cbar :=
          Submodule.map_comap_eq_self (fun y _ => Submodule.mkQ_surjective K₀ y)
        have hPdim : Module.finrank F P = k + 1 := by
          let f : P →ₗ[F] Hbar := K₀.mkQ.comp P.subtype
          have hrf : LinearMap.range f = Cbar := by
            rw [LinearMap.range_comp, Submodule.range_subtype, hPmap]
          have hkf_map : (LinearMap.ker f).map P.subtype = K₀ := by
            ext x
            simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
              Submodule.coe_subtype]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rwa [← Submodule.ker_mkQ K₀, LinearMap.mem_ker]
            · intro hx
              refine ⟨⟨x, hKP hx⟩, ?_, rfl⟩
              rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
          have hkf_dim : Module.finrank F (LinearMap.ker f) = 1 :=
            (finrank_map_subtype P (LinearMap.ker f)).symm.trans
              ((congrArg (fun S : Submodule F H => Module.finrank F S) hkf_map).trans hK₀_dim)
          have hrk := LinearMap.finrank_range_add_finrank_ker f
          rw [hrf, hCdim, hkf_dim] at hrk
          exact hrk.symm
        let KP : Submodule F P := K₀.comap P.subtype
        have hKP_dim : Module.finrank F KP = 1 :=
          (finrank_comap_subtype_of_le hKP).trans hK₀_dim
        have heq : {x : SubH // proj x = ⟨Cbar, hCdim, hCsymp⟩} ≃
            {W : Submodule F P //
              Module.finrank F W = Module.finrank F (⊥ : Submodule F P) + k ∧ W ⊓ KP = ⊥} :=
          { toFun := fun ⟨⟨CH, hCHdim, hdisj, _⟩, hproj⟩ => by
              have hmap_eq : CH.map K₀.mkQ = Cbar := congrArg Subtype.val hproj
              have hCHP : CH ≤ P := fun x hx => by
                change K₀.mkQ x ∈ Cbar; rw [← hmap_eq]; exact Submodule.mem_map_of_mem hx
              refine ⟨CH.comap P.subtype, ?_, ?_⟩
              · rw [finrank_bot, zero_add, finrank_comap_subtype_of_le hCHP, hCHdim]
              · rw [Submodule.eq_bot_iff]
                intro w ⟨hwCH, hwKP⟩
                exact Subtype.ext ((Submodule.mem_bot F).mp (hdisj.le_bot ⟨hwCH, hwKP⟩))
            invFun := fun ⟨W, hWdim, hWinf⟩ => by
              let CH := W.map P.subtype
              have hCHP : CH ≤ P := Submodule.map_subtype_le P W
              have hCHdim : Module.finrank F CH = k := by
                rw [finrank_map_subtype P W]; simpa using hWdim
              have hdisj : Disjoint CH K₀ := by
                rw [disjoint_iff, Submodule.eq_bot_iff]
                rintro _ ⟨⟨w, hwW, rfl⟩, hwK⟩
                have hw0 : w = 0 := (Submodule.mem_bot F).mp (hWinf ▸ ⟨hwW, hwK⟩)
                simp [hw0]
              have hmap_eq : CH.map K₀.mkQ = Cbar :=
                Submodule.eq_of_le_of_finrank_eq (hPmap ▸ Submodule.map_mono hCHP)
                  ((hmap_dim_of_disj hdisj).trans (hCHdim.trans hCdim.symm))
              exact ⟨⟨CH, hCHdim, hdisj, hmap_eq.symm ▸ hCsymp⟩, Subtype.ext hmap_eq⟩
            left_inv := fun ⟨⟨CH, _, _, _⟩, hproj⟩ => by
              have hmap_eq : CH.map K₀.mkQ = Cbar := congrArg Subtype.val hproj
              have hCHP : CH ≤ P := fun x hx => by
                change K₀.mkQ x ∈ Cbar; rw [← hmap_eq]; exact Submodule.mem_map_of_mem hx
              apply Subtype.ext; apply Subtype.ext; dsimp only
              rw [Submodule.map_comap_subtype, inf_of_le_right hCHP]
            right_inv := fun ⟨W, _, _⟩ => by
              apply Subtype.ext
              exact Submodule.comap_map_eq_of_injective P.injective_subtype W }
        rw [Nat.card_congr heq, Submodule.natCard_finrank_eq_add_and_inf_eq KP ⊥ bot_le k]
        rw [hPdim, hKP_dim, finrank_bot, Nat.add_sub_cancel, tsub_zero, one_mul, qBinom_self,
          one_mul, Nat.card_eq_fintype_card])
      rw [hfib_card]
      have hk_two : k = 2 * (k / 2) := by obtain ⟨b, rfl⟩ := hk_even; omega
      have hBase : Nat.card Base =
          q ^ (2 * (k / 2) * (n / 2 - 1 - k / 2)) * qBinom (q ^ 2) (n / 2 - 1) (k / 2) := by
        dsimp only [Base]
        rw [← symplecticCount_def]
        conv_lhs => rw [hk_two]
        exact symplecticCount_two_mul (k / 2) hωbar_alt hωbar_nd hHbar_dim
      rw [hBase]
      have hexp : 2 * (k / 2) * (n / 2 - 1 - k / 2) + k = (k * (n - k)) / 2 := by
        obtain ⟨a, rfl⟩ := hn
        obtain ⟨b, rfl⟩ := hk_even
        have hba : b + 1 ≤ a := by omega
        have h1 : (a + a) / 2 = a := by omega
        have h2 : (b + b) / 2 = b := by omega
        have h3 : ((b + b) * (a + a - (b + b))) / 2 = 2 * b * (a - b) := by
          have : (b + b) * (a + a - (b + b)) = 2 * (2 * b * (a - b)) := by
            have hsub : a + a - (b + b) = 2 * (a - b) := by omega
            rw [hsub]; ring
          rw [this, Nat.mul_div_right _ (by decide)]
        rw [h1, h2, h3]
        have : 2 * b * (a - 1 - b) + (b + b) = 2 * b * (a - 1 - b + 1) := by ring
        rw [this, (by omega : a - 1 - b + 1 = a - b)]
      calc
        q ^ (2 * (k / 2) * (n / 2 - 1 - k / 2)) * qBinom (q ^ 2) (n / 2 - 1) (k / 2) * q ^ k
          = (q ^ (2 * (k / 2) * (n / 2 - 1 - k / 2)) * q ^ k) *
              qBinom (q ^ 2) (n / 2 - 1) (k / 2) := by ring
        _ = q ^ ((k * (n - k)) / 2) * qBinom (q ^ 2) (n / 2 - 1) (k / 2) := by
            rw [← pow_add, hexp]

end EvenLengthMass

section MainMassFormula

/-- Exact mass formula for `[n, k]_q` LCD codes over any finite field `F` of characteristic `2`,
for `1 ≤ k ≤ n`. -/
theorem lcdCount_even_eq {F : Type*} [Field F] [Fintype F] (hchar : ringChar F = 2)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lcdCount F n k =
      if Odd k then
        if Even n then
          Fintype.card F ^ ((n * k - k ^ 2 + n - 1) / 2) *
            qBinom (Fintype.card F ^ 2) (n / 2 - 1) ((k - 1) / 2)
        else
          Fintype.card F ^ (((n - k) * (k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else
        if Even n then
          Fintype.card F ^ ((k * (n - k)) / 2) *
            (Fintype.card F ^ (n - k) *
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2 - 1) +
              qBinom (Fintype.card F ^ 2) (n / 2 - 1) (k / 2))
        else
          Fintype.card F ^ ((k * (n - k + 1)) / 2) *
            qBinom (Fintype.card F ^ 2) ((n - 1) / 2) (k / 2) := by
  by_cases hn : Even n
  · let AllLCD := {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ C.IsLCD}
    have hsplit : lcdCount F n k =
        Nat.card {C : AllLCD // C.1 ≤ charTwoHyperplane F n} +
          Nat.card {C : AllLCD // ¬ C.1 ≤ charTwoHyperplane F n} := by
      rw [lcdCount_def]
      exact natCard_eq_add_not (α := AllLCD) (fun C => C.1 ≤ charTwoHyperplane F n)
    have hle_eq : Nat.card {C : AllLCD // C.1 ≤ charTwoHyperplane F n} =
        Nat.card {C : LinearCode F (Fin n) //
          Module.finrank F C = k ∧ C.IsLCD ∧ C ≤ charTwoHyperplane F n} :=
      Nat.card_congr
        { toFun := fun ⟨⟨C, hd, hl⟩, hle⟩ => ⟨C, hd, hl, hle⟩
          invFun := fun ⟨C, hd, hl, hle⟩ => ⟨⟨C, hd, hl⟩, hle⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hnle_eq : Nat.card {C : AllLCD // ¬ C.1 ≤ charTwoHyperplane F n} =
        Nat.card {C : LinearCode F (Fin n) //
          Module.finrank F C = k ∧ C.IsLCD ∧ ¬ C ≤ charTwoHyperplane F n} :=
      Nat.card_congr
        { toFun := fun ⟨⟨C, hd, hl⟩, hnle⟩ => ⟨C, hd, hl, hnle⟩
          invFun := fun ⟨C, hd, hl, hnle⟩ => ⟨⟨C, hd, hl⟩, hnle⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [hsplit, hle_eq, hnle_eq,
      natCard_lcd_le_hyperplane_even hchar hn hk1 hkn,
      natCard_lcd_not_le_hyperplane_even hchar hn hk1 hkn]
    have hn_odd : Odd (n - 1) := by obtain ⟨a, rfl⟩ := hn; exact ⟨a - 1, by omega⟩
    let q := Fintype.card F
    by_cases hk : Odd k
    · simp only [hk, hn, ↓reduceIte, zero_add]
      rcases eq_or_lt_of_le hk1 with rfl | hkgt1
      · rw [Nat.sub_self, lcdCount_zero, mul_one, Nat.zero_div, qBinom_zero_right, mul_one]
        congr 1
        obtain ⟨a, rfl⟩ := hn
        omega
      · have hk1_even : Even (k - 1) := by obtain ⟨b, rfl⟩ := hk; exact ⟨b, by omega⟩
        rw [lcdCount_odd_even hchar hn_odd hk1_even (by omega) (by omega)]
        have hdiv_n : (n - 1 - 1) / 2 = n / 2 - 1 := by obtain ⟨a, rfl⟩ := hn; omega
        rw [hdiv_n]
        have hexp : (n - k) + ((k - 1) * (n - 1 - (k - 1) + 1)) / 2 =
            (n * k - k ^ 2 + n - 1) / 2 := by
          obtain ⟨a, rfl⟩ := hn
          obtain ⟨b, rfl⟩ := hk
          obtain ⟨c, rfl⟩ : ∃ c, a = b + 1 + c := ⟨a - b - 1, by omega⟩
          have h1 : (2 * b * ((b + 1 + c + (b + 1 + c) - 1 - (2 * b + 1 - 1)) + 1)) / 2 =
              2 * b * (c + 1) := by
            have hsub : b + 1 + c + (b + 1 + c) - 1 - (2 * b + 1 - 1) + 1 = 2 * (c + 1) := by
              omega
            rw [hsub]
            have : 2 * b * (2 * (c + 1)) = 2 * (2 * b * (c + 1)) := by ring
            rw [this, Nat.mul_div_right _ (by decide)]
          have h2 : ((b + 1 + c + (b + 1 + c)) * (2 * b + 1) - (2 * b + 1) ^ 2 +
              (b + 1 + c + (b + 1 + c)) - 1) / 2 =
              (2 * c + 1) + 2 * b * (c + 1) := by
            have hmul : (b + 1 + c + (b + 1 + c)) * (2 * b + 1) =
                (2 * b + 1) ^ 2 + (2 * c + 1) * (2 * b + 1) := by ring
            rw [hmul, Nat.add_sub_cancel_left]
            have hnum : (2 * c + 1) * (2 * b + 1) + (b + 1 + c + (b + 1 + c)) - 1 =
                2 * ((2 * c + 1) + 2 * b * (c + 1)) := by
              have hlin : b + 1 + c + (b + 1 + c) = (2 * b + 2 * c + 1) + 1 := by omega
              rw [hlin, ← add_assoc, Nat.add_sub_cancel]
              ring
            rw [hnum, Nat.mul_div_right _ (by decide)]
          have h0 : b + 1 + c + (b + 1 + c) - (2 * b + 1) = 2 * c + 1 := by omega
          have hdiv_b : (2 * b + 1 - 1) = 2 * b := by omega
          calc
            (b + 1 + c + (b + 1 + c) - (2 * b + 1)) +
                ((2 * b + 1 - 1) * (b + 1 + c + (b + 1 + c) - 1 - (2 * b + 1 - 1) + 1)) / 2
              = (2 * c + 1) + 2 * b * (c + 1) := by
                rw [h0]
                exact congrArg ((2 * c + 1) + ·) (by simpa [hdiv_b] using h1)
            _ = ((b + 1 + c + (b + 1 + c)) * (2 * b + 1) - (2 * b + 1) ^ 2 +
                  (b + 1 + c + (b + 1 + c)) - 1) / 2 := h2.symm
        calc
          q ^ (n - k) * (q ^ (((k - 1) * (n - 1 - (k - 1) + 1)) / 2) *
              qBinom (q ^ 2) (n / 2 - 1) ((k - 1) / 2))
            = (q ^ (n - k) * q ^ (((k - 1) * (n - 1 - (k - 1) + 1)) / 2)) *
                qBinom (q ^ 2) (n / 2 - 1) ((k - 1) / 2) := by ring
          _ = q ^ ((n * k - k ^ 2 + n - 1) / 2) *
                qBinom (q ^ 2) (n / 2 - 1) ((k - 1) / 2) := by rw [← pow_add, hexp]
    · simp only [hk, hn, ↓reduceIte]
      have hk_even : Even k := Nat.not_odd_iff_even.mp hk
      have hk2 : 2 ≤ k := by obtain ⟨b, rfl⟩ := hk_even; omega
      have hk1_odd : Odd (k - 1) := by obtain ⟨b, rfl⟩ := hk_even; exact ⟨b - 1, by omega⟩
      rw [lcdCount_odd_odd hchar hn_odd hk1_odd (by omega) (by omega)]
      have hdiv_n : (n - 1 - 1) / 2 = n / 2 - 1 := by obtain ⟨a, rfl⟩ := hn; omega
      have hdiv_k : (k - 1 - 1) / 2 = k / 2 - 1 := by obtain ⟨b, rfl⟩ := hk_even; omega
      have hexp : ((n - 1 - (k - 1)) * (k - 1 + 1)) / 2 = (k * (n - k)) / 2 := by
        have h1 : n - 1 - (k - 1) = n - k := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2, mul_comm]
      rw [hdiv_n, hdiv_k, hexp]
      ring
  · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn
    by_cases hk : Odd k
    · simp only [hk, hn, ↓reduceIte]
      exact lcdCount_odd_odd hchar hn_odd hk hk1 hkn
    · simp only [hk, hn, ↓reduceIte]
      exact lcdCount_odd_even hchar hn_odd (Nat.not_odd_iff_even.mp hk) hk1 hkn

/-- Concrete benchmark check: over `𝔽₂`, there are `20` binary `[4, 2]` LCD codes. -/
theorem lcdCount_zmod2_four_two : lcdCount (ZMod 2) 4 2 = 20 := by
  rw [lcdCount_even_eq (ZMod.ringChar_zmod_n 2) (by decide) (by decide)]
  have hodd : ¬ Odd 2 := by decide
  have heven : Even 4 := by decide
  simp [hodd, heven, ZMod.card]

end MainMassFormula

end Papers.arxiv_2605_23120

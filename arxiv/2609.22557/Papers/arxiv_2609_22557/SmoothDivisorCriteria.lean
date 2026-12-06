module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.LinearSeries
public import Papers.arxiv_2609_22557.ConcreteCurves
public import Papers.arxiv_2609_22557.HyperellipticSetup
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor

import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalSubfield
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.Regular

/-!
# Smooth-Curve Divisor Criteria for Gonality of Nodal and Cuspidal Curves

Smooth-curve and function-field divisor criteria underlying the gonality theorems of Sections 4.3
and 4.4 of Hilario, Salomão, and Martins (arXiv:2609.22557v3): pole-degree lower bounds and
Möbius characterization for `g ≥ 2`, the genus-three Castelnuovo obstruction, elliptic divisor
non-equivalence lemmas via quadratic constant field extensions, Lemma 4.10 on
base-point-freeness of effective degree-three divisors in genus two, canonical-divisor and
node-vanishing characterizations for trigonal divisors, the tetragonal criterion when `P_∞` is the
unique rational place, and the concrete rational-function witness over `𝔽_3`, all under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2609_22557

open Polynomial TauCeti AlgebraicGeometry
open scoped IntermediateField TensorProduct

universe u u₂ v

/-! ### Section 1: Pole-Degree Lower Bound and Möbius Characterization for `g ≥ 2` -/

section PoleBoundsAndMobius

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private theorem transcendental_of_notMem_range (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {fn : F} (hfn : fn ∉ Set.range (algebraMap k F)) :
    Transcendental k fn := fun halg ↦
  hfn ((hF.isAlgebraic_iff_mem_range_algebraMap hF hex).mp halg)

/-- A function outside the constant field is nonzero. -/
theorem ne_zero_of_notMem_range {fn : F} (hfn : fn ∉ Set.range (algebraMap k F)) :
    fn ≠ 0 := fun h0 ↦ hfn ⟨0, by rw [map_zero, h0]⟩

private theorem linearIndependent_one_pair {fn : F} (htr : Transcendental k fn) :
    LinearIndependent k ![(1 : F), fn] := by
  rw [Fintype.linearIndependent_iff]; intro g hgsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.smul_def, mul_one] at hgsum
  have hg1 : g 1 = 0 := by
    by_contra h1ne
    have hfn_eq : fn = algebraMap k F (-(g 0 / g 1)) := by
      rw [map_neg, map_div₀]; field_simp [(_root_.map_ne_zero _).mpr h1ne]; linear_combination hgsum
    exact htr (hfn_eq ▸ isAlgebraic_algebraMap _)
  have hg0 : g 0 = 0 := by
    rw [hg1, map_zero, zero_mul, add_zero] at hgsum
    exact (algebraMap k F).injective (hgsum.trans (map_zero _).symm)
  intro i; fin_cases i <;> assumption

/-- In any function field `F / k` of positive genus with exact constant field, every nonconstant
function has pole divisor of degree at least `2`. -/
theorem two_le_degree_poles_of_genus_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F) {fn : F}
    (hfn : fn ∉ Set.range (algebraMap k F)) :
    2 ≤ Divisor.degree (Divisor.poles hF (Units.mk0 fn (ne_zero_of_notMem_range hfn))) := by
  have htr : Transcendental k fn := transcendental_of_notMem_range hF hex hfn
  rw [Divisor.degree_poles hF (Units.mk0 fn (ne_zero_of_notMem_range hfn)) htr, Units.val_mk0]
  have : FiniteDimensional k⟮fn⟯ F := hF.finiteDimensional_adjoin htr
  have hpos : 0 < Module.finrank k⟮fn⟯ F := Module.finrank_pos
  have hne1 : Module.finrank k⟮fn⟯ F ≠ 1 := fun h1 ↦ by
    have := genus_eq_zero_of_adjoin_eq_top (IntermediateField.finrank_eq_one_iff_eq_top.mp h1)
    omega
  omega

/-- For an odd-degree hyperelliptic function field `y² = f(x)` of genus `g ≥ 2`, every
nonconstant function `fn ∈ F` with `deg (fn)_∞ = 2` is a Möbius transformation of `x` over `k`. -/
theorem exists_mobius_of_degree_poles_eq_two [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] {g : ℕ} (hg : 2 ≤ g) (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) {fn : F}
    (hfn : fn ∉ Set.range (algebraMap k F))
    (hpoles : Divisor.degree
      (Divisor.poles (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (Units.mk0 fn (ne_zero_of_notMem_range hfn))) = 2) :
    ∃ a b c d : k, a * d - b * c ≠ 0 ∧
      algebraMap k F c * coordX k F + algebraMap k F d ≠ 0 ∧
      fn = (algebraMap k F a * coordX k F + algebraMap k F b) /
        (algebraMap k F c * coordX k F + algebraMap k F d) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hgf : genus k F = g := genus_eq_of_oddModel hdeg hgen hy h2 hf
  have htr : Transcendental k fn := transcendental_of_notMem_range hF hex hfn
  have hfn_rank : Module.finrank k⟮fn⟯ F = 2 := by
    have hd := Divisor.degree_poles hF (Units.mk0 fn (ne_zero_of_notMem_range hfn)) htr
    rw [Units.val_mk0] at hd; omega
  let x₀ : F := algebraMap (RatFunc k) F RatFunc.X
  have htrX₀ : Transcendental k x₀ := by
    simpa only [coordX_def] using transcendental_coordX (k := k) (F := F)
  have hx₀_rank : Module.finrank k⟮x₀⟯ F = 2 := by
    rw [finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]
  have heq : k⟮fn⟯ = k⟮x₀⟯ :=
    adjoin_eq_adjoin_of_finrank_adjoin_eq_two hF hex (by omega) htrX₀ hx₀_rank hfn_rank
  let e : RatFunc k ≃ₐ[k] k⟮x₀⟯ := RatFunc.algEquivOfTranscendental x₀ htrX₀
  have hcoe (q : RatFunc k) : (e q : F) = algebraMap (RatFunc k) F q :=
    coe_algEquivOfTranscendental_algebraMap_X_apply (k := k) q
  set r : RatFunc k := e.symm ⟨fn, heq ▸ IntermediateField.mem_adjoin_simple_self k fn⟩
  have hfn_eq_er : (e r : F) = fn := congrArg Subtype.val
    (e.apply_symm_apply ⟨fn, heq ▸ IntermediateField.mem_adjoin_simple_self k fn⟩)
  have htop : IntermediateField.adjoin k ({r} : Set (RatFunc k)) = ⊤ := by
    let φ : RatFunc k →ₐ[k] F := IsScalarTower.toAlgHom k (RatFunc k) F
    have hle : k⟮fn⟯ ≤
        IntermediateField.map φ (IntermediateField.adjoin k ({r} : Set (RatFunc k))) :=
      IntermediateField.adjoin_simple_le_iff.mpr
        ⟨r, IntermediateField.mem_adjoin_simple_self k r, (hcoe r).symm.trans hfn_eq_er⟩
    refine eq_top_iff.mpr fun q _ ↦ ?_
    rcases hle (by rw [heq]; exact (hcoe q).symm ▸ (e q).2 : φ q ∈ k⟮fn⟯) with ⟨q', hq', hqq'⟩
    exact (φ.injective hqq') ▸ hq'
  obtain ⟨a, b, c, d, hdet, hmob⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  refine ⟨a, b, c, d, hdet, ?_, ?_⟩
  · have hmap_den : algebraMap (RatFunc k) F (RatFunc.C c * RatFunc.X + RatFunc.C d) =
        algebraMap k F c * coordX k F + algebraMap k F d := by
      simp [coordX_def, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rw [← hmap_den]; exact (_root_.map_ne_zero _).mpr (RatFunc.mobiusOf_den_ne_zero hdet)
  · calc fn = (e r : F) := hfn_eq_er.symm
      _ = algebraMap (RatFunc k) F (RatFunc.mobiusOf a b c d) := by rw [hcoe, ← hmob]
      _ = (algebraMap k F a * coordX k F + algebraMap k F b) /
          (algebraMap k F c * coordX k F + algebraMap k F d) := by
        rw [RatFunc.mobiusOf_def, map_div₀, map_add, map_add, map_mul, map_mul]
        simp [coordX_def, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

end PoleBoundsAndMobius

/-! ### Section 2: Genus `g = 3` Castelnuovo Obstruction -/

section GenusThreeCastelnuovo

variable {k : Type u} {F : Type v} [Field k] [Field F]
  [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

/-- In an odd-degree hyperelliptic function field `y² = f(x)` of genus `3` (away from char `2`),
there is no nonconstant function whose pole divisor has degree `3` (Castelnuovo's inequality). -/
theorem degree_poles_ne_three_of_genus_eq_three (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 7) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) {fn : F}
    (hfn : fn ∉ Set.range (algebraMap k F)) :
    Divisor.degree
      (Divisor.poles (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 3) hdeg)
        hgen hy) (Units.mk0 fn (ne_zero_of_notMem_range hfn))) ≠ 3 := by
  intro h3
  have hodd : Odd f.natDegree := odd_of_eq_two_mul_add_one (g := 3) hdeg
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hg3 : genus k F = 3 := genus_eq_of_oddModel (g := 3) hdeg hgen hy h2 hf
  have htr : Transcendental k fn := transcendental_of_notMem_range hF hex hfn
  have htrX : Transcendental k (coordX k F) := transcendental_coordX (k := k) (F := F)
  have hfn_rank : Module.finrank k⟮fn⟯ F = 3 := by
    have hd := Divisor.degree_poles hF (Units.mk0 fn (ne_zero_of_notMem_range hfn)) htr
    rw [Units.val_mk0] at hd; omega
  have hx_rank : Module.finrank k⟮coordX k F⟯ F = 2 := by
    rw [coordX_def, finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]
  have : FiniteDimensional k⟮coordX k F⟯ F := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k⟮fn⟯ F := Module.finite_of_finrank_pos (by omega)
  have hfn_not_mem : fn ∉ k⟮coordX k F⟯ := fun hmem ↦ by
    have hmul := IntermediateField.relfinrank_mul_finrank_top
      (IntermediateField.adjoin_simple_le_iff.mpr hmem)
    rw [hx_rank, hfn_rank] at hmul; omega
  have htop : IntermediateField.adjoin k⟮coordX k F⟯ (Set.range (algebraMap k⟮fn⟯ F)) = ⊤ := by
    set L := IntermediateField.adjoin k⟮coordX k F⟯ (Set.range (algebraMap k⟮fn⟯ F))
    have hgt : 1 < Module.finrank k⟮coordX k F⟯ L := by
      by_contra hle1
      have hpos : 0 < Module.finrank k⟮coordX k F⟯ L := Module.finrank_pos
      have hfnL : fn ∈ L := IntermediateField.subset_adjoin _ _
        ⟨⟨fn, IntermediateField.mem_adjoin_simple_self k fn⟩, rfl⟩
      rw [show L = ⊥ from IntermediateField.finrank_eq_one_iff.mp (by omega)] at hfnL
      rcases IntermediateField.mem_bot.mp hfnL with ⟨w, hw⟩; exact hfn_not_mem (hw ▸ w.2)
    have hmul := Module.finrank_mul_finrank k⟮coordX k F⟯ L F
    rw [hx_rank] at hmul; exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by nlinarith)
  have : Algebra.IsSeparable k⟮coordX k F⟯ F := by
    rw [coordX_def]
    exact isSeparable_adjoin_algebraMap_X_iff.mpr (isSeparable_of_oddModel hodd hgen hy h2)
  have hcast := genus_le_finrank_mul_genus_add_finrank_mul_genus_add
    (F₁ := k⟮coordX k F⟯) (F₂ := k⟮fn⟯) hF hex htrX htop
  rw [hg3, hx_rank, hfn_rank, genus_adjoin_simple_eq_zero,
    genus_adjoin_simple_eq_zero] at hcast; omega

end GenusThreeCastelnuovo

/-! ### Section 3: Genus `g = 1` Elliptic Divisor Lemmas -/

section GenusOneElliptic

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- In a function field of genus `1` with exact constant field, every place `P` of degree `2` is
the pole divisor of a nonconstant function `fn ∈ F`. -/
theorem exists_poles_eq_ofPoint_of_genus_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) {P : Place k F} (hP : P.degree = 2) :
    ∃ (fn : F) (hfn : fn ≠ 0), fn ∉ Set.range (algebraMap k F) ∧
      Divisor.poles hF (Units.mk0 fn hfn) = WeilDivisor.ofPoint P := by
  have hdim : Divisor.dim (WeilDivisor.ofPoint P : Divisor k F) = 2 := by
    have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := WeilDivisor.ofPoint P) (by rw [Divisor.degree_ofPoint, hP, hg]; omega)
    rw [Divisor.degree_ofPoint, hP, hg] at h; omega
  obtain ⟨fn, hfn_mem, hfn_tr⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF hex
    (D := WeilDivisor.ofPoint P) (by omega)
  have hfn0 : fn ≠ 0 := hfn_tr.ne_zero
  have hfn_nc : fn ∉ Set.range (algebraMap k F) := fun ⟨c, hc⟩ ↦
    hfn_tr (hc ▸ isAlgebraic_algebraMap c)
  have hle : Divisor.poles hF (Units.mk0 fn hfn0) ≤ WeilDivisor.ofPoint P :=
    (poles_le_iff_mem_riemannRochSpace hF (WeilDivisor.ofPoint_nonneg P)
      (Units.mk0 fn hfn0)).mpr hfn_mem
  have hdeg_ge : 2 ≤ Divisor.degree (Divisor.poles hF (Units.mk0 fn hfn0)) :=
    two_le_degree_poles_of_genus_pos hF hex (by omega) hfn_nc
  have hdeg_le : Divisor.degree (Divisor.poles hF (Units.mk0 fn hfn0)) ≤ 2 := by
    have := Divisor.degree_le_of_le hle; rwa [Divisor.degree_ofPoint, hP] at this
  exact ⟨fn, hfn0, hfn_nc,
    Divisor.eq_of_le_of_degree_eq hF hle (by rw [Divisor.degree_ofPoint, hP]; omega)⟩

section OddModelElliptic

variable {k₂ : Type u₂} [Finite k] [Field k₂] [Algebra k k₂]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

/-- Concrete quadratic constant field extension `F₂ = F ⊗[k] k₂` with `constantCompositum = ⊤`. -/
private theorem exists_quad_constantExtension [FiniteDimensional k k₂] (h2 : (2 : k) ≠ 0)
    {f : k[X]} (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    ∃ (F₂ : Type (max v u₂)) (_ : Field F₂) (_ : Algebra k F₂) (_ : Algebra k₂ F₂)
      (_ : Algebra F F₂) (_ : IsScalarTower k k₂ F₂) (_ : IsScalarTower k F F₂)
      (_ : FiniteDimensional F F₂),
      constantCompositum F k₂ F₂ = ⊤ := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hsepX : Algebra.IsSeparable k⟮coordX k F⟯ F := by
    rw [coordX_def]
    exact isSeparable_adjoin_algebraMap_X_iff.mpr (isSeparable_of_oddModel hodd hgen hy h2)
  have : IsDomain (F ⊗[k] k₂) :=
    isDomain_tensorProduct_of_separating hex (x := coordX k F) k₂
  let _ : Algebra k₂ (F ⊗[k] k₂) := Algebra.TensorProduct.rightAlgebra
  let _ : IsScalarTower k k₂ (F ⊗[k] k₂) := Algebra.TensorProduct.right_isScalarTower
  let _ : Field (F ⊗[k] k₂) :=
    (Algebra.TensorProduct.isField_of_isAlgebraic k F k₂ (.inr inferInstance)).toField
  have : FiniteDimensional F (F ⊗[k] k₂) := inferInstance
  have hcomp : constantCompositum F k₂ (F ⊗[k] k₂) = ⊤ := by
    rw [eq_top_iff, constantCompositum_def]; intro z _
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hmul : a ⊗ₜ[k] b = algebraMap F (F ⊗[k] k₂) a * algebraMap k₂ (F ⊗[k] k₂) b := by
        change a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b); simp
      rw [hmul]; exact mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  exact ⟨F ⊗[k] k₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcomp⟩

variable [FiniteDimensional (RatFunc k) F]

/-- For an odd-degree elliptic curve `y² = f(x)` (`deg f = 3`) over a finite field of odd
characteristic and a degree-two place `P` with rational `y`-coordinate `β ∈ k`, the places `P`
and `P⁻` are not linearly equivalent. -/
theorem not_linearlyEquivalent_place_conjugate_of_g1_beta_mem (h2 : (2 : k) ≠ 0)
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hf : Squarefree f) (hdeg : f.natDegree = 3) {β : k₂}
    (hβ : β ^ 2 = Polynomial.aeval α f) (hfα : Polynomial.aeval α f ≠ 0)
    (hβ_mem : β ∈ Set.range (algebraMap k k₂)) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    ¬ (Place.orderSystem (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg)
        hgen hy)).LinearlyEquivalent (WeilDivisor.ofPoint P)
      (WeilDivisor.ofPoint
        (conjugatePlace (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy P)) := by
  classical
  intro hlin
  have hodd : Odd f.natDegree := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hg1 : genus k F = 1 := genus_eq_of_oddModel (g := 1) hdeg hgen hy h2 hf
  let _ : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨β₀, hβ₀⟩ := hβ_mem
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ hfα (by rw [← hβ, ← hβ₀, h0, map_zero, zero_pow two_ne_zero])
  have hlam : interpPoly hfin hα β = Polynomial.C β₀ :=
    (interpPoly_eq_C_iff hfin hα β β₀).mpr hβ₀
  have hh_deg : (quotientPoly hfin hα f β).natDegree = 1 :=
    natDegree_quotientPoly hfin hα (g := 1) le_rfl hdeg hβ
  have hh_lc_ne : (quotientPoly hfin hα f β).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (quotientPoly_ne_zero hfin hα (g := 1) le_rfl hdeg hβ)
  set h₁ : k := (quotientPoly hfin hα f β).leadingCoeff
  set x₃ : k := -((quotientPoly hfin hα f β).coeff 0 / h₁)
  have hh_eq : quotientPoly hfin hα f β = Polynomial.C h₁ * (Polynomial.X - Polynomial.C x₃) := by
    have hcoeff1 : (quotientPoly hfin hα f β).coeff 1 = h₁ := by
      simpa only [hh_deg] using Polynomial.coeff_natDegree (p := quotientPoly hfin hα f β)
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hh_deg.le, hcoeff1]
    ext n; rcases n with _ | _ | n
    · simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_sub, coeff_X_zero, zero_sub, x₃,
        neg_neg, mul_zero, zero_add]; exact (mul_div_cancel₀ _ hh_lc_ne).symm
    · simp [mul_sub]
    · simp [mul_sub]
  have hfx₃ : f.eval x₃ = β₀ ^ 2 := by
    have hfac := congrArg (Polynomial.eval x₃) (minpoly_mul_quotientPoly hfin hα hβ)
    rw [hlam, hh_eq] at hfac
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, sub_self, mul_zero] at hfac
    exact sub_eq_zero.mp hfac.symm
  obtain ⟨⟨Q₃, ⟨hQ₃r, hQ₃ord⟩, _⟩, hQ₃deg_all⟩ :=
    existsUnique_place_over_X_sub_C h2 hf hodd hgen hy hfx₃.symm
  have hQ₃deg : Q₃.degree = 1 := hQ₃deg_all Q₃ hQ₃r hQ₃ord
  set Q₃' : Place k F := conjugatePlace hodd hgen hy Q₃
  have hQ₃'deg : Q₃'.degree = 1 := by rw [degree_conjugatePlace, hQ₃deg]
  have hQ₃'ord : 0 < Q₃'.ord (y + algebraMap k F β₀) := by
    rw [ord_conjugatePlace, map_add, hyperellipticInvolution_y,
      IsScalarTower.algebraMap_apply k (RatFunc k) F,
      hyperellipticInvolution_algebraMap_ratFunc, ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
      show -y + algebraMap k F β₀ = -(y - algebraMap k F β₀) by ring, Place.ord_neg]
    exact hQ₃ord
  have hQ₃_ne_Q₃' : Q₃ ≠ Q₃' := fun hEq ↦ by
    have hdiff : (y + algebraMap k F β₀) + -(y - algebraMap k F β₀) =
        algebraMap k F (2 * β₀) := by rw [map_mul, map_ofNat]; ring
    have hmin := Q₃.min_ord_le_ord_add
      (hdiff ▸ (_root_.map_ne_zero _).mpr (mul_ne_zero h2 hβ₀_ne))
    rw [Place.ord_neg, hdiff, Q₃.ord_algebraMap] at hmin
    have hQ₃_add : 0 < Q₃.ord (y + algebraMap k F β₀) := hEq ▸ hQ₃'ord; omega
  obtain ⟨F₂, _, _, _, _, _, _, _, hcomp⟩ :=
    exists_quad_constantExtension (k₂ := k₂) h2 hodd hgen hy
  have hF₂ : IsFunctionField k₂ F₂ := hF.of_constantCompositum_eq_top hcomp
  have hgF₂ : genus k₂ F₂ = 1 := by
    rw [genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp, hg1]
  obtain ⟨P₁, P₂, P₁', P₂', Pinf', hP12, hP'12, hP1d, hP2d, hP1'd, hP2'd, hPinf'd,
    hP1r, hP2r, hP1'r, hP2'r, _, hconP, hconP', hconInf, _, _,
    hP1y, hP2y, hP1'y, hP2'y, _, _⟩ :=
    exists_splitting_constantExtension h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP ht hcomp
  obtain ⟨P₃, hP₃r, hP₃u⟩ :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF hcomp hQ₃deg
  obtain ⟨P₃', hP₃'r, hP₃'u⟩ :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF hcomp hQ₃'deg
  have hdeg_lift {Q : Place k F} {R : Place k₂ F₂} (hQd : Q.degree = 1) (hRr : R.restrict k F = Q)
      (hRu : ∀ S : Place k₂ F₂, S.restrict k F = Q → S = R) : R.degree = 1 := by
    have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex hcomp Q
    have hset : {S : Place k₂ F₂ | S.restrict k F = Q} = {R} :=
      Set.ext fun S ↦ ⟨fun hS ↦ hRu S hS, fun hS ↦ hS ▸ hRr⟩
    rw [hset, finsum_mem_singleton, hQd] at hsum; exact hsum
  have hP₃deg := hdeg_lift hQ₃deg hP₃r hP₃u
  have hP₃'deg := hdeg_lift hQ₃'deg hP₃'r hP₃'u
  have hord_map (R : Place k₂ F₂) (z : F) : R.ord (algebraMap F F₂ z) = (R.restrict k F).ord z := by
    rw [Place.ord_algebraMap_restrict k F R z,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp R,
      Nat.cast_one, one_mul]
  have hlin12 : (Place.orderSystem hF₂).LinearlyEquivalent
      (WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂)
      (WeilDivisor.ofPoint P₁' + WeilDivisor.ofPoint P₂') := by
    rw [← hconP, ← hconP']; exact Divisor.linearlyEquivalent_conorm k₂ F₂ hF hF₂ hlin
  have hβ_pow : β ^ Nat.card k = β := (pow_card_eq_self_iff β).mpr ⟨β₀, hβ₀⟩
  have hβ_eq : algebraMap k₂ F₂ β = algebraMap F F₂ (algebraMap k F β₀) := by
    rw [← hβ₀, ← IsScalarTower.algebraMap_apply k k₂ F₂, IsScalarTower.algebraMap_apply k F F₂]
  have hy_shift_ne (c : k) : y + algebraMap k F c ≠ 0 := fun h0 ↦ by
    have hinf := (placeInfty hodd hgen hy).ord_algebraMap (-c)
    rw [map_neg, ← eq_neg_of_add_eq_zero_left h0, ord_placeInfty_y (g := 1) hdeg hgen hy] at hinf
    omega
  have hpoles_y_shift (c : k) :
      Divisor.poles hF₂ (Units.mk0 (algebraMap F F₂ (y + algebraMap k F c))
        ((_root_.map_ne_zero _).mpr (hy_shift_ne c))) = (3 : ℤ) • WeilDivisor.ofPoint Pinf' := by
    have hpolesF : Divisor.poles hF (Units.mk0 (y + algebraMap k F c) (hy_shift_ne c)) =
        (3 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy) := by
      refine Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (n := 3) ?_ fun Q hQ ↦
        Q.mem_integers_iff_ord_nonneg.mp
          (add_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hQ) (Q.algebraMap_mem_integers c))
      rw [Units.val_mk0]; by_cases hc : c = 0
      · subst hc; rw [map_zero, add_zero, ord_placeInfty_y (g := 1) hdeg hgen hy]; norm_num
      · rw [(placeInfty hodd hgen hy).ord_add_eq_min_of_ord_ne (y_ne_zero_of_oddModel hodd hy)
          ((_root_.map_ne_zero _).mpr hc)] <;>
        · rw [ord_placeInfty_y (g := 1) hdeg hgen hy, (placeInfty hodd hgen hy).ord_algebraMap]
          norm_num
    have hcon := Divisor.conorm_poles k₂ F₂ hF hF₂
      (Units.mk0 (y + algebraMap k F c) (hy_shift_ne c))
    rw [hpolesF, map_zsmul, hconInf,
      show Units.map (algebraMap F F₂ : F →* F₂)
          (Units.mk0 (y + algebraMap k F c) (hy_shift_ne c)) =
        Units.mk0 (algebraMap F F₂ (y + algebraMap k F c))
          ((_root_.map_ne_zero _).mpr (hy_shift_ne c)) from Units.ext rfl] at hcon
    exact hcon.symm
  have hQ₃_ne_P : Q₃ ≠ P := fun h ↦ by
    have hdeg1 := congrArg Place.degree (hQ₃r.symm.trans (h ▸ hP))
    rw [Place.degree_adicOfIrreducible_X_sub_C, Place.degree_adicOfIrreducible,
      natDegree_minpoly_quad hfin hα] at hdeg1; omega
  have hQ₃'_ne_P' : Q₃' ≠ conjugatePlace hodd hgen hy P := fun h ↦ hQ₃_ne_P (by
    simpa only [Q₃', conjugatePlace_invol] using congrArg (conjugatePlace hodd hgen hy) h)
  set uSub : F₂ˣ := Units.mk0 (algebraMap F F₂ (y + algebraMap k F (-β₀)))
    ((_root_.map_ne_zero _).mpr (hy_shift_ne (-β₀)))
  set uAdd : F₂ˣ := Units.mk0 (algebraMap F F₂ (y + algebraMap k F β₀))
    ((_root_.map_ne_zero _).mpr (hy_shift_ne β₀))
  have hdiv_aux (u : F₂ˣ) (R₁ R₂ R₃ : Place k₂ F₂) (h12 : R₁ ≠ R₂) (h31 : R₃ ≠ R₁)
      (h32 : R₃ ≠ R₂) (hd1 : R₁.degree = 1) (hd2 : R₂.degree = 1) (hd3 : R₃.degree = 1)
      (hpol : Divisor.poles hF₂ u = (3 : ℤ) • WeilDivisor.ofPoint Pinf')
      (ho1 : 1 ≤ R₁.ord (u : F₂)) (ho2 : 1 ≤ R₂.ord (u : F₂)) (ho3 : 1 ≤ R₃.ord (u : F₂)) :
      Divisor.principal hF₂ u = WeilDivisor.ofPoint R₁ + WeilDivisor.ofPoint R₂ +
        WeilDivisor.ofPoint R₃ - (3 : ℤ) • WeilDivisor.ofPoint Pinf' := by
    rw [← Divisor.zeros_sub_poles, hpol]; congr 1; symm
    refine Divisor.eq_of_le_of_degree_eq hF₂ (WeilDivisor.le_iff.mpr fun R ↦ ?_) ?_
    · rw [Divisor.coeff_zeros, WeilDivisor.coeff_add, WeilDivisor.coeff_add]
      rcases eq_or_ne R R₁ with rfl | h1
      · simp [WeilDivisor.coeff_ofPoint_of_ne h12, WeilDivisor.coeff_ofPoint_of_ne h31.symm, ho1]
      · rcases eq_or_ne R R₂ with rfl | h2'
        · simp [WeilDivisor.coeff_ofPoint_of_ne h12.symm,
            WeilDivisor.coeff_ofPoint_of_ne h32.symm, ho2]
        · rcases eq_or_ne R R₃ with rfl | h3
          · simp [WeilDivisor.coeff_ofPoint_of_ne h31, WeilDivisor.coeff_ofPoint_of_ne h32, ho3]
          · simp [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2',
              WeilDivisor.coeff_ofPoint_of_ne h3]
    · rw [Divisor.degree_zeros_eq_degree_poles, hpol, Divisor.degree_add, Divisor.degree_add,
        Divisor.degree_zsmul, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        Divisor.degree_ofPoint, Divisor.degree_ofPoint, hd1, hd2, hd3, hPinf'd]; norm_num
  have huSub_val : (uSub : F₂) = algebraMap F F₂ y - algebraMap k₂ F₂ β := by
    simp [uSub, map_neg, hβ_eq, sub_eq_add_neg]
  have hdivSub := hdiv_aux uSub P₁ P₂ P₃ hP12 (fun h ↦ hQ₃_ne_P (hP₃r.symm.trans (h ▸ hP1r)))
    (fun h ↦ hQ₃_ne_P (hP₃r.symm.trans (h ▸ hP2r))) hP1d hP2d hP₃deg (hpoles_y_shift (-β₀))
    (by rwa [huSub_val]) (by simpa only [huSub_val, hβ_pow] using hP2y)
    (by simp only [uSub, Units.val_mk0, map_neg, ← sub_eq_add_neg, hord_map, hP₃r]; omega)
  have hdivAdd := hdiv_aux uAdd P₁' P₂' P₃' hP'12
    (fun h ↦ hQ₃'_ne_P' (hP₃'r.symm.trans (h ▸ hP1'r)))
    (fun h ↦ hQ₃'_ne_P' (hP₃'r.symm.trans (h ▸ hP2'r))) hP1'd hP2'd hP₃'deg (hpoles_y_shift β₀)
    (by simpa only [uAdd, Units.val_mk0, map_add, hβ_eq] using hP1'y)
    (by simpa only [uAdd, Units.val_mk0, map_add, hβ_eq, hβ_pow] using hP2'y)
    (by simp only [uAdd, Units.val_mk0, hord_map, hP₃'r]; omega)
  have hlinP3 : (Place.orderSystem hF₂).LinearlyEquivalent
      (WeilDivisor.ofPoint P₃) (WeilDivisor.ofPoint P₃') := by
    obtain ⟨w, hw⟩ := (Divisor.linearlyEquivalent_iff hF₂).mp hlin12
    refine (Divisor.linearlyEquivalent_iff hF₂).mpr ⟨uSub * uAdd⁻¹ * w⁻¹, ?_⟩
    rw [Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_inv, Divisor.principal_inv,
      hdivSub, hdivAdd, hw]; abel
  exact (fun h : P₃ = P₃' ↦ hQ₃_ne_Q₃' (hP₃r.symm.trans (h ▸ hP₃'r)))
    (Place.eq_of_linearlyEquivalent_ofPoint_of_genus_pos hF₂ (by omega) hP₃deg hlinP3)

/-- For an odd-degree elliptic curve `y² = f(x)` (`deg f = 3`) over a finite field of odd
characteristic and any degree-two place `P` over `φ = minpoly k α`, the divisor `P` is never
linearly equivalent to `2 P_∞`. -/
theorem not_linearlyEquivalent_place_two_infty_of_g1 (h2 : (2 : k) ≠ 0)
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {f : k[X]} (hf : Squarefree f) (hdeg : f.natDegree = 3) {β : k₂}
    (hβ : β ^ 2 = Polynomial.aeval α f) (hfα : Polynomial.aeval α f ≠ 0)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    ¬ (Place.orderSystem (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one (g := 1) hdeg)
        hgen hy)).LinearlyEquivalent (WeilDivisor.ofPoint P)
      ((2 : ℤ) • WeilDivisor.ofPoint
        (placeInfty (odd_of_eq_two_mul_add_one (g := 1) hdeg) hgen hy)) := by
  intro hlin
  have hodd : Odd f.natDegree := odd_of_eq_two_mul_add_one (g := 1) hdeg
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hg1 : genus k F = 1 := genus_eq_of_oddModel (g := 1) hdeg hgen hy h2 hf
  let _ : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨F₂, _, _, _, _, _, _, _, hcomp⟩ :=
    exists_quad_constantExtension (k₂ := k₂) h2 hodd hgen hy
  have hF₂ : IsFunctionField k₂ F₂ := hF.of_constantCompositum_eq_top hcomp
  have hgF₂ : genus k₂ F₂ = 1 := by
    rw [genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp, hg1]
  obtain ⟨P₁, P₂, P₁', _, Pinf', _, _, _, hP2d, _, _, _,
    _, hP2r, hP1'r, _, _, hconP, _, hconInf, _, _, _, _, _, _, hxα, hdivxα⟩ :=
    exists_splitting_constantExtension h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP ht hcomp
  have hcon_lin : (Place.orderSystem hF₂).LinearlyEquivalent
      (WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂) ((2 : ℤ) • WeilDivisor.ofPoint Pinf') := by
    have h := Divisor.linearlyEquivalent_conorm k₂ F₂ hF hF₂ hlin
    rwa [hconP, map_zsmul, hconInf] at h
  have hlinP2 : (Place.orderSystem hF₂).LinearlyEquivalent
      (WeilDivisor.ofPoint P₂) (WeilDivisor.ofPoint P₁') := by
    obtain ⟨w, hw⟩ := (Divisor.linearlyEquivalent_iff hF₂).mp hcon_lin
    refine (Divisor.linearlyEquivalent_iff hF₂).mpr
      ⟨w * (Units.mk0 (algebraMap F F₂ (coordX k F) - algebraMap k₂ F₂ α) hxα)⁻¹, ?_⟩
    rw [Divisor.principal_mul, Divisor.principal_inv, hw, hdivxα]; abel
  have hEq : P₂ = P₁' :=
    Place.eq_of_linearlyEquivalent_ofPoint_of_genus_pos hF₂ (by omega) hP2d hlinP2
  exact place_ne_conjugatePlace h2 hfin hα (g := 1) le_rfl hf hdeg hβ hfα hgen hy hP
    (hP2r.symm.trans (hEq ▸ hP1'r))

end OddModelElliptic

end GenusOneElliptic

/-! ### Section 4: Genus `g = 2` Base-Point-Freeness, Trigonal, and Tetragonal Criteria -/

section GenusTwoCriteria

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- **Lemma 4.10**: for any function field `F / k` of genus `2` with exact
constant field and any effective divisor `D` of degree `3`, `ℓ(D) = 2`, and `|D|` is base-point-free
if and only if `D = div_∞(h)` for some nonzero `h ∈ F`. -/
theorem dim_eq_two_and_isBasepointFree_iff_exists_poles_of_genus_eq_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 2) {D : Divisor k F} (hD0 : 0 ≤ D)
    (hDdeg : D.degree = 3) :
    D.dim = 2 ∧
      (D.IsBasepointFree ↔ ∃ (h : F) (hh : h ≠ 0), D = Divisor.poles hF (Units.mk0 h hh)) := by
  have hdim : D.dim = 2 := by
    have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := D) (by omega); omega
  refine ⟨hdim, ⟨fun hbpf ↦ ?_, fun ⟨h, hh, hD⟩ ↦ ?_⟩⟩
  · obtain ⟨h, hh_mem, hh_tr⟩ :=
      Divisor.exists_mem_riemannRochSpace_transcendental hF hex (D := D) (by omega)
    have hh0 : h ≠ 0 := hh_tr.ne_zero
    have hle : Divisor.poles hF (Units.mk0 h hh0) ≤ D :=
      (poles_le_iff_mem_riemannRochSpace hF hD0 (Units.mk0 h hh0)).mpr hh_mem
    refine ⟨h, hh0, ?_⟩
    by_contra hne
    have hpos_sub : 0 < D - Divisor.poles hF (Units.mk0 h hh0) :=
      lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne).symm
    obtain ⟨R, hR⟩ : ∃ R : Place k F, 1 ≤ (D - Divisor.poles hF (Units.mk0 h hh0)).coeff R := by
      by_contra hall; push Not at hall; apply hpos_sub.ne'; ext R
      have hge := WeilDivisor.coeff_le_coeff hpos_sub.le R
      have hlt := hall R; rw [WeilDivisor.coeff_zero] at hge ⊢; omega
    have hpoles_le_sub : Divisor.poles hF (Units.mk0 h hh0) ≤ D - WeilDivisor.ofPoint R :=
      WeilDivisor.le_iff.mpr fun Q ↦ by
        have hQ := WeilDivisor.coeff_le_coeff hpos_sub.le Q
        rcases eq_or_ne Q R with rfl | hQR
        · rw [WeilDivisor.coeff_sub] at hR ⊢; rw [WeilDivisor.coeff_ofPoint_self]; omega
        · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQR]
          rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub] at hQ; omega
    have hsub0 : 0 ≤ D - WeilDivisor.ofPoint R :=
      (Divisor.poles_nonneg hF _).trans hpoles_le_sub
    have h1_mem : (1 : F) ∈ riemannRochSpace (D - WeilDivisor.ofPoint R) :=
      one_mem_riemannRochSpace_iff.mpr hsub0
    have hh_sub : h ∈ riemannRochSpace (D - WeilDivisor.ofPoint R) :=
      (poles_le_iff_mem_riemannRochSpace hF hsub0 (Units.mk0 h hh0)).mp hpoles_le_sub
    have hspan_le : Submodule.span k (Set.range ![(1 : F), h]) ≤
        riemannRochSpace (D - WeilDivisor.ofPoint R) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    have : FiniteDimensional k (riemannRochSpace (D - WeilDivisor.ofPoint R)) :=
      finiteDimensional_riemannRochSpace hF _
    have hdim_ge : 2 ≤ (D - WeilDivisor.ofPoint R).dim := by
      rw [Divisor.dim_def]
      calc 2 = Fintype.card (Fin 2) := rfl
        _ = Module.finrank k (Submodule.span k (Set.range ![(1 : F), h])) :=
          (finrank_span_eq_card (linearIndependent_one_pair hh_tr)).symm
        _ ≤ Module.finrank k (riemannRochSpace (D - WeilDivisor.ofPoint R)) :=
          Submodule.finrank_mono hspan_le
    have hdim_le : (D - WeilDivisor.ofPoint R).dim ≤ 2 :=
      (Divisor.dim_mono hF (sub_le_self D (WeilDivisor.ofPoint_nonneg R))).trans_eq hdim
    exact (Divisor.isBasepointFree_iff.mp hbpf) R ((Divisor.isBasepoint_iff_dim_eq hF).mpr
      (by omega))
  · rw [Divisor.isBasepointFree_iff]; intro R hR
    have h1_sub : (1 : F) ∈ riemannRochSpace (D - WeilDivisor.ofPoint R) :=
      (Divisor.isBasepoint_iff_forall_mem.mp hR) 1 (one_mem_riemannRochSpace_iff.mpr hD0)
    have hh_sub : h ∈ riemannRochSpace (D - WeilDivisor.ofPoint R) :=
      (Divisor.isBasepoint_iff_forall_mem.mp hR) h
        (by rw [hD]; exact mem_riemannRochSpace_poles hF (Units.mk0 h hh))
    have h1b := (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp h1_sub R
    have hhb := (mem_riemannRochSpace_iff_neg_le_ord hh).mp hh_sub R
    have hDc : D.coeff R = -R.ord h ⊔ 0 := by rw [hD, Divisor.coeff_poles, Units.val_mk0]
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, Place.ord_one] at h1b
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hhb; omega

/-- In genus `2`, an effective divisor `D` of degree `3` is base-point-free if and only if
`D ≁ W + R` for every rational place `R`, where `W` is any canonical divisor. -/
theorem isBasepointFree_iff_not_linearlyEquivalent_canonical_add_of_genus_eq_two
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 2)
    {D W : Divisor k F} (hD0 : 0 ≤ D) (hDdeg : D.degree = 3)
    (hW : (Place.orderSystem hF).divisorClass W = canonicalClass hF hex) :
    D.IsBasepointFree ↔
      ∀ R : Place k F, R.degree = 1 →
        ¬ (Place.orderSystem hF).LinearlyEquivalent D (W + WeilDivisor.ofPoint R) := by
  have hWRR : W.IsRiemannRochDivisor 2 := by
    rw [← hg]; exact isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hW
  have hWdeg : W.degree = 2 := by have := hWRR.degree_eq hF hex; omega
  have hWdim : W.dim = 2 := by have := hWRR.dim_eq hF hex; omega
  have hDdim : D.dim = 2 :=
    (dim_eq_two_and_isBasepointFree_iff_exists_poles_of_genus_eq_two hF hex hg hD0 hDdeg).1
  constructor
  · intro hbpf R _ hlin
    have hlin_sub : (Place.orderSystem hF).LinearlyEquivalent (D - WeilDivisor.ofPoint R) W := by
      obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin
      exact (Divisor.linearlyEquivalent_iff hF).mpr ⟨z, by rw [hz]; abel⟩
    have hdim_sub : (D - WeilDivisor.ofPoint R).dim = 2 := by
      rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin_sub, hWdim]
    exact (Divisor.isBasepointFree_iff.mp hbpf) R ((Divisor.isBasepoint_iff_dim_eq hF).mpr
      (by omega))
  · intro hno; rw [Divisor.isBasepointFree_iff]; intro R hR
    have hdim_sub : (D - WeilDivisor.ofPoint R).dim = 2 := by
      rw [(Divisor.isBasepoint_iff_dim_eq hF).mp hR, hDdim]
    have hRpos : 1 ≤ R.degree := R.one_le_degree_of_isFunctionField hF
    by_cases hR1 : R.degree = 1
    · have hRR := Divisor.isRiemannRochDivisor_iff.mp hWRR (D - WeilDivisor.ofPoint R)
      have hdeg_sub : (D - WeilDivisor.ofPoint R).degree = 2 := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hDdeg, hR1]; norm_num
      have hdeg_rem : (W - (D - WeilDivisor.ofPoint R)).degree = 0 := by
        rw [Divisor.degree_sub, hWdeg, hdeg_sub, sub_self]
      obtain ⟨z, hz⟩ := (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF
        (D := W - (D - WeilDivisor.ofPoint R)) hdeg_rem).mp (by omega)
      exact hno R hR1 ((Divisor.linearlyEquivalent_iff hF).mpr ⟨z⁻¹, by
        rw [Divisor.principal_inv, hz]; abel⟩)
    · have hdeg_sub : (D - WeilDivisor.ofPoint R).degree = 3 - (R.degree : ℤ) := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hDdeg]
      by_cases hneg : (D - WeilDivisor.ofPoint R).degree < 0
      · have := Divisor.dim_eq_zero_of_degree_neg hF hneg; omega
      · have hcliff := Divisor.two_mul_dim_le_degree_add_two hF hex
          (D := D - WeilDivisor.ofPoint R) (by omega) (by rw [hg]; omega); omega

/-- In genus `2`, for a nonzero function `fn ∈ F` with pole divisor `D = (fn)_∞` of degree `3` and
any degree-`2` place `P'`, either `fn` has a pole at `P'` or `fn` is regular at `P'` with residue
in `k`, if and only if `D ∼ P' + R` for some rational place `R`. -/
theorem ord_neg_or_residue_mem_range_iff_exists_linearlyEquivalent_add_of_genus_eq_two
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 2)
    {fn : F} (hfn : fn ≠ 0)
    (hdeg : Divisor.degree (Divisor.poles hF (Units.mk0 fn hfn)) = 3)
    {P' : Place k F} (hP' : P'.degree = 2) :
    (P'.ord fn < 0 ∨
      ∃ hmem : fn ∈ P'.integers,
        IsLocalRing.residue P'.integers ⟨fn, hmem⟩ ∈ Set.range (algebraMap k P'.ResidueField)) ↔
      ∃ R : Place k F, R.degree = 1 ∧
        (Place.orderSystem hF).LinearlyEquivalent
          (Divisor.poles hF (Units.mk0 fn hfn))
          (WeilDivisor.ofPoint P' + WeilDivisor.ofPoint R) := by
  set D : Divisor k F := Divisor.poles hF (Units.mk0 fn hfn)
  have hD0 : 0 ≤ D := Divisor.poles_nonneg hF _
  have hDdim : D.dim = 2 :=
    (dim_eq_two_and_isBasepointFree_iff_exists_poles_of_genus_eq_two hF hex hg hD0 hdeg).1
  have hfn_tr : Transcendental k fn := fun halg ↦ by
    have hpr : Divisor.principal hF (Units.mk0 fn hfn) = 0 :=
      Divisor.principal_eq_zero_of_isAlgebraic hF halg
    have hpol0 : D = 0 := by
      ext Q; rw [Divisor.coeff_poles, WeilDivisor.coeff_zero, Units.val_mk0]
      have hQ := congrArg (fun E : Divisor k F ↦ E.coeff Q) hpr
      rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, Units.val_mk0] at hQ; simp [hQ]
    rw [hpol0, Divisor.degree_zero] at hdeg; norm_num at hdeg
  constructor
  · rintro (hneg | ⟨hmem, c, hc⟩)
    · have hle : WeilDivisor.ofPoint P' ≤ D := WeilDivisor.le_iff.mpr fun Q ↦ by
        rcases eq_or_ne Q P' with rfl | hQP'
        · rw [WeilDivisor.coeff_ofPoint_self, Divisor.coeff_poles, Units.val_mk0]; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hQP']; exact WeilDivisor.coeff_le_coeff hD0 Q
      have hsub_deg : (D - WeilDivisor.ofPoint P').degree = 1 := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hdeg, hP']; norm_num
      obtain ⟨R, hRdeg, hReq⟩ :=
        Divisor.exists_eq_ofPoint_of_degree_eq_one hF (sub_nonneg.mpr hle) hsub_deg
      refine ⟨R, hRdeg, (Divisor.linearlyEquivalent_iff hF).mpr ⟨1, ?_⟩⟩
      rw [Divisor.principal_one, ← hReq, add_sub_cancel, sub_self]
    · have hfn_sub_ne : fn - algebraMap k F c ≠ 0 := fun h0 ↦
        hfn_tr (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap c)
      have hord_pos : 0 < P'.ord (fn - algebraMap k F c) := by
        have hcoe : ((⟨fn, hmem⟩ - algebraMap k P'.integers c : P'.integers) : F) =
            fn - algebraMap k F c := by
          rw [AddSubgroupClass.coe_sub, Place.coe_algebraMap_constants]
        rw [← hcoe, ← P'.residue_eq_zero_iff_ord_pos (hcoe ▸ hfn_sub_ne), map_sub,
          ← Place.algebraMap_residueField, hc, sub_self]
      have hpoles_eq : Divisor.poles hF (Units.mk0 (fn - algebraMap k F c) hfn_sub_ne) = D := by
        ext Q; rw [Divisor.coeff_poles, Divisor.coeff_poles, Units.val_mk0, Units.val_mk0]
        by_cases hQneg : Q.ord fn < 0
        · by_cases hc0 : c = 0
          · subst hc0; simp
          · have hord_eq : Q.ord (fn - algebraMap k F c) = Q.ord fn := by
              rw [sub_eq_add_neg, Q.ord_add_eq_min_of_ord_ne hfn
                (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hc0))] <;>
              · rw [Place.ord_neg, Q.ord_algebraMap]; omega
            rw [hord_eq]
        · have hsub_nn : 0 ≤ Q.ord (fn - algebraMap k F c) :=
            Q.mem_integers_iff_ord_nonneg.mp (sub_mem (Q.mem_integers_iff_ord_nonneg.mpr (by omega))
              (Q.algebraMap_mem_integers c))
          omega
      set Z : Divisor k F := Divisor.zeros hF (Units.mk0 (fn - algebraMap k F c) hfn_sub_ne)
      have hZdeg : Z.degree = 3 := by
        rw [Divisor.degree_zeros_eq_degree_poles, hpoles_eq, hdeg]
      have hP'leZ : WeilDivisor.ofPoint P' ≤ Z := WeilDivisor.le_iff.mpr fun Q ↦ by
        rcases eq_or_ne Q P' with rfl | hQP'
        · rw [WeilDivisor.coeff_ofPoint_self, Divisor.coeff_zeros, Units.val_mk0]; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hQP']
          exact WeilDivisor.coeff_le_coeff (Divisor.zeros_nonneg hF _) Q
      have hrem_deg : (Z - WeilDivisor.ofPoint P').degree = 1 := by
        rw [Divisor.degree_sub, Divisor.degree_ofPoint, hZdeg, hP']; norm_num
      obtain ⟨R, hRdeg, hReq⟩ :=
        Divisor.exists_eq_ofPoint_of_degree_eq_one hF (sub_nonneg.mpr hP'leZ) hrem_deg
      have hZeq : Divisor.zeros hF (Units.mk0 (fn - algebraMap k F c) hfn_sub_ne) =
          WeilDivisor.ofPoint P' + WeilDivisor.ofPoint R := by
        change Z = _; rw [← hReq, add_sub_cancel]
      refine ⟨R, hRdeg, (Divisor.linearlyEquivalent_iff hF).mpr
        ⟨(Units.mk0 (fn - algebraMap k F c) hfn_sub_ne)⁻¹, ?_⟩⟩
      rw [Divisor.principal_inv, ← Divisor.zeros_sub_poles, hpoles_eq, hZeq]; abel
  · rintro ⟨R, _, hlin⟩
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin.symm
    have hz_mem : (z : F) ∈ riemannRochSpace D := by
      rw [mem_riemannRochSpace_units_iff hF, hz, sub_add_cancel]
      exact add_nonneg (WeilDivisor.ofPoint_nonneg P') (WeilDivisor.ofPoint_nonneg R)
    have hspan_eq : Submodule.span k (Set.range ![(1 : F), fn]) = riemannRochSpace D := by
      have : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact one_mem_riemannRochSpace_iff.mpr hD0
        · exact mem_riemannRochSpace_poles hF (Units.mk0 fn hfn)
      · rw [finrank_span_eq_card (linearIndependent_one_pair hfn_tr), ← Divisor.dim_def, hDdim]; rfl
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hz_mem
    obtain ⟨coeff, hcoeff⟩ := hz_mem
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.smul_def, mul_one] at hcoeff
    set a : k := coeff 0; set b : k := coeff 1
    by_cases hb : b = 0
    · left
      have hpr0 : Divisor.principal hF z = 0 := Divisor.principal_eq_zero_of_isAlgebraic hF
        (by rw [← hcoeff, hb, map_zero, zero_mul, add_zero]; exact isAlgebraic_algebraMap a)
      rw [hpr0] at hz
      have hP'c : D.coeff P' ≥ 1 := by
        rw [(sub_eq_zero.mp hz.symm).symm, WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self]
        have := WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg R) P'
        rw [WeilDivisor.coeff_zero] at this; omega
      rw [Divisor.coeff_poles, Units.val_mk0] at hP'c; omega
    · by_cases hP'neg : P'.ord fn < 0
      · exact Or.inl hP'neg
      · right
        have hmem : fn ∈ P'.integers := P'.mem_integers_iff_ord_nonneg.mpr (by omega)
        refine ⟨hmem, -(a / b), ?_⟩
        have hpoles_z : Divisor.poles hF z = D := by
          ext Q; rw [Divisor.coeff_poles, Divisor.coeff_poles, Units.val_mk0, ← hcoeff]
          have hbF : algebraMap k F b ≠ 0 := (_root_.map_ne_zero _).mpr hb
          by_cases hQneg : Q.ord fn < 0
          · have hbfn : Q.ord (algebraMap k F b * fn) = Q.ord fn := by
              rw [Q.ord_mul hbF hfn, Q.ord_algebraMap, zero_add]
            by_cases ha0 : a = 0
            · rw [ha0, map_zero, zero_add, hbfn]
            · have hord_eq : Q.ord (algebraMap k F a + algebraMap k F b * fn) = Q.ord fn := by
                rw [Q.ord_add_eq_min_of_ord_ne ((_root_.map_ne_zero _).mpr ha0)
                  (mul_ne_zero hbF hfn)] <;>
                · rw [Q.ord_algebraMap, hbfn]; omega
              rw [hord_eq]
          · have hfn_int : fn ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
            have hznn := Q.mem_integers_iff_ord_nonneg.mp (add_mem (Q.algebraMap_mem_integers a)
              (mul_mem (Q.algebraMap_mem_integers b) hfn_int))
            omega
        have hzeros_z : Divisor.zeros hF z = WeilDivisor.ofPoint P' + WeilDivisor.ofPoint R := by
          have h1 := Divisor.zeros_sub_poles hF z; rw [hz, hpoles_z] at h1; exact sub_left_inj.mp h1
        have hord_z_pos : 0 < P'.ord (z : F) := by
          have hc := congrArg (fun E : Divisor k F ↦ E.coeff P') hzeros_z
          rw [Divisor.coeff_zeros, WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at hc
          have := WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg R) P'
          rw [WeilDivisor.coeff_zero] at this; omega
        have hz_int : (z : F) ∈ P'.integers := P'.mem_integers_iff_ord_nonneg.mpr hord_z_pos.le
        have hz_res0 : IsLocalRing.residue P'.integers ⟨(z : F), hz_int⟩ = 0 :=
          (P'.residue_eq_zero_iff_ord_pos z.ne_zero).mpr hord_z_pos
        have hsub_int : (⟨(z : F), hz_int⟩ : P'.integers) =
            algebraMap k P'.integers a + algebraMap k P'.integers b * ⟨fn, hmem⟩ :=
          Subtype.ext (by
            change (z : F) =
              (algebraMap k P'.integers a : F) + (algebraMap k P'.integers b : F) * fn
            rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants]; exact hcoeff.symm)
        rw [hsub_int, map_add, map_mul, ← Place.algebraMap_residueField,
          ← Place.algebraMap_residueField] at hz_res0
        have hbR : algebraMap k P'.ResidueField b ≠ 0 := (_root_.map_ne_zero _).mpr hb
        rw [map_neg, map_div₀]; apply eq_of_sub_eq_zero; field_simp [hbR]
        linear_combination -hz_res0

/-- For an odd-degree genus-`2` hyperelliptic curve `y² = f(x)` over a finite field of odd
characteristic, if `P_∞` is the unique rational place, then no effective divisor `D` of degree `3`
satisfies both `D ∼ P + R̃` and `D ∼ P⁻ + R̂` for rational places `R̃, R̂`. -/
theorem not_exists_trigonal_divisor_of_rationalPlaces_eq_singleton {k₂ : Type u₂} [Finite k]
    [Field k₂] [Algebra k k₂] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2)
    {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂)) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 5) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (huniq : {R : Place k F | R.degree = 1} =
      {placeInfty (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy}) :
    ¬ ∃ D : Divisor k F, 0 ≤ D ∧ D.degree = 3 ∧
        (∃ R₁ : Place k F, R₁.degree = 1 ∧
          (Place.orderSystem (isFunctionField_of_oddModel
            (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).LinearlyEquivalent
            D (WeilDivisor.ofPoint P + WeilDivisor.ofPoint R₁)) ∧
        (∃ R₂ : Place k F, R₂.degree = 1 ∧
          (Place.orderSystem (isFunctionField_of_oddModel
            (odd_of_eq_two_mul_add_one (g := 2) hdeg) hgen hy)).LinearlyEquivalent
            D (WeilDivisor.ofPoint (conjugatePlace (odd_of_eq_two_mul_add_one (g := 2) hdeg)
              hgen hy P) + WeilDivisor.ofPoint R₂)) := by
  rintro ⟨D, _, _, ⟨R₁, hR₁d, hlin₁⟩, ⟨R₂, hR₂d, hlin₂⟩⟩
  have hodd : Odd f.natDegree := odd_of_eq_two_mul_add_one (g := 2) hdeg
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hg2 : genus k F = 2 := genus_eq_of_oddModel (g := 2) hdeg hgen hy h2 hf
  have hR₁eq : R₁ = placeInfty hodd hgen hy :=
    Set.mem_singleton_iff.mp (huniq ▸ hR₁d : R₁ ∈ ({placeInfty hodd hgen hy} : Set (Place k F)))
  have hR₂eq : R₂ = placeInfty hodd hgen hy :=
    Set.mem_singleton_iff.mp (huniq ▸ hR₂d : R₂ ∈ ({placeInfty hodd hgen hy} : Set (Place k F)))
  subst hR₁eq; subst hR₂eq
  set P' := conjugatePlace hodd hgen hy P
  have hPP' : (Place.orderSystem hF).LinearlyEquivalent
      (WeilDivisor.ofPoint P) (WeilDivisor.ofPoint P') := by
    obtain ⟨w, hw⟩ := (Divisor.linearlyEquivalent_iff hF).mp (hlin₁.symm.trans hlin₂)
    exact (Divisor.linearlyEquivalent_iff hF).mpr ⟨w, by rw [hw]; abel⟩
  have hPne : P ≠ P' :=
    place_ne_conjugatePlace h2 hfin hα (g := 2) (by omega) hf hdeg hβ hfα hgen hy hP
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα (g := 2) (by omega) hf hdeg hβ hfα hgen hy
      hP).1
  have hdimP : 2 ≤ Divisor.dim (WeilDivisor.ofPoint P : Divisor k F) := by
    by_contra hlt
    have hpos : 1 ≤ Divisor.dim (WeilDivisor.ofPoint P : Divisor k F) := by
      have := Divisor.dim_mono hF (WeilDivisor.ofPoint_nonneg P)
      rwa [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at this
    exact hPne (WeilDivisor.ofPoint_injective (Divisor.eq_of_linearlyEquivalent_of_dim_eq_one hF
      (WeilDivisor.ofPoint_nonneg P) (WeilDivisor.ofPoint_nonneg P') (by omega) hPP'))
  have hPcan : (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P) =
      canonicalClass hF hex :=
    (divisorClass_eq_canonicalClass_iff hF hex _).mpr
      ⟨by rw [Divisor.degree_ofPoint, hPdeg, hg2]; norm_num, by omega⟩
  have htrX : Transcendental k (coordX k F) := transcendental_coordX (k := k) (F := F)
  have hx_rank : Module.finrank k⟮coordX k F⟯ F = 2 := by
    rw [coordX_def, finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]
  have h2inf_can : (Place.orderSystem hF).divisorClass
      ((2 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)) = canonicalClass hF hex := by
    have hc := divisorClass_sub_one_zsmul_poles_eq_canonicalClass hF hex htrX hx_rank
    rwa [hg2, Nat.cast_ofNat, show (2 - 1 : ℤ) = 1 by norm_num, one_zsmul,
      poles_coordX hodd hgen hy hF] at hc
  have hP_lin_2inf : (Place.orderSystem hF).LinearlyEquivalent
      (WeilDivisor.ofPoint P) ((2 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)) :=
    (Place.orderSystem hF).divisorClass_eq_iff.mp (hPcan.trans h2inf_can.symm)
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hP_lin_2inf
  have hz_mem : (z : F) ∈ riemannRochSpace
      ((2 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy)) := by
    rw [mem_riemannRochSpace_units_iff hF, hz, sub_add_cancel]; exact WeilDivisor.ofPoint_nonneg P
  have hspan := riemannRochSpace_sub_one_zsmul_poles_eq_span hF hex htrX hx_rank
  rw [hg2, Nat.cast_ofNat, show (2 - 1 : ℤ) = 1 by norm_num, one_zsmul,
    poles_coordX hodd hgen hy hF] at hspan
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hz_mem
  obtain ⟨coeff, hcoeff⟩ := hz_mem
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Algebra.smul_def, mul_one] at hcoeff
  set a : k := coeff 0; set b : k := coeff 1
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hb : b ≠ 0 := fun hb0 ↦ by
    have hpr0 : Divisor.principal hF z = 0 := Divisor.principal_eq_zero_of_isAlgebraic hF
      (by rw [← hcoeff, hb0, map_zero, zero_mul, add_zero]; exact isAlgebraic_algebraMap a)
    rw [hpr0] at hz
    have hc := congrArg (fun E : Divisor k F ↦ E.coeff P) (sub_eq_zero.mp hz.symm)
    simp [WeilDivisor.coeff_ofPoint_of_ne hPinf] at hc
  have hord_z_pos : 0 < P.ord (z : F) := by
    have hc := congrArg (fun E : Divisor k F ↦ E.coeff P) hz
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPinf, mul_zero, sub_zero] at hc
    omega
  have hxint := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
  have hzint : (z : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hord_z_pos.le
  have hz_res0 : IsLocalRing.residue P.integers ⟨(z : F), hzint⟩ = 0 :=
    (P.residue_eq_zero_iff_ord_pos z.ne_zero).mpr hord_z_pos
  have hz_sub : (⟨(z : F), hzint⟩ : P.integers) =
      algebraMap k P.integers a + algebraMap k P.integers b * ⟨coordX k F, hxint⟩ :=
    Subtype.ext (by
      change (z : F) = (algebraMap k P.integers a : F) +
        (algebraMap k P.integers b : F) * coordX k F
      rw [Place.coe_algebraMap_constants, Place.coe_algebraMap_constants]; exact hcoeff.symm)
  rw [hz_sub, map_add, map_mul, ← Place.algebraMap_residueField,
    ← Place.algebraMap_residueField] at hz_res0
  have hbR : algebraMap k P.ResidueField b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have hx_res : IsLocalRing.residue P.integers ⟨coordX k F, hxint⟩ =
      algebraMap k P.ResidueField (-(a / b)) := by
    rw [map_neg, map_div₀]; apply eq_of_sub_eq_zero; field_simp [hbR]; linear_combination hz_res0
  exact residue_coordX_notMem_range hfin hodd hgen hy hα hP hPdeg ⟨-(a / b), hx_res.symm⟩

end GenusTwoCriteria

/-! ### Section 5: Concrete `𝔽_3` Trigonal Rational Function Witness -/

section ConcreteF3TrigonalWitness

/-- The rational function `f = (y + 1) / (x² - 1)` on the genus-`2` curve `y² = x⁵ - x + 1` over
`𝔽_3`. -/
noncomputable def witnessFnF3trig : HyperellipticFF fF3trig :=
  (hyperellipticY fF3trig + 1) / (coordX (ZMod 3) (HyperellipticFF fF3trig) ^ 2 - 1)

theorem witnessFn_F3trig_def :
    witnessFnF3trig = (hyperellipticY fF3trig + 1) /
      (coordX (ZMod 3) (HyperellipticFF fF3trig) ^ 2 - 1) := by rfl

private theorem denom_F3trig_eq_polyToF :
    coordX (ZMod 3) (HyperellipticFF fF3trig) ^ 2 - 1 =
      polyToF (ZMod 3) (HyperellipticFF fF3trig) (Polynomial.X ^ 2 - 1) := by simp

private theorem denom_F3trig_ne_zero :
    coordX (ZMod 3) (HyperellipticFF fF3trig) ^ 2 - 1 ≠ 0 := by
  rw [denom_F3trig_eq_polyToF]; refine polyToF_ne_zero fun h0 ↦ ?_
  have := congrArg (fun p : (ZMod 3)[X] ↦ p.eval 0) h0; simp at this

private theorem numer_F3trig_ne_zero : hyperellipticY fF3trig + 1 ≠ 0 := fun h0 ↦ by
  have hord := (placeInfty instFactOddNatDegreeFF3Trig.out (adjoin_hyperellipticY fF3trig)
    (hyperellipticY_sq fF3trig)).ord_algebraMap (-1 : ZMod 3)
  rw [map_neg, map_one, ← eq_neg_of_add_eq_zero_left h0,
    ord_placeInfty_y (g := 2) natDegree_f_F3trig] at hord; omega

private theorem ord_placeInfty_witnessFn_F3trig :
    (placeInfty instFactOddNatDegreeFF3Trig.out (adjoin_hyperellipticY fF3trig)
      (hyperellipticY_sq fF3trig)).ord witnessFnF3trig = -1 := by
  set Pinf := placeInfty instFactOddNatDegreeFF3Trig.out (adjoin_hyperellipticY fF3trig)
    (hyperellipticY_sq fF3trig)
  have hord_num : Pinf.ord (hyperellipticY fF3trig + 1) = -5 := by
    rw [Pinf.ord_add_eq_min_of_ord_ne
      (y_ne_zero_of_oddModel instFactOddNatDegreeFF3Trig.out (hyperellipticY_sq fF3trig))
      one_ne_zero] <;>
    · rw [ord_placeInfty_y (g := 2) natDegree_f_F3trig, Place.ord_one]; norm_num
  have hord_den : Pinf.ord (coordX (ZMod 3) (HyperellipticFF fF3trig) ^ 2 - 1) = -4 := by
    rw [denom_F3trig_eq_polyToF, ord_placeInfty_polyToF,
      show (Polynomial.X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]; norm_num
  rw [witnessFn_F3trig_def, Pinf.ord_div numer_F3trig_ne_zero denom_F3trig_ne_zero,
    hord_num, hord_den]; norm_num

theorem witnessFn_F3trig_ne_zero : witnessFnF3trig ≠ 0 := by
  rw [witnessFn_F3trig_def]; exact div_ne_zero numer_F3trig_ne_zero denom_F3trig_ne_zero

theorem witnessFn_F3trig_notMem_range :
    witnessFnF3trig ∉ Set.range (algebraMap (ZMod 3) (HyperellipticFF fF3trig)) := by
  rintro ⟨c, hc⟩
  have hord_w := ord_placeInfty_witnessFn_F3trig; rw [← hc] at hord_w
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [map_zero, Place.ord_zero] at hord_w; norm_num at hord_w
  · rw [Place.ord_algebraMap] at hord_w; norm_num at hord_w

/-- The pole divisor of `witnessFnF3trig = (y + 1) / (x² - 1)` on `y² = x⁵ - x + 1` over `𝔽_3`
has degree `3`. -/
theorem degree_poles_witnessFn_F3trig :
    Divisor.degree (Divisor.poles (isFunctionField_hyperellipticFF fF3trig)
      (Units.mk0 witnessFnF3trig witnessFn_F3trig_ne_zero)) = 3 := by
  classical
  set F := HyperellipticFF fF3trig; set y : F := hyperellipticY fF3trig
  set x : F := coordX (ZMod 3) F
  have hodd := instFactOddNatDegreeFF3Trig.out
  have hgen : (RatFunc (ZMod 3))⟮y⟯ = ⊤ := adjoin_hyperellipticY fF3trig
  have hy : y ^ 2 = algebraMap (RatFunc (ZMod 3)) F (algebraMap (ZMod 3)[X] _ fF3trig) :=
    hyperellipticY_sq fF3trig
  have hF : IsFunctionField (ZMod 3) F := isFunctionField_hyperellipticFF fF3trig
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  set Pinf := placeInfty hodd hgen hy
  have hf1 : (1 : ZMod 3) ^ 2 = fF3trig.eval 1 := by rw [f_F3trig_def]; simp
  have hf2 : (1 : ZMod 3) ^ 2 = fF3trig.eval 2 := by
    rw [f_F3trig_def]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]; decide
  obtain ⟨⟨Q₁, ⟨hQ₁r, hQ₁y⟩, hQ₁u⟩, hQ₁d_all⟩ :=
    existsUnique_place_over_X_sub_C h2 squarefree_f_F3trig hodd hgen hy hf1
  obtain ⟨⟨Q₂, ⟨hQ₂r, hQ₂y⟩, hQ₂u⟩, hQ₂d_all⟩ :=
    existsUnique_place_over_X_sub_C h2 squarefree_f_F3trig hodd hgen hy hf2
  have hQ₁d : Q₁.degree = 1 := hQ₁d_all Q₁ hQ₁r hQ₁y
  have hQ₂d : Q₂.degree = 1 := hQ₂d_all Q₂ hQ₂r hQ₂y
  have hne_inf {Q : Place (ZMod 3) F} {c : ZMod 3}
      (hr : Q.restrict (ZMod 3) (RatFunc (ZMod 3)) =
        Place.adicOfIrreducible (irreducible_X_sub_C c)) : Q ≠ Pinf := fun h ↦
    Place.adicOfIrreducible_ne_infty _ (by rw [h, restrict_placeInfty] at hr; exact hr.symm)
  have hnot_assoc12 : ¬ Associated (Polynomial.X - Polynomial.C (2 : ZMod 3))
      (Polynomial.X - Polynomial.C (1 : ZMod 3)) := fun hA ↦ by
    have hr := dvd_iff_isRoot.mp hA.dvd
    simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
    exact (by decide : (2 : ZMod 3) - 1 ≠ 0) hr
  have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := fun h ↦ hnot_assoc12
    ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff (irreducible_X_sub_C (2 : ZMod 3))
      (irreducible_X_sub_C (1 : ZMod 3))).mp (hQ₂r.symm.trans (h ▸ hQ₁r)))
  have hp3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat (Polynomial.C : ZMod 3 →+* (ZMod 3)[X]) 3,
      show (3 : ZMod 3) = 0 by decide, map_zero]
  have hden_fac : (Polynomial.X ^ 2 - 1 : (ZMod 3)[X]) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := by
    have hC2 : Polynomial.C (2 : ZMod 3) = 2 := rfl
    rw [map_one, hC2]; linear_combination (Polynomial.X - 1) * hp3
  have hy_fac : (y - 1) * (y + 1) =
      polyToF (ZMod 3) F (Polynomial.X * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X ^ 2 + 1)) := by
    have hpoly : fF3trig - 1 = Polynomial.X * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X ^ 2 + 1) := by
      have hC2 : Polynomial.C (2 : ZMod 3) = 2 := rfl
      rw [f_F3trig_def, map_one, hC2]
      linear_combination (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X) *
        hp3
    rw [← hpoly, map_sub, map_one, polyToF_eq_algebraMap, ← hy]; ring
  have : Algebra.IsSeparable (RatFunc (ZMod 3)) F := isSeparable_of_oddModel hodd hgen hy h2
  have hram_eq_one {Q : Place (ZMod 3) F} {c : ZMod 3} (hfc : (1 : ZMod 3) ^ 2 = fF3trig.eval c)
      (hr : Q.restrict (ZMod 3) (RatFunc (ZMod 3)) =
        Place.adicOfIrreducible (irreducible_X_sub_C c)) :
      Place.ramificationIdx (RatFunc (ZMod 3)) Q = 1 :=
    Place.ramificationIdx_eq_one_of_restrict_eq h2 squarefree_f_F3trig hgen hy
      (irreducible_X_sub_C c) (fun hd ↦ by
        have h := dvd_iff_isRoot.mp hd; rw [IsRoot.def, ← hfc] at h; exact one_ne_zero h) hr
  have hord_den_finite (Q : Place (ZMod 3) F) (hQinf : Q ≠ Pinf) :
      Q.ord (x ^ 2 - 1) = if Q.restrict (ZMod 3) (RatFunc (ZMod 3)) =
          Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 3)) ∨
        Q.restrict (ZMod 3) (RatFunc (ZMod 3)) =
          Place.adicOfIrreducible (irreducible_X_sub_C (2 : ZMod 3)) then 1 else 0 := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict (ZMod 3) (RatFunc (ZMod 3)))
      with hinf | ⟨q, hq, hQq⟩
    · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy Q hinf) hQinf
    · rw [denom_F3trig_eq_polyToF, hden_fac, map_mul,
        Q.ord_mul (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 1))
          (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 2)),
        polyToF_eq_algebraMap, polyToF_eq_algebraMap,
        Place.ord_algebraMap_restrict (ZMod 3) (RatFunc (ZMod 3)),
        Place.ord_algebraMap_restrict (ZMod 3) (RatFunc (ZMod 3)), hQq,
        Place.ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C 1),
        Place.ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C 2)]
      simp only [map_one]
      have h1_iff : Associated q (Polynomial.X - 1 : (ZMod 3)[X]) ↔ Place.adicOfIrreducible hq =
          Place.adicOfIrreducible (irreducible_X_sub_C (1 : ZMod 3)) := by
        rw [← Polynomial.C_1 (R := ZMod 3)]
        exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C 1)).symm
      have h2_iff : Associated q (Polynomial.X - Polynomial.C (2 : ZMod 3)) ↔
          Place.adicOfIrreducible hq =
            Place.adicOfIrreducible (irreducible_X_sub_C (2 : ZMod 3)) :=
        (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C 2)).symm
      by_cases h1 : Associated q (Polynomial.X - 1 : (ZMod 3)[X])
      · have hnot2 : ¬ Associated q (Polynomial.X - Polynomial.C (2 : ZMod 3)) := fun h2' ↦
          hnot_assoc12 (h2'.symm.trans (by simpa only [map_one] using h1))
        simp [h1, hnot2, h1_iff.mp h1, hram_eq_one hf1 (hQq.trans (h1_iff.mp h1))]
      · by_cases h2' : Associated q (Polynomial.X - Polynomial.C (2 : ZMod 3))
        · simp [h1, h2', h2_iff.mp h2', hram_eq_one hf2 (hQq.trans (h2_iff.mp h2'))]
        · simp [h1, h2', show Place.adicOfIrreducible hq ≠
            Place.adicOfIrreducible (irreducible_X_sub_C (2 : ZMod 3)) from
              fun h ↦ h2' (h2_iff.mpr h)]
  have hpoles_eq : Divisor.poles hF (Units.mk0 witnessFnF3trig witnessFn_F3trig_ne_zero) =
      WeilDivisor.ofPoint Pinf + WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint Q₂ := by
    ext Q; rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_add, WeilDivisor.coeff_add]
    by_cases hQinf : Q = Pinf
    · subst hQinf; rw [ord_placeInfty_witnessFn_F3trig, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne (hne_inf hQ₁r).symm,
        WeilDivisor.coeff_ofPoint_of_ne (hne_inf hQ₂r).symm]; norm_num
    · have hy_nn : 0 ≤ Q.ord (y + 1) := Q.mem_integers_iff_ord_nonneg.mp
        (add_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hQinf) Q.integers.one_mem)
      have hy_sub_nn : 0 ≤ Q.ord (y - 1) := Q.mem_integers_iff_ord_nonneg.mp
        (sub_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hQinf) Q.integers.one_mem)
      have hdiff_y : (y + 1) + -(y - 1) = algebraMap (ZMod 3) F 2 := by rw [map_ofNat]; ring
      have hmin_y := Q.min_ord_le_ord_add (hdiff_y ▸ (_root_.map_ne_zero _).mpr h2)
      rw [Place.ord_neg, hdiff_y, Q.ord_algebraMap] at hmin_y
      have hord_w : Q.ord witnessFnF3trig = Q.ord (y + 1) - Q.ord (x ^ 2 - 1) :=
        Q.ord_div numer_F3trig_ne_zero denom_F3trig_ne_zero
      rw [hord_w, hord_den_finite Q hQinf, WeilDivisor.coeff_ofPoint_of_ne hQinf]
      by_cases hQ1 : Q = Q₁
      · subst hQ1; have : 0 < Q.ord (y - 1) := by simpa only [map_one] using hQ₁y
        simp [hQ₁r, show Q.ord (y + 1) = 0 by omega, WeilDivisor.coeff_ofPoint_of_ne hQ₁_ne_Q₂]
      · by_cases hQ2 : Q = Q₂
        · subst hQ2; have : 0 < Q.ord (y - 1) := by simpa only [map_one] using hQ₂y
          simp [hQ₂r, show Q.ord (y + 1) = 0 by omega,
            WeilDivisor.coeff_ofPoint_of_ne hQ₁_ne_Q₂.symm]
        · simp only [WeilDivisor.coeff_ofPoint_of_ne hQ1, WeilDivisor.coeff_ofPoint_of_ne hQ2,
            add_zero]
          split_ifs with hres
          · have hord_sub0 : Q.ord (y - 1) = 0 := by
              by_contra hne0
              have hpos : 0 < Q.ord (y - algebraMap (ZMod 3) F 1) := by rw [map_one]; omega
              rcases hres with h1 | h2'
              · exact hQ1 (hQ₁u Q ⟨h1, hpos⟩)
              · exact hQ2 (hQ₂u Q ⟨h2', hpos⟩)
            have hprod_pos : 1 ≤ Q.ord ((y - 1) * (y + 1)) := by
              rw [hy_fac, map_mul, map_mul, map_mul]
              have hnn (p : (ZMod 3)[X]) :=
                ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQinf p
              have hq_ne : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 :=
                polyF9_trig_def ▸ irreducible_polyF9_trig.ne_zero
              rw [Q.ord_mul (mul_ne_zero (mul_ne_zero (polyToF_ne_zero Polynomial.X_ne_zero)
                  (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 1)))
                  (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 2))) (polyToF_ne_zero hq_ne),
                Q.ord_mul (mul_ne_zero (polyToF_ne_zero Polynomial.X_ne_zero)
                  (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 1)))
                  (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 2)),
                Q.ord_mul (polyToF_ne_zero Polynomial.X_ne_zero)
                  (polyToF_ne_zero (Polynomial.X_sub_C_ne_zero 1))]
              have hpos_c (c : ZMod 3) (hr : Q.restrict (ZMod 3) (RatFunc (ZMod 3)) =
                  Place.adicOfIrreducible (irreducible_X_sub_C c)) :
                  1 ≤ Q.ord (polyToF (ZMod 3) F (Polynomial.X - Polynomial.C c)) := by
                rw [polyToF_eq_algebraMap]
                exact Place.ord_algebraMap_pos_of_restrict_eq (irreducible_X_sub_C c) hr
                  (Polynomial.X_sub_C_ne_zero c) dvd_rfl
              have := hnn Polynomial.X; have := hnn (Polynomial.X - Polynomial.C 1)
              have := hnn (Polynomial.X - Polynomial.C 2); have := hnn (Polynomial.X ^ 2 + 1)
              rcases hres with h1 | h2'
              · have := hpos_c 1 h1; omega
              · have := hpos_c 2 h2'; omega
            have hsub_ne : y - 1 ≠ 0 := fun h0 ↦ by
              have hord := Pinf.ord_algebraMap (1 : ZMod 3)
              rw [map_one, ← sub_eq_zero.mp h0, ord_placeInfty_y (g := 2) natDegree_f_F3trig]
                at hord; omega
            have hmul_ord := Q.ord_mul hsub_ne numer_F3trig_ne_zero
            change Q.ord ((y - 1) * (y + 1)) = Q.ord (y - 1) + Q.ord (y + 1) at hmul_ord
            rw [hmul_ord, hord_sub0, zero_add] at hprod_pos; omega
          · omega
  rw [hpoles_eq, Divisor.degree_add, Divisor.degree_add, Divisor.degree_ofPoint,
    Divisor.degree_ofPoint, Divisor.degree_ofPoint, degree_placeInfty, hQ₁d, hQ₂d]; norm_num

/-- For the degree-two place `P` over `x² + 1` with `y(P) = 1` on `y² = x⁵ - x + 1` over `𝔽_3`
and its conjugate `P⁻`, `witnessFnF3trig` is regular at both `P` and `P⁻` with residues `-1` and
`0` respectively, hence both lie in `𝔽_3`. -/
theorem witnessFn_F3trig_regular_and_residue_mem_range
    {P : Place (ZMod 3) (HyperellipticFF fF3trig)}
    (hP : P.restrict (ZMod 3) (RatFunc (ZMod 3)) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F9_trig αF3trig))
    (ht : 1 ≤ P.ord (shiftedY finrank_F9_trig α_F3trig_notMem_range βF3trig
      (hyperellipticY fF3trig))) :
    let P' := conjugatePlace instFactOddNatDegreeFF3Trig.out (adjoin_hyperellipticY fF3trig)
      (hyperellipticY_sq fF3trig) P
    (∃ hPmem : witnessFnF3trig ∈ P.integers,
      IsLocalRing.residue P.integers ⟨witnessFnF3trig, hPmem⟩ =
        algebraMap (ZMod 3) P.ResidueField (-1)) ∧
    (∃ hP'mem : witnessFnF3trig ∈ P'.integers,
      IsLocalRing.residue P'.integers ⟨witnessFnF3trig, hP'mem⟩ =
        algebraMap (ZMod 3) P'.ResidueField 0) := by
  set F := HyperellipticFF fF3trig; set y : F := hyperellipticY fF3trig
  set x : F := coordX (ZMod 3) F
  have hodd : Odd fF3trig.natDegree := instFactOddNatDegreeFF3Trig.out
  have hgen : (RatFunc (ZMod 3))⟮y⟯ = ⊤ := adjoin_hyperellipticY fF3trig
  have hy : y ^ 2 = algebraMap (RatFunc (ZMod 3)) F (algebraMap (ZMod 3)[X] _ fF3trig) :=
    hyperellipticY_sq fF3trig
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hint := interpolation_f_F3trig
  set P' := conjugatePlace hodd hgen hy P
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly finrank_F9_trig hodd hgen hy hP
  have hP'inf := conjugate_ne_placeInfty finrank_F9_trig hodd hgen hy hP
  have hPdeg : P.degree = 2 :=
    (degree_eq_two_and_fibre_over_minpoly h2 finrank_F9_trig α_F3trig_notMem_range (g := 2)
      (by omega) squarefree_f_F3trig natDegree_f_F3trig hint.1 hint.2.1 hgen hy hP).1
  have hden_int (Q : Place (ZMod 3) F) (hQ : Q ≠ placeInfty hodd hgen hy) :
      x ^ 2 - 1 ∈ Q.integers :=
    sub_mem (pow_mem (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hQ) 2) Q.integers.one_mem
  have hnum_int (Q : Place (ZMod 3) F) (hQ : Q ≠ placeInfty hodd hgen hy) : y + 1 ∈ Q.integers :=
    add_mem (y_mem_integers_of_ne_placeInfty hodd hgen hy hQ) Q.integers.one_mem
  have h3_res (Q : Place (ZMod 3) F) : (3 : Q.ResidueField) = 0 := by
    rw [show (3 : Q.ResidueField) = algebraMap (ZMod 3) Q.ResidueField 3 by rw [map_ofNat],
      show (3 : ZMod 3) = 0 by decide, map_zero]
  have hmem_and_res {Q : Place (ZMod 3) F} (hQ : Q ≠ placeInfty hodd hgen hy)
      (hx_sq : IsLocalRing.residue Q.integers
        ⟨x, coordX_mem_integers_of_ne_placeInfty hodd hgen hy hQ⟩ ^ 2 = -1) :
      ∃ hQmem : witnessFnF3trig ∈ Q.integers,
        IsLocalRing.residue Q.integers ⟨witnessFnF3trig, hQmem⟩ =
          IsLocalRing.residue Q.integers
            ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hQ⟩ + 1 := by
    have hres : IsLocalRing.residue Q.integers ⟨x ^ 2 - 1, hden_int Q hQ⟩ =
        algebraMap (ZMod 3) Q.ResidueField 1 := by
      have hsub : (⟨x ^ 2 - 1, hden_int Q hQ⟩ : Q.integers) =
          ⟨x, coordX_mem_integers_of_ne_placeInfty hodd hgen hy hQ⟩ ^ 2 - 1 := Subtype.ext rfl
      rw [hsub, map_sub, map_pow, map_one, hx_sq, map_one]; linear_combination -(h3_res Q)
    have hnn := Q.mem_integers_iff_ord_nonneg.mp (hden_int Q hQ)
    have hord0 : Q.ord (x ^ 2 - 1) = 0 := by
      have hne : IsLocalRing.residue Q.integers ⟨x ^ 2 - 1, hden_int Q hQ⟩ ≠ 0 := by
        rw [hres, map_one]; exact one_ne_zero
      have : ¬ 0 < Q.ord (x ^ 2 - 1) := fun hpos ↦
        hne ((Q.residue_eq_zero_iff_ord_pos denom_F3trig_ne_zero).mpr hpos)
      omega
    have hQmem : witnessFnF3trig ∈ Q.integers := by
      rw [Q.mem_integers_iff_ord_nonneg, witnessFn_F3trig_def,
        Q.ord_div numer_F3trig_ne_zero denom_F3trig_ne_zero, hord0, sub_zero]
      exact Q.mem_integers_iff_ord_nonneg.mp (hnum_int Q hQ)
    refine ⟨hQmem, ?_⟩
    have hres_mul := congrArg (IsLocalRing.residue Q.integers)
      (Subtype.ext (div_mul_cancel₀ _ denom_F3trig_ne_zero) :
        (⟨witnessFnF3trig, hQmem⟩ : Q.integers) * ⟨x ^ 2 - 1, hden_int Q hQ⟩ =
          ⟨y + 1, hnum_int Q hQ⟩)
    rw [map_mul, hres, map_one, mul_one] at hres_mul
    have hsub : (⟨y + 1, hnum_int Q hQ⟩ : Q.integers) =
        ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hQ⟩ + 1 := Subtype.ext rfl
    rw [hres_mul, hsub, map_add, map_one]
  obtain ⟨hPmem, hPres⟩ := hmem_and_res hPinf (by
    rw [← residueFieldEquivOverMinpoly_alpha finrank_F9_trig hodd hgen hy α_F3trig_notMem_range
      hP hPdeg, ← map_pow, α_F3trig_sq, map_neg, map_one])
  obtain ⟨hP'mem, hP'res⟩ := hmem_and_res hP'inf (by
    rw [← residueFieldEquivConjugate_alpha finrank_F9_trig hodd hgen hy α_F3trig_notMem_range
      hP hPdeg, ← map_pow, α_F3trig_sq, map_neg, map_one])
  refine ⟨⟨hPmem, ?_⟩, ⟨hP'mem, ?_⟩⟩
  · rw [hPres, ← residueFieldEquivOverMinpoly_beta finrank_F9_trig hodd hgen hy
      α_F3trig_notMem_range hP hPdeg ht, β_F3trig_def, map_one, map_neg, map_one]
    linear_combination h3_res P
  · rw [hP'res, ← residueFieldEquivConjugate_neg_beta finrank_F9_trig hodd hgen hy
      α_F3trig_notMem_range hP hPdeg ht, β_F3trig_def, map_neg, map_one, map_zero, neg_add_cancel]

end ConcreteF3TrigonalWitness

attribute [nolint defsWithUnderscore] witnessFnF3trig
end Papers.arxiv_2609_22557

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

import Papers.arxiv_2603_14046.PreviousResultsLocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frobenius Adapted Charts and Foliation Characterizations of Null Force-Free Fields

This module formalizes, under standard Lean axioms, Section 2 (`Previous Results`) of Govind Menon
and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1`:
* Frobenius adapted charts (`AdaptedNullChart`, `adaptedNullChart_exists`,
  `AdaptedNullChart.alpha_flat_eq`, `AdaptedNullChart.l_flat_eq`, `AdaptedNullChart.inducedForm`)
  with transverse projection $x_{\mathrm{trans}} = (x^3, x^4)$, dual coordinate vector fields
  $(E_3, E_4)$, entries $\alpha_3, \alpha_4, l_3, l_4$, and factor
  $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$.
* Equipartition characterization of leaf-constant force-free fields (`theorem1_existunifianl_iff`,
  `theorem1_existunifianl_unit_iff`, `theorem1_existunifianl_forward`,
  `theorem1_existunifianl_converse_nonzero`,
  `AdaptedNullChart.isClosed_and_isNull_of_leafFunction`).
* Null field sheet foliations vs. null force-free solutions
  (`corollary1_nullFieldSheetFoliation_forward`, `corollary1_nullFieldSheetFoliation_converse`,
  `isNullFieldSheetFoliation_of_wedge_solution`) and foliation widening (`rotatedSpanField`,
  `orthogonalSpanField`, `theorem2_hatsoltheo`, `theorem2_hatsoltheo_foliation`).

## Source correspondence (`Arxiv_macro.tex`)
* Eq. (2) (lines 160--166) and Eq. (5) (lines 212--230):
  `AdaptedNullChart`, `adaptedNullChart_exists`, `AdaptedNullChart.alpha_flat_eq`,
  `AdaptedNullChart.l_flat_eq`, `AdaptedNullChart.inducedForm`.
* Theorem 1 (lines 205--233): `theorem1_existunifianl_forward`,
  `theorem1_existunifianl_converse_nonzero`, `theorem1_existunifianl_unit_iff`,
  `theorem1_existunifianl_iff`.
* Corollary 1 (lines 283--285): `corollary1_nullFieldSheetFoliation_forward`,
  `corollary1_nullFieldSheetFoliation_converse`, `isNullFieldSheetFoliation_of_wedge_solution`.
* Theorem 2 (lines 294--298): `theorem2_hatsoltheo`,
  `theorem2_hatsoltheo_foliation`.

## Formalization Notes
None.
-/

public section
open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Papers.arxiv_2603_14046
local notation "TVec(" I ", " E ", " M ")" => Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "GMet(" I ", " M ")" => ContMDiffNondegenerateMetric (I := I) (M := M)

section AdaptedCharts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_pullbackTangentFromTarget {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) (ξ : P) :
    ContMDiff I I.tangent ∞ (T% (fun y : (⟨χ.source, χ.open_source⟩ : Opens M) ↦
      (tangentSpaceOpenEquiv (I := I) y).symm (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ))) := by
  let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hF : ContMDiff I I.tangent ∞ (fun y : U ↦
      TotalSpace.mk' E (χ.symm (χ y.1)) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)) :=
    (χ.symm.contMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp)
      χ.open_target ξ).comp_contMDiff
      (χ.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2) fun y ↦ χ.map_source y.2
  intro x₀; refine contMDiffAt_symm_tangentSpaceOpenEquiv' _ ?_
  have heq : (fun y : U ↦ TotalSpace.mk' E (y : M) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)) =
      (fun y : U ↦
        TotalSpace.mk' E (χ.symm (χ y.1)) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)) :=
    funext fun y ↦ Bundle.TotalSpace.ext (χ.left_inv y.2).symm (heq_of_eq rfl)
  rw [heq]; exact hF x₀

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mfderiv_comp_symm_eq_id {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) {y : M} (hy : y ∈ χ.source) :
    (mfderiv I 𝓘(ℝ, P) χ y).comp (mfderiv 𝓘(ℝ, P) I χ.symm (χ y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, P) (χ y)) := by
  have hsymmd := (χ.symm.contMDiffOn.contMDiffAt
    (χ.open_target.mem_nhds (χ.map_source hy))).mdifferentiableAt (by simp)
  have hχd := (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hxy : (χ.symm : P → M) (χ y) = y := χ.left_inv hy
  have h : HasMFDerivAt I 𝓘(ℝ, P) χ (χ.symm (χ y)) (mfderiv I 𝓘(ℝ, P) χ y) :=
    Eq.recOn (motive := fun z _ ↦
      HasMFDerivAt I 𝓘(ℝ, P) χ z (mfderiv I 𝓘(ℝ, P) χ y)) hxy.symm hχd.hasMFDerivAt
  have hid := (hasMFDerivAt_id (I := 𝓘(ℝ, P)) (χ y)).congr_of_eventuallyEq
    (eventually_of_mem (χ.open_target.mem_nhds (χ.map_source hy)) fun _ hz ↦ χ.right_inv hz)
  exact (h.comp (χ y) hsymmd.hasMFDerivAt).mfderiv.symm.trans hid.mfderiv

/-- Bundled Frobenius adapted coordinate chart `(U, χ)` for a foliation-adapted null frame
`(s, l, α, n)` of `D`: flat coordinates $\chi : U \to \mathbb{R}^2 \times \mathbb{R}^2$ whose
transverse projection $(x^3, x^4)$ annihilates $l$ and $s$, dual transverse coordinate fields
$(E_3, E_4)$, and smooth nonvanishing $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$ satisfying
$\kappa (\alpha^\flat \wedge l^\flat) = dx^3 \wedge dx^4$. -/
structure AdaptedNullChart (g : GMet(I, M))
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (s l α n : TVec(I, E, M)) where
  /-- Open chart neighborhood in `M`. -/ U : Opens M
  /-- Frobenius partial diffeomorphism to `Euc2 × Euc2`. -/
  chart : PartialDiffeomorph I 𝓘(ℝ, Euc2 × Euc2) M (Euc2 × Euc2) ∞
  /-- Identification of `U` with `chart.source`. -/ source_eq : (U : Set M) = chart.source
  /-- Transverse coordinate vector fields `(E₃, E₄)` dual to `(dx³, dx⁴)`. -/
  transVec : Fin 2 → TVec(I, E, U)
  /-- Smooth conformal factor $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$. -/ kappa : U → ℝ
  /-- Smoothness of `kappa` on `U`. -/ contMDiff_kappa : ContMDiff I 𝓘(ℝ, ℝ) ∞ kappa
  /-- Nonvanishing of `kappa` on `U`. -/ kappa_ne_zero : ∀ y : U, kappa y ≠ 0
  /-- Leaf-annihilation of transverse coordinates along `l`. -/
  mfderiv_trans_l : ∀ y : U,
    mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y (restrictSection U l y) = 0
  /-- Leaf-annihilation of transverse coordinates along `s`. -/
  mfderiv_trans_s : ∀ y : U,
    mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y (restrictSection U s y) = 0
  /-- Coordinate duality of `(E₃, E₄)` with `(dx³, dx⁴)`: $dx_{\mathrm{trans}}(E_i) = e_i$. -/
  mfderiv_trans_transVec : ∀ (y : U) (i : Fin 2),
    mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y (transVec i y) =
      EuclideanSpace.single i (1 : ℝ)
  /-- Explicit formula $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$ in terms of `(E₃, E₄)`. -/
  kappa_eq_inv_det : ∀ y : U,
    let gU := g.restrictOpenTangentSpace U
    kappa y = (gU y (restrictSection U α y) (transVec 0 y) *
        gU y (restrictSection U l y) (transVec 1 y) -
      gU y (restrictSection U α y) (transVec 1 y) *
        gU y (restrictSection U l y) (transVec 0 y))⁻¹
  /-- Wedge-product identity $\kappa (\alpha^\flat_U \wedge l^\flat_U) = dx^3 \wedge dx^4$. -/
  kappa_smul_wedge_eq : ∀ y : U,
    let dx := (NormedSpace.fromTangentSpace (chart y.1).2).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, Euc2) (fun z : U ↦ (chart z.1).2) y)
    let dx3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc2 →L[ℝ] ℝ).comp dx
    let dx4 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc2 →L[ℝ] ℝ).comp dx
    kappa y • (SmoothForm.wedge
        (flatForm (g.restrictOpenTangentSpace U) (restrictSection U α))
        (flatForm (g.restrictOpenTangentSpace U) (restrictSection U l))).1 y =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) dx3)
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) dx4)

omit [FiniteDimensional ℝ E] in
private theorem tangent_coord_decomp {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (gN : ContMDiffNondegenerateMetric (I := I) (M := N))
    (h4 : Module.finrank ℝ E = 4) {sN lN αN nN : TVec(I, E, N)}
    (htetN : IsNullTetrad gN sN lN αN nN) (E3 E4 : TVec(I, E, N))
    (prAt : ∀ y : N, Fin 2 → TangentSpace I y →L[ℝ] ℝ)
    (hpr_l : ∀ y i, prAt y i (lN y) = 0) (hpr_s : ∀ y i, prAt y i (sN y) = 0)
    (hpr_E0 : ∀ y i, prAt y i (E3 y) = if i = 0 then 1 else 0)
    (hpr_E1 : ∀ y i, prAt y i (E4 y) = if i = 1 then 1 else 0)
    (u : TVec(I, E, N)) (hul : ∀ y, gN y (u y) (lN y) = 0)
    (hus : ∀ y, gN y (u y) (sN y) = 0) (y : N) (v : TangentSpace I y) :
    gN y (u y) v = gN y (u y) (E3 y) * prAt y 0 v + gN y (u y) (E4 y) * prAt y 1 v := by
  have h4y : Module.finrank ℝ (TangentSpace I y) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
  have hli : LinearIndependent ℝ ![lN y, sN y, E3 y, E4 y] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hci : ∀ j : Fin 2, c (if j = 0 then 2 else 3) = 0 := fun j ↦ by
      have hj := congrArg (prAt y j) hc; rw [map_zero, Fin.sum_univ_four] at hj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, map_add, map_smul, smul_eq_mul] at hj
      change c 0 * prAt y j (lN y) + c 1 * prAt y j (sN y) +
        c 2 * prAt y j (E3 y) + c 3 * prAt y j (E4 y) = 0 at hj
      fin_cases j
      · rw [hpr_l, hpr_s, hpr_E0, hpr_E1] at hj
        simpa only [Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, zero_add,
          add_zero, mul_one] using hj
      · rw [hpr_l, hpr_s, hpr_E0, hpr_E1] at hj
        simpa only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add,
          add_zero, mul_one] using hj
    have hc2 : c 2 = 0 := hci 0; have hc3 : c 3 = 0 := hci 1
    have hc01 : c 0 • lN y + c 1 • sN y = 0 := by
      have hsum := hc; rw [Fin.sum_univ_four] at hsum
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at hsum
      rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hsum; exact hsum
    have h01 := Fintype.linearIndependent_iff.mp (linearIndependent_l_s_of_isNullTetrad gN htetN y)
      ![c 0, c 1] (by rw [Fin.sum_univ_two]; exact hc01)
    intro i; fin_cases i; exacts [h01 0, h01 1, hc2, hc3]
  have hspan : Submodule.span ℝ ({lN y, sN y, E3 y, E4 y} : Set (TangentSpace I y)) = ⊤ := by
    have hr := hli.span_eq_top_of_card_eq_finrank (by simp [h4y])
    have hrange : Set.range ![lN y, sN y, E3 y, E4 y] = {lN y, sN y, E3 y, E4 y} := by
      ext w; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [← hrange]
  have hv_mem : v ∈ Submodule.span ℝ ({lN y, sN y, E3 y, E4 y} : Set (TangentSpace I y)) := by
    rw [hspan]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    simp only [map_add, ha, hb]; ring) (fun r a _ ha ↦ by
    simp only [map_smul, smul_eq_mul, ha]; ring) hv_mem
  rintro w (rfl | rfl | rfl | rfl)
  · rw [hul y, hpr_l y 0, hpr_l y 1]; ring
  · rw [hus y, hpr_s y 0, hpr_s y 1]; ring
  · rw [hpr_E0 y 0, hpr_E0 y 1]; norm_num
  · rw [hpr_E1 y 0, hpr_E1 y 1]; norm_num

namespace AdaptedNullChart
variable {g : GMet(I, M)} {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
/-- Transverse coordinate map $x_{\mathrm{trans}} = (x^3, x^4) : U \to \mathbb{R}^2$. -/
def xTrans (C : AdaptedNullChart g D s l α n) (y : C.U) : Euc2 := (C.chart y.1).2
@[simp, grind =] theorem xTrans_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.xTrans y = (C.chart y.1).2 := by rfl
/-- Transition matrix entry $\alpha_3 = g(\alpha, \partial / \partial x^3)$ on `C.U`. -/
def alpha3 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 0 y)
@[simp, grind =] theorem alpha3_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.alpha3 y = (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 0 y) := by
  rfl
/-- Transition matrix entry $\alpha_4 = g(\alpha, \partial / \partial x^4)$ on `C.U`. -/
def alpha4 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 1 y)
@[simp, grind =] theorem alpha4_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.alpha4 y = (g.restrictOpenTangentSpace C.U) y (restrictSection C.U α y) (C.transVec 1 y) := by
  rfl
/-- Transition matrix entry $l_3 = g(l, \partial / \partial x^3)$ on `C.U`. -/
def l3 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 0 y)
@[simp, grind =] theorem l3_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.l3 y = (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 0 y) := by
  rfl
/-- Transition matrix entry $l_4 = g(l, \partial / \partial x^4)$ on `C.U`. -/
def l4 (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 1 y)
@[simp, grind =] theorem l4_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.l4 y = (g.restrictOpenTangentSpace C.U) y (restrictSection C.U l y) (C.transVec 1 y) := by
  rfl
/-- Transverse coordinate 1-form $dx^{3+i}$ ($i \in \{0, 1\}$) at $y \in C.U$. -/
def dxTrans (C : AdaptedNullChart g D s l α n) (y : C.U) (i : Fin 2) :
    TangentSpace I y →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Euc2 →L[ℝ] ℝ).comp
    ((NormedSpace.fromTangentSpace (C.xTrans y)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, Euc2) C.xTrans y))
@[simp, grind =] theorem dxTrans_apply (C : AdaptedNullChart g D s l α n) (y : C.U) (i : Fin 2)
    (v : TangentSpace I y) :
    C.dxTrans y i v =
      (NormedSpace.fromTangentSpace (C.xTrans y) (mfderiv I 𝓘(ℝ, Euc2) C.xTrans y v)) i := by rfl
private theorem dxTrans_l (C : AdaptedNullChart g D s l α n) (y : C.U) (i : Fin 2) :
    C.dxTrans y i (restrictSection C.U l y) = 0 := by
  rw [dxTrans_apply, show mfderiv I 𝓘(ℝ, Euc2) C.xTrans y (restrictSection C.U l y) = 0 from
    C.mfderiv_trans_l y, map_zero]; rfl
private theorem dxTrans_s (C : AdaptedNullChart g D s l α n) (y : C.U) (i : Fin 2) :
    C.dxTrans y i (restrictSection C.U s y) = 0 := by
  rw [dxTrans_apply, show mfderiv I 𝓘(ℝ, Euc2) C.xTrans y (restrictSection C.U s y) = 0 from
    C.mfderiv_trans_s y, map_zero]; rfl
private theorem dxTrans_transVec (C : AdaptedNullChart g D s l α n) (y : C.U) (i j : Fin 2) :
    C.dxTrans y i (C.transVec j y) = if i = j then 1 else 0 := by
  rw [dxTrans_apply, show mfderiv I 𝓘(ℝ, Euc2) C.xTrans y (C.transVec j y) =
    EuclideanSpace.single j (1 : ℝ) from C.mfderiv_trans_transVec y j]
  change (EuclideanSpace.single j (1 : ℝ) : Euc2).ofLp i = _; simp [PiLp.single_apply]
/-- Eq. (5) 1-form transition identity $\alpha^\flat = \alpha_3\,dx^3 + \alpha_4\,dx^4$ on `C.U`. -/
theorem alpha_flat_eq (C : AdaptedNullChart g D s l α n) (h4 : Module.finrank ℝ E = 4)
    (htet : IsNullTetrad g s l α n) (y : C.U) (v : TangentSpace I y) :
    (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U α)).1 y ![v] =
      C.alpha3 y * C.dxTrans y 0 v + C.alpha4 y * C.dxTrans y 1 v := by
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g C.U htet)
  rw [flatForm_apply]
  exact tangent_coord_decomp (g.restrictOpenTangentSpace C.U) h4 (isNullTetrad_restrict g C.U htet)
    (C.transVec 0) (C.transVec 1) C.dxTrans C.dxTrans_l C.dxTrans_s
    (fun z i ↦ C.dxTrans_transVec z i 0) (fun z i ↦ C.dxTrans_transVec z i 1)
    (restrictSection C.U α)
    (fun z ↦ ((g.restrictOpenTangentSpace C.U).apply_comm z _ _).trans
      (htetU z).2.2.2.2.2.2.2.2.1)
    (fun z ↦ ((g.restrictOpenTangentSpace C.U).apply_comm z _ _).trans (htetU z).2.2.2.2.2.2.1) y v
/-- Eq. (5) 1-form transition identity $l^\flat = l_3\,dx^3 + l_4\,dx^4$ on `C.U`. -/
theorem l_flat_eq (C : AdaptedNullChart g D s l α n) (h4 : Module.finrank ℝ E = 4)
    (htet : IsNullTetrad g s l α n) (y : C.U) (v : TangentSpace I y) :
    (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U l)).1 y ![v] =
      C.l3 y * C.dxTrans y 0 v + C.l4 y * C.dxTrans y 1 v := by
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g C.U htet)
  rw [flatForm_apply]
  exact tangent_coord_decomp (g.restrictOpenTangentSpace C.U) h4 (isNullTetrad_restrict g C.U htet)
    (C.transVec 0) (C.transVec 1) C.dxTrans C.dxTrans_l C.dxTrans_s
    (fun z i ↦ C.dxTrans_transVec z i 0) (fun z i ↦ C.dxTrans_transVec z i 1)
    (restrictSection C.U l) (fun z ↦ (htetU z).2.2.2.1)
    (fun z ↦ ((g.restrictOpenTangentSpace C.U).apply_comm z _ _).trans (htetU z).2.2.2.2.2.1) y v
/-- Transition determinant $\alpha_3 l_4 - \alpha_4 l_3$ on `C.U`. -/
def frameDet (C : AdaptedNullChart g D s l α n) (y : C.U) : ℝ :=
  C.alpha3 y * C.l4 y - C.alpha4 y * C.l3 y
@[simp, grind =] theorem frameDet_apply (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.frameDet y = C.alpha3 y * C.l4 y - C.alpha4 y * C.l3 y := by rfl
/-- Inverse-determinant formula and nonvanishing of `C.frameDet` on `C.U`. -/
theorem kappa_eq_frameDet_inv_and_ne_zero (C : AdaptedNullChart g D s l α n) (y : C.U) :
    C.kappa y = (C.frameDet y)⁻¹ ∧ C.frameDet y ≠ 0 :=
  let hk : C.kappa y = (C.frameDet y)⁻¹ := C.kappa_eq_inv_det y
  ⟨hk, fun h0 ↦ C.kappa_ne_zero y (by rw [hk, h0, inv_zero])⟩
/-- Smoothness of the transverse coordinate submersion `C.xTrans` on `C.U`. -/
theorem contMDiff_xTrans (C : AdaptedNullChart g D s l α n) : ContMDiff I 𝓘(ℝ, Euc2) ∞ C.xTrans :=
  (ContinuousLinearMap.snd ℝ Euc2 Euc2).contDiff.contMDiff.comp
    (C.chart.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ C.source_eq ▸ y.2)

/-- Standard coordinate 2-form $u(z) \, dz^0 \wedge dz^1$ on $\mathbb{R}^2$. -/
def baseTwoForm (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) : SmoothForm 𝓘(ℝ, Euc2) Euc2 ℝ 2 :=
  let e0 := ContinuousAlternatingMap.ofSubsingleton ℝ Euc2 ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc2 →L[ℝ] ℝ)
  let e1 := ContinuousAlternatingMap.ofSubsingleton ℝ Euc2 ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc2 →L[ℝ] ℝ)
  let ω0 := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ e0 e1
  ⟨fun z ↦ u z • ω0.compContinuousLinearMap (NormedSpace.fromTangentSpace z).toContinuousLinearMap,
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun z₀ v ↦ by
      let tr := trivializationAt Euc2 (TangentSpace 𝓘(ℝ, Euc2) : Euc2 → Type _) z₀
      have hev : (fun z : Euc2 ↦
          (u z • ω0.compContinuousLinearMap (NormedSpace.fromTangentSpace z).toContinuousLinearMap)
            (fun i ↦ tr.symmL ℝ z (v i))) =ᶠ[𝓝 z₀] fun z ↦ u z * ω0 v := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        change u z * ω0 (fun i ↦ NormedSpace.fromTangentSpace z (tr.symmL ℝ z (v i))) = u z * ω0 v
        congr 2; ext i; rw [TangentBundle.symmL_model_space]; rfl
      exact (hu.contDiffAt.contMDiffAt.mul contMDiffAt_const).congr_of_eventuallyEq
        hev).mem_smoothBundleForms⟩

/-- Every smooth 2-form $u(z) \, dz^0 \wedge dz^1$ on $\mathbb{R}^2$ is closed. -/
theorem isClosed_baseTwoForm (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) : (baseTwoForm u hu).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simp) (baseTwoForm u hu)
/-- Electromagnetic 2-form $F = u(x^3, x^4) \, dx^3 \wedge dx^4$ on `C.U`. -/
def inducedForm (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    SmoothForm I C.U ℝ 2 :=
  SmoothForm.mpullback C.xTrans C.contMDiff_xTrans (baseTwoForm u hu)
/-- Closedness $dF = 0$ of `C.inducedForm u hu` on `C.U`. -/
theorem isClosed_inducedForm (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) : (C.inducedForm u hu).IsClosed :=
  (isClosed_baseTwoForm u hu).mpullback C.xTrans C.contMDiff_xTrans

/-- Frame wedge representation $F_y = (u(x_{\mathrm{trans}}(y)) \cdot \kappa(y))
(\alpha^\flat \wedge l^\flat)_y$ of `C.inducedForm u hu`. -/
theorem inducedForm_apply (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) (y : C.U) :
    (C.inducedForm u hu).1 y = (u (C.xTrans y) * C.kappa y) •
      (SmoothForm.wedge (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U α))
        (flatForm (g.restrictOpenTangentSpace C.U) (restrictSection C.U l))).1 y := by
  rw [mul_smul, C.kappa_smul_wedge_eq y]; ext w
  have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, inducedForm, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  change (baseTwoForm u hu).1 (C.xTrans y) _ = _; dsimp only [baseTwoForm]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply]
  have hf : ((NormedSpace.fromTangentSpace (C.xTrans y)).toContinuousLinearMap ∘
      fun i : Fin 2 ↦ mfderiv I 𝓘(ℝ, Euc2) C.xTrans y (![w 0, w 1] i)) =
      ![NormedSpace.fromTangentSpace (C.chart y.1).2
          (mfderiv I 𝓘(ℝ, Euc2) (fun z : C.U ↦ (C.chart z.1).2) y (w 0)),
        NormedSpace.fromTangentSpace (C.chart y.1).2
          (mfderiv I 𝓘(ℝ, Euc2) (fun z : C.U ↦ (C.chart z.1).2) y (w 1))] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hf, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    ContinuousAlternatingMap.pairedWedge_apply_one_one]; rfl

private theorem contMDiff_leafWeight (C : AdaptedNullChart g D s l α n) (u : Euc2 → ℝ)
    (hu : ContDiff ℝ ∞ u) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : C.U ↦ u (C.xTrans z) * C.kappa z) :=
  (hu.contMDiff.comp C.contMDiff_xTrans).mul C.contMDiff_kappa

/-- Smoothness and leaf-constancy of $u \circ x_{\mathrm{trans}}$ on `C.U`. -/
theorem leafFunction_smooth_and_const_on_leaves (C : AdaptedNullChart g D s l α n)
    (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (u ∘ C.xTrans) ∧ ∀ y : C.U,
      mvfderiv I (u ∘ C.xTrans) y (restrictSection C.U l y) = 0 ∧
      mvfderiv I (u ∘ C.xTrans) y (restrictSection C.U s y) = 0 := by
  refine ⟨hu.contMDiff.comp C.contMDiff_xTrans, fun y ↦ ?_⟩
  have hcomp := mfderiv_comp y (hu.contDiffAt.contMDiffAt.mdifferentiableAt (by simp))
    (C.contMDiff_xTrans.mdifferentiableAt (by simp))
  exact ⟨by erw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ContinuousLinearMap.comp_apply,
    C.mfderiv_trans_l y, map_zero]; rfl,
    by erw [mvfderiv_apply_eq_mfderiv_apply, hcomp, ContinuousLinearMap.comp_apply,
      C.mfderiv_trans_s y, map_zero]; rfl⟩

/-- For every smooth leaf function $u$, `C.inducedForm u hu` is closed and algebraically null. -/
theorem isClosed_and_isNull_of_leafFunction (C : AdaptedNullChart g D s l α n)
    (htet : IsNullTetrad g s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    (C.inducedForm u hu).IsClosed ∧
      ∀ y : C.U, IsNullEMFieldAt (g.restrictOpenTangentSpace C.U) (C.inducedForm u hu) y := by
  refine ⟨C.isClosed_inducedForm u hu, fun y ↦ ?_⟩
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g C.U htet)
  exact isNullEMFieldAt_of_smul_wedge_flat (g.restrictOpenTangentSpace C.U)
    (restrictSection C.U α) (restrictSection C.U l) (C.inducedForm u hu)
    (fun z ↦ u (C.xTrans z) * C.kappa z) (C.inducedForm_apply u hu)
    (htetU y).2.2.2.1 (((g.restrictOpenTangentSpace C.U).apply_comm y _ _).trans
      (htetU y).2.2.2.2.2.2.2.2.1)
end AdaptedNullChart

/-- Existence of a local Frobenius adapted coordinate chart `(U, χ)` around any point `x₀ : M` for
any foliation-adapted null frame `(s, l, α, n)` on a boundaryless smooth 4-manifold. -/
theorem adaptedNullChart_exists [I.Boundaryless] (g : GMet(I, M)) (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x₀ : M) :
    ∃ C : AdaptedNullChart g D s l α n, x₀ ∈ C.U := by
  obtain ⟨htet, _, hD, hinv⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨e, W, he, hx₀e, hW2, hflat⟩ :=
    hinv.exists_flatChart (m := (⊤ : ℕ∞)) (n := (∞ : ℕ∞ω)) le_top (by simp)
      (isContMDiffDistribution_of_isFoliationAdaptedFrame g hframe)
      BoundarylessManifold.isInteriorPoint
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  obtain ⟨T, hT⟩ := W.exists_isCompl
  have hT2 : Module.finrank ℝ T = 2 := by have := Submodule.finrank_add_eq_of_isCompl hT; omega
  let toEuc := fun {S : Submodule ℝ E} (hS : Module.finrank ℝ S = 2) ↦
    ((Module.finBasisOfFinrankEq ℝ S hS).equiv (PiLp.basisFun 2 ℝ (Fin 2))
      (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let eW := toEuc hW2; let eT := toEuc hT2
  let L := (Submodule.prodEquivOfIsCompl W T hT).symm.toContinuousLinearEquiv.trans
    (eW.prodCongr eT)
  let χ := Φ.trans (L.toPartialDiffeomorph (n := ∞)); let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hΦ_eq : (Φ : M → E) = I ∘ e := e.coe_toPartialDiffeomorphOfMemMaximalAtlas he
  have hx₀U : x₀ ∈ U := by
    change x₀ ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source
    rw [PartialDiffeomorph.trans_source]; refine ⟨by simpa [Φ] using hx₀e, by simp⟩
  let mkE (i : Fin 2) : TVec(I, E, U) :=
    ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm
      (mfderiv 𝓘(ℝ, Euc2 × Euc2) I χ.symm (χ y.1) (0, EuclideanSpace.single i (1 : ℝ))),
     contMDiff_pullbackTangentFromTarget χ (0, EuclideanSpace.single i (1 : ℝ))⟩
  let E3 := mkE 0; let E4 := mkE 1; let transVec : Fin 2 → TVec(I, E, U) := ![E3, E4]
  let gU := g.restrictOpenTangentSpace U; let sU := restrictSection U s
  let lU := restrictSection U l; let αU := restrictSection U α; let nU := restrictSection U n
  have htetU := (isNullTetrad_iff _ _ _ _ _).mp (isNullTetrad_restrict g U htet)
  let det34 : U → ℝ := fun y ↦
    gU y (αU y) (E3 y) * gU y (lU y) (E4 y) - gU y (αU y) (E4 y) * gU y (lU y) (E3 y)
  have hdet_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ det34 := by
    have hpair : ∀ A B : TVec(I, E, U), ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ gU y (A y) (B y)) :=
      fun A B y ↦ (contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := fun _ : U ↦ ℝ) (gU.contMDiff y) (A.contMDiff y) (B.contMDiff y))).2
    exact ((hpair αU E3).mul (hpair lU E4)).sub ((hpair αU E4).mul (hpair lU E3))
  let xTrans : U → Euc2 := fun y ↦ (χ y.1).2
  have hmf_χ : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2 × Euc2) χ y.1 =
      (L : E →L[ℝ] Euc2 × Euc2).comp (mfderiv I 𝓘(ℝ, E) Φ y.1) := fun y ↦ by
    have hyΦ : y.1 ∈ Φ.source := by
      have hy' : y.1 ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source := y.2
      rw [PartialDiffeomorph.trans_source] at hy'; exact hy'.1
    have hL_coe : (L.toPartialDiffeomorph (n := ∞) : E → Euc2 × Euc2) = L := funext fun z ↦
      congrFun (congrArg PartialEquiv.toFun (L.toPartialDiffeomorph_toPartialEquiv (n := ∞))) z
    have hχ_eq : (χ : M → Euc2 × Euc2) = L ∘ Φ := by
      change ⇑(Φ.trans (L.toPartialDiffeomorph (n := ∞))) = L ∘ Φ
      rw [PartialDiffeomorph.coe_trans, hL_coe]
    rw [hχ_eq, mfderiv_comp y.1 ((L.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hyΦ)).mdifferentiableAt (by simp)),
      L.mfderiv_eq]; rfl
  have hdx_apply : ∀ (y : U) (v : TangentSpace I y), mfderiv I 𝓘(ℝ, Euc2) xTrans y v =
      (mfderiv I 𝓘(ℝ, Euc2 × Euc2) χ y.1 (tangentSpaceOpenEquiv (I := I) y v)).2 := fun y v ↦ by
    let pr2 := ContinuousLinearMap.snd ℝ Euc2 Euc2
    have hχd := (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds y.2)).mdifferentiableAt (by simp)
    have hsnd := (pr2.contDiff.contMDiff (n := ∞)).mdifferentiableAt (x := χ y.1) (by simp)
    rw [show xTrans = (pr2 ∘ χ) ∘ (Subtype.val : U → M) from rfl, mfderiv_comp y
      (hsnd.comp y.1 hχd) (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mfderiv_comp y.1 hsnd hχd, pr2.mfderiv_eq, mfderiv_subtype_val]; rfl
  have hdx_ker : ∀ (y : U) (v : TangentSpace I y), tangentSpaceOpenEquiv (I := I) y v ∈ D y.1 →
      mfderiv I 𝓘(ℝ, Euc2) xTrans y v = 0 := fun y v hv ↦ by
    have hyΦ : y.1 ∈ e.source := by
      have hy' : y.1 ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source := y.2
      rw [PartialDiffeomorph.trans_source] at hy'; simpa [Φ] using hy'.1
    have hvW : mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v) ∈ W := by
      rw [hΦ_eq, ← hflat y.1 hyΦ]; exact ⟨_, hv, rfl⟩
    rw [hdx_apply, hmf_χ y]
    change eT ((Submodule.prodEquivOfIsCompl W T hT).symm
      (mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v))).2 = 0
    rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W T hT).mpr hvW, map_zero]
  have hdx_l : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2) xTrans y (lU y) = 0 := fun y ↦ hdx_ker y (lU y)
    (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact Submodule.subset_span (by simp))
  have hdx_s : ∀ y : U, mfderiv I 𝓘(ℝ, Euc2) xTrans y (sU y) = 0 := fun y ↦ hdx_ker y (sU y)
    (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact Submodule.subset_span (by simp))
  have hdx_Ei : ∀ (i : Fin 2) (y : U),
      mfderiv I 𝓘(ℝ, Euc2) xTrans y (transVec i y) = EuclideanSpace.single i (1 : ℝ) := fun i y ↦ by
    have hvec : tangentSpaceOpenEquiv (I := I) y (transVec i y) =
        mfderiv 𝓘(ℝ, Euc2 × Euc2) I χ.symm (χ y.1) (0, EuclideanSpace.single i (1 : ℝ)) := by
      fin_cases i <;> exact (tangentSpaceOpenEquiv (I := I) y).apply_symm_apply _
    rw [hdx_apply, hvec]
    exact congrArg Prod.snd
      (DFunLike.congr_fun (mfderiv_comp_symm_eq_id χ y.2) (0, EuclideanSpace.single i (1 : ℝ)))
  let dxAt (y : U) := (NormedSpace.fromTangentSpace (xTrans y)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, Euc2) xTrans y)
  let prAt (y : U) (i : Fin 2) : TangentSpace I y →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Euc2 →L[ℝ] ℝ).comp (dxAt y)
  have hpr_E : ∀ (j y i), prAt y i (transVec j y) = if i = j then 1 else 0 := fun j y i ↦ by
    simp only [prAt, dxAt, ContinuousLinearMap.comp_apply, hdx_Ei j y]
    change (EuclideanSpace.single j (1 : ℝ) : Euc2).ofLp i = _; simp [PiLp.single_apply]
  have honeForm_decomp := fun u hul hus ↦ tangent_coord_decomp gU h4
    (isNullTetrad_restrict g U htet) E3 E4 prAt
    (fun y i ↦ by
      dsimp only [prAt, dxAt]; simp only [ContinuousLinearMap.comp_apply]
      rw [show restrictSection U l y = lU y from rfl, hdx_l y, map_zero, map_zero])
    (fun y i ↦ by
      dsimp only [prAt, dxAt]; simp only [ContinuousLinearMap.comp_apply]
      rw [show restrictSection U s y = sU y from rfl, hdx_s y, map_zero, map_zero])
    (hpr_E 0) (hpr_E 1) u hul hus
  have hwedge_eq : ∀ y : U,
      (SmoothForm.wedge (flatForm gU αU) (flatForm gU lU)).1 y =
        det34 y • ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (prAt y 0))
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (prAt y 1)) :=
    fun y ↦ by
      have hαl := fun z ↦ (gU.apply_comm z (αU z) (lU z)).trans (htetU z).2.2.2.2.2.2.2.2.1
      have hαs := fun z ↦ (gU.apply_comm z (αU z) (sU z)).trans (htetU z).2.2.2.2.2.2.1
      have hls := fun z ↦ (gU.apply_comm z (lU z) (sU z)).trans (htetU z).2.2.2.2.2.1
      ext w; rw [show w = ![w 0, w 1] from funext fun i ↦ by fin_cases i <;> rfl,
        SmoothForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.pairedWedge_apply_one_one]
      simp only [flatForm_apply, Matrix.cons_val_zero,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.mul_apply',
        smul_eq_mul]
      rw [honeForm_decomp αU hαl hαs y (w 0), honeForm_decomp αU hαl hαs y (w 1),
        honeForm_decomp lU (fun z ↦ (htetU z).2.2.2.1) hls y (w 0),
        honeForm_decomp lU (fun z ↦ (htetU z).2.2.2.1) hls y (w 1)]
      dsimp only [det34]; ring
  have hdet_ne : ∀ y : U, det34 y ≠ 0 := fun y h0 ↦ by
    have heval := congrArg (fun η : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![αU y, nU y])
      (hwedge_eq y)
    rw [h0, zero_smul, SmoothForm.wedge_apply_one_one] at heval
    simp only [flatForm_apply, Matrix.cons_val_zero] at heval
    have hln : gU y (lU y) (nU y) = -1 := (gU.apply_comm y (lU y) (nU y)).trans (htetU y).2.2.1
    rw [(htetU y).2.1, hln, (htetU y).2.2.2.2.2.2.2.2.2, (htetU y).2.2.2.2.2.2.2.2.1] at heval
    norm_num at heval
  refine ⟨⟨U, χ, rfl, transVec, fun y ↦ (det34 y)⁻¹, hdet_sm.inv₀ hdet_ne,
      fun y ↦ inv_ne_zero (hdet_ne y), hdx_l, hdx_s, fun y i ↦ hdx_Ei i y,
      fun _ ↦ rfl, fun y ↦ ?_⟩, hx₀U⟩
  rw [hwedge_eq y, smul_smul, inv_mul_cancel₀ (hdet_ne y), one_smul]
end AdaptedCharts

section PreviousResultsTheorems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Kernel span and dimension for any simple wedge $F = \psi (\alpha^\flat \wedge l^\flat)$ in a 4D
smooth null tetrad $(s, l, \alpha, n)$ with $\psi(x) \ne 0$. -/
theorem fieldKernelSubmodule_wedge_flat_eq_span (g : GMet(I, M)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) (ψ : M → ℝ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    {x : M} (hψx : ψ x ≠ 0) :
    fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} ∧
      Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2 := by
  obtain ⟨_, hαα, hnl, hll, _, hsl, hsα, _, hlα, hαn⟩ := (isNullTetrad_iff g s l α n).mp htet x
  have hαl := (g.apply_comm x (α x) (l x)).trans hlα
  have hαs := (g.apply_comm x (α x) (s x)).trans hsα
  have hls := (g.apply_comm x (l x) (s x)).trans hsl
  have hln := (g.apply_comm x (l x) (n x)).trans hnl
  have hker : fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} := by
    ext v; rw [mem_fieldKernelSubmodule_iff]; constructor
    · intro hv; have hvα := hv (α x); have hvn := hv (n x)
      rw [hF x, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one] at hvα hvn
      simp only [flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, hαα, hlα, hαn, hln] at hvα hvn
      have hvl : g x v (l x) = 0 := (g.apply_comm x v (l x)).trans
        (by linarith [(mul_eq_zero.mp hvα).resolve_left hψx])
      have hvα0 : g x v (α x) = 0 := (g.apply_comm x v (α x)).trans
        (by linarith [(mul_eq_zero.mp hvn).resolve_left hψx])
      have hexp := tetrad_expand g h4 htet x v
      rw [hvα0, hvl, zero_smul, zero_smul, add_zero, sub_zero, sub_eq_add_neg, ← neg_smul,
        add_comm] at hexp
      exact hexp ▸ Submodule.mem_span_pair.mpr ⟨-g x v (n x), g x v (s x), rfl⟩
    · intro hv w; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      rw [hF x, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one]
      simp [flatForm_apply, map_add, map_smul, hαl, hαs, hll, hls]
  refine ⟨hker, ?_⟩; rw [← fieldKernelSubmodule_def, hker]
  have hr : Set.range ![l x, s x] = {l x, s x} := by
    ext u; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hr, finrank_span_eq_card (linearIndependent_l_s_of_isNullTetrad g htet x), Fintype.card_fin]

/-- Sufficiency of equipartition in an adapted chart: under `AdmitsEquipartition g l s α`, for
every smooth $u : \mathbb{R}^2 \to \mathbb{R}$, `C.inducedForm u hu` is closed, everywhere null,
and force-free on `C.U`, and yields an `IsNullForceFreeSolution` whenever
$u \circ x_{\mathrm{trans}}$ is everywhere nonzero on `C.U`. -/
theorem theorem1_existunifianl_forward (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) (heq : AdmitsEquipartition g l s α)
    (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) :
    ((C.inducedForm u hu).IsClosed ∧
      (∀ y : C.U, IsNullEMFieldAt (g.restrictOpenTangentSpace C.U) (C.inducedForm u hu) y) ∧
      IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm u hu)) ∧
      ((∀ y : C.U, u (C.xTrans y) ≠ 0) →
        IsNullForceFreeSolution (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
          (C.inducedForm u hu)) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨hcl, hnull⟩ := C.isClosed_and_isNull_of_leafFunction htet u hu
  have htetU := isNullTetrad_restrict g C.U htet
  have hff : IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (C.inducedForm u hu) := (isForceFreeEMField_iff _ _ _ _).mpr fun y ↦
    (isForceFreeEMFieldAt_iff _ _ _ _ _).mpr fun v ↦ by
      rw [f_emCurrentVec_eq_of_isClosed (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        htetU (isNullGeodesicField_restrict g C.U hgeod) _ (C.contMDiff_leafWeight u hu)
        (C.inducedForm u hu) (C.inducedForm_apply u hu) hcl y v,
        (admitsEquipartition_iff _ _ _ _).mp (admitsEquipartition_restrict g C.U heq) y,
        sub_self, mul_zero, zero_mul]
  exact ⟨⟨hcl, hnull, hff⟩, fun hunz ↦ (isNullForceFreeSolution_iff _ _ _ _).mpr
    ⟨hcl, hnull, hff, fun y ↦ (fieldKernelSubmodule_wedge_flat_eq_span
      (g.restrictOpenTangentSpace C.U) h4 htetU _ (C.inducedForm u hu) (C.inducedForm_apply u hu)
      (mul_ne_zero (hunz y) (C.kappa_ne_zero y))).2⟩⟩

/-- Pointwise converse in an adapted chart: if `C.inducedForm u hu` is force-free at $y \in C.U$
and $u(x_{\mathrm{trans}}(y)) \ne 0$, then equipartition of null mean curvature holds at $y$. -/
theorem theorem1_existunifianl_converse_nonzero (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u) {y : C.U}
    (hff : IsForceFreeEMFieldAt (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (C.inducedForm u hu) y) (huy : u (C.xTrans y) ≠ 0) :
    g y.1 (g.leviCivitaConnection l y.1 (s y.1)) (s y.1) =
      g y.1 (g.leviCivitaConnection l y.1 (α y.1)) (α y.1) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have heqU := (isForceFreeEMFieldAt_wedge_flat_iff (g.restrictOpenTangentSpace C.U)
    (o.restrict C.U) h4 (isNullTetrad_restrict g C.U htet)
    (isNullGeodesicField_restrict g C.U hgeod) _ (C.contMDiff_leafWeight u hu)
    (C.inducedForm u hu) (C.inducedForm_apply u hu) (C.isClosed_inducedForm u hu)
    (mul_ne_zero huy (C.kappa_ne_zero y))).mp hff
  rwa [g_restrictOpenTangentSpace_leviCivita, g_restrictOpenTangentSpace_leviCivita] at heqU

/-- Unit-normalization equivalence ($u \equiv 1$) on `C.U`. -/
theorem theorem1_existunifianl_unit_iff (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm (fun _ ↦ 1) contDiff_const) ↔
      AdmitsEquipartition (g.restrictOpenTangentSpace C.U)
        (restrictSection C.U l) (restrictSection C.U s) (restrictSection C.U α) := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [isForceFreeEMField_iff, admitsEquipartition_iff]
  exact forall_congr' fun y ↦
    isForceFreeEMFieldAt_wedge_flat_iff (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
      (isNullTetrad_restrict g C.U htet) (isNullGeodesicField_restrict g C.U hgeod)
      _ (C.contMDiff_leafWeight (fun _ ↦ 1) contDiff_const)
      (C.inducedForm (fun _ ↦ 1) contDiff_const) (C.inducedForm_apply (fun _ ↦ 1) contDiff_const)
      (C.isClosed_inducedForm (fun _ ↦ 1) contDiff_const)
      (mul_ne_zero one_ne_zero (C.kappa_ne_zero y))

/-- Exact biconditional characterization of equipartition on `C.U` by the class of smooth
leaf-constant fields $F = (u \circ x_{\mathrm{trans}}) \kappa (\alpha^\flat \wedge l^\flat)$. -/
theorem theorem1_existunifianl_iff (g : GMet(I, M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : TVec(I, E, M)} (C : AdaptedNullChart g D s l α n)
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    (∀ (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u),
      IsForceFreeEMField (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
        (C.inducedForm u hu)) ↔
      AdmitsEquipartition (g.restrictOpenTangentSpace C.U)
        (restrictSection C.U l) (restrictSection C.U s) (restrictSection C.U α) := by
  refine ⟨fun hall ↦ (theorem1_existunifianl_unit_iff g o h4 C hframe).mp
    (hall (fun _ ↦ 1) contDiff_const), fun heqU u hu ↦ ?_⟩
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [isForceFreeEMField_iff]; intro y; rw [isForceFreeEMFieldAt_iff]; intro v
  rw [f_emCurrentVec_eq_of_isClosed (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
    (isNullTetrad_restrict g C.U htet) (isNullGeodesicField_restrict g C.U hgeod)
    _ (C.contMDiff_leafWeight u hu) (C.inducedForm u hu) (C.inducedForm_apply u hu)
    (C.isClosed_inducedForm u hu) y v, (admitsEquipartition_iff _ _ _ _).mp heqU y, sub_self,
    mul_zero, zero_mul]

/-- Every null field sheet foliation admits around every point $x_0 \in M$ an adapted chart `C` in
which every nonvanishing smooth leaf function $u(x^3, x^4) \ne 0$ defines a local
`IsNullForceFreeSolution` on `C.U`. -/
theorem corollary1_nullFieldSheetFoliation_forward [I.Boundaryless] (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (x₀ : M) :
    ∃ C : AdaptedNullChart g D s l α n, x₀ ∈ C.U ∧
      ∀ (u : Euc2 → ℝ) (hu : ContDiff ℝ ∞ u), (∀ y : C.U, u (C.xTrans y) ≠ 0) →
        IsNullForceFreeSolution (g.restrictOpenTangentSpace C.U) (o.restrict C.U) h4
          (C.inducedForm u hu) := by
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨C, hx₀⟩ := adaptedNullChart_exists g h4 hframe x₀
  exact ⟨C, hx₀, fun u hu hunz ↦ (theorem1_existunifianl_forward g o h4 C hframe heq u hu).2 hunz⟩

/-- For any smooth null tetrad $(s, l, \alpha, n)$ with affinely parameterized null geodesic vector
field $l$ and nowhere-vanishing smooth function $\psi$ such that $F = \psi (\alpha^\flat \wedge
l^\flat)$ is closed and force-free, `fieldKernelSubmodule F` is an `IsNullFieldSheetFoliation`. -/
theorem isNullFieldSheetFoliation_of_wedge_solution (g : GMet(I, M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψ_ne : ∀ x, ψ x ≠ 0) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hcl : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) :
    IsNullFieldSheetFoliation g (fieldKernelSubmodule F) s l α n := by
  have hker : ∀ x, fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x} :=
    fun x ↦ (fieldKernelSubmodule_wedge_flat_eq_span g h4 htet ψ F hF (hψ_ne x)).1
  have heq : AdmitsEquipartition g l s α := (admitsEquipartition_iff g l s α).mpr fun x ↦
    (isForceFreeEMFieldAt_wedge_flat_iff g o h4 htet hgeod ψ hψ F hF hcl (hψ_ne x)).mp
      ((isForceFreeEMField_iff g o h4 F).mp hff x)
  exact (isNullFieldSheetFoliation_iff g _ s l α n).mpr
    ⟨(isFoliationAdaptedFrame_iff g _ s l α n).mpr
      ⟨htet, hgeod, hker, isInvolutiveDistribution_fieldKernelSubmodule F hcl⟩, heq⟩

private theorem null_wedge_repr_of_span (g : GMet(I, M)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : TVec(I, E, M)} (htet : IsNullTetrad g s l α n)
    (F : SmoothForm I M ℝ 2) (hrank : ∀ x, Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2)
    (hspan : ∀ x, fieldKernelSubmodule F x = Submodule.span ℝ {l x, s x}) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x, ψ x ≠ 0) ∧
      ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  let ψ : M → ℝ := fun x ↦ -F.1 x ![α x, n x]
  have hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := fun x₀ ↦ by
    have hv := (F.contMDiff.contMDiffAt (x := x₀)).continuousAlternatingMap_bundle_apply (b := id)
      (v := ![fun y ↦ α y, fun y ↦ n y]) fun i ↦ by
        fin_cases i; exacts [α.contMDiff x₀, n.contMDiff x₀]
    have h := (contMDiffAt_totalSpace_iff.mp hv).2
    simp only [show ∀ z : M, (fun i ↦ ![fun y ↦ α y, fun y ↦ n y] i z) = ![α z, n z] from
      fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl] at h
    exact (by simpa using h : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ F.1 z ![α z, n z]) x₀).neg
  have hF_eq : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x := fun x ↦ by
    obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet' x
    have hln := (g.apply_comm x (l x) (n x)).trans hnl
    have hls := (g.apply_comm x (l x) (s x)).trans hsl
    have hns := (g.apply_comm x (n x) (s x)).trans hsn
    have hαs := (g.apply_comm x (α x) (s x)).trans hsα
    have hαl := (g.apply_comm x (α x) (l x)).trans hlα
    have hnα := (g.apply_comm x (n x) (α x)).trans hαn
    have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
      rw [TauCeti.finrank_tangentSpace, h4]; simp
    let b := basisOfLinearIndependentOfCardEqFinrank
      (tetrad_linearIndependent (g x).toBilinForm (s x) (l x) (α x) (n x)
        hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα).2 hcard
    have hb : ∀ i, b i = ![s x, l x, α x, n x] i :=
      fun i ↦ congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank _ hcard) i
    have hker_l : ∀ w, F.1 x ![l x, w] = 0 := (mem_fieldKernelSubmodule_iff F x (l x)).mp
      (by rw [hspan x]; exact Submodule.subset_span (Set.mem_insert _ _))
    have hker_s : ∀ w, F.1 x ![s x, w] = 0 := (mem_fieldKernelSubmodule_iff F x (s x)).mp
      (by rw [hspan x]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (by simp)))
    have hswap : ∀ u v, F.1 x ![u, v] = -F.1 x ![v, u] := fun u v ↦ by
      simpa [Matrix.cons_swap] using (F.1 x).map_swap ![v, u] Fin.zero_ne_one
    have hker_lr : ∀ u, F.1 x ![u, l x] = 0 := fun u ↦ by rw [hswap, hker_l, neg_zero]
    have hker_sr : ∀ u, F.1 x ![u, s x] = 0 := fun u ↦ by rw [hswap, hker_s, neg_zero]
    have hself : ∀ u, F.1 x ![u, u] = 0 := fun u ↦
      (F.1 x).map_eq_zero_of_eq _ (show (![u, u] : Fin 2 → _) 0 = _ by rfl) Fin.zero_ne_one
    refine continuousAlternatingMap_eq_of_apply_basis b (F.1 x) _ fun f ↦ ?_
    rw [show b ∘ f = ![b (f 0), b (f 1)] from funext fun r ↦ by fin_cases r <;> rfl,
      ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one]
    simp only [flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, hb]
    generalize f 0 = i0; generalize f 1 = i1
    fin_cases i0 <;> fin_cases i1 <;>
      first
        | (simp [hker_s, hαs, hls]; done)
        | (simp [hker_l, hαl, hll]; done)
        | (simp [hker_sr, hαs, hαn, hls]; done)
        | (simp [hker_lr, hαl, hαn, hlα, hll]; done)
        | (simp [hself, ψ, hαα, hln, hαn, hlα]; done)
        | (change F.1 x ![n x, α x] = _; rw [hswap (n x) (α x)]; simp [ψ, hαα, hln, hαn, hlα])
  have hψ_ne : ∀ x, ψ x ≠ 0 := fun x h0 ↦ by
    have hF0 : F.1 x = 0 := by rw [hF_eq x, h0, zero_smul]
    have hker_top : LinearMap.ker (F.bilinFormAt x) = ⊤ := by
      ext v; rw [← fieldKernelSubmodule_def, mem_fieldKernelSubmodule_iff, hF0]; simp
    have hdim := hrank x
    rw [hker_top, finrank_top, TauCeti.finrank_tangentSpace, h4] at hdim; omega
  exact ⟨ψ, hψ, hψ_ne, hF_eq⟩

private theorem exists_local_tetrad_of_nullForceFree
    (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (hnull : ∀ x, IsNullEMFieldAt g F x)
    (hrank : ∀ x, Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2) (x₀ : M) :
    ∃ (V₂ : Opens M) (_ : x₀ ∈ V₂) (s₀ l₀ α₀ n₀ : Π y : M, TangentSpace I y),
      (∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% s₀) y) ∧
      (∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% l₀) y) ∧
      (∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% α₀) y) ∧
      (∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% n₀) y) ∧
      (∀ y ∈ V₂.1,
        g y (s₀ y) (s₀ y) = 1 ∧ g y (α₀ y) (α₀ y) = 1 ∧ g y (n₀ y) (l₀ y) = -1 ∧
        g y (l₀ y) (l₀ y) = 0 ∧ g y (n₀ y) (n₀ y) = 0 ∧ g y (s₀ y) (l₀ y) = 0 ∧
        g y (s₀ y) (α₀ y) = 0 ∧ g y (s₀ y) (n₀ y) = 0 ∧ g y (l₀ y) (α₀ y) = 0 ∧
        g y (α₀ y) (n₀ y) = 0) ∧
      (∀ y ∈ V₂.1, l₀ y ≠ 0 ∧ fieldKernelSubmodule F y = Submodule.span ℝ {l₀ y, s₀ y}) := by
  classical
  have hdist := isContMDiffDistribution_fieldKernelSubmodule F fun x ↦ by
    rw [fieldKernelSubmodule_def]; exact hrank x
  rw [isContMDiffDistribution_iff] at hdist
  obtain ⟨U₀, hU₀_open, hx₀U₀, X, hX_sm, hX_li, hX_span⟩ := hdist x₀
  obtain ⟨ℓ₀, hℓ₀_K, _, _, hK_pos⟩ :=
    lorentzian_null_kernel_pointwise g hg h4 F x₀ (hnull x₀) (hrank x₀)
  have hX_not_both : X 0 x₀ ∉ Submodule.span ℝ {ℓ₀} ∨ X 1 x₀ ∉ Submodule.span ℝ {ℓ₀} := by
    by_contra hboth; push Not at hboth
    have hle : fieldKernelSubmodule F x₀ ≤ Submodule.span ℝ {ℓ₀} := by
      rw [← hX_span hx₀U₀]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hboth.1, hboth.2]
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({ℓ₀} : Set (TangentSpace I x₀))) ≤ 1 := by
      simpa using finrank_span_le_card ({ℓ₀} : Set (TangentSpace I x₀))
    have h2 := Submodule.finrank_mono hle; rw [fieldKernelSubmodule_def] at h2; linarith [hrank x₀]
  let sw : Bool := decide (X 1 x₀ ∈ Submodule.span ℝ {ℓ₀})
  let Y₀ := if sw then X 1 else X 0; let Y₁ := if sw then X 0 else X 1
  have hY₀_sm : ∀ {y}, y ∈ U₀ → ContMDiffAt I I.tangent ∞ (T% Y₀) y := fun hy ↦ by
    by_cases hs : sw <;> simp only [Y₀, hs, ↓reduceIte] <;>
      exact (hX_sm _).contMDiffAt (hU₀_open.mem_nhds hy)
  have hY₁_sm : ∀ {y}, y ∈ U₀ → ContMDiffAt I I.tangent ∞ (T% Y₁) y := fun hy ↦ by
    by_cases hs : sw <;> simp only [Y₁, hs, ↓reduceIte] <;>
      exact (hX_sm _).contMDiffAt (hU₀_open.mem_nhds hy)
  have hY_span : ∀ {y}, y ∈ U₀ → fieldKernelSubmodule F y = Submodule.span ℝ {Y₀ y, Y₁ y} :=
    fun {y} hy ↦ by
      rw [← hX_span hy]; congr 1; by_cases hs : sw <;> simp only [Y₀, Y₁, hs, ↓reduceIte] <;>
        ext v <;> simp [Fin.exists_fin_two, eq_comm, or_comm]
  have hY_li : ∀ {y}, y ∈ U₀ → LinearIndependent ℝ ![Y₀ y, Y₁ y] := fun {y} hy ↦ by
    have hli := hX_li hy; by_cases hs : sw <;> simp only [Y₀, Y₁, hs, ↓reduceIte]
    · convert hli.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _) using 1
      ext i; fin_cases i <;> rfl
    · convert hli using 1; ext i; fin_cases i <;> rfl
  have hY₁_x₀_pos : 0 < g x₀ (Y₁ x₀) (Y₁ x₀) := by
    refine hK_pos (Y₁ x₀) (by rw [hY_span hx₀U₀]; exact Submodule.subset_span (by simp)) ?_
    by_cases hs : X 1 x₀ ∈ Submodule.span ℝ {ℓ₀}
    · simpa [Y₁, sw, hs] using hX_not_both.resolve_right (not_not.mpr hs)
    · simp [Y₁, sw, hs]
  let fY₁ : M → ℝ := fun y ↦ g y (Y₁ y) (Y₁ y)
  let s_raw : Π y : M, TangentSpace I y := fun y ↦ (Real.sqrt (fY₁ y))⁻¹ • Y₁ y
  let ℓ_raw : Π y : M, TangentSpace I y := fun y ↦ Y₀ y - g y (Y₀ y) (s_raw y) • s_raw y
  have hs_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → ContMDiffAt I I.tangent ∞ (T% s_raw) y :=
    fun {y} hy hp ↦ (((Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp y
      (contMDiffAt_g_apply' g (hY₁_sm hy) (hY₁_sm hy))).inv₀
      (Real.sqrt_ne_zero'.mpr hp)).smul_section (hY₁_sm hy)
  have hℓ_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → ContMDiffAt I I.tangent ∞ (T% ℓ_raw) y :=
    fun hy hp ↦ (hY₀_sm hy).sub_section
      ((contMDiffAt_g_apply' g (hY₀_sm hy) (hs_sm hy hp)).smul_section (hs_sm hy hp))
  have hsℓ_pt : ∀ {y}, y ∈ U₀ → 0 < fY₁ y →
      g y (s_raw y) (s_raw y) = 1 ∧ g y (ℓ_raw y) (s_raw y) = 0 ∧ g y (ℓ_raw y) (ℓ_raw y) = 0 ∧
      ℓ_raw y ≠ 0 ∧ fieldKernelSubmodule F y = Submodule.span ℝ {ℓ_raw y, s_raw y} :=
    fun {y} hy hp ↦ by
      have hss : g y (s_raw y) (s_raw y) = 1 := by
        simp only [s_raw, map_smul, smul_apply, smul_eq_mul]
        change (Real.sqrt (fY₁ y))⁻¹ * ((Real.sqrt (fY₁ y))⁻¹ * fY₁ y) = 1
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      have hℓs : g y (ℓ_raw y) (s_raw y) = 0 := by
        simp only [ℓ_raw, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hss]; ring
      have hsp : Submodule.span ℝ {ℓ_raw y, s_raw y} = Submodule.span ℝ {Y₀ y, Y₁ y} := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ (rfl | rfl)
          · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
              (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · rintro _ (rfl | rfl)
          · rw [show Y₀ y = ℓ_raw y + g y (Y₀ y) (s_raw y) • s_raw y from by simp [ℓ_raw]]
            exact Submodule.add_mem _ (Submodule.subset_span (by simp))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · rw [show Y₁ y = Real.sqrt (fY₁ y) • s_raw y from by
              simp [s_raw, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne']]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hℓ_ne : ℓ_raw y ≠ 0 := fun h0 ↦ by
        have hdep := Fintype.linearIndependent_iff.mp (hY_li hy)
          ![1, -(g y (Y₀ y) (s_raw y) * (Real.sqrt (fY₁ y))⁻¹)] (by
            rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
            calc Y₀ y + (-(g y (Y₀ y) (s_raw y) * (Real.sqrt (fY₁ y))⁻¹)) • Y₁ y
                = ℓ_raw y := by simp only [ℓ_raw, s_raw, sub_eq_add_neg, neg_smul, smul_smul]
              _ = 0 := h0)
        have h1 := hdep 0; norm_num at h1
      obtain ⟨ℓy, hℓy_K, hℓy_ne, hℓy_orth, _⟩ :=
        lorentzian_null_kernel_pointwise g hg h4 F y (hnull y) (hrank y)
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (by rw [hsp, ← hY_span hy]; exact hℓy_K)
      have hb : b = 0 := by
        have hp' : (g y) (a • ℓ_raw y + b • s_raw y) (s_raw y) = 0 := hab.symm ▸
          hℓy_orth (s_raw y) (by rw [hY_span hy, ← hsp]; exact Submodule.subset_span (by simp))
        rw [(g y).map_add, add_apply, (g y).map_smul, smul_apply, (g y).map_smul, smul_apply,
          smul_eq_mul, smul_eq_mul, hℓs, hss] at hp'; linarith
      have hℓy_eq : a • ℓ_raw y = ℓy := by simpa [hb] using hab
      have hℓℓ : g y (ℓ_raw y) (ℓ_raw y) = 0 := by
        have hh := hℓy_orth ℓy hℓy_K
        rw [← hℓy_eq, (g y).map_smul, smul_apply, ((g y) (ℓ_raw y)).map_smul,
          smul_eq_mul] at hh
        exact (mul_eq_zero.mp (by linear_combination hh : a ^ 2 * _ = 0)).resolve_left
          (pow_ne_zero 2 fun h0 ↦ hℓy_ne (by rw [← hℓy_eq, h0, zero_smul]))
      exact ⟨hss, hℓs, hℓℓ, hℓ_ne, (hY_span hy).trans hsp.symm⟩
  obtain ⟨hx₀_ss, hx₀_ℓs, hx₀_ℓℓ, hx₀_ℓ_ne, _⟩ := hsℓ_pt hx₀U₀ hY₁_x₀_pos
  obtain ⟨w₀', hw₀'_ne⟩ : ∃ w₀', g x₀ w₀' (ℓ_raw x₀) ≠ 0 := by
    by_contra h; push Not at h; exact hx₀_ℓ_ne ((g.nondegenerate x₀).2 (ℓ_raw x₀) h)
  let w₀ := w₀' - g x₀ w₀' (s_raw x₀) • s_raw x₀
  have hw₀_ne : g x₀ w₀ (ℓ_raw x₀) ≠ 0 := by
    simpa [w₀, (g.apply_comm x₀ (s_raw x₀) (ℓ_raw x₀)).trans hx₀_ℓs] using hw₀'_ne
  have hw₀_s : g x₀ w₀ (s_raw x₀) = 0 := by simp [w₀, hx₀_ss]
  let c₀ := -(g x₀ w₀ (ℓ_raw x₀))⁻¹
  let n₀ := c₀ • w₀ + ((1 / 2 : ℝ) * c₀ ^ 2 * g x₀ w₀ w₀) • ℓ_raw x₀
  have hn₀ℓ : g x₀ n₀ (ℓ_raw x₀) = -1 := by simp [n₀, hx₀_ℓℓ, c₀]; field_simp [hw₀_ne]
  have hn₀n : g x₀ n₀ n₀ = 0 := by
    simp only [n₀, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hx₀_ℓℓ,
      g.apply_comm x₀ (ℓ_raw x₀) w₀]
    have hc0 : c₀ * g x₀ w₀ (ℓ_raw x₀) = -1 := by dsimp [c₀]; field_simp [hw₀_ne]
    linear_combination ((1 / 2 : ℝ) * c₀ ^ 2 * g x₀ w₀ w₀ * 2) * hc0
  have hT₀ : g x₀ (ℓ_raw x₀ + n₀) (ℓ_raw x₀ + n₀) < 0 := by
    simp only [map_add, add_apply, hx₀_ℓℓ, hn₀n, g.apply_comm x₀ (ℓ_raw x₀) n₀, hn₀ℓ]; norm_num
  let φ₀ : TangentSpace I x₀ →ₗ[ℝ] Fin 3 → ℝ :=
    ⟨⟨fun v ↦ ![g x₀ (ℓ_raw x₀) v, g x₀ n₀ v, g x₀ (s_raw x₀) v],
      fun u v ↦ by ext i; fin_cases i <;> simp [map_add]⟩,
      fun r v ↦ by ext i; fin_cases i <;> simp [map_smul]⟩
  have hker_dim : 0 < Module.finrank ℝ (LinearMap.ker φ₀) := by
    have h4x₀ : Module.finrank ℝ (TangentSpace I x₀) = 4 := by rw [TauCeti.finrank_tangentSpace, h4]
    have := LinearMap.finrank_range_add_finrank_ker φ₀
    have : Module.finrank ℝ (LinearMap.range φ₀) ≤ 3 := by simpa using Submodule.finrank_le φ₀.range
    omega
  obtain ⟨⟨a₀, ha₀_ker⟩, ha₀ne⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp hker_dim
  have ha₀_orth : g x₀ a₀ (ℓ_raw x₀) = 0 ∧ g x₀ a₀ n₀ = 0 ∧ g x₀ a₀ (s_raw x₀) = 0 := by
    have h := LinearMap.mem_ker.mp ha₀_ker
    exact ⟨(g.apply_comm x₀ a₀ (ℓ_raw x₀)).trans (congrFun h 0),
      (g.apply_comm x₀ a₀ n₀).trans (congrFun h 1),
      (g.apply_comm x₀ a₀ (s_raw x₀)).trans (congrFun h 2)⟩
  have ha₀_pos : 0 < g x₀ a₀ a₀ := hg.pos_of_ortho_timelike hT₀ (by
    rw [map_add, add_apply, (g.apply_comm x₀ (ℓ_raw x₀) a₀).trans ha₀_orth.1,
      (g.apply_comm x₀ n₀ a₀).trans ha₀_orth.2.1, add_zero]) fun h0 ↦ ha₀ne (Subtype.ext h0)
  let bE : Module.Basis (Fin 4) ℝ E := (Module.finBasis ℝ E).reindex (finCongr h4)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
  have hlf := e.isLocalFrameOn_localFrame_baseSet I ∞ bE; let bx₀ := hlf.toBasisAt hx₀e
  let extVec (v : TangentSpace I x₀) (y : M) := ∑ i : Fin 4, bx₀.repr v i • e.localFrame bE i y
  have hext_at : ∀ v, extVec v x₀ = v := fun v ↦ by
    simpa only [extVec, ← hlf.toBasisAt_coe hx₀e] using bx₀.sum_repr v
  have hext_sm : ∀ v {y}, y ∈ e.baseSet → ContMDiffAt I I.tangent ∞ (T% (extVec v)) y :=
    fun v {y} hy ↦ by
      have hf := fun i ↦ contMDiffAt_const (c := bx₀.repr v i).smul_section
        (hlf.contMDiffAt e.open_baseSet hy i)
      rw [show extVec v = fun z ↦ (bx₀.repr v 0 • e.localFrame bE 0 z +
          bx₀.repr v 1 • e.localFrame bE 1 z) + (bx₀.repr v 2 • e.localFrame bE 2 z +
          bx₀.repr v 3 • e.localFrame bE 3 z) from by
        funext z; simp [extVec, Fin.sum_univ_four, add_assoc]]
      exact ((hf 0).add_section (hf 1)).add_section ((hf 2).add_section (hf 3))
  let W := extVec w₀; let A₀ := extVec a₀
  let W_perp (y : M) := W y - g y (W y) (s_raw y) • s_raw y
  let f₁ (y : M) := g y (W_perp y) (ℓ_raw y); let cFun (y : M) := -(f₁ y)⁻¹
  let N_raw (y : M) := cFun y • W_perp y +
    ((1 / 2 : ℝ) * (cFun y) ^ 2 * g y (W_perp y) (W_perp y)) • ℓ_raw y
  let B_raw (y : M) := A₀ y + g y (A₀ y) (N_raw y) • ℓ_raw y + g y (A₀ y) (ℓ_raw y) • N_raw y
  let P₂ (y : M) := B_raw y - g y (B_raw y) (s_raw y) • s_raw y
  let f₃ (y : M) := g y (P₂ y) (P₂ y); let α_raw (y : M) := (Real.sqrt (f₃ y))⁻¹ • P₂ y
  have hWp_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet →
      ContMDiffAt I I.tangent ∞ (T% W_perp) y := fun hy hp hye ↦ (hext_sm w₀ hye).sub_section
    ((contMDiffAt_g_apply' g (hext_sm w₀ hye) (hs_sm hy hp)).smul_section (hs_sm hy hp))
  have hf₁_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₁ y :=
    fun hy hp hye ↦ contMDiffAt_g_apply' g (hWp_sm hy hp hye) (hℓ_sm hy hp)
  have hN_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet → f₁ y ≠ 0 →
      ContMDiffAt I I.tangent ∞ (T% N_raw) y := fun hy hp hye h1 ↦
    (((hf₁_sm hy hp hye).inv₀ h1).neg.smul_section (hWp_sm hy hp hye)).add_section
      (((contMDiffAt_const.mul (((hf₁_sm hy hp hye).inv₀ h1).neg.pow 2)).mul
        (contMDiffAt_g_apply' g (hWp_sm hy hp hye) (hWp_sm hy hp hye))).smul_section (hℓ_sm hy hp))
  have hP₂_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet → f₁ y ≠ 0 →
      ContMDiffAt I I.tangent ∞ (T% P₂) y := fun {y} hy hp hye h1 ↦
    have hB : ContMDiffAt I I.tangent ∞ (T% B_raw) y :=
      ((hext_sm a₀ hye).add_section ((contMDiffAt_g_apply' g (hext_sm a₀ hye)
        (hN_sm hy hp hye h1)).smul_section (hℓ_sm hy hp))).add_section
        ((contMDiffAt_g_apply' g (hext_sm a₀ hye) (hℓ_sm hy hp)).smul_section (hN_sm hy hp hye h1))
    hB.sub_section ((contMDiffAt_g_apply' g hB (hs_sm hy hp)).smul_section (hs_sm hy hp))
  have hf₃_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet → f₁ y ≠ 0 →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₃ y := fun hy hp hye h1 ↦
    contMDiffAt_g_apply' g (hP₂_sm hy hp hye h1) (hP₂_sm hy hp hye h1)
  have hα_sm : ∀ {y}, y ∈ U₀ → 0 < fY₁ y → y ∈ e.baseSet → f₁ y ≠ 0 → 0 < f₃ y →
      ContMDiffAt I I.tangent ∞ (T% α_raw) y := fun {y} hy hp hye h1 h3 ↦
    (((Real.contDiffAt_sqrt h3.ne').contMDiffAt.comp y
      (hf₃_sm hy hp hye h1)).inv₀ (Real.sqrt_ne_zero'.mpr h3)).smul_section (hP₂_sm hy hp hye h1)
  have hWp_at : W_perp x₀ = w₀ := by simp [W_perp, W, hext_at w₀, hw₀_s]
  have hx₀_ne1 : f₁ x₀ ≠ 0 := by simpa only [f₁, hWp_at] using hw₀_ne
  have hx₀_pos3 : 0 < f₃ x₀ := by
    have hN_at : N_raw x₀ = n₀ := by simp [N_raw, cFun, f₁, hWp_at, n₀, c₀]
    simpa only [f₃, show P₂ x₀ = a₀ by
      simp [P₂, B_raw, A₀, hext_at a₀, hN_at, ha₀_orth.2.1, ha₀_orth.1, ha₀_orth.2.2]]
      using ha₀_pos
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ U₀ ∧ y ∈ e.baseSet ∧ 0 < fY₁ y ∧ f₁ y ≠ 0 ∧ 0 < f₃ y := by
    filter_upwards [hU₀_open.mem_nhds hx₀U₀, e.open_baseSet.mem_nhds hx₀e,
      continuousAt_const.eventually_lt
        (contMDiffAt_g_apply' g (hY₁_sm hx₀U₀) (hY₁_sm hx₀U₀)).continuousAt hY₁_x₀_pos,
      (hf₁_sm hx₀U₀ hY₁_x₀_pos hx₀e).continuousAt.eventually_ne hx₀_ne1,
      continuousAt_const.eventually_lt
        (hf₃_sm hx₀U₀ hY₁_x₀_pos hx₀e hx₀_ne1).continuousAt hx₀_pos3] with
      y h1 h2 h3 h4' h5 using ⟨h1, h2, h3, h4', h5⟩
  obtain ⟨V₂set, hV₂_cond, hV₂_open, hx₀V₂⟩ := eventually_nhds_iff.mp hev
  let V₂ : Opens M := ⟨V₂set, hV₂_open⟩
  have htet_raw : ∀ {y : M}, y ∈ V₂set →
      g y (s_raw y) (s_raw y) = 1 ∧ g y (α_raw y) (α_raw y) = 1 ∧
      g y (N_raw y) (ℓ_raw y) = -1 ∧ g y (ℓ_raw y) (ℓ_raw y) = 0 ∧
      g y (N_raw y) (N_raw y) = 0 ∧ g y (s_raw y) (ℓ_raw y) = 0 ∧
      g y (s_raw y) (α_raw y) = 0 ∧ g y (s_raw y) (N_raw y) = 0 ∧
      g y (ℓ_raw y) (α_raw y) = 0 ∧ g y (α_raw y) (N_raw y) = 0 := fun {y} hy ↦ by
    obtain ⟨hyU₀, _, hyf1pos, hyf1ne, hyf3pos⟩ := hV₂_cond y hy
    obtain ⟨hss, hℓs, hℓℓ, _, _⟩ := hsℓ_pt hyU₀ hyf1pos
    have hsl := (g.apply_comm y (s_raw y) (ℓ_raw y)).trans hℓs
    have hWps : g y (W_perp y) (s_raw y) = 0 := by simp [W_perp, hss]
    have hNl : g y (N_raw y) (ℓ_raw y) = -1 := by
      rw [show N_raw y = cFun y • W_perp y +
          ((1 / 2 : ℝ) * (cFun y) ^ 2 * g y (W_perp y) (W_perp y)) • ℓ_raw y from rfl,
        (g y).map_add, add_apply, (g y).map_smul, smul_apply, (g y).map_smul, smul_apply,
        smul_eq_mul, smul_eq_mul, hℓℓ, mul_zero, add_zero]
      change -(f₁ y)⁻¹ * f₁ y = -1; field_simp [hyf1ne]
    have hNn : g y (N_raw y) (N_raw y) = 0 := by
      simp only [N_raw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hℓℓ,
        g.apply_comm y (ℓ_raw y) (W_perp y)]
      have hc : cFun y * g y (W_perp y) (ℓ_raw y) = -1 := by
        change -(f₁ y)⁻¹ * f₁ y = -1; field_simp [hyf1ne]
      linear_combination ((1 / 2 : ℝ) * (cFun y) ^ 2 * g y (W_perp y) (W_perp y) * 2) * hc
    have hNs : g y (N_raw y) (s_raw y) = 0 := by simp [N_raw, hWps, hℓs]
    have hBl : g y (B_raw y) (ℓ_raw y) = 0 := by simp [B_raw, hℓℓ, hNl]
    have hBN : g y (B_raw y) (N_raw y) = 0 := by
      simp [B_raw, hNn, g.apply_comm y (ℓ_raw y) (N_raw y), hNl]
    have hαα : g y (α_raw y) (α_raw y) = 1 := by
      simp only [α_raw, map_smul, smul_apply, smul_eq_mul]
      change (Real.sqrt (f₃ y))⁻¹ * ((Real.sqrt (f₃ y))⁻¹ * f₃ y) = 1
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hyf3pos.le, inv_mul_cancel₀ hyf3pos.ne']
    exact ⟨hss, hαα, hNl, hℓℓ, hNn, hsl,
      (g.apply_comm y (s_raw y) (α_raw y)).trans (by simp [α_raw, P₂, hss]),
      (g.apply_comm y (s_raw y) (N_raw y)).trans hNs,
      (g.apply_comm y (ℓ_raw y) (α_raw y)).trans (by simp [α_raw, P₂, hBl, hsl]),
      by simp [α_raw, P₂, hBN, (g.apply_comm y (s_raw y) (N_raw y)).trans hNs]⟩
  exact ⟨V₂, hx₀V₂, s_raw, ℓ_raw, α_raw, N_raw,
    fun y hy ↦ hs_sm (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1,
    fun y hy ↦ hℓ_sm (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1,
    fun y hy ↦ hα_sm (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1
      (hV₂_cond y hy).2.1 (hV₂_cond y hy).2.2.2.1 (hV₂_cond y hy).2.2.2.2,
    fun y hy ↦ hN_sm (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1
      (hV₂_cond y hy).2.1 (hV₂_cond y hy).2.2.2.1,
    fun _ hy ↦ htet_raw hy,
    fun y hy ↦ ⟨(hsℓ_pt (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1).2.2.2.1,
      (hsℓ_pt (hV₂_cond y hy).1 (hV₂_cond y hy).2.2.1).2.2.2.2⟩⟩

private theorem exists_local_pregeod_tetrad_of_nullForceFree
    (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) (F : SmoothForm I M ℝ 2)
    (hcl : F.IsClosed) (hnull : ∀ x, IsNullEMFieldAt g F x)
    (hff : IsForceFreeEMField g o h4 F)
    (hrank : ∀ x, Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2) (x₀ : M) :
    ∃ (V₂ : Opens M) (_ : x₀ ∈ V₂) (s₀ l₀ α₀ n₀ : Π y : M, TangentSpace I y)
      (_ : ∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% s₀) y)
      (_ : ∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% l₀) y)
      (_ : ∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% α₀) y)
      (_ : ∀ y ∈ V₂.1, ContMDiffAt I I.tangent ∞ (T% n₀) y)
      (l₂ : TVec(I, E, V₂)) (lam₂ : V₂ → ℝ),
      (∀ y : V₂, tangentSpaceOpenEquiv (I := I) y (l₂ y) = l₀ y.1) ∧
      (∀ y ∈ V₂.1,
        g y (s₀ y) (s₀ y) = 1 ∧ g y (α₀ y) (α₀ y) = 1 ∧ g y (n₀ y) (l₀ y) = -1 ∧
        g y (l₀ y) (l₀ y) = 0 ∧ g y (n₀ y) (n₀ y) = 0 ∧ g y (s₀ y) (l₀ y) = 0 ∧
        g y (s₀ y) (α₀ y) = 0 ∧ g y (s₀ y) (n₀ y) = 0 ∧ g y (l₀ y) (α₀ y) = 0 ∧
        g y (α₀ y) (n₀ y) = 0) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ lam₂ ∧
      (∀ y : V₂, (g.restrictOpenTangentSpace V₂).leviCivitaConnection l₂ y (l₂ y) =
        lam₂ y • l₂ y) ∧
      (∀ y ∈ V₂.1, l₀ y ≠ 0 ∧ fieldKernelSubmodule F y = Submodule.span ℝ {l₀ y, s₀ y}) := by
  classical
  obtain ⟨V₂, hx₀V₂, s₀, l₀, α₀, n₀, hs₀_sm, hl₀_sm, hα₀_sm, hn₀_sm, htet_raw, hker_raw⟩ :=
    exists_local_tetrad_of_nullForceFree g hg h4 F hnull hrank x₀
  let g₂ := g.restrictOpenTangentSpace V₂; let o₂ := o.restrict V₂
  let s₂ := mkOpenSec V₂ s₀ hs₀_sm
  let l₂ := mkOpenSec V₂ l₀ hl₀_sm
  let α₂ := mkOpenSec V₂ α₀ hα₀_sm
  let n₂ := mkOpenSec V₂ n₀ hn₀_sm
  have htet₂ : IsNullTetrad g₂ s₂ l₂ α₂ n₂ := (isNullTetrad_iff _ _ _ _ _).mpr fun y ↦ by
    simp only [g₂, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      s₂, l₂, α₂, n₂, mkOpenSec_apply]; exact htet_raw y.1 y.2
  have htet₂' := (isNullTetrad_iff _ _ _ _ _).mp htet₂
  let F₂ : SmoothForm I V₂ ℝ 2 :=
    SmoothForm.mpullback (Subtype.val : V₂ → M) contMDiff_subtype_val F
  have hF₂_cl : F₂.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback
      (Subtype.val : V₂ → M) contMDiff_subtype_val 2 F,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero F).mp hcl, map_zero]
  have hspan₂ : ∀ y : V₂, fieldKernelSubmodule F₂ y = Submodule.span ℝ {l₂ y, s₂ y} := fun y ↦ by
    have hK := congrFun (fieldKernelSubmodule_mpullback_subtype_val F V₂) y
    have hsp := (hker_raw y.1 y.2).2
    ext v; rw [hK, mem_restrictDistribution_iff, hsp,
      Submodule.mem_span_pair, Submodule.mem_span_pair]
    refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, (tangentSpaceOpenEquiv (I := I) y).injective ?_⟩,
      fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩⟩
    · rw [map_add, map_smul, map_smul, show l₂ y = mkOpenSec V₂ l₀ hl₀_sm y from rfl,
        show s₂ y = mkOpenSec V₂ s₀ hs₀_sm y from rfl, mkOpenSec_apply, mkOpenSec_apply, hab]
    · rw [← hab, map_add, map_smul, map_smul, show l₂ y = mkOpenSec V₂ l₀ hl₀_sm y from rfl,
        show s₂ y = mkOpenSec V₂ s₀ hs₀_sm y from rfl, mkOpenSec_apply, mkOpenSec_apply]
  have hrank₂ := finrank_ker_eq_two_of_span_tetrad g₂ htet₂ F₂ hspan₂
  obtain ⟨ψ₂, hψ₂_sm, hψ₂_ne, hF₂_eq⟩ := null_wedge_repr_of_span g₂ h4 htet₂ F₂ hrank₂ hspan₂
  have hcov_s₂ : ∀ y : V₂, g₂ y (g₂.leviCivitaConnection l₂ y (l₂ y)) (s₂ y) = 0 := fun y ↦ by
    have hd := mextDeriv_smul_wedge_flat_vlu g₂ α₂ s₂ l₂ ψ₂ hψ₂_sm (fun z ↦ (htet₂' z).2.1)
      (fun z ↦ (g₂.apply_comm z (α₂ z) (s₂ z)).trans (htet₂' z).2.2.2.2.2.2.1)
      (fun z ↦ (g₂.apply_comm z (α₂ z) (l₂ z)).trans (htet₂' z).2.2.2.2.2.2.2.2.1)
      (fun z ↦ (htet₂' z).2.2.2.2.2.1) (fun z ↦ (htet₂' z).2.2.2.1) F₂ hF₂_eq y
    rw [show mextDeriv F₂.1 y ![s₂ y, l₂ y, α₂ y] = 0 from by
      rw [← TauCeti.mextDerivₗ_apply I 2 F₂,
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero F₂).mp hF₂_cl]; rfl] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (hψ₂_ne y)
  let ε₂ : V₂ → ℝ := fun y ↦ (metricVolumeForm g₂ o₂ h4).1 y ![s₂ y, l₂ y, α₂ y, n₂ y]
  have hε₂_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ε₂ := fun y₀ ↦ by
    have hv := ((metricVolumeForm g₂ o₂ h4).contMDiff.contMDiffAt
      (x := y₀)).continuousAlternatingMap_bundle_apply (b := id)
      (v := ![fun y ↦ s₂ y, fun y ↦ l₂ y, fun y ↦ α₂ y, fun y ↦ n₂ y]) fun i ↦ by
        fin_cases i; exacts [s₂.contMDiff y₀, l₂.contMDiff y₀, α₂.contMDiff y₀, n₂.contMDiff y₀]
    have h := (contMDiffAt_totalSpace_iff.mp hv).2
    simp only [show ∀ z : V₂, (fun i ↦ ![fun y ↦ s₂ y, fun y ↦ l₂ y, fun y ↦ α₂ y,
      fun y ↦ n₂ y] i z) = ![s₂ z, l₂ z, α₂ z, n₂ z] from
      fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl] at h
    simpa [ε₂] using h
  have hε₂_ne : ∀ y : V₂, ε₂ y ≠ 0 := fun y h0 ↦ by
    obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10⟩ := htet₂' y
    have hsq := metricVolumeForm_tetrad_sq g₂ o₂ h4 (s₂ y) (l₂ y) (α₂ y) (n₂ y)
      h1 h2 h3 h4' h5 h6 h7 h8 h9 h10
    change ε₂ y ^ 2 = 1 at hsq; rw [h0] at hsq; norm_num at hsq
  let G₂ : SmoothForm I V₂ ℝ 2 := hodgeStarForm g₂ o₂ h4 (show 2 + 2 = 4 by rfl) F₂
  have hG₂_eq : ∀ y : V₂, G₂.1 y =
      (ψ₂ y * ε₂ y) • (SmoothForm.wedge (flatForm g₂ s₂) (flatForm g₂ l₂)).1 y := fun y ↦ by
    have hstar := congrFun (hodgeStarForm_two_tetrad_wedge g₂ o₂ h4 s₂ l₂ α₂ n₂ htet₂') y
    change (hodgeStarForm g₂ o₂ h4 (show 2 + 2 = 4 by rfl) F₂).1 y = _
    rw [hodgeStarForm_apply, hF₂_eq y, map_smul, ← hodgeStarForm_apply, hstar, smul_smul]
  have hcov_α₂ : ∀ y : V₂, g₂ y (g₂.leviCivitaConnection l₂ y (l₂ y)) (α₂ y) = 0 := fun y ↦ by
    have hff_y := (isForceFreeEMFieldAt_iff g₂ o₂ h4 F₂ y).mp
      ((isForceFreeEMField_iff g₂ o₂ h4 F₂).mp
        (isForceFreeEMField_mpullback_subtype_val g o h4 V₂ F hff) y) (α₂ y)
    rw [hF₂_eq y, ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one] at hff_y
    simp only [flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, (htet₂' y).2.1,
      (htet₂' y).2.2.2.2.2.2.2.2.1] at hff_y
    have hj_l : (emCurrentForm g₂ o₂ h4 F₂).1 y ![l₂ y] = 0 := by
      have hh : ψ₂ y * g₂ y (emCurrentVec g₂ o₂ h4 F₂ y) (l₂ y) = 0 := by
        simpa [g₂.apply_comm y (l₂ y) (emCurrentVec g₂ o₂ h4 F₂ y)] using hff_y
      rw [← g_emCurrentVec_eq g₂ o₂ h4 F₂ y (l₂ y)]
      exact (mul_eq_zero.mp hh).resolve_left (hψ₂_ne y)
    obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10⟩ := htet₂' y
    have htri := (hodgeStarForm_three_tetrad g₂ o₂ h4 (s₂ y) (l₂ y) (α₂ y) (n₂ y)
      h1 h2 h3 h4' h5 h6 h7 h8 h9 h10 (mextDerivₗ I 2 G₂)).2.1
    rw [show (hodgeStarForm g₂ o₂ h4 (show 3 + 1 = 4 by rfl) (mextDerivₗ I 2 G₂)) =
      emCurrentForm g₂ o₂ h4 F₂ from (emCurrentForm_def g₂ o₂ h4 F₂).symm] at htri
    rw [hj_l] at htri
    have hd_als : mextDeriv G₂.1 y ![α₂ y, l₂ y, s₂ y] = 0 := by
      have hsw := ((mextDerivₗ I 2 G₂).1 y).map_swap ![s₂ y, l₂ y, α₂ y]
        (by decide : (0 : Fin 3) ≠ 2)
      rw [show ![s₂ y, l₂ y, α₂ y] ∘ Equiv.swap (0 : Fin 3) 2 = ![α₂ y, l₂ y, s₂ y] from
        funext fun i ↦ by fin_cases i <;> rfl] at hsw
      have htri' : (0 : ℝ) = ε₂ y * (mextDerivₗ I 2 G₂).1 y ![s₂ y, l₂ y, α₂ y] := htri
      have hzero : (mextDerivₗ I 2 G₂).1 y ![s₂ y, l₂ y, α₂ y] = 0 :=
        (mul_eq_zero.mp htri'.symm).resolve_left (hε₂_ne y)
      calc mextDeriv G₂.1 y ![α₂ y, l₂ y, s₂ y]
          = ((mextDerivₗ I 2 G₂).1 y).toAlternatingMap ![α₂ y, l₂ y, s₂ y] := by
              rw [← TauCeti.mextDerivₗ_apply I 2 G₂]; rfl
        _ = -((mextDerivₗ I 2 G₂).1 y).toAlternatingMap ![s₂ y, l₂ y, α₂ y] := hsw
        _ = -0 := congrArg Neg.neg hzero
        _ = 0 := neg_zero
    have hd := mextDeriv_smul_wedge_flat_vlu g₂ s₂ α₂ l₂ (fun z ↦ ψ₂ z * ε₂ z)
      (hψ₂_sm.mul hε₂_sm) (fun z ↦ (htet₂' z).1) (fun z ↦ (htet₂' z).2.2.2.2.2.2.1)
      (fun z ↦ (htet₂' z).2.2.2.2.2.1)
      (fun z ↦ (g₂.apply_comm z (α₂ z) (l₂ z)).trans (htet₂' z).2.2.2.2.2.2.2.2.1)
      (fun z ↦ (htet₂' z).2.2.2.1) G₂ hG₂_eq y
    rw [hd_als] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (hψ₂_ne y) (hε₂_ne y))
  let lam₂ : V₂ → ℝ := fun y ↦ -g₂ y (g₂.leviCivitaConnection l₂ y (l₂ y)) (n₂ y)
  have hlam₂_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam₂ := (contMDiff_g_leviCivita_pair g₂ l₂ l₂ n₂).neg
  have hpregeod₂ : ∀ y : V₂, g₂.leviCivitaConnection l₂ y (l₂ y) = lam₂ y • l₂ y := fun y ↦ by
    have hexp := tetrad_expand g₂ h4 htet₂ y (g₂.leviCivitaConnection l₂ y (l₂ y))
    rw [hcov_s₂ y, hcov_α₂ y,
      g_leviCivita_self_eq_zero_of_const g₂ l₂ (fun z ↦ (htet₂' z).2.2.2.1) y (l₂ y)] at hexp
    simpa [lam₂, neg_smul, sub_eq_add_neg] using hexp
  refine ⟨V₂, hx₀V₂, s₀, l₀, α₀, n₀, hs₀_sm, hl₀_sm, hα₀_sm, hn₀_sm, l₂, lam₂, ?_, htet_raw,
    hlam₂_sm, hpregeod₂, hker_raw⟩
  exact fun y ↦ mkOpenSec_apply V₂ l₀ hl₀_sm y

/-- Converse of Corollary 1: any `IsNullForceFreeSolution` $F$ on a boundaryless 4D Lorentzian
spacetime generates a smooth rank-2 characteristic foliation `fieldSheetFoliationOfSolution g hsol`
with distribution `fieldKernelSubmodule F`, and locally around every point $x_0 \in M$ admits an
open neighborhood $U \ni x_0$ and smooth null tetrad $(s, l, \alpha, n)$ on $U$ making
`restrictDistribution U (fieldKernelSubmodule F)` an `IsNullFieldSheetFoliation`. -/
theorem corollary1_nullFieldSheetFoliation_converse [I.Boundaryless]
    (g : GMet(I, M)) (hg : IsLorentzianMetric 3 g) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) (F : SmoothForm I M ℝ 2)
    (hsol : IsNullForceFreeSolution g o h4 F) :
    (∀ x : M, (fieldSheetFoliationOfSolution g hsol).distribution x = fieldKernelSubmodule F x) ∧
      ∀ x₀ : M, ∃ (U : Opens M) (_ : x₀ ∈ U) (s l α n : TVec(I, E, U)),
        IsNullFieldSheetFoliation (g.restrictOpenTangentSpace U)
          (restrictDistribution U (fieldKernelSubmodule F)) s l α n := by
  classical
  refine ⟨fieldSheetFoliationOfSolution_distribution g hsol, fun x₀ ↦ ?_⟩
  obtain ⟨hcl, hnull, hff, hrank⟩ := (isNullForceFreeSolution_iff g o h4 F).mp hsol
  obtain ⟨V₂, hx₀V₂, s₀, l₀, α₀, n₀, hs₀_sm, hl₀_sm, hα₀_sm, hn₀_sm,
      l₂, lam₂, hl₂_Z, hZ_tet, hlam₂_sm, hpregeod₂, hZ_ker⟩ :=
    exists_local_pregeod_tetrad_of_nullForceFree g hg o h4 F hcl hnull hff hrank x₀
  have hl₂_x₀_ne : l₂ ⟨x₀, hx₀V₂⟩ ≠ 0 := fun h0 ↦ (hZ_ker x₀ hx₀V₂).1 <| by
    have := hl₂_Z ⟨x₀, hx₀V₂⟩; rw [h0, map_zero] at this; exact this.symm
  obtain ⟨T, hx₀W, _⟩ := exists_flowboxTransportChart h4 l₂ hl₂_x₀_ne
  let φ : T.W → ℝ := T.solve (-lam₂) 0
  obtain ⟨hφ_sm, hφ_deriv⟩ := T.solve_smooth_and_deriv hlam₂_sm.neg 0 contDiff_const
  obtain ⟨S, hS_open, hSW⟩ := isOpen_induced_iff.mp T.W.isOpen
  let U : Opens M := ⟨S ∩ V₂.1, hS_open.inter V₂.2⟩
  have hx₀U : x₀ ∈ U := by
    refine ⟨?_, hx₀V₂⟩
    have hx₀' : (⟨x₀, hx₀V₂⟩ : V₂) ∈ (Subtype.val : V₂ → M) ⁻¹' S := by rw [hSW]; exact hx₀W
    exact hx₀'
  let uToV₂ : U → V₂ := fun y ↦ ⟨y.1, y.2.2⟩
  let uToW : U → T.W := fun y ↦ ⟨uToV₂ y, by
    have hy' : uToV₂ y ∈ (Subtype.val : V₂ → M) ⁻¹' S := y.2.1
    rw [hSW] at hy'; exact hy'⟩
  have huToV₂ : ContMDiff I I ∞ uToV₂ :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff V₂ uToV₂).mp contMDiff_subtype_val
  have huToW : ContMDiff I I ∞ uToW :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff T.W uToW).mp huToV₂
  let gU := g.restrictOpenTangentSpace U; let oU := o.restrict U
  have hUV₂ : ∀ y ∈ U.1, y ∈ V₂.1 := fun _ hy ↦ hy.2
  let sU := mkOpenSec U s₀ fun y hy ↦ hs₀_sm y hy.2
  let lRawU := mkOpenSec U l₀ fun y hy ↦ hl₀_sm y hy.2
  let αU := mkOpenSec U α₀ fun y hy ↦ hα₀_sm y hy.2
  let nRawU := mkOpenSec U n₀ fun y hy ↦ hn₀_sm y hy.2
  let φU : U → ℝ := fun y ↦ φ (uToW y)
  have hφU_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ φU := hφ_sm.comp huToW
  let lU : TVec(I, E, U) := ⟨fun y ↦ Real.exp (φU y) • lRawU y,
    ContMDiff.smul_section ((Real.contDiff_exp (n := ∞)).contMDiff.comp hφU_sm) lRawU.contMDiff⟩
  let nU : TVec(I, E, U) := ⟨fun y ↦ Real.exp (-φU y) • nRawU y,
    ContMDiff.smul_section ((Real.contDiff_exp (n := ∞)).contMDiff.comp hφU_sm.neg) nRawU.contMDiff⟩
  have htetU_raw : IsNullTetrad gU sU lRawU αU nRawU := (isNullTetrad_iff _ _ _ _ _).mpr fun y ↦ by
    simp only [gU, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      sU, lRawU, αU, nRawU, mkOpenSec_apply]; exact hZ_tet y.1 y.2.2
  have htetU : IsNullTetrad gU sU lU αU nU := (isNullTetrad_iff _ _ _ _ _).mpr fun y ↦ by
    obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10⟩ := (isNullTetrad_iff _ _ _ _ _).mp htetU_raw y
    have hexp : Real.exp (-φU y) * Real.exp (φU y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_⟩
    · change gU y (Real.exp (-φU y) • nRawU y) (Real.exp (φU y) • lRawU y) = -1
      rw [(gU y).map_smul, smul_apply, (gU y (nRawU y)).map_smul, smul_eq_mul, smul_eq_mul, h3]
      linear_combination -hexp
    · simp [lU, h4']
    · simp [nU, h5]
    · simp [lU, h6]
    · simp [nU, h8]
    · simp [lU, h9]
    · simp [nU, h10]
  have hcovU_lRaw : ∀ x : U,
      gU.leviCivitaConnection lRawU x (lRawU x) = lam₂ (uToV₂ x) • lRawU x := fun x ↦ by
    have hl_eq_U : (lRawU : Π z : U, TangentSpace I z) =
        VectorField.mpullback I I Subtype.val l₀ := funext fun z ↦ by
      simp only [VectorField.mpullback_apply, mfderiv_subtype_val,
        ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
      exact (tangentSpaceOpenEquiv (I := I) z).eq_symm_apply.mpr (mkOpenSec_apply U l₀ _ z)
    have hl_eq_V₂ : (l₂ : Π z : V₂, TangentSpace I z) =
        VectorField.mpullback I I Subtype.val l₀ := funext fun z ↦ by
      simp only [VectorField.mpullback_apply, mfderiv_subtype_val,
        ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
      exact (tangentSpaceOpenEquiv (I := I) z).eq_symm_apply.mpr (hl₂_Z z)
    have hcompat :=
      ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback_eq
        g (U := U) (V := V₂) (gU.isLeviCivitaConnection_leviCivitaConnection)
        ((g.restrictOpenTangentSpace V₂).isLeviCivitaConnection_leviCivitaConnection)
        x.2 (hUV₂ x.1 x.2) ((hl₀_sm x.1 x.2.2).mdifferentiableAt (by simp)) (l₀ x.1)
    rw [← hl_eq_U, ← hl_eq_V₂,
      show (tangentSpaceOpenEquiv (I := I) (⟨x.1, x.2⟩ : U)).symm (l₀ x.1) = lRawU x from
        (tangentSpaceOpenEquiv (I := I) x).symm_apply_eq.mpr (mkOpenSec_apply U l₀ _ x).symm,
      show (tangentSpaceOpenEquiv (I := I) (⟨x.1, hUV₂ x.1 x.2⟩ : V₂)).symm (l₀ x.1) =
          l₂ (uToV₂ x) from
        (tangentSpaceOpenEquiv (I := I) (uToV₂ x)).symm_apply_eq.mpr (hl₂_Z (uToV₂ x)).symm]
      at hcompat
    change tangentSpaceOpenEquiv (I := I) x (gU.leviCivitaConnection lRawU x (lRawU x)) =
      tangentSpaceOpenEquiv (I := I) (uToV₂ x)
        ((g.restrictOpenTangentSpace V₂).leviCivitaConnection l₂ (uToV₂ x) (l₂ (uToV₂ x)))
      at hcompat
    rw [hpregeod₂ (uToV₂ x), map_smul, hl₂_Z (uToV₂ x)] at hcompat
    apply (tangentSpaceOpenEquiv (I := I) x).injective
    rw [hcompat, map_smul, show lRawU x = mkOpenSec U l₀ _ x from rfl, mkOpenSec_apply]
  have hderiv_φU : ∀ x : U, mvfderiv I φU x (lRawU x) = -lam₂ (uToV₂ x) := fun x ↦ by
    have hpush : mfderiv I I uToW x (lRawU x) =
        VectorField.mpullback I I Subtype.val l₂ (uToW x) := by
      have h1 : mfderiv I I (Subtype.val : V₂ → M) (uToV₂ x)
          (mfderiv I I (Subtype.val : T.W → V₂) (uToW x) (mfderiv I I uToW x (lRawU x))) =
          l₀ x.1 := by
        have ha : mfderiv I I (Subtype.val : T.W → V₂) (uToW x) (mfderiv I I uToW x (lRawU x)) =
            mfderiv I I uToV₂ x (lRawU x) := by
          rw [← ContinuousLinearMap.comp_apply,
            ← mfderiv_comp (f := uToW) (g := (Subtype.val : T.W → V₂)) x
              ((contMDiff_subtype_val : ContMDiff I I ∞ (Subtype.val : T.W → V₂)).mdifferentiableAt
                (by simp))
              (huToW.mdifferentiableAt (by simp))]
          rfl
        rw [ha, ← ContinuousLinearMap.comp_apply,
          ← mfderiv_comp (f := uToV₂) (g := (Subtype.val : V₂ → M)) x
            ((contMDiff_subtype_val : ContMDiff I I ∞ (Subtype.val : V₂ → M)).mdifferentiableAt
              (by simp))
            (huToV₂.mdifferentiableAt (by simp))]
        change mfderiv I I (Subtype.val : U → M) x (lRawU x) = _
        rw [mfderiv_subtype_val]; exact mkOpenSec_apply U l₀ _ x
      have h2 : mfderiv I I (Subtype.val : V₂ → M) (uToV₂ x) (mfderiv I I (Subtype.val : T.W → V₂)
          (uToW x) (VectorField.mpullback I I Subtype.val l₂ (uToW x))) = l₀ x.1 := by
        simp only [VectorField.mpullback_apply, mfderiv_subtype_val,
          ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        exact hl₂_Z (uToV₂ x)
      exact
        (show Function.Injective (mfderiv I I (Subtype.val : T.W → V₂) (uToW x)) by
          rw [mfderiv_subtype_val]; exact (tangentSpaceOpenEquiv (I := I) (uToW x)).injective)
        ((show Function.Injective (mfderiv I I (Subtype.val : V₂ → M) (uToV₂ x)) by
          rw [mfderiv_subtype_val]; exact (tangentSpaceOpenEquiv (I := I) (uToV₂ x)).injective)
          (h1.trans h2.symm))
    have hcomp : mfderiv I 𝓘(ℝ, ℝ) φU x (lRawU x) =
        mfderiv I 𝓘(ℝ, ℝ) φ (uToW x) (mfderiv I I uToW x (lRawU x)) := by
      have hφ' : MDiffAt φ (uToW x) := (hφ_sm.mdifferentiable (by simp)).mdifferentiableAt
      change mfderiv I 𝓘(ℝ, ℝ) (φ ∘ uToW) x (lRawU x) = _
      rw [mfderiv_comp x hφ' (huToW.mdifferentiable (by simp)).mdifferentiableAt,
        ContinuousLinearMap.comp_apply]
    change mfderiv I 𝓘(ℝ, ℝ) φU x (lRawU x) = _; rw [hcomp, hpush]; exact hφ_deriv (uToW x)
  have hgeodU : IsNullGeodesicField gU lU := (isNullGeodesicField_iff gU lU).mpr fun x ↦ by
    refine ⟨(isNullTetrad_iff _ _ _ _ _).mp htetU x |>.2.2.2.1, fun h0 ↦ ?_, ?_⟩
    · have hl0 : lRawU x = 0 := smul_eq_zero.mp h0 |>.resolve_left (Real.exp_ne_zero _)
      have heq : l₀ x.1 = 0 := by
        have := mkOpenSec_apply U l₀ (fun y hy ↦ hl₀_sm y hy.2) x
        rw [show mkOpenSec U l₀ _ = lRawU from rfl, hl0, map_zero] at this; exact this.symm
      exact (hZ_ker x.1 x.2.2).1 heq
    · have hleib := gU.leviCivitaConnection.covariantDerivative_smul_section_apply
        (f := fun y : U ↦ Real.exp (φU y)) (σ := (lRawU : Π y : U, TangentSpace I y))
        (((Real.contDiff_exp (n := ∞)).contMDiff.comp hφU_sm).mdifferentiable (by simp) x)
        (lRawU.contMDiff.mdifferentiable (by simp) x) (lRawU x)
      have hexp_d : (d% (fun y : U ↦ Real.exp (φU y)) x (lRawU x)) =
          Real.exp (φU x) * (-lam₂ (uToV₂ x)) := by
        change mvfderiv I (Real.exp ∘ φU) x (lRawU x) = _
        rw [mvfderiv_scalar_comp (hφU_sm.mdifferentiable (by simp)).mdifferentiableAt
          Real.differentiableAt_exp, smul_apply, Real.deriv_exp, smul_eq_mul, hderiv_φU x]
      have hlU_cov_raw : gU.leviCivitaConnection lU x (lRawU x) = 0 := by
        change gU.leviCivitaConnection ((fun y : U ↦ Real.exp (φU y)) •
          (lRawU : Π y : U, TangentSpace I y)) x (lRawU x) = 0
        rw [hleib, hcovU_lRaw x, hexp_d, smul_smul]; module
      change gU.leviCivitaConnection lU x (Real.exp (φU x) • lRawU x) = 0
      rw [map_smul, hlU_cov_raw, smul_zero]
  let FU : SmoothForm I U ℝ 2 :=
    SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val F
  have hK_eq_U := (fieldKernelSubmodule_mpullback_subtype_val F U).symm
  have hspanU : ∀ x : U, fieldKernelSubmodule FU x = Submodule.span ℝ {lU x, sU x} := fun x ↦ by
    rw [← hK_eq_U]; have hsp := (hZ_ker x.1 x.2.2).2
    ext v; rw [mem_restrictDistribution_iff, hsp, Submodule.mem_span_pair, Submodule.mem_span_pair]
    have hlU_app : lU x = Real.exp (φU x) • lRawU x := rfl
    refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a * Real.exp (-φU x), b,
      (tangentSpaceOpenEquiv (I := I) x).injective ?_⟩, fun ⟨a, b, hab⟩ ↦
      ⟨a * Real.exp (φU x), b, ?_⟩⟩
    · rw [map_add, map_smul, hlU_app, map_smul, smul_smul,
        show lRawU x = mkOpenSec U l₀ _ x from rfl, mkOpenSec_apply,
        map_smul, show sU x = mkOpenSec U s₀ _ x from rfl, mkOpenSec_apply,
        ← hab, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · rw [← hab, map_add, map_smul, map_smul, hlU_app, map_smul,
        show lRawU x = mkOpenSec U l₀ _ x from rfl, mkOpenSec_apply,
        show sU x = mkOpenSec U s₀ _ x from rfl, mkOpenSec_apply, smul_smul, mul_comm a]
  have hrankU := finrank_ker_eq_two_of_span_tetrad gU htetU FU hspanU
  obtain ⟨ψU, hψU_sm, hψU_ne, hFU_eq⟩ := null_wedge_repr_of_span gU h4 htetU FU hrankU hspanU
  have hFU_cl : FU.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero,
      SmoothForm.mextDerivₗ_mpullback (Subtype.val : U → M) contMDiff_subtype_val 2 F,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero F).mp hcl, map_zero]
  have hFU_ff : IsForceFreeEMField gU oU h4 FU :=
    isForceFreeEMField_mpullback_subtype_val g o h4 U F hff
  refine ⟨U, hx₀U, sU, lU, αU, nU, ?_⟩; rw [hK_eq_U]
  exact isNullFieldSheetFoliation_of_wedge_solution gU oU h4 htetU hgeodU ψU hψU_sm hψU_ne FU
    hFU_eq hFU_cl hFU_ff

omit [FiniteDimensional ℝ E] in
/-- Smooth transverse combination $\hat s = A s + B \alpha$. -/
def rotatedSpanField (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) : TVec(I, E, M) :=
  ⟨fun x ↦ A x • s x + B x • α x,
    (ContMDiff.smul_section hA s.contMDiff).add_section (ContMDiff.smul_section hB α.contMDiff)⟩
omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem rotatedSpanField_apply (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) (x : M) :
    rotatedSpanField s α A B hA hB x = A x • s x + B x • α x := by rfl
omit [FiniteDimensional ℝ E] in
/-- Smooth orthogonal transverse companion $\hat\alpha = -B s + A \alpha$. -/
def orthogonalSpanField (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) : TVec(I, E, M) :=
  ⟨fun x ↦ (-B x) • s x + A x • α x,
    (ContMDiff.smul_section hB.neg s.contMDiff).add_section (ContMDiff.smul_section hA α.contMDiff)⟩
omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem orthogonalSpanField_apply (s α : TVec(I, E, M)) (A B : M → ℝ)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) (x : M) :
    orthogonalSpanField s α A B hA hB x = (-B x) • s x + A x • α x := by rfl

/-- Widening of null field sheet foliations under uniform equipartition: if $(s, l, \alpha, n)$ is
adapted to a null field sheet foliation $D$ admitting uniform equipartition and $A^2 + B^2 = 1$
everywhere with $\hat D_x = \mathrm{span}_{\mathbb{R}}\{l_x, A(x) s_x + B(x) \alpha_x\}$
involutive, then $(\hat s, l, \hat\alpha, n)$ is a null field sheet foliation frame for $\hat D$
and also admits uniform equipartition. -/
theorem theorem2_hatsoltheo (g : GMet(I, M))
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (hunif : AdmitsUniformEquipartition g l s α)
    (A B : M → ℝ) (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hunit : ∀ x : M, A x ^ 2 + B x ^ 2 = 1) {Dhat : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hDhat : ∀ x : M, Dhat x = Submodule.span ℝ {l x, rotatedSpanField s α A B hA hB x})
    (hinv : IsInvolutiveDistribution I Dhat) :
    IsNullFieldSheetFoliation g Dhat
        (rotatedSpanField s α A B hA hB) l (orthogonalSpanField s α A B hA hB) n ∧
      AdmitsUniformEquipartition g l
        (rotatedSpanField s α A B hA hB) (orthogonalSpanField s α A B hA hB) := by
  obtain ⟨hframe, _⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  obtain ⟨heq, hcross⟩ := (admitsUniformEquipartition_iff g l s α).mp hunif
  let sh := rotatedSpanField s α A B hA hB; let ah := orthogonalSpanField s α A B hA hB
  have htet_hat : IsNullTetrad g sh l ah n := (isNullTetrad_iff g sh l ah n).mpr fun x ↦
    isNullTetradAt_orthoRotation g (s x) (l x) (α x) (n x)
      ((isNullTetrad_iff g s l α n).mp htet x) (hunit x)
  have heq_hat : AdmitsEquipartition g l sh ah := (admitsEquipartition_iff g l sh ah).mpr fun x ↦ by
    rw [rotatedSpanField_apply, orthogonalSpanField_apply,
      cov_diag_linear_comb g l s α x (A x) (B x), cov_diag_linear_comb g l s α x (-B x) (A x),
      ((admitsEquipartition_iff g l s α).mp heq) x, hcross x]; ring
  have hunif_hat : AdmitsUniformEquipartition g l sh ah := by
    rw [admitsUniformEquipartition_iff]; refine ⟨heq_hat, fun x ↦ ?_⟩
    rw [rotatedSpanField_apply, orthogonalSpanField_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linear_combination (A x ^ 2 - B x ^ 2) * (hcross x) -
      (2 * A x * B x) * (((admitsEquipartition_iff g l s α).mp heq) x)
  exact ⟨(isNullFieldSheetFoliation_iff g Dhat sh l ah n).mpr
    ⟨(isFoliationAdaptedFrame_iff g Dhat sh l ah n).mpr ⟨htet_hat, hgeod, hDhat, hinv⟩, heq_hat⟩,
    hunif_hat⟩

/-- Smooth rank-2 null foliation `TauCeti.Foliation I ∞ M 2` induced by the widened distribution
$\hat D = \mathrm{span}_{\mathbb{R}}\{l, A s + B \alpha\}$ under uniform equipartition. -/
theorem theorem2_hatsoltheo_foliation (g : GMet(I, M))
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {s l α n : TVec(I, E, M)}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (hunif : AdmitsUniformEquipartition g l s α)
    (A B : M → ℝ) (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B)
    (hunit : ∀ x : M, A x ^ 2 + B x ^ 2 = 1) {Dhat : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hDhat : ∀ x : M, Dhat x = Submodule.span ℝ {l x, rotatedSpanField s α A B hA hB x})
    (hinv : IsInvolutiveDistribution I Dhat) :
    let hframe_hat := ((isNullFieldSheetFoliation_iff g Dhat
      (rotatedSpanField s α A B hA hB) l (orthogonalSpanField s α A B hA hB) n).mp
      (theorem2_hatsoltheo g hfs hunif A B hA hB hunit hDhat hinv).1).1
    IsNullFoliation g (foliationOfAdaptedFrame g hframe_hat) ∧
      (∀ x : M, (foliationOfAdaptedFrame g hframe_hat).distribution x = Dhat x) := by
  intro hframe_hat
  exact ⟨isNullFoliation_foliationOfAdaptedFrame g hframe_hat,
    foliationOfAdaptedFrame_distribution g hframe_hat⟩
end PreviousResultsTheorems
end Papers.arxiv_2603_14046
end

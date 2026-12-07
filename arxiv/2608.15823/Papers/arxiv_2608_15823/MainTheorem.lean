module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Reza Haj Saeedi Sadegh, Jody Trout,
   "Fredholm Δ-Filtrations of Fredholm Groups", arXiv:2608.15823,
   https://arxiv.org/abs/2608.15823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import PaperLib.Analysis.Fredholm.PalaisSvarc
public import PaperLib.Analysis.Fredholm.PerturbationClass
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2608_15823.BasisApproximation
public import Papers.arxiv_2608_15823.ErrataCounterexample
public import Papers.arxiv_2608_15823.FredholmFiltration
public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Fredholm.Inessential
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.ApproximationProperty.CompactOperator

/-!
# Main Theorems: Fredholm Δ-Filtrations of Fredholm Groups

This module completes the formalization of `arXiv:2608.15823` (*Fredholm Δ-Filtrations of
Fredholm Groups*, Ahmad Reza Haj Saeedi Sadegh and Jody Trout):

1. **Fredholm groups, Schatten abbreviations, and subgroup filtrations** (`schattenFredholmGroup`,
   `subspaceComplGLSubgroup`, `subspaceComplGLEquivUnits`, `subspaceComplGLSubgroup_le_finiteRank`,
   `finiteRank_le_perturbationClass`, `finiteGLSubgroupEquivUnits`, `finiteGLSubgroup_chain_units`).
2. **Approximation property, matricial perturbation classes, and Proposition 4**:
   the approximation-property remark for $\mathcal{K}(\mathcal{E})$,
   $\mathcal{S}(\mathcal{E})$, and $\mathcal{I}(\mathcal{E})$
   (`compact_dense_finiteRank_of_isMatricial`,
   `not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`,
   `not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`,
   `compact_isMatricial_of_superset_isMatricial`,
   `not_isMatricial_strictlySingular_of_not_isMatricial_compact`,
   `not_isMatricial_inessential_of_not_isMatricial_compact`),
   bridging of `IsShrinking` with `SchauderBasis.IsShrinking` (`isShrinking_iff_tauCeti`), shrinking
   of the standard unit bases of $c_0$ (`stdC0Basis_isShrinking`) and $\ell^q$ for $1 < q < \infty$
   (`stdLqBasis_isShrinking`), Proposition 4(a) (`compact_isMatricial_of_isShrinking`), and
   Proposition 4(b) (`schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial`).
3. **Generalized Palais–Švarc Lemma, Main Theorem, and Corollaries**:
   Lemma 6 (`generalized_palais_svarc`, `generalized_palais_svarc_banach`, via
   `PaperLib.Analysis.Fredholm.PalaisSvarc`), Theorem 7
   (`fredholmDeltaFiltrationWith_of_natFlag`, `fredholmDeltaFiltration_of_natFlag`,
   `fredholmDeltaFiltration_of_isMatricial`), Corollary 8
   (`fredholmDeltaFiltration_compact_of_isShrinking`), and Corollary 9
   (`fredholmDeltaFiltration_schatten_of_hilbertBasis`, `fredholmDeltaFiltration_schatten`).
4. **Concrete intended-domain non-vacuity and sharpness witnesses**:
   `realL2_compact_fredholmDeltaFiltration`, `realL2_schatten_fredholmDeltaFiltration`, and
   `realL2_strict_chain` on $\ell^2(\mathbb{N}, \mathbb{R})$ (`RealL2`).

## Main declarations

* `Papers.arxiv_2608_15823.schattenFredholmGroup`
* `Papers.arxiv_2608_15823.subspaceComplGLSubgroup`,
  `Papers.arxiv_2608_15823.subspaceComplGLEquivUnits`,
  `Papers.arxiv_2608_15823.finiteGLSubgroupEquivUnits`,
  `Papers.arxiv_2608_15823.finiteGLSubgroup_chain_units`
* `Papers.arxiv_2608_15823.compact_dense_finiteRank_of_isMatricial`,
  `not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`,
  `not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`,
  `Papers.arxiv_2608_15823.compact_isMatricial_of_superset_isMatricial`,
  `Papers.arxiv_2608_15823.not_isMatricial_strictlySingular_of_not_isMatricial_compact`,
  `Papers.arxiv_2608_15823.not_isMatricial_inessential_of_not_isMatricial_compact`,
  `Papers.arxiv_2608_15823.stdC0Basis_isShrinking`,
  `Papers.arxiv_2608_15823.stdLqBasis_isShrinking`
* `Papers.arxiv_2608_15823.compact_isMatricial_of_isShrinking`,
  `Papers.arxiv_2608_15823.schatten_isMatricial_of_hilbertBasis`,
  `Papers.arxiv_2608_15823.schatten_isMatricial`
* `Papers.arxiv_2608_15823.generalized_palais_svarc`,
  `Papers.arxiv_2608_15823.fredholmDeltaFiltrationWith_of_natFlag`,
  `Papers.arxiv_2608_15823.fredholmDeltaFiltration_of_isMatricial`,
  `Papers.arxiv_2608_15823.fredholmDeltaFiltration_compact_of_isShrinking`,
  `Papers.arxiv_2608_15823.fredholmDeltaFiltration_schatten_of_hilbertBasis`
* `Papers.arxiv_2608_15823.realL2_compact_fredholmDeltaFiltration`,
  `Papers.arxiv_2608_15823.realL2_schatten_fredholmDeltaFiltration`

## Source correspondence

Corresponds to `revised.main.tex` (`arXiv:2608.15823`):
* Lines 130–132: `schattenFredholmGroup`.
* Lines 151–153: `compact_dense_finiteRank_of_isMatricial`,
  `not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank`,
  `not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`,
  `compact_isMatricial_of_superset_isMatricial`,
  `not_isMatricial_strictlySingular_of_not_isMatricial_compact`,
  `not_isMatricial_inessential_of_not_isMatricial_compact`,
  `stdC0Basis_isShrinking`, `stdLqBasis_isShrinking`.
* Lines 155–158 (Proposition 4): `compact_isMatricial_of_isShrinking`,
  `schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial`.
* Lines 192–196: `subspaceComplGLSubgroup`, `subspaceComplGLEquivUnits`,
  `subspaceComplGLSubgroup_le_finiteRank`, `finiteRank_le_perturbationClass`,
  `finiteGLSubgroupEquivUnits`, `finiteGLSubgroup_chain_units`.
* Line 200 (Lemma 6, Generalized Palais–Švarc Lemma): `generalized_palais_svarc`,
  `generalized_palais_svarc_banach`, `generalized_palais_svarc_normed`.
* Line 204 (Main Theorem / Theorem 7): `fredholmDeltaFiltrationWith_of_natFlag`,
  `fredholmDeltaFiltration_of_natFlag`, `fredholmDeltaFiltration_of_isMatricial`.
* Line 211 (Corollary 8): `fredholmDeltaFiltration_compact_of_isShrinking`.
* Line 215 (Corollary 9): `fredholmDeltaFiltration_schatten_of_hilbertBasis`,
  `fredholmDeltaFiltration_schatten`.

## Formalization notes

At `revised.main.tex:151`, the manuscript remarks that if $\mathcal{E}$ lacks the approximation
property then $\mathcal{K}(\mathcal{E})$, $\mathcal{S}(\mathcal{E})$, and
$\mathcal{I}(\mathcal{E})$ are not matricial. Because Grothendieck's approximation property
(`TauCeti.HasApproximationProperty`) characterizes finite-rank approximation of compact operators
across all domain Banach spaces `F →L[ℝ] E` whereas matriciality constrains compact
endomorphisms `E →L[ℝ] E`,
`not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank` proves
non-matriciality from existence of a compact endomorphism outside the norm-closure of finite-rank
endomorphisms (which implies `¬ TauCeti.HasApproximationProperty ℝ E` via
`not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank`).

Proposition 4(b) (`schatten_isMatricial_of_hilbertBasis`, `schatten_isMatricial`) and Corollary 9
hold as stated and are proved via finite-rank Schatten density rather than the flawed Schatten tail
identity claimed at `revised.main.tex:168-174` (refuted for all `1 ≤ q < ∞` with `q ≠ 2` in
`ErrataCounterexample.lean`). All sections, Lemma 6, Theorem 7, Corollaries 8–9, and the concrete
basis and `RealL2` witness results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped BigOperators ContinuousMap ENNReal Manifold ContDiff ZeroAtInfty

namespace Papers.arxiv_2608_15823

open ContinuousLinearMap (DeltaFlag NatFlag NormedPerturbationClass PerturbationClass
  BanachPerturbationClass sqDimSeq compactBanachPerturbationClass schattenBanachPerturbationClass
  finiteRankPerturbationClass strictlySingularBanachPerturbationClass
  inessentialBanachPerturbationClass)

/-! ### Section 1: Fredholm Groups and Subgroup Filtrations -/

section FredholmGroupsAndSubgroups

/-- The Schatten Fredholm group `GL_q(E) = GL_{P_q}(E)` for `1 ≤ q < ∞` on a real Hilbert space
`E` (`revised.main.tex:132`). -/
abbrev schattenFredholmGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (q : ℝ) (hq : 1 ≤ q) : Type _ :=
  (schattenBanachPerturbationClass ℝ E q hq).FredholmGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Given complementary closed subspaces `E₀` and `F₀` of `E`, the subgroup `GL(E, E₀, F₀)` of
`GL(E) = (E →L[ℝ] E)ˣ` consisting of operators preserving `E₀` and acting as the identity on
`F₀` (`revised.main.tex:192`). -/
def subspaceComplGLSubgroup (E₀ F₀ : Submodule ℝ E) (hcompl : IsCompl E₀ F₀) :
    Subgroup (E →L[ℝ] E)ˣ where
  carrier := {u : (E →L[ℝ] E)ˣ |
    (∀ x ∈ E₀, (u : E →L[ℝ] E) x ∈ E₀) ∧ (∀ y ∈ F₀, (u : E →L[ℝ] E) y = y)}
  one_mem' := ⟨fun _ hx ↦ hx, fun _ _ ↦ rfl⟩
  mul_mem' {u v} hu hv :=
    ⟨fun x hx ↦ by
      change (u : E →L[ℝ] E) ((v : E →L[ℝ] E) x) ∈ E₀
      exact hu.1 _ (hv.1 x hx),
     fun y hy ↦ by
      change (u : E →L[ℝ] E) ((v : E →L[ℝ] E) y) = y
      rw [hv.2 y hy, hu.2 y hy]⟩
  inv_mem' {u} hu := by
    have hinv_y : ∀ y ∈ F₀, ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y = y := fun y hy ↦ by
      have hy' : (u : E →L[ℝ] E) y = y := hu.2 y hy
      calc ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y
          = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) y) := by rw [hy']
        _ = y := congrArg (fun f : E →L[ℝ] E ↦ f y) u.inv_mul
    refine ⟨fun x hx ↦ ?_, hinv_y⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (hcompl.codisjoint.eq_top ▸ (Submodule.mem_top :
        ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x ∈ ⊤))
    have hux : (u : E →L[ℝ] E) (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x) = x :=
      congrArg (fun f : E →L[ℝ] E ↦ f x) u.mul_inv
    have hsum : (u : E →L[ℝ] E) a + b = x := by
      have h1 : (u : E →L[ℝ] E) (a + b) = (u : E →L[ℝ] E) a + (u : E →L[ℝ] E) b := map_add _ a b
      rw [hab, hux, hu.2 b hb] at h1
      exact h1.symm
    have hbE0 : b ∈ E₀ := by
      have hsub : x - (u : E →L[ℝ] E) a = b := by rw [← hsum]; abel
      rw [← hsub]
      exact E₀.sub_mem hx (hu.1 a ha)
    have hb0 : b = 0 := hcompl.disjoint.le_bot ⟨hbE0, hb⟩
    rw [← hab, hb0, add_zero]
    exact ha

theorem mem_subspaceComplGLSubgroup_iff (E₀ F₀ : Submodule ℝ E) (hcompl : IsCompl E₀ F₀)
    (u : (E →L[ℝ] E)ˣ) :
    u ∈ subspaceComplGLSubgroup E₀ F₀ hcompl ↔
      (∀ x ∈ E₀, (u : E →L[ℝ] E) x ∈ E₀) ∧ (∀ y ∈ F₀, (u : E →L[ℝ] E) y = y) := by
  rfl

private def extendComplCLM {E₀ F₀ : Submodule ℝ E} (hcompl : Submodule.IsTopCompl E₀ F₀)
    (a : E₀ →L[ℝ] E₀) : E →L[ℝ] E :=
  E₀.subtypeL.comp (a.comp (E₀.projectionOntoL F₀ hcompl)) +
    (1 - E₀.projectionL F₀ hcompl)

private lemma extendComplCLM_apply_left {E₀ F₀ : Submodule ℝ E}
    (hcompl : Submodule.IsTopCompl E₀ F₀) (a : E₀ →L[ℝ] E₀) {x : E} (hx : x ∈ E₀) :
    extendComplCLM hcompl a x = (a ⟨x, hx⟩ : E) := by
  simp only [extendComplCLM, add_apply, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  rw [Submodule.projectionOntoL_apply_left hcompl ⟨x, hx⟩,
    Submodule.projectionL_apply_left hcompl ⟨x, hx⟩, sub_self, add_zero]
  rfl

private lemma extendComplCLM_apply_right {E₀ F₀ : Submodule ℝ E}
    (hcompl : Submodule.IsTopCompl E₀ F₀) (a : E₀ →L[ℝ] E₀) {y : E} (hy : y ∈ F₀) :
    extendComplCLM hcompl a y = y := by
  simp only [extendComplCLM, add_apply, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  rw [Submodule.projectionOntoL_apply_right hcompl ⟨y, hy⟩, map_zero, map_zero,
    Submodule.projectionL_apply_right hcompl ⟨y, hy⟩, sub_zero, zero_add]

private lemma extendComplCLM_one {E₀ F₀ : Submodule ℝ E}
    (hcompl : Submodule.IsTopCompl E₀ F₀) :
    extendComplCLM hcompl 1 = 1 := by
  ext x
  have h1 : E₀.projectionL F₀ hcompl x ∈ E₀ := Submodule.projectionL_apply_mem hcompl x
  have h2 : x - E₀.projectionL F₀ hcompl x ∈ F₀ := by
    have hEq := (Submodule.projectionL_eq_self_sub_projectionL hcompl x).symm
    rw [hEq]
    exact Submodule.projectionL_apply_mem hcompl.symm x
  have hdec : x = E₀.projectionL F₀ hcompl x + (x - E₀.projectionL F₀ hcompl x) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hdec, map_add]
  rw [extendComplCLM_apply_left hcompl 1 h1, extendComplCLM_apply_right hcompl 1 h2]
  change (E₀.projectionL F₀ hcompl x : E) + (x - E₀.projectionL F₀ hcompl x) = x
  abel

private lemma extendComplCLM_comp {E₀ F₀ : Submodule ℝ E}
    (hcompl : Submodule.IsTopCompl E₀ F₀) (a b : E₀ →L[ℝ] E₀) :
    extendComplCLM hcompl (a.comp b) =
      (extendComplCLM hcompl a).comp (extendComplCLM hcompl b) := by
  ext x
  have h1 : E₀.projectionL F₀ hcompl x ∈ E₀ := Submodule.projectionL_apply_mem hcompl x
  have h2 : x - E₀.projectionL F₀ hcompl x ∈ F₀ := by
    have hEq := (Submodule.projectionL_eq_self_sub_projectionL hcompl x).symm
    rw [hEq]
    exact Submodule.projectionL_apply_mem hcompl.symm x
  have hdec : x = E₀.projectionL F₀ hcompl x + (x - E₀.projectionL F₀ hcompl x) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hdec, map_add]
  conv_rhs => rw [ContinuousLinearMap.comp_apply]; arg 2; rw [hdec, map_add]
  rw [extendComplCLM_apply_left hcompl (a.comp b) h1,
    extendComplCLM_apply_right hcompl (a.comp b) h2,
    extendComplCLM_apply_left hcompl b h1, extendComplCLM_apply_right hcompl b h2,
    map_add, extendComplCLM_apply_left hcompl a (b ⟨_, h1⟩).2,
    extendComplCLM_apply_right hcompl a h2]
  rfl

private def extendComplMonoidHom {E₀ F₀ : Submodule ℝ E} (hcompl : Submodule.IsTopCompl E₀ F₀) :
    (E₀ →L[ℝ] E₀) →* (E →L[ℝ] E) where
  toFun := extendComplCLM hcompl
  map_one' := extendComplCLM_one hcompl
  map_mul' a b := extendComplCLM_comp hcompl a b

/-- Canonical group isomorphism `GL(E₀) ≃* GL(E, E₀, F₀)` extending each invertible operator on
`E₀` by the identity on the topological complement `F₀` (`revised.main.tex:192`). -/
def subspaceComplGLEquivUnits {E₀ F₀ : Submodule ℝ E} (hcompl : Submodule.IsTopCompl E₀ F₀) :
    (E₀ →L[ℝ] E₀)ˣ ≃* subspaceComplGLSubgroup E₀ F₀ hcompl.isCompl where
  toFun g :=
    ⟨Units.map (extendComplMonoidHom hcompl) g, by
      rw [mem_subspaceComplGLSubgroup_iff]
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · change extendComplCLM hcompl (g : E₀ →L[ℝ] E₀) x ∈ E₀
        rw [extendComplCLM_apply_left hcompl _ hx]
        exact ((g : E₀ →L[ℝ] E₀) ⟨x, hx⟩).2
      · change extendComplCLM hcompl (g : E₀ →L[ℝ] E₀) y = y
        exact extendComplCLM_apply_right hcompl _ hy⟩
  invFun u :=
    let res : ∀ (v : (E →L[ℝ] E)ˣ), (∀ x ∈ E₀, (v : E →L[ℝ] E) x ∈ E₀) → (E₀ →L[ℝ] E₀) :=
      fun v hv ↦ ((v : E →L[ℝ] E).comp E₀.subtypeL).codRestrict E₀ fun x ↦ hv x.1 x.2
    { val := res u.1 u.2.1
      inv := res u.1⁻¹ ((subspaceComplGLSubgroup E₀ F₀ hcompl.isCompl).inv_mem u.2).1
      val_inv := by
        ext ⟨x, hx⟩
        exact congrArg (fun f : E →L[ℝ] E ↦ f x) u.1.mul_inv
      inv_val := by
        ext ⟨x, hx⟩
        exact congrArg (fun f : E →L[ℝ] E ↦ f x) u.1.inv_mul }
  map_mul' g₁ g₂ := Subtype.ext (map_mul (Units.map (extendComplMonoidHom hcompl)) g₁ g₂)
  left_inv g := by
    ext ⟨x, hx⟩
    change ((extendComplCLM hcompl (g : E₀ →L[ℝ] E₀) x) : E) = ((g : E₀ →L[ℝ] E₀) ⟨x, hx⟩ : E)
    rw [extendComplCLM_apply_left hcompl _ hx]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext x
    have h1 : E₀.projectionL F₀ hcompl x ∈ E₀ := Submodule.projectionL_apply_mem hcompl x
    have h2 : x - E₀.projectionL F₀ hcompl x ∈ F₀ := by
      have hEq := (Submodule.projectionL_eq_self_sub_projectionL hcompl x).symm
      rw [hEq]
      exact Submodule.projectionL_apply_mem hcompl.symm x
    have hdec : x = E₀.projectionL F₀ hcompl x + (x - E₀.projectionL F₀ hcompl x) :=
      (add_sub_cancel _ _).symm
    conv_lhs => rw [hdec]
    conv_rhs => rw [hdec]
    change extendComplCLM hcompl _
        (E₀.projectionL F₀ hcompl x + (x - E₀.projectionL F₀ hcompl x)) =
      (u.1 : E →L[ℝ] E) (E₀.projectionL F₀ hcompl x + (x - E₀.projectionL F₀ hcompl x))
    rw [map_add, map_add, extendComplCLM_apply_left hcompl _ h1,
      extendComplCLM_apply_right hcompl _ h2, u.2.2 _ h2]
    rfl

/-- If `E₀` is finite-dimensional, then `GL(E, E₀, F₀) ⊆ GL_F(E)` (`revised.main.tex:192`). -/
theorem subspaceComplGLSubgroup_le_finiteRank {E₀ F₀ : Submodule ℝ E}
    (hcompl : IsCompl E₀ F₀) [FiniteDimensional ℝ E₀] :
    subspaceComplGLSubgroup E₀ F₀ hcompl ≤ (finiteRankPerturbationClass ℝ E).fredholmSubgroup := by
  intro u hu
  rw [PerturbationClass.mem_fredholmSubgroup_iff,
    ContinuousLinearMap.mem_finiteRankPerturbationClass_iff, LinearMap.hasFiniteRange_iff_range]
  have hle : ((u : E →L[ℝ] E) - 1 : E →ₗ[ℝ] E).range ≤ E₀ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (hcompl.codisjoint.eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
    change (u : E →L[ℝ] E) x - x ∈ E₀
    rw [← hab, map_add, hu.2 b hb]
    have hEq : (u : E →L[ℝ] E) a + b - (a + b) = (u : E →L[ℝ] E) a - a := by abel
    rw [hEq]
    exact E₀.sub_mem (hu.1 a ha) ha
  exact (Module.Finite.iff_fg).1
    (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

/-- For any perturbation class `P`, `GL_F(E) ⊆ GL_P(E)` (`revised.main.tex:192`). -/
theorem finiteRank_le_perturbationClass (P : PerturbationClass ℝ E) :
    (finiteRankPerturbationClass ℝ E).fredholmSubgroup ≤ P.fredholmSubgroup := by
  intro u hu
  rw [PerturbationClass.mem_fredholmSubgroup_iff] at hu ⊢
  exact P.finiteRank_le _ ((ContinuousLinearMap.mem_finiteRankPerturbationClass_iff ℝ).1 hu)

/-- Combined inclusion `GL(E, E₀, F₀) ⊆ GL_P(E)` whenever `dim E₀ < ∞` (`revised.main.tex:192`).
-/
theorem subspaceComplGLSubgroup_le_perturbationClass {E₀ F₀ : Submodule ℝ E}
    (hcompl : IsCompl E₀ F₀) [FiniteDimensional ℝ E₀] (P : PerturbationClass ℝ E) :
    subspaceComplGLSubgroup E₀ F₀ hcompl ≤ P.fredholmSubgroup :=
  (subspaceComplGLSubgroup_le_finiteRank hcompl).trans (finiteRank_le_perturbationClass P)

/-- Under the embedding `toUnitHom : GL_P(E) →* GL(E)`, `GL(n)` identifies with
`GL(E, E_n, E^{∞-n})` (`revised.main.tex:194`). -/
theorem finiteGLSubgroup_map_toUnitHom (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E)
    (n : ℕ+) :
    (F.finiteGLSubgroup P n).map (NormedPerturbationClass.FredholmGroup.toUnitHom P) =
      subspaceComplGLSubgroup (F.subspace n) (F.compl n) (F.isCompl n) := by
  ext u
  rw [Subgroup.mem_map, mem_subspaceComplGLSubgroup_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [NormedPerturbationClass.FredholmGroup.toUnitHom_apply]
    exact (F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P n).1 hT
  · intro hu
    have hu_mem : u ∈ P.toPerturbationClass.fredholmSubgroup :=
      subspaceComplGLSubgroup_le_perturbationClass (F.isCompl n) P.toPerturbationClass hu
    rw [PerturbationClass.mem_fredholmSubgroup_iff] at hu_mem
    refine ⟨⟨u, hu_mem⟩, ?_, NormedPerturbationClass.FredholmGroup.toUnitHom_apply _⟩
    exact (F.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl P n).2 hu

/-- For any `ℕ`-flag `F` and normed perturbation class `P`, `GL(E_n) ≃* GL(n)`
(`revised.main.tex:194`). -/
def finiteGLSubgroupEquivUnits (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    (F.subspace n →L[ℝ] F.subspace n)ˣ ≃* F.finiteGLSubgroup P n :=
  let e1 := subspaceComplGLEquivUnits (F.isTopCompl n)
  let hmap := F.finiteGLSubgroup P n |>.equivMapOfInjective
    (NormedPerturbationClass.FredholmGroup.toUnitHom P)
    NormedPerturbationClass.FredholmGroup.toUnitHom_injective
  e1.trans ((MulEquiv.subgroupCongr (finiteGLSubgroup_map_toUnitHom F P n).symm).trans hmap.symm)

/-- Full canonical subgroup chain associated with an `ℕ`-flag `F` and perturbation class `P`
(`revised.main.tex:195-196`): `GL(1) < ⋯ < GL(n) < GL(n+1) < ⋯`, `GL(∞) ⊆ GL_F(E) ⊆ GL_P(E)`. -/
theorem finiteGLSubgroup_chain_units [CompleteSpace E] (F : NatFlag ℝ E)
    (P : PerturbationClass ℝ E) :
    let Q := P.toNormedPerturbationClass
    (∀ n : ℕ+, F.finiteGLSubgroup Q n < F.finiteGLSubgroup Q (n + 1)) ∧
    (∀ n : ℕ+,
      (F.finiteGLSubgroup Q n).map (NormedPerturbationClass.FredholmGroup.toUnitHom Q) ≤
        (finiteRankPerturbationClass ℝ E).fredholmSubgroup) ∧
    ((finiteRankPerturbationClass ℝ E).fredholmSubgroup ≤ P.fredholmSubgroup) ∧
    (Set.range (fun x : F.finiteGLInf Q ↦ x.val.toUnit) ⊆
      ((finiteRankPerturbationClass ℝ E).fredholmSubgroup : Set (E →L[ℝ] E)ˣ)) := by
  intro Q
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, finiteRank_le_perturbationClass P, ?_⟩
  · exact lt_of_le_of_ne (F.finiteGLSubgroup_mono Q n) fun heq ↦
      (finiteGLSubgroup_ssubset_succ F Q n).ne
        (congrArg (fun H : Subgroup Q.FredholmGroup ↦ (H : Set Q.FredholmGroup)) heq)
  · rw [finiteGLSubgroup_map_toUnitHom]
    exact subspaceComplGLSubgroup_le_finiteRank (F.isCompl n)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.mem
    have hu : x.val.toUnit ∈
        (F.finiteGLSubgroup Q n).map (NormedPerturbationClass.FredholmGroup.toUnitHom Q) :=
      ⟨x.val, hn, NormedPerturbationClass.FredholmGroup.toUnitHom_apply x.val⟩
    rw [finiteGLSubgroup_map_toUnitHom] at hu
    exact subspaceComplGLSubgroup_le_finiteRank (F.isCompl n) hu

end FredholmGroupsAndSubgroups

/-! ### Section 2: Approximation Property, Matricial Classes, and Proposition 4 -/

section ApproximationAndMatricial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_finiteRank_of_mem_matrixSubmodule {Δ : ℕ+ → ℕ} (F : DeltaFlag ℝ E Δ)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) {K : P.Carrier}
    (hK : K ∈ F.matrixSubmodule P n) :
    (K.toCLM : E →ₗ[ℝ] E).HasFiniteRange := by
  have hK' := (F.mem_matrixSubmodule_iff P n).1 hK
  rw [LinearMap.hasFiniteRange_iff_range]
  have hle : (K.toCLM : E →ₗ[ℝ] E).range ≤ F.subspace n := by
    rintro _ ⟨x, rfl⟩
    have hsub : K.toCLM (x - F.proj n x) = 0 := hK'.2 _ (F.sub_proj_mem_compl n x)
    rw [map_sub, sub_eq_zero] at hsub
    change K.toCLM x ∈ F.subspace n
    rw [hsub]
    exact hK'.1 _ (F.proj_mem_subspace n x)
  exact (Module.Finite.iff_fg).1
    (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

/-- If a Banach perturbation class `P` is matricial, every operator in `P` lies in the
operator-norm closure of bounded finite-rank operators. -/
theorem mem_closure_finiteRank_of_isMatricial [CompleteSpace E]
    {P : BanachPerturbationClass ℝ E} (hP : P.IsMatricial) {T : E →L[ℝ] E}
    (hT : T ∈ P.toPerturbationClass) :
    T ∈ _root_.closure {R : E →L[ℝ] E | (R : E →ₗ[ℝ] E).HasFiniteRange} := by
  rw [P.isMatricial_iff_dense] at hP
  obtain ⟨F, hdense⟩ := hP
  let Q := P.toNormedPerturbationClass
  have hTQ : T ∈ Q.toSubmodule := by
    rw [PerturbationClass.mem_toSubmodule, P.toNormedPerturbationClass_toPerturbationClass]
    exact hT
  let x : Q.Carrier := ⟨T, hTQ⟩
  have hx : x ∈ _root_.closure (⋃ n : ℕ+, (F.matrixSubmodule Q n : Set Q.Carrier)) := hdense x
  have himg : Q.inclL x ∈ _root_.closure (Q.inclL ''
      (⋃ n : ℕ+, (F.matrixSubmodule Q n : Set Q.Carrier))) :=
    image_closure_subset_closure_image Q.inclL.continuous ⟨x, hx, rfl⟩
  rw [Q.inclL_apply] at himg
  change T ∈ _root_.closure (Q.inclL ''
      (⋃ n : ℕ+, (F.matrixSubmodule Q n : Set Q.Carrier))) at himg
  refine closure_mono ?_ himg
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hK
  rw [Q.inclL_apply]
  exact mem_finiteRank_of_mem_matrixSubmodule F Q n hn

/-- If `K(E)` is matricial, then every compact operator on `E` lies in the operator-norm closure
of bounded finite-rank operators (`revised.main.tex:151`). -/
theorem compact_dense_finiteRank_of_isMatricial [CompleteSpace E]
    (hK : (compactBanachPerturbationClass ℝ E).IsMatricial) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) :
    T ∈ _root_.closure {R : E →L[ℝ] E | (R : E →ₗ[ℝ] E).HasFiniteRange} :=
  mem_closure_finiteRank_of_isMatricial hK
    ((ContinuousLinearMap.mem_compactBanachPerturbationClass_iff ℝ).2 hT)

/-- If some compact operator on `E` is not an operator-norm limit of finite-rank operators (which
implies `E` lacks the approximation property), then `K(E)`, `S(E)`, and `I(E)` fail to be
matricial (`revised.main.tex:151`). -/
theorem not_isMatricial_compact_strictlySingular_inessential_of_not_dense_finiteRank
    [CompleteSpace E]
    (hfail : ∃ T : E →L[ℝ] E, IsCompactOperator T ∧
      T ∉ _root_.closure {R : E →L[ℝ] E | (R : E →ₗ[ℝ] E).HasFiniteRange}) :
    ¬ (compactBanachPerturbationClass ℝ E).IsMatricial ∧
    ¬ (strictlySingularBanachPerturbationClass ℝ E).IsMatricial ∧
    ¬ (inessentialBanachPerturbationClass ℝ E).IsMatricial := by
  obtain ⟨T, hT, hnot⟩ := hfail
  refine ⟨fun h ↦ hnot (compact_dense_finiteRank_of_isMatricial h hT), fun h ↦ hnot ?_,
    fun h ↦ hnot ?_⟩
  · exact mem_closure_finiteRank_of_isMatricial h
      ((ContinuousLinearMap.mem_strictlySingularBanachPerturbationClass_iff ℝ).2
        hT.isStrictlySingular)
  · exact mem_closure_finiteRank_of_isMatricial h
      ((ContinuousLinearMap.mem_inessentialBanachPerturbationClass_iff ℝ).2 hT.isInessential)

/-- Any Banach space admitting a compact endomorphism outside the operator-norm closure of
finite-rank operators does not have `TauCeti.HasApproximationProperty` (`revised.main.tex:151`). -/
theorem not_hasApproximationProperty_of_exists_compact_not_mem_closure_finiteRank
    (hfail : ∃ T : E →L[ℝ] E, IsCompactOperator T ∧
      T ∉ _root_.closure {R : E →L[ℝ] E | (R : E →ₗ[ℝ] E).HasFiniteRange}) :
    ¬ TauCeti.HasApproximationProperty ℝ E := by
  obtain ⟨T, hT, hnot⟩ := hfail
  intro hAP
  exact hnot (hAP.mem_closure_setOf_hasFiniteRange hT)

/-- If `P` is a Banach perturbation class containing all compact operators `K(E)` and `P` is
matricial, then `K(E)` is matricial (`revised.main.tex:151`). -/
theorem compact_isMatricial_of_superset_isMatricial [CompleteSpace E]
    (P : BanachPerturbationClass ℝ E)
    (hsub : ∀ T : E →L[ℝ] E, IsCompactOperator T → T ∈ P.toPerturbationClass)
    (hP : P.IsMatricial) :
    (compactBanachPerturbationClass ℝ E).IsMatricial := by
  rw [P.isMatricial_iff_dense] at hP
  obtain ⟨F, hdense⟩ := hP
  rw [(compactBanachPerturbationClass ℝ E).isMatricial_iff_dense]
  refine ⟨F, fun K ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  let Q := P.toNormedPerturbationClass
  let C : ℝ := ‖Q.inclL‖ + 1
  have hC_pos : 0 < C := by positivity
  have hKc : IsCompactOperator K.toCLM :=
    (ContinuousLinearMap.mem_compactBanachPerturbationClass_iff ℝ).1
      (BanachPerturbationClass.mem_toPerturbationClass_of_carrier K)
  let K' : P.Carrier := ⟨K.toCLM, by
    rw [PerturbationClass.mem_toSubmodule, P.toNormedPerturbationClass_toPerturbationClass]
    exact hsub K.toCLM hKc⟩
  have hcl : K' ∈ _root_.closure (⋃ n : ℕ+, (F.matrixSubmodule Q n : Set P.Carrier)) :=
    hdense K'
  obtain ⟨R', hR'_mem, hR'_dist⟩ := Metric.mem_closure_iff.1 hcl (ε / C) (div_pos hε hC_pos)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hR'_mem
  have hfin : (R'.toCLM : E →ₗ[ℝ] E).HasFiniteRange :=
    mem_finiteRank_of_mem_matrixSubmodule F Q n hn
  let R : (compactBanachPerturbationClass ℝ E).Carrier := ⟨R'.toCLM, by
    rw [PerturbationClass.mem_toSubmodule,
      (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass_toPerturbationClass,
      ContinuousLinearMap.mem_compactBanachPerturbationClass_iff]
    exact hfin.isCompactOperator⟩
  refine ⟨R, Set.mem_iUnion.2 ⟨n, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, F.mem_matrixSubmodule_iff]
    exact (F.mem_matrixSubmodule_iff Q n).1 hn
  · have hdiff : (K - R).toCLM = Q.inclL (K' - R') := by
      rw [ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_sub, Q.inclL_apply,
        ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_sub]
    rw [dist_eq_norm, ContinuousLinearMap.compactBanachPerturbationClass_norm, hdiff]
    calc ‖Q.inclL (K' - R')‖
        ≤ ‖Q.inclL‖ * ‖K' - R'‖ := Q.inclL.le_opNorm _
      _ ≤ ‖Q.inclL‖ * (ε / C) := by
          gcongr
          rw [← dist_eq_norm]
          exact hR'_dist.le
      _ < C * (ε / C) := by
          gcongr
          linarith
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- If `K(E)` is not matricial, then `S(E)` is not matricial (`revised.main.tex:151`). -/
theorem not_isMatricial_strictlySingular_of_not_isMatricial_compact [CompleteSpace E]
    (hK : ¬ (compactBanachPerturbationClass ℝ E).IsMatricial) :
    ¬ (strictlySingularBanachPerturbationClass ℝ E).IsMatricial := fun hS ↦
  hK (compact_isMatricial_of_superset_isMatricial _
    (fun _ hT ↦ (ContinuousLinearMap.mem_strictlySingularBanachPerturbationClass_iff ℝ).2
      hT.isStrictlySingular) hS)

/-- If `K(E)` is not matricial, then `I(E)` is not matricial (`revised.main.tex:151`). -/
theorem not_isMatricial_inessential_of_not_isMatricial_compact [CompleteSpace E]
    (hK : ¬ (compactBanachPerturbationClass ℝ E).IsMatricial) :
    ¬ (inessentialBanachPerturbationClass ℝ E).IsMatricial := fun hI ↦
  hK (compact_isMatricial_of_superset_isMatricial _
    (fun _ hT ↦ (ContinuousLinearMap.mem_inessentialBanachPerturbationClass_iff ℝ).2
      hT.isInessential) hI)

/-- Equivalence between `IsShrinking` (tail dual norms `‖f‖_n → 0`) and `TauCeti`'s
`SchauderBasis.IsShrinking` (norm-density of `span (range b.coord)` in `StrongDual ℝ E`) on a
Banach space (`revised.main.tex:153, 162`). -/
theorem isShrinking_iff_tauCeti [CompleteSpace E] (b : SchauderBasis ℝ E) :
    IsShrinking b ↔ SchauderBasis.IsShrinking b := by
  rw [isShrinking_iff, SchauderBasis.isShrinking_iff b]
  constructor
  · intro hb
    have hb' : IsShrinking b := (isShrinking_iff b).2 hb
    refine top_unique fun f _ ↦ ?_
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    have hlim : Tendsto (fun n ↦ ‖f.comp (1 - b.proj n)‖) atTop (𝓝 0) := by
      have h0 := (tendsto_comp_one_sub_proj_of_isShrinking hb' f).norm
      rwa [norm_zero] at h0
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨f.comp (b.proj n), ?_, ?_⟩
    · rw [SetLike.mem_coe, SchauderBasis.comp_proj_eq_sum b]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · have hsub : f - f.comp (b.proj n) = f.comp (1 - b.proj n) := by
        ext x
        simp
      rw [dist_eq_norm, hsub]
      have hn' := hn n le_rfl
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn'
  · intro hdense f
    have hzero : ∀ n, 0 ≤ tailDualNorm b f n := fun n ↦ by
      rw [tailDualNorm_def]
      exact norm_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf_mem :
        f ∈ _root_.closure (Submodule.span ℝ (Set.range b.coord) : Set (StrongDual ℝ E)) := by
      rw [← Submodule.topologicalClosure_coe, hdense]
      exact Submodule.mem_top
    obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.1 hf_mem (ε / 2) (half_pos hε)
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg_mem
    obtain ⟨c, rfl⟩ := hg_mem
    let N : ℕ := c.support.sup id + 1
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hzero n)]
    rw [tailDualNorm_def]
    have hle : ‖f.comp (basisTailSubspace b n).subtypeL‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
      have hg_x : (∑ i ∈ c.support, c i • b.coord i) x.1 = 0 := by
        have hker : x.1 ∈ (b.proj n).toLinearMap.ker := by
          rw [ker_proj_eq_basisTailSubspace]
          exact x.2
        have hpx : b.proj n x.1 = 0 := hker
        have hcoord : ∀ i ∈ c.support, b.coord i x.1 = 0 := fun i hi ↦ by
          have hin : i < n := Nat.lt_of_lt_of_le
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hn
          have hcomp := congrArg (b.coord i) hpx
          rw [map_zero, b.proj_apply, map_sum] at hcomp
          have hsum :
              ∑ j ∈ Finset.range n, b.coord i (b.coord j x.1 • b j) = b.coord i x.1 := by
            rw [Finset.sum_eq_single i]
            · simp [b.ortho i i]
            · intro j _ hji
              simp [b.ortho i j, hji.symm]
            · intro hi'
              exact absurd (Finset.mem_range.2 hin) hi'
          rw [hsum] at hcomp
          exact hcomp
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoord i hi, mul_zero]
      have hfx : (f.comp (basisTailSubspace b n).subtypeL) x =
          (f - ∑ i ∈ c.support, c i • b.coord i) x.1 := by
        change f x.1 = f x.1 - (∑ i ∈ c.support, c i • b.coord i) x.1
        rw [hg_x, sub_zero]
      rw [hfx]
      calc ‖(f - ∑ i ∈ c.support, c i • b.coord i) x.1‖
          ≤ ‖f - ∑ i ∈ c.support, c i • b.coord i‖ * ‖x.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / 2) * ‖x‖ := by
            change ‖f - ∑ i ∈ c.support, c i • b.coord i‖ * ‖x.1‖ ≤ (ε / 2) * ‖x.1‖
            rw [dist_eq_norm] at hfg
            exact mul_le_mul_of_nonneg_right hfg.le (norm_nonneg _)
    exact hle.trans_lt (half_lt_self hε)

/-- The standard unit vector basis of `c₀(ℕ, ℝ)` (`C₀(ℕ, ℝ)`) is shrinking
(`revised.main.tex:153`). -/
theorem stdC0Basis_isShrinking :
    IsShrinking (UnconditionalSchauderBasis.toSchauderBasis
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ))) := by
  let b := UnconditionalSchauderBasis.toSchauderBasis
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ))
  rw [isShrinking_iff]
  intro f
  have hsum_le : ∀ s : Finset ℕ, ∑ i ∈ s, |f (b i)| ≤ ‖f‖ := by
    intro s
    let x : C₀(ℕ, ℝ) := ∑ i ∈ s, (if 0 ≤ f (b i) then (1 : ℝ) else -1) • b i
    have hx_norm : ‖x‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun j ↦ ?_
      have hx_eq : x = ∑ i ∈ s, ZeroAtInftyContinuousMap.single i
          (if 0 ≤ f (b i) then (1 : ℝ) else -1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [b]
        rw [UnconditionalSchauderBasis.coe_toSchauderBasis,
          ZeroAtInftyContinuousMap.unconditionalBasis_apply,
          ZeroAtInftyContinuousMap.smul_single_one]
      rw [hx_eq, ZeroAtInftyContinuousMap.sum_single_apply]
      split_ifs <;> norm_num
    have hfx : f x = ∑ i ∈ s, |f (b i)| := by
      simp only [x, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    calc ∑ i ∈ s, |f (b i)| = f x := hfx.symm
      _ ≤ ‖f x‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  have hsumm : Summable (fun i : ℕ ↦ |f (b i)|) :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) hsum_le
  have hle : ∀ n : ℕ,
      tailDualNorm b f n ≤ (∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)| := by
    intro n
    rw [tailDualNorm_def]
    have hnn : 0 ≤ (∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)| := by
      have h1 := hsumm.sum_le_tsum (Finset.range n) fun _ _ ↦ abs_nonneg _
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
    have hpx : b.proj n x.1 = 0 := by
      have hxmem : x.1 ∈ (b.proj n).toLinearMap.ker := by
        rw [ker_proj_eq_basisTailSubspace]
        exact x.2
      exact hxmem
    have hlim : Tendsto (fun m : ℕ ↦ |f (b.proj m x.1)|) atTop (𝓝 |f x.1|) :=
      (continuous_abs.comp f.continuous).continuousAt.tendsto.comp (b.tendsto_proj x.1)
    have hbd : ∀ᶠ m in atTop, |f (b.proj m x.1)| ≤
        ((∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)|) * ‖x‖ := by
      refine Filter.eventually_atTop.2 ⟨n, fun m hnm ↦ ?_⟩
      have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
        omega
      have hproj_eq : b.proj m x.1 = ∑ i ∈ Finset.Ico n m, b.coord i x.1 • b i := by
        rw [b.proj_apply, hsplit, Finset.sum_union hdisj, ← b.proj_apply, hpx, zero_add]
      rw [hproj_eq, map_sum]
      calc |∑ i ∈ Finset.Ico n m, f (b.coord i x.1 • b i)|
          ≤ ∑ i ∈ Finset.Ico n m, |f (b.coord i x.1 • b i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.Ico n m, |x.1 i| * |f (b i)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcoord : b.coord i x.1 = x.1 i := by
              dsimp [b]
              rw [UnconditionalSchauderBasis.toSchauderBasis_coord,
                ZeroAtInftyContinuousMap.unconditionalBasis_coord,
                ZeroAtInftyContinuousMap.evalCLM_apply]
            rw [map_smul, smul_eq_mul, abs_mul, hcoord]
        _ ≤ ∑ i ∈ Finset.Ico n m, ‖x‖ * |f (b i)| := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact ZeroAtInftyContinuousMap.norm_coe_le_norm x.1 i
        _ = ‖x‖ * ∑ i ∈ Finset.Ico n m, |f (b i)| := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖x‖ * ((∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)|) := by
            gcongr
            have hle_m : ∑ i ∈ Finset.range m, |f (b i)| ≤ ∑' i : ℕ, |f (b i)| :=
              hsumm.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
            have hsum_split : ∑ i ∈ Finset.range m, |f (b i)| =
                ∑ i ∈ Finset.range n, |f (b i)| + ∑ i ∈ Finset.Ico n m, |f (b i)| := by
              rw [hsplit, Finset.sum_union hdisj]
            linarith
        _ = ((∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)|) * ‖x‖ := mul_comm _ _
    exact le_of_tendsto hlim hbd
  have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, |f (b i)|) atTop
      (𝓝 (∑' i : ℕ, |f (b i)|)) :=
    hsumm.hasSum.tendsto_sum_nat
  have hlim_tail : Tendsto (fun n : ℕ ↦
      (∑' i : ℕ, |f (b i)|) - ∑ i ∈ Finset.range n, |f (b i)|) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, |f (b i)|)).sub hlim_sum
  exact squeeze_zero (fun n ↦ by rw [tailDualNorm_def]; exact norm_nonneg _) hle hlim_tail

/-- The standard unit vector basis of `ℓ^q(ℕ, ℝ)` is shrinking for every `1 < q < ∞`
(`revised.main.tex:153`). -/
theorem stdLqBasis_isShrinking {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    IsShrinking (UnconditionalSchauderBasis.toSchauderBasis
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := q) hqtop)) := by
  let b := UnconditionalSchauderBasis.toSchauderBasis
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := q) hqtop)
  let p := ENNReal.conjExponent q
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.conjExponent hq1.le
  have hpq : p.HolderConjugate q := hqp.symm
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have hp_top : p ≠ ⊤ := by
    rw [show p = 1 + (q - 1)⁻¹ from hqp.conj_eq]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq1).ne'⟩
  rw [isShrinking_iff]
  intro f
  let e := lp.dualEquiv ℝ ℕ p q hqtop
  let a : lp (fun _ : ℕ ↦ ℝ) p := e.symm f
  have hsub_lim : Tendsto (fun n : ℕ ↦ ‖f - f.comp (b.proj n)‖) atTop (𝓝 0) := by
    have hnorm_eq : ∀ n : ℕ, ‖f - f.comp (b.proj n)‖ =
        ‖a - ∑ i ∈ Finset.range n, lp.single p i (a i)‖ := by
      intro n
      have hmap : e.symm (f.comp (b.proj n)) = ∑ i ∈ Finset.range n, lp.single p i (a i) := by
        ext j
        rw [lp.dualEquiv_symm_apply, ContinuousLinearMap.comp_apply]
        have hproj : b.proj n (lp.single q j (1 : ℝ)) =
            if j ∈ Finset.range n then lp.single q j (1 : ℝ) else 0 := by
          dsimp [b]
          rw [UnconditionalSchauderBasis.toSchauderBasis_proj]
          ext k
          rw [lp.unconditionalBasis_proj_apply]
          by_cases hjn : j ∈ Finset.range n
          · simp only [hjn, ↓reduceIte]
            by_cases hk : k ∈ Finset.range n
            · simp [hk]
            · have hkj : k ≠ j := fun h ↦ hk (h ▸ hjn)
              simp only [hk, ↓reduceIte]
              exact (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkj (1 : ℝ)).symm
          · simp only [hjn, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
            split_ifs with hk
            · exact lp.single_apply_ne (p := q) (E := fun _ : ℕ ↦ ℝ) j (1 : ℝ)
                (fun h ↦ hjn (h ▸ hk))
            · rfl
        rw [hproj]
        have hsum_j : (∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ ℝ) p i (a i)) j =
            if j ∈ Finset.range n then a j else 0 := by
          rw [lp.coeFn_sum, Finset.sum_apply]
          by_cases hjn : j ∈ Finset.range n
          · simp only [hjn, ↓reduceIte]
            rw [Finset.sum_eq_single j]
            · exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) p j (a j)
            · intro i _ hij
              exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p i (a i) hij.symm
            · intro h
              exact absurd hjn h
          · simp only [hjn, ↓reduceIte]
            exact Finset.sum_eq_zero fun i hi ↦
              lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p i (a i) (fun h ↦ hjn (h ▸ hi))
        rw [hsum_j]
        split_ifs
        · exact (lp.dualEquiv_symm_apply (p := p) (q := q) hqtop f j).symm
        · exact map_zero f
      rw [← (e.symm.norm_map (f - f.comp (b.proj n))), map_sub, hmap]
    simp_rw [hnorm_eq]
    have hsum := (lp.hasSum_single hp_top a).tendsto_sum_nat
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hsum
  have hle : ∀ n : ℕ, tailDualNorm b f n ≤ ‖f - f.comp (b.proj n)‖ := by
    intro n
    rw [tailDualNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hpx : b.proj n x.1 = 0 := by
      have hxmem : x.1 ∈ (b.proj n).toLinearMap.ker := by
        rw [ker_proj_eq_basisTailSubspace]
        exact x.2
      exact hxmem
    have hfx : (f.comp (basisTailSubspace b n).subtypeL) x = (f - f.comp (b.proj n)) x.1 := by
      change f x.1 = f x.1 - f (b.proj n x.1)
      rw [hpx, map_zero, sub_zero]
    rw [hfx]
    exact ContinuousLinearMap.le_opNorm (f - f.comp (b.proj n)) x.1
  exact squeeze_zero (fun n ↦ by rw [tailDualNorm_def]; exact norm_nonneg _) hle hsub_lim

private lemma tendsto_pnat_coe_atTop :
    Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun m ↦
    ⟨⟨max m 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)⟩,
      fun _ hk ↦ le_trans (le_max_left m 1) hk⟩

/-- **Proposition 4(a) (`revised.main.tex:155`)**: If a Banach space `E` has a shrinking Schauder
basis, then `K(E)` is a matricial Banach perturbation class. -/
theorem compact_isMatricial_of_isShrinking [CompleteSpace E] {b : SchauderBasis ℝ E}
    (hb : IsShrinking b) :
    (compactBanachPerturbationClass ℝ E).IsMatricial := by
  refine (compactBanachPerturbationClass ℝ E).isMatricial_of_tendsto_matrixProj
    (ContinuousLinearMap.schauderNatFlag b) fun K ↦ ?_
  have hproj : ∀ n : ℕ+, (ContinuousLinearMap.schauderNatFlag b).matrixProj
      (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass n K =
      (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass.sandwichL
        (b.proj (n : ℕ)) (b.proj (n : ℕ)) K := fun n ↦ by
    apply ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_injective
    rw [DeltaFlag.toCLM_matrixProj, ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL,
      ContinuousLinearMap.schauderNatFlag_proj b n]
  simp_rw [hproj]
  exact (tendsto_sandwich_compact hb K).comp tendsto_pnat_coe_atTop

end ApproximationAndMatricial

section SchattenApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Proposition 4(b) (`revised.main.tex:157`, explicit orthonormal basis)**: For any countable
orthonormal basis on a real Hilbert space `E` and any `1 ≤ q < ∞`, the Schatten `q`-class `P_q(E)`
is a matricial Banach perturbation class. -/
theorem schatten_isMatricial_of_hilbertBasis (b : HilbertBasis ℕ ℝ E) {q : ℝ} (hq : 1 ≤ q) :
    (schattenBanachPerturbationClass ℝ E q hq).IsMatricial := by
  refine (schattenBanachPerturbationClass ℝ E q hq).isMatricial_of_tendsto_matrixProj
    (ContinuousLinearMap.hilbertBasisNatFlag b) fun K ↦ ?_
  have hproj : ∀ n : ℕ+, (ContinuousLinearMap.hilbertBasisNatFlag b).matrixProj
      (schattenBanachPerturbationClass ℝ E q hq).toNormedPerturbationClass n K =
      (schattenBanachPerturbationClass ℝ E q hq).toNormedPerturbationClass.sandwichL
        (b.toSchauderBasis.proj (n : ℕ)) (b.toSchauderBasis.proj (n : ℕ)) K := fun n ↦ by
    apply ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_injective
    rw [DeltaFlag.toCLM_matrixProj, ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL,
      ContinuousLinearMap.hilbertBasisNatFlag_proj b n]
  simp_rw [hproj]
  exact (tendsto_sandwich_schatten b hq K).comp tendsto_pnat_coe_atTop

/-- **Proposition 4(b) (`revised.main.tex:157`)**: For any separable infinite-dimensional real
Hilbert space `E` and any `1 ≤ q < ∞`, the Schatten `q`-class `P_q(E)` is a matricial Banach
perturbation class. -/
theorem schatten_isMatricial [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional ℝ E)
    {q : ℝ} (hq : 1 ≤ q) :
    (schattenBanachPerturbationClass ℝ E q hq).IsMatricial := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat hinf
  exact schatten_isMatricial_of_hilbertBasis b hq

end SchattenApproximation

/-! ### Section 3: Generalized Palais–Švarc Lemma, Main Theorem, and Corollaries -/

section MainTheorems

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 6 (Generalized Palais–Švarc Lemma, `revised.main.tex:200`)**: For any perturbation
class `P` on a real Banach space `E` and any `ℕ`-flag `F` on `E`, the inductive-limit inclusion
`GL(∞) ↪ GL_P(E)` is a homotopy equivalence. -/
theorem generalized_palais_svarc [CompleteSpace E] (P : PerturbationClass ℝ E) (F : NatFlag ℝ E) :
    ∃ e : F.finiteGLInf P.toNormedPerturbationClass ≃ₕ
        P.toNormedPerturbationClass.FredholmGroup,
      e.toFun = F.finiteGLInfIncl P.toNormedPerturbationClass :=
  PerturbationClass.finiteGLInfIncl_homotopyEquiv P F

/-- Banach perturbation class specialization of the Generalized Palais–Švarc Lemma
(`revised.main.tex:200`). -/
theorem generalized_palais_svarc_banach [CompleteSpace E] (P : BanachPerturbationClass ℝ E)
    (F : NatFlag ℝ E) :
    ∃ e : F.finiteGLInf P.toNormedPerturbationClass ≃ₕ P.FredholmGroup,
      e.toFun = F.finiteGLInfIncl P.toNormedPerturbationClass :=
  BanachPerturbationClass.finiteGLInfIncl_homotopyEquiv P F

/-- Normed perturbation class specialization of the Generalized Palais–Švarc Lemma
(`revised.main.tex:200`). -/
theorem generalized_palais_svarc_normed [CompleteSpace E] (P : NormedPerturbationClass ℝ E)
    (F : NatFlag ℝ E) :
    ∃ e : F.finiteGLInf P ≃ₕ P.FredholmGroup, e.toFun = F.finiteGLInfIncl P :=
  DeltaFlag.elworthy_tromba_finiteGLInfIncl_homotopyEquiv P F

/-- **Theorem 7 (`revised.main.tex:204`, explicit flag & chart form)**: Given a Banach perturbation
class `P` on `E` and an `ℕ`-flag `F` for which `⋃ n, M(n)` is dense in `P.Carrier`, the sequence
`GL(n)` equipped with `glChartedSpace F P.toNormedPerturbationClass n` satisfies all conditions
(a)–(f) of `FredholmDeltaFiltrationWith` on `M = GL_P(E)` with dimension sequence `Δ(n) = n²`. -/
theorem fredholmDeltaFiltrationWith_of_natFlag [CompleteSpace E] (P : BanachPerturbationClass ℝ E)
    (F : NatFlag ℝ E)
    (hdense :
      Dense (⋃ n : ℕ+, (F.matrixSubmodule P.toNormedPerturbationClass n : Set P.Carrier))) :
    FredholmDeltaFiltrationWith P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup))
      (fun n ↦ glChartedSpace F P.toNormedPerturbationClass n) where
  strictMono_dim := ContinuousLinearMap.strictMono_sqDimSeq
  isManifold_step n := isManifold_finiteGLSubgroup F P.toNormedPerturbationClass n
  isSmoothEmbedding_ambient n := isSmoothEmbedding_finiteGL_ambient F P.toNormedPerturbationClass n
  sub_mono n := F.finiteGLSubgroup_mono P.toNormedPerturbationClass n
  isSmoothEmbedding_step n := isSmoothEmbedding_finiteGL_step F P.toNormedPerturbationClass n
  trivialNormal_step n := hasTrivialNormalBundle_finiteGL_step F P.toNormedPerturbationClass n
  trivialNormal_ambient n := hasTrivialNormalBundle_finiteGL_ambient F P.toNormedPerturbationClass n
  dense_iUnion := dense_iUnion_finiteGLSubgroup F P.toNormedPerturbationClass hdense
  homotopyEquiv_inductiveLimit := by
    obtain ⟨e, he⟩ := generalized_palais_svarc_banach P F
    refine ⟨e, ?_⟩
    rw [he]
    ext x
    simp
  exists_fredholm_flag := by
    let Q := P.toNormedPerturbationClass
    refine ⟨P.Carrier, inferInstance, inferInstance, inferInstance,
      NormedPerturbationClass.FredholmGroup.toOffset, F.matrixDeltaFlag Q hdense,
      isFredholmMapOfIndex_toOffset Q, isTransverseToDeltaFlag_toOffset Q _, fun n ↦ ?_⟩
    rw [F.finiteGLSubgroup_eq_preimage_toOffset Q n, F.matrixDeltaFlag_subspace Q hdense n]

/-- **Theorem 7 (`revised.main.tex:204`, explicit flag form)**: If `F` is an `ℕ`-flag on `E` whose
induced matrix subspaces have dense union in `P.Carrier`, then `{GL(n)}` is a Fredholm
`Δ`-filtration of `GL_P(E)` with dimension sequence `Δ(n) = n²`. -/
theorem fredholmDeltaFiltration_of_natFlag [CompleteSpace E] (P : BanachPerturbationClass ℝ E)
    (F : NatFlag ℝ E)
    (hdense :
      Dense (⋃ n : ℕ+, (F.matrixSubmodule P.toNormedPerturbationClass n : Set P.Carrier))) :
    FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) :=
  (fredholmDeltaFiltration_iff _ _ _ _).2
    ⟨fun n ↦ glChartedSpace F P.toNormedPerturbationClass n,
      fredholmDeltaFiltrationWith_of_natFlag P F hdense⟩

/-- **Theorem 7 (`revised.main.tex:204`)**: If `P` is a matricial Banach perturbation class on a
real Banach space `E`, there exists an `ℕ`-flag `F` on `E` such that the induced sequence `{GL(n)}`
is a Fredholm `Δ`-filtration of `GL_P(E)` with dimension sequence `Δ(n) = n²`. -/
theorem fredholmDeltaFiltration_of_isMatricial [CompleteSpace E] (P : BanachPerturbationClass ℝ E)
    (hP : P.IsMatricial) :
    ∃ F : NatFlag ℝ E, FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) := by
  obtain ⟨F, hdense⟩ := P.isMatricial_iff_dense.1 hP
  exact ⟨F, fredholmDeltaFiltration_of_natFlag P F hdense⟩

private lemma fredholmDeltaFiltration_of_tendsto_sandwich [CompleteSpace E]
    (P : BanachPerturbationClass ℝ E) (F : NatFlag ℝ E)
    (p : ℕ → E →L[ℝ] E) (hp : ∀ n : ℕ+, F.proj n = p (n : ℕ))
    (htend : ∀ K : P.Carrier,
      Tendsto (fun n : ℕ ↦ P.toNormedPerturbationClass.sandwichL (p n) (p n) K) atTop (𝓝 K)) :
    FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) := by
  have hdense : Dense (⋃ n : ℕ+,
      (F.matrixSubmodule P.toNormedPerturbationClass n : Set P.Carrier)) := by
    intro K
    have hlim : Tendsto (fun n : ℕ+ ↦ F.matrixProj P.toNormedPerturbationClass n K)
        atTop (𝓝 K) := by
      have hproj : ∀ n : ℕ+, F.matrixProj P.toNormedPerturbationClass n K =
          P.toNormedPerturbationClass.sandwichL (p (n : ℕ)) (p (n : ℕ)) K := fun n ↦ by
        apply ContinuousLinearMap.NormedPerturbationClass.Carrier.toCLM_injective
        rw [DeltaFlag.toCLM_matrixProj, ContinuousLinearMap.NormedPerturbationClass.toCLM_sandwichL,
          hp n]
      simp_rw [hproj]
      exact (htend K).comp tendsto_pnat_coe_atTop
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
      Set.mem_iUnion.2 ⟨n, ?_⟩)
    rw [SetLike.mem_coe, F.mem_matrixSubmodule_iff_proj P.toNormedPerturbationClass n]
    exact congrArg
      (fun f : P.Carrier →L[ℝ] P.Carrier ↦ f K)
      (F.matrixProj_idem P.toNormedPerturbationClass n)
  exact fredholmDeltaFiltration_of_natFlag P F hdense

/-- **Corollary 8 (`revised.main.tex:211`)**: If `E` has a shrinking Schauder basis `b`, then the
induced sequence `{GL(n)}` associated with `schauderNatFlag b` is a Fredholm `Δ`-filtration of
`GL_K(E)` with dimension sequence `Δ(n) = n²`. -/
theorem fredholmDeltaFiltration_compact_of_isShrinking [CompleteSpace E] (b : SchauderBasis ℝ E)
    (hb : IsShrinking b) :
    let P := compactBanachPerturbationClass ℝ E
    let F := ContinuousLinearMap.schauderNatFlag b
    FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) :=
  fredholmDeltaFiltration_of_tendsto_sandwich _ _ b.proj
    (ContinuousLinearMap.schauderNatFlag_proj b) (tendsto_sandwich_compact hb)

end MainTheorems

section SchattenMainTheorems

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Corollary 9 (`revised.main.tex:215`, explicit orthonormal basis)**: For any real Hilbert space
`E` with a countable orthonormal basis `b` and any `1 ≤ q < ∞`, the induced sequence `{GL(n)}`
associated with `hilbertBasisNatFlag b` is a Fredholm `Δ`-filtration of `GL_q(E)` with dimension
sequence `Δ(n) = n²`. -/
theorem fredholmDeltaFiltration_schatten_of_hilbertBasis
    (b : HilbertBasis ℕ ℝ E) {q : ℝ} (hq : 1 ≤ q) :
    let P := schattenBanachPerturbationClass ℝ E q hq
    let F := ContinuousLinearMap.hilbertBasisNatFlag b
    FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
      (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) :=
  fredholmDeltaFiltration_of_tendsto_sandwich _ _ b.toSchauderBasis.proj
    (ContinuousLinearMap.hilbertBasisNatFlag_proj b) (tendsto_sandwich_schatten b hq)

/-- **Corollary 9 (`revised.main.tex:215`)**: For any separable infinite-dimensional real Hilbert
space `E` and any `1 ≤ q < ∞`, there exists a countable orthonormal basis `b` whose induced
sequence `{GL(n)}` is a Fredholm `Δ`-filtration of `GL_q(E)` with dimension sequence `Δ(n) = n²`.
-/
theorem fredholmDeltaFiltration_schatten
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional ℝ E) {q : ℝ} (hq : 1 ≤ q) :
    ∃ b : HilbertBasis ℕ ℝ E,
      let P := schattenBanachPerturbationClass ℝ E q hq
      let F := ContinuousLinearMap.hilbertBasisNatFlag b
      FredholmDeltaFiltration P.Carrier P.FredholmGroup sqDimSeq
        (fun n ↦ (F.finiteGLSubgroup P.toNormedPerturbationClass n : Set P.FredholmGroup)) := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat hinf
  exact ⟨b, fredholmDeltaFiltration_schatten_of_hilbertBasis b hq⟩

end SchattenMainTheorems

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on `RealL2 = ℓ²(ℕ, ℝ)` (`revised.main.tex:100`):
the canonical orthonormal basis `stdL2Basis` induces a Fredholm `Δ`-filtration of `GL_K(ℓ²)` with
`Δ(n) = n²`. -/
theorem realL2_compact_fredholmDeltaFiltration :
    FredholmDeltaFiltration
      (compactBanachPerturbationClass ℝ RealL2).Carrier
      (compactBanachPerturbationClass ℝ RealL2).FredholmGroup sqDimSeq
      (fun n ↦
        ((ContinuousLinearMap.hilbertBasisNatFlag stdL2Basis).finiteGLSubgroup
          (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass n :
            Set (compactBanachPerturbationClass ℝ RealL2).FredholmGroup)) :=
  fredholmDeltaFiltration_of_tendsto_sandwich _ _ stdL2Basis.toSchauderBasis.proj
    (ContinuousLinearMap.hilbertBasisNatFlag_proj stdL2Basis)
    (tendsto_sandwich_compact (hilbertBasis_isShrinking stdL2Basis))

/-- Concrete intended-domain non-vacuity witness on `RealL2 = ℓ²(ℕ, ℝ)` (`revised.main.tex:215`):
for every `1 ≤ q < ∞`, `stdL2Basis` induces a Fredholm `Δ`-filtration of `GL_q(ℓ²)`. -/
theorem realL2_schatten_fredholmDeltaFiltration {q : ℝ} (hq : 1 ≤ q) :
    FredholmDeltaFiltration
      (schattenBanachPerturbationClass ℝ RealL2 q hq).Carrier
      (schattenBanachPerturbationClass ℝ RealL2 q hq).FredholmGroup sqDimSeq
      (fun n ↦
        ((ContinuousLinearMap.hilbertBasisNatFlag stdL2Basis).finiteGLSubgroup
          (schattenBanachPerturbationClass ℝ RealL2 q hq).toNormedPerturbationClass n :
            Set (schattenBanachPerturbationClass ℝ RealL2 q hq).FredholmGroup)) :=
  fredholmDeltaFiltration_schatten_of_hilbertBasis stdL2Basis hq

/-- Strict subgroup inclusions `GL(n) ⊂ GL(n + 1)` inside `GL_K(ℓ²)` on `RealL2`
(`revised.main.tex:101, 195`). -/
theorem realL2_strict_chain (n : ℕ+) :
    ((ContinuousLinearMap.hilbertBasisNatFlag stdL2Basis).finiteGLSubgroup
        (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass n :
      Set (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass.FredholmGroup) ⊂
    ((ContinuousLinearMap.hilbertBasisNatFlag stdL2Basis).finiteGLSubgroup
        (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass (n + 1) :
      Set (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass.FredholmGroup) :=
  finiteGLSubgroup_ssubset_succ (ContinuousLinearMap.hilbertBasisNatFlag stdL2Basis)
    (compactBanachPerturbationClass ℝ RealL2).toNormedPerturbationClass n

end NonVacuityWitnesses

end Papers.arxiv_2608_15823

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_10476.CurveProjections
public import Papers.arxiv_2608_10476.Defs
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Local Stability of Fold Non-Degeneracy and Comparison Results

This module formalizes local and global parameter-space stability of fold non-degeneracy, stable
good-witness parameter neighbourhoods, openness of fixed-set good-witness parameters, the
escaping critical-line counterexample, and comparison with Peres--Schlag transversality for
`arXiv:2608.10476v1`.

## Main declarations

- `localFoldStability`: local parameter and compact spatial stability of fold non-degeneracy and
  admissibility (`thm:localfoldstability-genexample`).
- `stableGoodWitnessNeighbourhoods`, `introStableFiniteWitnesses`: uniform good-witness
  parameter neighbourhoods on compact sets (`thm:stablegoodwitnessneighbourhoods-genexample`,
  `thm:introstablefinitewitnesses`).
- `globalStableGoodWitnessNeighbourhoods`: global version under a global fold-stability
  neighbourhood (`cor:globalstablegoodwitnessneighbourhoods-genexample`).
- `isOpen_goodParameters`: openness of good-witness parameters for a fixed rectifiable set
  (`prop:fixedgoodwitnessopen-genexample`).
- `escapingCriticalLine`, `escapingCriticalLine_contDiff`, `escapingCriticalLine_zero_eq`,
  `escapingCriticalLine_zero_isFoldNondegenerateOn`, `escapingCriticalLine_jacobianDet`,
  `escapingCriticalLine_criticalSet`, `escapingCriticalLine_tangentialRank_zero`,
  `escapingCriticalLine_not_isTangentialImmersion`,
  `escapingCriticalLine_not_isFoldNondegenerate`, `escapingCriticalLine_badSegment`: global
  instability counterexample (`ex:globalinstabilityescapingcriticalline-genexample`).
- `normalizedTwoPointDiff`, `IsPeresSchlagOrderZero`,
  `not_isPeresSchlagOrderZero_of_exists_distinct_eq`, `squaredDistance_isPeresSchlagOrderZero`,
  `collinearPins3_not_isFoldNondegenerate`: independence of fold non-degeneracy and
  Peres--Schlag order-zero transversality (`subsec:peresschlagcomparison-genexample`).

## Source correspondence

- `main.tex:244–257` (`thm:introstablefinitewitnesses`): `introStableFiniteWitnesses`.
- `main.tex:1149–1477` (`thm:localfoldstability-genexample`): `localFoldStability`.
- `main.tex:1482–1554` (`thm:stablegoodwitnessneighbourhoods-genexample`):
  `stableGoodWitnessNeighbourhoods`.
- `main.tex:1558–1633` (`cor:globalstablegoodwitnessneighbourhoods-genexample`):
  `globalStableGoodWitnessNeighbourhoods`.
- `main.tex:1637–1731` (`prop:fixedgoodwitnessopen-genexample`): `isOpen_goodParameters`.
- `main.tex:1737–1931` (`ex:globalinstabilityescapingcriticalline-genexample`):
  `escapingCriticalLine` and companion theorems.
- `main.tex:1933–2015` (`subsec:peresschlagcomparison-genexample`):
  `normalizedTwoPointDiff`, `IsPeresSchlagOrderZero`,
  `not_isPeresSchlagOrderZero_of_exists_distinct_eq`, `squaredDistance_isPeresSchlagOrderZero`,
  `collinearPins3_not_isFoldNondegenerate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Shared calculus helpers -/

private noncomputable def precompSnd {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (P × E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  let ι₂ : E →L[ℝ] P × E := ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E)
  LinearMap.mkContinuous
    { toFun := fun T => T.comp ι₂
      map_add' := fun _ _ => ContinuousLinearMap.add_comp _ _ _
      map_smul' := fun _ _ => ContinuousLinearMap.smul_comp _ _ _ }
    ‖ι₂‖ fun T => by rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le T ι₂

private lemma fderiv_snd_slice {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × E → F} {sP : Set P} {sE : Set E} (hsP : IsOpen sP) (hsE : IsOpen sE)
    (hG : ContDiffOn ℝ 1 G (sP ×ˢ sE)) {p : P} {y : E} (hp : p ∈ sP) (hy : y ∈ sE) :
    precompSnd (fderiv ℝ G (p, y)) = fderiv ℝ (fun y' => G (p, y')) y := by
  have hdiff : DifferentiableAt ℝ G (p, y) :=
    (hG.differentiableOn one_ne_zero).differentiableAt ((hsP.prod hsE).mem_nhds ⟨hp, hy⟩)
  have hin : HasFDerivAt (fun y' : E => (p, y'))
      (ContinuousLinearMap.prod (0 : E →L[ℝ] P) (ContinuousLinearMap.id ℝ E)) y :=
    (hasFDerivAt_const p y).prodMk (hasFDerivAt_id y)
  exact (hdiff.hasFDerivAt.comp y hin).fderiv.symm

/-! ### Local stability of fold non-degeneracy -/

section LocalFoldStability

private lemma exists_adjugate_ne_zero_of_rank_eq {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hrk : A.rank = d - 1) :
    ∃ j₀ i₀ : Fin d, A.adjugate j₀ i₀ ≠ 0 := by
  have hnotli : ¬ LinearIndependent ℝ A.row := fun hli => by
    have hcard := hli.rank_matrix; rw [Fintype.card_fin] at hcard; omega
  obtain ⟨c, hsum, i₀, hci₀⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (A.row '' {i | i ≠ i₀})
  have hsplit : c i₀ • A.row i₀ + ∑ i ∈ Finset.univ.erase i₀, c i • A.row i = 0 := by
    simpa only [← Finset.add_sum_erase Finset.univ (fun i => c i • A.row i)
      (Finset.mem_univ i₀)] using hsum
  have hrow_mem : A.row i₀ ∈ S := by
    rw [← inv_smul_smul₀ hci₀ (A.row i₀), eq_neg_of_add_eq_zero_left hsplit]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)))
  have hS_eq : S = Submodule.span ℝ (Set.range A.row) :=
    le_antisymm (Submodule.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩))
      (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩; by_cases hi : i = i₀
        · subst hi; exact hrow_mem
        · exact Submodule.subset_span ⟨i, hi, rfl⟩))
  have hS_finrank : Module.finrank ℝ S = d - 1 := by
    rw [hS_eq, ← Matrix.rank_eq_finrank_span_row, hrk]
  have hex_j : ∃ j₀ : Fin d, (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) ∉ S := by
    by_contra hnot; push Not at hnot
    have htop : S = ⊤ := top_unique (by
      rw [← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; simpa only [Pi.basisFun_apply, SetLike.mem_coe] using hnot j)
    have hdim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    rw [htop, finrank_top, hdim] at hS_finrank; omega
  obtain ⟨j₀, hj₀⟩ := hex_j
  let B := A.updateRow i₀ (Pi.single j₀ 1)
  have hS_le_B : S ≤ Submodule.span ℝ (Set.range B.row) := Submodule.span_le.mpr (by
    rintro _ ⟨i, hi, rfl⟩; refine Submodule.subset_span ⟨i, ?_⟩
    simp only [B, Matrix.row, Matrix.updateRow_ne hi])
  have hB_lt : S < Submodule.span ℝ (Set.range B.row) := lt_of_le_of_ne hS_le_B fun heq => hj₀ (by
    rw [heq]; refine Submodule.subset_span ⟨i₀, ?_⟩
    simp only [B, Matrix.row, Matrix.updateRow_self])
  have hB_rk : B.rank = d := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hB_lt
    rw [hS_finrank, ← Matrix.rank_eq_finrank_span_row] at hlt
    have hle : B.rank ≤ d := by simpa using B.rank_le_width
    omega
  have hB_det : B.det ≠ 0 := fun hdet0 => by
    have hdet_lm : LinearMap.det B.mulVecLin = B.det := by
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    have hker : LinearMap.ker B.mulVecLin ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp (hdet_lm.trans hdet0)
    have hsum := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [← Matrix.rank, hB_rk, Module.finrank_fin_fun] at hsum
    exact hker (Submodule.finrank_eq_zero.mp (by omega))
  exact ⟨j₀, i₀, by rwa [Matrix.adjugate_apply]⟩

private lemma rank_ge_pred_of_adjugate_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {j₀ i₀ : Fin d} (hadj : A.adjugate j₀ i₀ ≠ 0) : d - 1 ≤ A.rank := by
  let B := A.updateRow i₀ (Pi.single j₀ 1)
  have hB_det : B.det ≠ 0 := by rwa [← Matrix.adjugate_apply]
  have hB_rk : B.rank = d := by simpa using Matrix.rank_of_det_ne_zero hB_det
  let E : Matrix (Fin d) (Fin d) ℝ := B - A
  have hE_span : Submodule.span ℝ (Set.range E.row) ≤ Submodule.span ℝ {E.row i₀} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩; by_cases hi : i = i₀
    · subst hi; exact Submodule.subset_span (mem_singleton _)
    · have hzero : E.row i = 0 := by ext j; simp [E, B, Matrix.row, Matrix.updateRow_ne hi]
      rw [hzero]; exact Submodule.zero_mem _
  have hE_rk : E.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono hE_span).trans ((finrank_span_le_card {E.row i₀}).trans (by simp))
  have hle := Matrix.rank_add_le A E
  rw [add_sub_cancel A B, hB_rk] at hle; omega

private lemma exists_compact_closure_subset {d : ℕ} {K U : Set (Euc d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ W : Set (Euc d), IsOpen W ∧ IsCompact (closure W) ∧ K ⊆ W ∧ closure W ⊆ U := by
  classical
  choose r hr_pos hr_sub using fun x : K => Metric.isOpen_iff.mp hU x.1 (hKU x.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  let W : Set (Euc d) := ⋃ p ∈ t, Metric.ball p.1 (r p / 2)
  have hcl_sub : closure W ⊆ ⋃ p ∈ t, Metric.closedBall p.1 (r p / 2) := by
    simp only [W]; rw [t.closure_biUnion]
    exact iUnion₂_mono fun p _ => Metric.closure_ball_subset_closedBall
  exact ⟨W, isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    (t.isCompact_biUnion fun p _ => isCompact_closedBall p.1 (r p / 2)).of_isClosed_subset
      isClosed_closure hcl_sub, ht, hcl_sub.trans (iUnion₂_subset fun p _ =>
      (Metric.closedBall_subset_ball (half_lt_self (hr_pos p))).trans (hr_sub p))⟩

private noncomputable def jacMat {d : ℕ} (T : Euc d →L[ℝ] Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (T (EuclideanSpace.basisFun (Fin d) ℝ j)) i

private lemma continuousOn_adjugate_entry {X : Type*} [TopologicalSpace X] {d : ℕ}
    {T : X → Euc d →L[ℝ] Euc d} {s : Set X} (hT : ContinuousOn T s) (j i : Fin d) :
    ContinuousOn (fun x => (jacMat (T x)).adjugate j i) s := by
  have hc : Continuous (@jacMat d) := continuous_matrix fun i j =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
      (continuous_eval_const (EuclideanSpace.basisFun (Fin d) ℝ j))
  have hadj : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M.adjugate j i) := by
    simp_rw [Matrix.adjugate_apply]
    exact continuous_id.matrix_det.comp (continuous_id.matrix_updateRow i continuous_const)
  exact hadj.comp_continuousOn (hc.comp_continuousOn hT)

private lemma jacMat_eq_toMatrix {d : ℕ} (T : Euc d →L[ℝ] Euc d) :
    jacMat T = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis T.toLinearMap := by
  ext i j
  rw [jacMat, Matrix.of_apply, LinearMap.toMatrix_apply]
  change (T (EuclideanSpace.basisFun (Fin d) ℝ j)) i =
    (EuclideanSpace.basisFun (Fin d) ℝ).repr (T (EuclideanSpace.basisFun (Fin d) ℝ j)) i
  rw [EuclideanSpace.basisFun_repr]

private lemma jacMat_rank_eq {d : ℕ} (T : Euc d →L[ℝ] Euc d) :
    (jacMat T).rank = Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
  rw [jacMat_eq_toMatrix T, LinearMap.rank_toMatrix]

private lemma adjugateCol_mem_ker {d : ℕ} (T : Euc d →L[ℝ] Euc d)
    (hdet : LinearMap.det T.toLinearMap = 0) (i₀ : Fin d) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => (jacMat T).adjugate k i₀) ∈
      LinearMap.ker T.toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext l
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let v : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => (jacMat T).adjugate k i₀)
  have h1 : (fun j => v j) = b.repr v := by ext j; simp [b, EuclideanSpace.basisFun_repr]
  have h2 : (fun i => (T v) i) = b.repr (T v) := by ext i; simp [b, EuclideanSpace.basisFun_repr]
  have hmv : Matrix.mulVec (jacMat T) (fun k => (jacMat T).adjugate k i₀) = fun i => (T v) i := by
    change Matrix.mulVec (jacMat T) (fun j => v j) = fun i => (T v) i
    rw [h1, h2, jacMat_eq_toMatrix T]
    exact LinearMap.toMatrix_mulVec_repr b b T.toLinearMap v
  change (T v).ofLp l = 0
  rw [← congrFun hmv l]
  have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M l i₀)
    (Matrix.mul_adjugate (jacMat T))
  have hdetM : (jacMat T).det = 0 := by rw [jacMat_eq_toMatrix T, LinearMap.det_toMatrix, hdet]
  rw [hdetM, zero_smul, Matrix.zero_apply] at hmul
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hmul

/-- **Local Stability of Fold Non-Degeneracy (`thm:localfoldstability-genexample`)**:
if `φ` is jointly `C^2` on `A ×ˢ Set.univ`, `K ⊆ U` is compact inside open `U`, and
`fun j => φ (α₀ j)` is fold non-degenerate on `closure U`, then there exist open neighbourhoods
`V` of `α₀` inside `A^d` and `W` (`K ⊆ W`, `IsCompact (closure W)`, `closure W ⊆ U`) such that
for every `β ∈ V`, `fun j => φ (β j)` is fold non-degenerate on `K` and `W` and admissible on `W`.
-/
theorem localFoldStability {d m : ℕ} (hd : 1 ≤ d) {A : Set (Euc m)} (hA : IsOpen A)
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ Set.univ))
    {K U : Set (Euc d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {α₀ : Fin d → Euc m} (hα₀ : ∀ j, α₀ j ∈ A)
    (hfold : IsFoldNondegenerateOn (closure U) (fun j => φ (α₀ j))) :
    ∃ (V : Set (Fin d → Euc m)) (W : Set (Euc d)),
      IsOpen V ∧ α₀ ∈ V ∧ (∀ β ∈ V, ∀ j, β j ∈ A) ∧ IsOpen W ∧ IsCompact (closure W) ∧
      K ⊆ W ∧ closure W ⊆ U ∧ ∀ β ∈ V,
        IsFoldNondegenerateOn K (fun j => φ (β j)) ∧
        IsFoldNondegenerateOn W (fun j => φ (β j)) ∧
        IsAdmissibleOn W (fun j => φ (β j)) := by
  classical
  obtain ⟨W, hW_open, hL_comp, hKW, hLU⟩ := exists_compact_closure_subset hK hU hKU
  let L : Set (Euc d) := closure W
  let Ωp : Set (Fin d → Euc m) := Set.univ.pi fun _ => A
  have hΩp_open : IsOpen Ωp := isOpen_set_pi Set.finite_univ fun _ _ => hA
  have hΩ_open : IsOpen (Ωp ×ˢ (Set.univ : Set (Euc d))) := hΩp_open.prod isOpen_univ
  have hα₀_mem : α₀ ∈ Ωp := fun j _ => hα₀ j
  let H : (Fin d → Euc m) → Euc d → Euc d := fun β => canonicalEncoding (fun j => φ (β j))
  let Ψ : (Fin d → Euc m) × Euc d → Euc d := fun p => H p.1 p.2
  have hΨ_cd : ContDiffOn ℝ 2 Ψ (Ωp ×ˢ Set.univ) := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp_contDiffOn ?_
    refine contDiffOn_pi.mpr fun j => hφ.comp (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => Euc m) j).comp (ContinuousLinearMap.fst ℝ (Fin d → Euc m)
      (Euc d))).prod (ContinuousLinearMap.snd ℝ (Fin d → Euc m) (Euc d))).contDiff.contDiffOn
      fun p hp => ⟨hp.1 j (mem_univ j), mem_univ _⟩
  let Dmap : (Fin d → Euc m) × Euc d → (Euc d →L[ℝ] Euc d) := fun p => precompSnd (fderiv ℝ Ψ p)
  have hDmap_cd : ContDiffOn ℝ 1 Dmap (Ωp ×ˢ Set.univ) :=
    precompSnd.contDiff.comp_contDiffOn (hΨ_cd.fderiv_of_isOpen hΩ_open (by norm_num))
  have hDmap_eq : ∀ β ∈ Ωp, ∀ y : Euc d, Dmap (β, y) = fderiv ℝ (H β) y := fun β hβ y =>
    fderiv_snd_slice hΩp_open isOpen_univ (hΨ_cd.of_le (by norm_num)) hβ (mem_univ y)
  let detL : (Fin d → Euc m) × Euc d → ℝ := fun p => LinearMap.det (Dmap p).toLinearMap
  have hdetL_cd : ContDiffOn ℝ 1 detL (Ωp ×ˢ Set.univ) :=
    ContinuousLinearMap.contDiff_det.comp_contDiffOn hDmap_cd
  have hdetL_eq : ∀ β ∈ Ωp, ∀ y : Euc d, detL (β, y) = jacobianDet (fun j => φ (β j)) y :=
    fun β hβ y => by rw [jacobianDet_def, ← hDmap_eq β hβ y]
  let dJmap : (Fin d → Euc m) × Euc d → (Euc d →L[ℝ] ℝ) := fun p => precompSnd (fderiv ℝ detL p)
  have hdJmap_cont : ContinuousOn dJmap (Ωp ×ˢ Set.univ) :=
    precompSnd.continuous.comp_continuousOn (hdetL_cd.continuousOn_fderiv_of_isOpen hΩ_open le_rfl)
  have hdJmap_eq : ∀ β ∈ Ωp, ∀ y : Euc d,
      dJmap (β, y) = fderiv ℝ (jacobianDet (fun j => φ (β j))) y := fun β hβ y => by
    rw [show jacobianDet (fun j => φ (β j)) = fun y' => detL (β, y') from
      funext fun y' => (hdetL_eq β hβ y').symm]
    exact fderiv_snd_slice hΩp_open isOpen_univ hdetL_cd hβ (mem_univ y)
  let Z : Set (Euc d) := L ∩ criticalSet (fun j => φ (α₀ j))
  have hJ0_cont : Continuous (jacobianDet (fun j => φ (α₀ j))) := by
    rw [show jacobianDet (fun j => φ (α₀ j)) = fun y => detL (α₀, y) from
      funext fun y => (hdetL_eq α₀ hα₀_mem y).symm]
    exact hdetL_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun y => ⟨hα₀_mem, mem_univ y⟩
  have hZ_comp : IsCompact Z := hL_comp.of_isClosed_subset (hL_comp.isClosed.inter (by
    rw [show criticalSet (fun j => φ (α₀ j)) = (jacobianDet (fun j => φ (α₀ j))) ⁻¹' {0} from
      Set.ext fun _ => mem_criticalSet_iff_jacobianDet_eq_zero hd]
    exact isClosed_singleton.preimage hJ0_cont)) inter_subset_left
  have hloc_Z : ∀ x : Z, ∃ (Vx : Set (Fin d → Euc m)) (Gx : Set (Euc d)),
      IsOpen Vx ∧ α₀ ∈ Vx ∧ Vx ⊆ Ωp ∧ IsOpen Gx ∧ x.1 ∈ Gx ∧
      ∀ β ∈ Vx, ∀ y ∈ Gx ∩ criticalSet (fun j => φ (β j)),
        IsFoldNondegenerateAt (fun j => φ (β j)) y := fun ⟨x, hxL, hxC⟩ => by
    have hxfold := isFoldNondegenerateAt_iff.mp (hfold x ⟨subset_closure (hLU hxL), hxC⟩)
    have hrkM : (jacMat (Dmap (α₀, x))).rank = d - 1 := by
      rw [jacMat_rank_eq, hDmap_eq α₀ hα₀_mem x]; exact hxfold.1
    obtain ⟨j₀, i₀, hadj₀⟩ := exists_adjugate_ne_zero_of_rank_eq hd _ hrkM
    let vfn : (Fin d → Euc m) × Euc d → Euc d := fun p =>
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => (jacMat (Dmap p)).adjugate k i₀)
    have hv_cont : ContinuousOn vfn (Ωp ×ˢ Set.univ) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun k => continuousOn_adjugate_entry hDmap_cd.continuousOn k i₀)
    have hv0_mem : vfn (α₀, x) ∈ LinearMap.ker (fderiv ℝ (H α₀) x).toLinearMap := by
      rw [← hDmap_eq α₀ hα₀_mem x]
      exact adjugateCol_mem_ker (Dmap (α₀, x)) (by
        rw [hDmap_eq α₀ hα₀_mem x, ← jacobianDet_def]
        exact (mem_criticalSet_iff_jacobianDet_eq_zero hd).mp hxC) i₀
    have hv0_ne : vfn (α₀, x) ≠ 0 := fun h0 => hadj₀ (congrArg (fun z : Euc d => z j₀) h0)
    have hdJ_ne : dJmap (α₀, x) (vfn (α₀, x)) ≠ 0 := by
      rw [hdJmap_eq α₀ hα₀_mem x]; exact hxfold.2 (vfn (α₀, x)) hv0_mem hv0_ne
    let pairFn : (Fin d → Euc m) × Euc d → ℝ × ℝ := fun p =>
      ((jacMat (Dmap p)).adjugate j₀ i₀, dJmap p (vfn p))
    have hpair_cont : ContinuousOn pairFn (Ωp ×ˢ Set.univ) :=
      (continuousOn_adjugate_entry hDmap_cd.continuousOn j₀ i₀).prodMk
        (hdJmap_cont.clm_apply hv_cont)
    obtain ⟨Vx, Gx, hVx_op, hα₀Vx, hGx_op, hxGx, hprod_sub⟩ := mem_nhds_prod_iff'.mp
      ((hpair_cont.isOpen_inter_preimage hΩ_open (isOpen_ne.prod isOpen_ne)).mem_nhds
        ⟨⟨hα₀_mem, mem_univ x⟩, hadj₀, hdJ_ne⟩)
    refine ⟨Vx, Gx, hVx_op, hα₀Vx, fun β hβ => (hprod_sub (mk_mem_prod hβ hxGx)).1.1,
      hGx_op, hxGx, fun β hβ y ⟨hyGx, hyC⟩ => ?_⟩
    have hmem := hprod_sub (mk_mem_prod hβ hyGx)
    have hβΩ : β ∈ Ωp := hmem.1.1
    have hrk_ge : d - 1 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (H β) y).toLinearMap) := by
      rw [← hDmap_eq β hβΩ y, ← jacMat_rank_eq]
      exact rank_ge_pred_of_adjugate_ne_zero _ hmem.2.1
    have hrk_eq : Module.finrank ℝ (LinearMap.range (fderiv ℝ (H β) y).toLinearMap) = d - 1 :=
      le_antisymm (mem_criticalSet_iff.mp hyC) hrk_ge
    rw [isFoldNondegenerateAt_iff]
    refine ⟨hrk_eq, fun w hw_ker hw0 => ?_⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (H β) y).toLinearMap) = 1 := by
      have hsum := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (H β) y).toLinearMap
      rw [hrk_eq, finrank_euclideanSpace_fin] at hsum; omega
    have hv_mem : vfn (β, y) ∈ LinearMap.ker (fderiv ℝ (H β) y).toLinearMap := by
      rw [← hDmap_eq β hβΩ y]
      exact adjugateCol_mem_ker (Dmap (β, y)) (by
        rw [hDmap_eq β hβΩ y, ← jacobianDet_def]
        exact (mem_criticalSet_iff_jacobianDet_eq_zero hd).mp hyC) i₀
    have hv_ne : vfn (β, y) ≠ 0 := fun hz => hmem.2.1 (congrArg (fun z : Euc d => z j₀) hz)
    have hspan_eq : Submodule.span ℝ {vfn (β, y)} =
        LinearMap.ker (fderiv ℝ (H β) y).toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        (by rw [hker_dim, finrank_span_singleton hv_ne])
    rw [← hspan_eq, Submodule.mem_span_singleton] at hw_ker
    obtain ⟨c, rfl⟩ := hw_ker
    rw [map_smul, smul_eq_mul, mul_ne_zero_iff]
    refine ⟨fun hc => hw0 (by simp [hc]), ?_⟩
    have hdj : dJmap (β, y) (vfn (β, y)) ≠ 0 := hmem.2.2
    rw [hdJmap_eq β hβΩ y] at hdj
    exact hdj
  choose Vx Gx hVx_op hα₀Vx hVxΩ hGx_op hxGx hfold_loc using hloc_Z
  obtain ⟨tZ, htZ⟩ := hZ_comp.elim_finite_subcover (fun x : Z => Gx x) hGx_op
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxGx ⟨x, hx⟩⟩
  let G : Set (Euc d) := ⋃ x ∈ tZ, Gx x
  let V₀ : Set (Fin d → Euc m) := Ωp ∩ ⋂ x ∈ tZ, Vx x
  have hV₀_open : IsOpen V₀ := hΩp_open.inter (isOpen_biInter_finset fun x _ => hVx_op x)
  have hα₀V₀ : α₀ ∈ V₀ := ⟨hα₀_mem, mem_iInter₂.mpr fun x _ => hα₀Vx x⟩
  have hV_final : ∃ V : Set (Fin d → Euc m),
      IsOpen V ∧ α₀ ∈ V ∧ V ⊆ V₀ ∧ ∀ β ∈ V, ∀ y ∈ L \ G, detL (β, y) ≠ 0 := by
    by_cases hLG : (L \ G).Nonempty
    · have hLG_comp : IsCompact (L \ G) := hL_comp.diff (isOpen_biUnion fun x _ => hGx_op x)
      have habs_cont : ContinuousOn (fun y : Euc d => |detL (α₀, y)|) (L \ G) :=
        continuous_abs.comp_continuousOn (hdetL_cd.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun y _ => ⟨hα₀_mem, mem_univ y⟩)
      obtain ⟨y₀, hy₀LG, hy₀_min⟩ := hLG_comp.exists_isMinOn hLG habs_cont
      have hy₀_ne : detL (α₀, y₀) ≠ 0 := fun h0 => hy₀LG.2 (htZ ⟨hy₀LG.1, by
        rw [mem_criticalSet_iff_jacobianDet_eq_zero hd, ← hdetL_eq α₀ hα₀_mem y₀]; exact h0⟩)
      let δ : ℝ := |detL (α₀, y₀)|
      have hloc_LG : ∀ y : ↥(L \ G), ∃ (Vy : Set (Fin d → Euc m)) (Uy : Set (Euc d)),
          IsOpen Vy ∧ α₀ ∈ Vy ∧ IsOpen Uy ∧ y.1 ∈ Uy ∧
          ∀ β ∈ Vy, ∀ y' ∈ Uy, dist (detL (β, y')) (detL (α₀, y.1)) < δ / 2 := fun ⟨y, _⟩ => by
        obtain ⟨Vy, Uy, hVy, hαVy, hUy, hyUy, hsub⟩ := mem_nhds_prod_iff'.mp
          ((hdetL_cd.continuousOn.isOpen_inter_preimage hΩ_open Metric.isOpen_ball).mem_nhds
            ⟨⟨hα₀_mem, mem_univ y⟩, Metric.mem_ball_self (half_pos (abs_pos.mpr hy₀_ne))⟩)
        exact ⟨Vy, Uy, hVy, hαVy, hUy, hyUy, fun β hβ y' hy' => (hsub (mk_mem_prod hβ hy')).2⟩
      choose Vy Uy hVy_op hα₀Vy hUy_op hyUy hdist_y using hloc_LG
      obtain ⟨tLG, htLG⟩ := hLG_comp.elim_finite_subcover (fun y : ↥(L \ G) => Uy y) hUy_op
        fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyUy ⟨y, hy⟩⟩
      refine ⟨V₀ ∩ ⋂ y ∈ tLG, Vy y, hV₀_open.inter (isOpen_biInter_finset fun y _ => hVy_op y),
        ⟨hα₀V₀, mem_iInter₂.mpr fun y _ => hα₀Vy y⟩, inter_subset_left, fun β hβ y' hy' h0 => ?_⟩
      obtain ⟨y, hy_mem, hy'Uy⟩ := mem_iUnion₂.mp (htLG hy')
      have hlt := hdist_y y β (mem_iInter₂.mp hβ.2 y hy_mem) y' hy'Uy
      have hle : δ ≤ |detL (α₀, y.1)| := hy₀_min y.2
      rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
      linarith [abs_pos.mpr hy₀_ne]
    · rw [not_nonempty_iff_eq_empty] at hLG
      exact ⟨V₀, hV₀_open, hα₀V₀, Subset.rfl, fun _ _ y hy => by simp [hLG] at hy⟩
  obtain ⟨V, hV_open, hα₀V, hVV₀, hno_crit⟩ := hV_final
  refine ⟨V, W, hV_open, hα₀V, fun β hβ j => (hVV₀ hβ).1 j (mem_univ j), hW_open, hL_comp,
    hKW, hLU, fun β hβ => ?_⟩
  have hβΩ : β ∈ Ωp := (hVV₀ hβ).1
  have hfold_W : IsFoldNondegenerateOn W (fun j => φ (β j)) := by
    rw [isFoldNondegenerateOn_iff]
    intro y ⟨hyW, hyC⟩
    have hyG : y ∈ G := by
      by_contra hyG
      exact hno_crit β hβ y ⟨subset_closure hyW, hyG⟩
        ((hdetL_eq β hβΩ y).trans ((mem_criticalSet_iff_jacobianDet_eq_zero hd).mp hyC))
    obtain ⟨x, hx_tZ, hyGx⟩ := mem_iUnion₂.mp hyG
    exact hfold_loc x β (mem_iInter₂.mp (hVV₀ hβ).2 x hx_tZ) y ⟨hyGx, hyC⟩
  have hφβ_cd : ∀ j, ContDiffOn ℝ 2 (φ (β j)) W := fun j =>
    hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨hβΩ j (mem_univ j), mem_univ x⟩
  exact ⟨hfold_W.mono hKW, hfold_W, hfold_W.isAdmissibleOn hd hW_open hφβ_cd⟩

end LocalFoldStability

/-! ### Uniform good-witness parameter neighbourhoods -/

section StableGoodWitnesses

private lemma pi_open_subset_of_open {d : ℕ} {P : Type*} [TopologicalSpace P]
    {V : Set (Fin d → P)} {A : Set P} {α₀ : Fin d → P}
    (hV : IsOpen V) (hα₀ : α₀ ∈ V) (hVA : ∀ β ∈ V, ∀ j, β j ∈ A) :
    ∃ U_p : Fin d → Set P,
      (∀ j, α₀ j ∈ U_p j) ∧ (∀ j, IsOpen (U_p j)) ∧ (∀ j, U_p j ⊆ A) ∧
      Set.univ.pi U_p ⊆ V := by
  classical
  obtain ⟨U_p, hUo, hUsub⟩ := isOpen_pi_iff'.mp hV α₀ hα₀
  have hUA : ∀ j, U_p j ⊆ A := fun j α hα => by
    let β := Function.update α₀ j α
    have hβ : β ∈ Set.univ.pi U_p := fun k _ => by
      by_cases hk : k = j
      · subst hk; simpa only [β, Function.update_self] using hα
      · simpa only [β, Function.update_of_ne hk] using (hUo k).2
    simpa only [β, Function.update_self] using hVA β (hUsub hβ) j
  exact ⟨U_p, fun j => (hUo j).2, fun j => (hUo j).1, hUA, hUsub⟩

/-- **Stable Neighbourhoods of Good Witnesses (`thm:stablegoodwitnessneighbourhoods-genexample`)**:
under the local fold non-degeneracy hypotheses on `closure U` for `K ⊆ U`, there exist open
neighbourhoods `α₀ j ∈ U_p j ⊆ A` depending only on `α₀` and `K` such that every Borel
`1`-rectifiable `E ⊆ K` of positive `μH[1]` measure admits some `j` with `0 < μH[1] (φ α '' E)`
for all `α ∈ U_p j`. -/
theorem stableGoodWitnessNeighbourhoods {d m : ℕ} (hd : 1 ≤ d) {A : Set (Euc m)} (hA : IsOpen A)
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ Set.univ))
    {K U : Set (Euc d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {α₀ : Fin d → Euc m} (hα₀ : ∀ j, α₀ j ∈ A)
    (hfold : IsFoldNondegenerateOn (closure U) (fun j => φ (α₀ j))) :
    ∃ U_p : Fin d → Set (Euc m),
      (∀ j, α₀ j ∈ U_p j) ∧ (∀ j, IsOpen (U_p j)) ∧ (∀ j, U_p j ⊆ A) ∧
      ∀ E : Set (Euc d), E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E →
        0 < μH[1] E → ∃ j : Fin d, ∀ α ∈ U_p j, 0 < μH[1] (φ α '' E) := by
  classical
  obtain ⟨V, W, hV_op, hα₀V, hVA, hW_op, _, hKW, _, hstab⟩ :=
    localFoldStability hd hA hφ hK hU hKU hα₀ hfold
  obtain ⟨U_p, hUm, hUo, hUA, hUsub⟩ := pi_open_subset_of_open hV_op hα₀V hVA
  refine ⟨U_p, hUm, hUo, hUA, fun E hEK hEm hEr hEpos => ?_⟩
  by_contra hnone; push Not at hnone
  choose β hβU hβle using hnone
  have hφ_cd : ∀ α ∈ A, ContDiffOn ℝ 1 (φ α) W := fun α hαA =>
    (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ => ⟨hαA, mem_univ _⟩
  exact Set.disjoint_left.mp
    (badParameters_disjoint_admissibleTuplesOn hW_op φ A hφ_cd (hEK.trans hKW) hEm hEr hEpos)
    (fun j => mem_badParameters_iff.mpr ⟨hUA j (hβU j), nonpos_iff_eq_zero.mp (hβle j)⟩)
    (mem_admissibleTuplesOn_iff.mpr
      ⟨fun j => hUA j (hβU j), (hstab β (hUsub fun j _ => hβU j)).2.2⟩)

/-- **Stable Finite Witnesses (`thm:introstablefinitewitnesses`)**: introduction form of
`stableGoodWitnessNeighbourhoods` for jointly `C^2` families that are fold non-degenerate on
`closure U` for compact `K ⊆ U`. -/
theorem introStableFiniteWitnesses {d m : ℕ} (hd : 1 ≤ d) {A : Set (Euc m)} (hA : IsOpen A)
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ Set.univ))
    {K U : Set (Euc d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {α₀ : Fin d → Euc m} (hα₀ : ∀ j, α₀ j ∈ A)
    (hfold : IsFoldNondegenerateOn (closure U) (fun j => φ (α₀ j))) :
    ∃ U_p : Fin d → Set (Euc m),
      (∀ j, α₀ j ∈ U_p j) ∧ (∀ j, IsOpen (U_p j)) ∧ (∀ j, U_p j ⊆ A) ∧
      ∀ E : Set (Euc d), E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E →
        0 < μH[1] E → ∃ j : Fin d, ∀ α ∈ U_p j, 0 < μH[1] (φ α '' E) :=
  stableGoodWitnessNeighbourhoods hd hA hφ hK hU hKU hα₀ hfold

/-- **Global Stable Neighbourhoods of Good Witnesses
(`cor:globalstablegoodwitnessneighbourhoods-genexample`)**: if `φ` is jointly `C^2` on `A ×ˢ univ`
and `fun j => φ (β j)` is globally fold non-degenerate on `Set.univ` for every `β` in an open
neighbourhood `V` of `α₀` inside `A^d`, then there exist open neighbourhoods `α₀ j ∈ U_p j ⊆ A`
such that every positive-length Borel `1`-rectifiable `E ⊆ Euc d` has some `U_p j` consisting
entirely of good witnesses for `E`. -/
theorem globalStableGoodWitnessNeighbourhoods {d m : ℕ} {A : Set (Euc m)}
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ Set.univ))
    {V : Set (Fin d → Euc m)} (hV : IsOpen V) (hVA : ∀ β ∈ V, ∀ j, β j ∈ A)
    {α₀ : Fin d → Euc m} (hα₀V : α₀ ∈ V)
    (hfold : ∀ β ∈ V, IsFoldNondegenerateOn Set.univ (fun j => φ (β j))) :
    ∃ U_p : Fin d → Set (Euc m),
      (∀ j, α₀ j ∈ U_p j) ∧ (∀ j, IsOpen (U_p j)) ∧ (∀ j, U_p j ⊆ A) ∧
      ∀ E : Set (Euc d), MeasurableSet E → TauCeti.CountablyRectifiable 1 E →
        0 < μH[1] E → ∃ j : Fin d, ∀ α ∈ U_p j, 0 < μH[1] (φ α '' E) := by
  classical
  obtain ⟨U_p, hUm, hUo, hUA, hUsub⟩ := pi_open_subset_of_open hV hα₀V hVA
  refine ⟨U_p, hUm, hUo, hUA, fun E hEm hEr hEpos => ?_⟩
  by_cases hd : 1 ≤ d
  · by_contra hnone; push Not at hnone
    choose β hβU hβle using hnone
    have hβV : β ∈ V := hUsub fun j _ => hβU j
    have hφ2 : ∀ α ∈ A, ContDiff ℝ 2 (φ α) := fun α hαA =>
      hφ.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨hαA, mem_univ _⟩
    have hadm : IsAdmissible (fun j => φ (β j)) :=
      (hfold β hβV).isAdmissibleOn hd isOpen_univ fun j => (hφ2 (β j) (hVA β hβV j)).contDiffOn
    exact Set.disjoint_left.mp
      (badParameters_disjoint_admissibleTuples φ A (fun α hα => (hφ2 α hα).of_le one_le_two)
        hEm hEr hEpos)
      (fun j => mem_badParameters_iff.mpr ⟨hUA j (hβU j), nonpos_iff_eq_zero.mp (hβle j)⟩)
      (mem_admissibleTuples_iff.mpr ⟨fun j => hUA j (hβU j), hadm⟩)
  · have : Subsingleton (Euc d) := by rw [show d = 0 by omega]; infer_instance
    have hns : NullSingletonClass (μH[1] : Measure (Euc d)) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff (Euc d) zero_lt_one
    have h0 : μH[1] E = 0 := by
      rcases (subsingleton_of_subsingleton.eq_empty_or_singleton (s := E)) with rfl | ⟨x, rfl⟩
      · exact measure_empty
      · exact @MeasureTheory.measure_singleton (Euc d) _ μH[1] hns x
    exact False.elim (hEpos.ne' h0)

end StableGoodWitnesses

/-! ### Openness of good-witness parameters for a fixed rectifiable set -/

section OpenGoodParameters

private noncomputable def eucOneIsoReal' : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toLinearEquiv
  norm_map' x := by
    have h := EuclideanSpace.norm_eq x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs] at h
    rw [Real.sqrt_sq_eq_abs (x 0)] at h
    simpa [LinearEquiv.trans_apply, Real.norm_eq_abs] using h.symm

private lemma countable_not_accPt_real (D : Set ℝ) :
    {t ∈ D | ¬ AccPt t (𝓟 D)}.Countable := by
  have hex : ∀ t ∈ {t ∈ D | ¬ AccPt t (𝓟 D)}, ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < t ∧ t < (q.2 : ℝ) ∧ Ioo (q.1 : ℝ) q.2 ∩ D ⊆ {t} := fun t ⟨_, hnot⟩ => by
    rw [accPt_iff_nhds] at hnot; push Not at hnot
    obtain ⟨U, hU_nhds, hU_disj⟩ := hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self t hδ)
    obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    exact ⟨(q₁, q₂), hq₁, hq₂, fun s ⟨hsI, hsD⟩ => hU_disj s ⟨hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsI.1, hsI.2])), hsD⟩⟩
  choose q hq₁ hq₂ hqsub using hex
  have hinj : Function.Injective (fun t : ↥{t ∈ D | ¬ AccPt t (𝓟 D)} => q t.1 t.2) :=
    fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq => by
      have h1 := hq₁ t₂ ht₂; have h2 := hq₂ t₂ ht₂
      rw [congrArg Prod.fst heq.symm] at h1; rw [congrArg Prod.snd heq.symm] at h2
      exact Subtype.ext (hqsub t₁ ht₁ ⟨⟨h1, h2⟩, ht₂.1⟩).symm
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma lintegral_abs_deriv_eq_lintegral_encard {D : Set ℝ} {g : ℝ → ℝ} {K : ℝ≥0}
    (hDm : MeasurableSet D) (hg : LipschitzWith K g) :
    ∫⁻ t in D, ENNReal.ofReal |deriv g t| =
      ∫⁻ y : ℝ, ((D ∩ g ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] := by
  have harea := hg.lintegral_normDet_fderiv_eq_lintegral_encard hDm.nullMeasurableSet
  rw [Module.finrank_self, MeasureTheory.Measure.euclideanHausdorffMeasure_one] at harea
  refine (setLIntegral_congr_fun hDm fun t _ => ?_).trans harea
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
    fderiv_apply_one_eq_deriv, Real.norm_eq_abs]

private lemma lintegral_abs_deriv_pos_of_pos_image {D : Set ℝ} {g : ℝ → ℝ} {K : ℝ≥0}
    (hDm : MeasurableSet D) (hImgM : MeasurableSet (g '' D)) (hg : LipschitzWith K g)
    (hpos : 0 < μH[1] (g '' D)) :
    0 < ∫⁻ t in D, ENNReal.ofReal |deriv g t| := by
  rw [lintegral_abs_deriv_eq_lintegral_encard hDm hg]
  have hle : μH[1] (g '' D) ≤ ∫⁻ y : ℝ, ((D ∩ g ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] := by
    calc μH[1] (g '' D) = ∫⁻ _ in g '' D, (1 : ℝ≥0∞) ∂μH[1] := (setLIntegral_one _).symm
      _ ≤ ∫⁻ y in g '' D, ((D ∩ g ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] :=
        setLIntegral_mono' hImgM fun y ⟨t, htD, hgt⟩ => ENat.toENNReal_one.symm.trans_le
          (ENat.toENNReal_mono (Set.one_le_encard_iff_nonempty.mpr ⟨t, htD, hgt⟩))
      _ ≤ ∫⁻ y : ℝ, ((D ∩ g ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] := setLIntegral_le_lintegral _ _
  exact lt_of_lt_of_le hpos hle

private lemma pos_image_of_lintegral_abs_deriv_pos {D : Set ℝ} {g : ℝ → ℝ} {K : ℝ≥0}
    (hDm : MeasurableSet D) (hg : LipschitzWith K g)
    (hpos : 0 < ∫⁻ t in D, ENNReal.ofReal |deriv g t|) :
    0 < μH[1] (g '' D) := by
  by_contra h0
  have hsupp : Function.support (fun y : ℝ => ((D ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) ⊆ g '' D :=
    fun y hy => by_contra fun hy_not => hy (by
      have hem : D ∩ g ⁻¹' {y} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun t ⟨htD, hgt⟩ => hy_not ⟨t, htD, hgt⟩
      simp [hem])
  exact hpos.ne' (by rw [lintegral_abs_deriv_eq_lintegral_encard hDm hg,
    ← setLIntegral_eq_of_support_subset hsupp,
    setLIntegral_measure_zero _ _ (nonpos_iff_eq_zero.mp (not_lt.mp h0))])

private lemma ae_deriv_extend_eq {d : ℕ} {U_K : Set (Euc d)} (hUK : IsOpen U_K)
    {φ₀ : Euc d → ℝ} (hφ₀ : ContDiffOn ℝ 1 φ₀ U_K) {D : Set ℝ} {γ : ℝ → Euc d} {g : ℝ → ℝ}
    {K L : ℝ≥0} (hγ : LipschitzWith K γ) (hg : LipschitzWith L g) (hDU : γ '' D ⊆ U_K)
    (hEq : EqOn g (φ₀ ∘ γ) D) :
    ∀ᵐ t ∂volume, t ∈ D → deriv g t = fderiv ℝ φ₀ (γ t) (deriv γ t) := by
  have hacc := measure_eq_zero_iff_ae_notMem.mp ((countable_not_accPt_real D).measure_zero volume)
  filter_upwards [hg.ae_differentiableAt, hγ.ae_differentiableAt, hacc] with t htg htγ hta htD
  have hpt_acc : AccPt t (𝓟 D) := by by_contra hnot; exact hta ⟨htD, hnot⟩
  have _ : (𝓝[D \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp hpt_acc
  have hφ_diff : DifferentiableAt ℝ φ₀ (γ t) :=
    (hφ₀.differentiableOn one_ne_zero).differentiableAt (hUK.mem_nhds (hDU ⟨t, htD, rfl⟩))
  have hw1 : HasDerivWithinAt g (fderiv ℝ φ₀ (γ t) (deriv γ t)) D t :=
    (hφ_diff.hasFDerivAt.comp_hasDerivAt t htγ.hasDerivAt).hasDerivWithinAt.congr hEq (hEq htD)
  have hw2 : HasDerivWithinAt g (deriv g t) D t := htg.hasDerivAt.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hw1 hw2
  exact tendsto_nhds_unique hw2 hw1

private lemma exists_closedBall_lipschitz_cover {d m : ℕ} {K U_K : Set (Euc d)} (hK : IsCompact K)
    (hUK : IsOpen U_K) (hKUK : K ⊆ U_K) {A : Set (Euc m)} (hA : IsOpen A)
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 1 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ U_K))
    {α₀ : Euc m} (hα₀A : α₀ ∈ A) :
    ∃ (ρ₀ : ℝ) (tK : Finset K) (ry : K → ℝ) (My : K → ℝ≥0),
      0 < ρ₀ ∧ Metric.closedBall α₀ ρ₀ ⊆ A ∧
      (∀ y, 0 < ry y) ∧ (∀ y, Metric.ball y.1 (ry y) ⊆ U_K) ∧
      (K ⊆ ⋃ y ∈ tK, Metric.ball y.1 (ry y / 2)) ∧
      ∀ y, ∀ α ∈ Metric.closedBall α₀ ρ₀,
        LipschitzOnWith (My y) (φ α) (Metric.ball y.1 (ry y / 2)) := by
  classical
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp hA α₀ hα₀A
  let ρ₀ : ℝ := rA / 2
  have hρ₀ : 0 < ρ₀ := half_pos hrA
  have hclA : Metric.closedBall α₀ ρ₀ ⊆ A :=
    (Metric.closedBall_subset_ball (half_lt_self hrA)).trans hballA
  let dF : Euc m × Euc d → (Euc d →L[ℝ] ℝ) :=
    fun p => precompSnd (fderiv ℝ (fun q : Euc m × Euc d => φ q.1 q.2) p)
  have hdF_cont : ContinuousOn dF (A ×ˢ U_K) :=
    precompSnd.continuous.comp_continuousOn (hφ.continuousOn_fderiv_of_isOpen (hA.prod hUK) le_rfl)
  choose ry hry_pos hry_sub using fun y : K => Metric.isOpen_iff.mp hUK y.1 (hKUK y.2)
  have hMy : ∀ y : K, ∃ M : ℝ≥0, ∀ α ∈ Metric.closedBall α₀ ρ₀,
      LipschitzOnWith M (φ α) (Metric.ball y.1 (ry y / 2)) := fun y => by
    let S : Set (Euc m × Euc d) := Metric.closedBall α₀ ρ₀ ×ˢ Metric.closedBall y.1 (ry y / 2)
    have hS_sub : S ⊆ A ×ˢ U_K := Set.prod_mono hclA
      ((Metric.closedBall_subset_ball (half_lt_self (hry_pos y))).trans (hry_sub y))
    obtain ⟨pmax, _, hpmax⟩ := ((isCompact_closedBall α₀ ρ₀).prod
      (isCompact_closedBall y.1 (ry y / 2))).exists_isMaxOn
      ⟨(α₀, y.1), Metric.mem_closedBall_self hρ₀.le,
        Metric.mem_closedBall_self (half_pos (hry_pos y)).le⟩
      (continuous_norm.comp_continuousOn (hdF_cont.mono hS_sub))
    refine ⟨‖dF pmax‖₊, fun α hα => ?_⟩
    refine (convex_ball y.1 (ry y / 2)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · intro x hx
      have hφ_slice : ContDiffOn ℝ 1 (φ α) (Metric.ball y.1 (ry y / 2)) :=
        hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ hx' => hS_sub ⟨hα, Metric.ball_subset_closedBall hx'⟩
      exact (hφ_slice.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)
    · intro x hx
      have hmemS : (α, x) ∈ S := ⟨hα, Metric.ball_subset_closedBall hx⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
        ← fderiv_snd_slice hA hUK hφ (hclA hα) (hS_sub hmemS).2]
      exact hpmax hmemS
  choose My hMy_lip using hMy
  obtain ⟨tK, htK⟩ := hK.elim_finite_subcover (fun y : K => Metric.ball y.1 (ry y / 2))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hry_pos ⟨x, hx⟩))⟩
  exact ⟨ρ₀, tK, ry, My, hρ₀, hclA, hry_pos, hry_sub, htK, hMy_lip⟩

private lemma exists_compact_rectifiable_patch_pos {d : ℕ} {K : Set (Euc d)}
    {tK : Finset K} {ry : K → ℝ} {My : K → ℝ≥0} {φ₀ : Euc d → ℝ} {E : Set (Euc d)}
    (hEK : E ⊆ K) (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (htK : K ⊆ ⋃ y ∈ tK, Metric.ball y.1 (ry y / 2))
    (hMy : ∀ y, LipschitzOnWith (My y) φ₀ (Metric.ball y.1 (ry y / 2)))
    (hpos : 0 < μH[1] (φ₀ '' E)) :
    ∃ (γ₀ : ℝ → Euc d) (K₀ : ℝ≥0) (y₀ : K) (D' : Set ℝ),
      LipschitzWith K₀ γ₀ ∧ IsCompact D' ∧ γ₀ '' D' ⊆ E ∧
      γ₀ '' D' ⊆ Metric.ball y₀.1 (ry y₀ / 2) ∧ 0 < μH[1] (φ₀ '' (γ₀ '' D')) := by
  classical
  obtain ⟨A_n, f_n, hA_n, hf_n, hnull⟩ := hEr.exists_bilipschitz_cover
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one] at hnull
  choose Kn _ hLipn _ using hf_n
  let γ : ℕ → ℝ → Euc d := fun n t => f_n n (eucOneIsoReal'.symm t)
  have hγ_lip : ∀ n, LipschitzWith (Kn n) (γ n) := fun n =>
    lipschitzWith_iff_dist_le_mul.2 fun s t => by
      have hdist := (hLipn n).dist_le_mul (eucOneIsoReal'.symm s) (eucOneIsoReal'.symm t)
      rwa [eucOneIsoReal'.symm.isometry.dist_eq] at hdist
  let S_p : ℕ → K → Set ℝ := fun n y =>
    (eucOneIsoReal'.symm ⁻¹' A_n n ∩ γ n ⁻¹' E) ∩ γ n ⁻¹' Metric.ball y.1 (ry y / 2)
  have hS_pm : ∀ n y, MeasurableSet (S_p n y) := fun n y =>
    (((hA_n n).preimage eucOneIsoReal'.symm.continuous.measurable).inter
      (hEm.preimage (hγ_lip n).continuous.measurable)).inter
      (Metric.isOpen_ball.measurableSet.preimage (hγ_lip n).continuous.measurable)
  have hrem_null : μH[1] (φ₀ '' (E \ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y)) = 0 := by
    have hE_null : μH[1] (E \ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y) = 0 := by
      refine measure_mono_null (fun x => ?_) hnull
      rintro ⟨hxE, hxU⟩; refine ⟨hxE, fun hfn => hxU ?_⟩
      rcases mem_iUnion.mp hfn with ⟨n, a, haA, rfl⟩
      obtain ⟨y, hy_tK, hy_ball⟩ := mem_iUnion₂.mp (htK (hEK hxE))
      exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨y, hy_tK, eucOneIsoReal' a,
        ⟨⟨by simpa using haA, by simpa [γ] using hxE⟩, by simpa [γ] using hy_ball⟩, by simp [γ]⟩⟩
    have hsub : E \ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y ⊆
        ⋃ y ∈ tK, ((E \ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y) ∩ Metric.ball y.1 (ry y / 2)) :=
      fun x hx => let ⟨y, hy_tK, hy_ball⟩ := mem_iUnion₂.mp (htK (hEK hx.1))
        mem_iUnion₂.mpr ⟨y, hy_tK, hx, hy_ball⟩
    refine measure_mono_null (image_mono hsub) ?_
    rw [image_iUnion₂]
    refine (measure_biUnion_null_iff tK.countable_toSet).mpr fun y _ => ?_
    have hsub_y :
        (E \ ⋃ n, ⋃ z ∈ tK, γ n '' S_p n z) ∩ Metric.ball y.1 (ry y / 2) ⊆
          Metric.ball y.1 (ry y / 2) :=
      inter_subset_right
    have hle := ((hMy y).mono hsub_y).hausdorffMeasure_image_le zero_le_one
    rw [measure_mono_null inter_subset_left hE_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hex_ny : ∃ n : ℕ, ∃ y ∈ tK, 0 < μH[1] (φ₀ '' (γ n '' S_p n y)) := by
    by_contra h0; push Not at h0
    have hcov : φ₀ '' E ⊆ φ₀ '' (E \ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y) ∪
        ⋃ n, ⋃ y ∈ tK, φ₀ '' (γ n '' S_p n y) := by
      rintro _ ⟨x, hxE, rfl⟩
      by_cases hx : x ∈ ⋃ n, ⋃ y ∈ tK, γ n '' S_p n y
      · rcases mem_iUnion.mp hx with ⟨n, hn⟩
        rcases mem_iUnion₂.mp hn with ⟨y, hy_tK, t, htS, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨y, hy_tK, γ n t, ⟨t, htS, rfl⟩, rfl⟩⟩)
      · exact Or.inl ⟨x, ⟨hxE, hx⟩, rfl⟩
    exact hpos.ne' (measure_mono_null hcov (measure_union_null hrem_null (measure_iUnion_null
      fun n => (measure_biUnion_null_iff tK.countable_toSet).mpr fun y hy =>
        nonpos_iff_eq_zero.mp (h0 n y hy))))
  obtain ⟨n₀, y₀, _, hny₀⟩ := hex_ny
  let T : ℕ → Set ℝ := fun k => S_p n₀ y₀ ∩ Icc (-(k : ℝ)) k
  have hCex : ∀ k m : ℕ, ∃ C, C ⊆ T k ∧ IsCompact C ∧
      volume (T k \ C) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k m =>
    ((hS_pm n₀ y₀).inter measurableSet_Icc).exists_isCompact_sdiff_lt (ne_top_of_le_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  choose C hCsub hCcomp hCdiff using hCex
  have hCnull : ∀ k : ℕ, μH[1] (φ₀ '' (γ n₀ '' (T k \ ⋃ m, C k m))) = 0 := fun k => by
    have hvol : volume (T k \ ⋃ m, C k m) = 0 := le_antisymm (le_of_tendsto_of_tendsto
      tendsto_const_nhds (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun m => (measure_mono (sdiff_subset_sdiff_right
        (subset_iUnion _ m))).trans (hCdiff k m).le)) bot_le
    rw [← MeasureTheory.hausdorffMeasure_real] at hvol
    have h1 := (hγ_lip n₀).hausdorffMeasure_image_le zero_le_one (T k \ ⋃ m, C k m)
    rw [hvol, mul_zero] at h1
    have hsub_t : γ n₀ '' (T k \ ⋃ m, C k m) ⊆ Metric.ball y₀.1 (ry y₀ / 2) := by
      rintro _ ⟨t, ht, rfl⟩; exact (ht.1.1).2
    have h2 := ((hMy y₀).mono hsub_t).hausdorffMeasure_image_le zero_le_one
    rw [nonpos_iff_eq_zero.mp h1, mul_zero] at h2
    exact nonpos_iff_eq_zero.mp h2
  have hT_comp : ∃ D' : Set ℝ, D' ⊆ S_p n₀ y₀ ∧ IsCompact D' ∧
      0 < μH[1] (φ₀ '' (γ n₀ '' D')) := by
    by_contra hnone; push Not at hnone
    have himg_sub : φ₀ '' (γ n₀ '' S_p n₀ y₀) ⊆
        (⋃ k, ⋃ m, φ₀ '' (γ n₀ '' C k m)) ∪ ⋃ k, φ₀ '' (γ n₀ '' (T k \ ⋃ m, C k m)) := by
      rintro _ ⟨_, ⟨t, htS, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_ge |t|
      by_cases hm : t ∈ ⋃ m, C k m
      · obtain ⟨m, htm⟩ := mem_iUnion.mp hm
        exact Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, _, ⟨t, htm, rfl⟩, rfl⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, _, ⟨t, ⟨⟨htS, abs_le.mp hk⟩, hm⟩, rfl⟩, rfl⟩)
    exact hny₀.ne' (measure_mono_null himg_sub (measure_union_null
      (measure_iUnion_null fun k => measure_iUnion_null fun m =>
        nonpos_iff_eq_zero.mp (hnone (C k m) ((hCsub k m).trans inter_subset_left) (hCcomp k m)))
      (measure_iUnion_null hCnull)))
  obtain ⟨D', hD'_sub, hD'_comp, hD'_pos⟩ := hT_comp
  exact ⟨γ n₀, Kn n₀, y₀, D', hγ_lip n₀, hD'_comp,
    (by rintro _ ⟨t, ht, rfl⟩; exact ((hD'_sub ht).1).2),
    (by rintro _ ⟨t, ht, rfl⟩; exact (hD'_sub ht).2), hD'_pos⟩

private lemma eventually_pos_image_of_compact_patch {d m : ℕ} {K U_K : Set (Euc d)}
    (hK : IsCompact K) (hUK : IsOpen U_K) (hKUK : K ⊆ U_K) {A : Set (Euc m)} (hA : IsOpen A)
    {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 1 (fun p : Euc m × Euc d => φ p.1 p.2) (A ×ˢ U_K))
    {α₀ : Euc m} (hα₀A : α₀ ∈ A) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hclA : Metric.closedBall α₀ ρ₀ ⊆ A) {B : Set (Euc d)} {M₀ K₀ : ℝ≥0} {γ₀ : ℝ → Euc d}
    {D' : Set ℝ} (hγ₀_lip : LipschitzWith K₀ γ₀) (hD'_comp : IsCompact D')
    (hγD'_K : γ₀ '' D' ⊆ K) (hγD'_B : γ₀ '' D' ⊆ B)
    (hB_lip : ∀ α ∈ Metric.closedBall α₀ ρ₀, LipschitzOnWith M₀ (φ α) B)
    (hD'_pos : 0 < μH[1] (φ α₀ '' (γ₀ '' D'))) :
    ∀ᶠ α in 𝓝 α₀, α ∈ A ∧ 0 < μH[1] (φ α '' (γ₀ '' D')) := by
  classical
  have hD'_meas : MeasurableSet D' := hD'_comp.isClosed.measurableSet
  have hγD'_UK : γ₀ '' D' ⊆ U_K := hγD'_K.trans hKUK
  have hg_ex : ∀ α : Metric.closedBall α₀ ρ₀, ∃ g : ℝ → ℝ,
      LipschitzWith (lipschitzExtensionConstant ℝ * (M₀ * K₀)) g ∧
      EqOn (φ α.1 ∘ γ₀) g D' := fun α =>
    ((hB_lip α.1 α.2).comp hγ₀_lip.lipschitzOnWith
      fun _ ht => hγD'_B ⟨_, ht, rfl⟩).extend_finite_dimension
  let g : Metric.closedBall α₀ ρ₀ → ℝ → ℝ := fun α => (hg_ex α).choose
  have hg_lip : ∀ α, LipschitzWith (lipschitzExtensionConstant ℝ * (M₀ * K₀)) (g α) :=
    fun α => (hg_ex α).choose_spec.1
  have hg_eq : ∀ α, EqOn (g α) (φ α.1 ∘ γ₀) D' :=
    fun α _ ht => ((hg_ex α).choose_spec.2 ht).symm
  have hg_img : ∀ α, g α '' D' = φ α.1 '' (γ₀ '' D') := fun α => by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h ▸ (hg_eq α ht).symm⟩,
      fun ⟨t, ht, h⟩ => ⟨t, ht, h ▸ hg_eq α ht⟩⟩
  let α₀B : Metric.closedBall α₀ ρ₀ := ⟨α₀, Metric.mem_closedBall_self hρ₀.le⟩
  have hint₀_pos : 0 < ∫⁻ t in D', ENNReal.ofReal |deriv (g α₀B) t| :=
    lintegral_abs_deriv_pos_of_pos_image hD'_meas
      (hD'_comp.image (hg_lip α₀B).continuous).isClosed.measurableSet (hg_lip α₀B)
      (by rw [hg_img α₀B]; exact hD'_pos)
  have hex_k : ∃ k : ℕ, 0 < volume {t ∈ D' | (1 / (k + 1 : ℝ)) ≤ |deriv (g α₀B) t|} := by
    by_contra h0; push Not at h0
    have hF_union : {t ∈ D' | 0 < |deriv (g α₀B) t|} =
        ⋃ k : ℕ, {t ∈ D' | (1 / (k + 1 : ℝ)) ≤ |deriv (g α₀B) t|} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨ht, hp⟩ => let ⟨k, hk⟩ := exists_nat_one_div_lt hp; ⟨k, ht, hk.le⟩,
        fun ⟨_, ht, hl⟩ => ⟨ht, lt_of_lt_of_le (by positivity) hl⟩⟩
    have hae0 : ∀ᵐ t ∂volume, t ∈ D' → ENNReal.ofReal |deriv (g α₀B) t| = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (hF_union ▸ measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h0 k))] with t ht htD'
      exact ENNReal.ofReal_eq_zero.mpr (not_lt.mp fun hgt => ht ⟨htD', hgt⟩)
    exact hint₀_pos.ne' (by rw [setLIntegral_congr_fun_ae hD'_meas hae0]; simp)
  obtain ⟨k₁, hk₁_pos⟩ := hex_k
  let c : ℝ := 1 / (k₁ + 1 : ℝ)
  have hc_pos : 0 < c := by positivity
  let F' : Set ℝ := {t ∈ D' | c ≤ |deriv (g α₀B) t|}
  have hF'_meas : MeasurableSet F' := hD'_meas.inter (measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_deriv (g α₀B))))
  let η : ℝ := c / (2 * max 1 (K₀ : ℝ))
  have hη_pos : 0 < η := by positivity
  let dF : Euc m × Euc d → (Euc d →L[ℝ] ℝ) :=
    fun p => precompSnd (fderiv ℝ (fun q : Euc m × Euc d => φ q.1 q.2) p)
  have hdF_cont : ContinuousOn dF (A ×ˢ U_K) :=
    precompSnd.continuous.comp_continuousOn (hφ.continuousOn_fderiv_of_isOpen (hA.prod hUK) le_rfl)
  have hloc_K : ∀ x : K, ∃ (Vx : Set (Euc m)) (Ux : Set (Euc d)),
      IsOpen Vx ∧ α₀ ∈ Vx ∧ IsOpen Ux ∧ x.1 ∈ Ux ∧
      ∀ α ∈ Vx, ∀ x' ∈ Ux, ‖dF (α, x') - dF (α₀, x.1)‖ < η / 2 := fun ⟨x, hxK⟩ => by
    obtain ⟨Vx, Ux, hVx, hαVx, hUx, hxUx, hsub⟩ := mem_nhds_prod_iff'.mp
      ((hdF_cont.isOpen_inter_preimage (hA.prod hUK) Metric.isOpen_ball).mem_nhds
        ⟨⟨hα₀A, hKUK hxK⟩, Metric.mem_ball_self (half_pos hη_pos)⟩)
    exact ⟨Vx, Ux, hVx, hαVx, hUx, hxUx, fun α hα x' hx' => by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp (hsub (mk_mem_prod hα hx')).2⟩
  choose Vx Ux hVx_op hα₀Vx hUx_op hxUx hdist_K using hloc_K
  obtain ⟨tC, htC⟩ := hK.elim_finite_subcover (fun x : K => Ux x) hUx_op
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxUx ⟨x, hx⟩⟩
  let V_nbhd : Set (Euc m) := Metric.ball α₀ ρ₀ ∩ ⋂ x ∈ tC, Vx x
  have hV_open : IsOpen V_nbhd :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun x _ => hVx_op x)
  have hα₀_V : α₀ ∈ V_nbhd :=
    ⟨Metric.mem_ball_self hρ₀, mem_iInter₂.mpr fun x _ => hα₀Vx x⟩
  refine Filter.mem_of_superset (hV_open.mem_nhds hα₀_V) fun α hαV => ?_
  have hα_cl : α ∈ Metric.closedBall α₀ ρ₀ := Metric.ball_subset_closedBall hαV.1
  let αB : Metric.closedBall α₀ ρ₀ := ⟨α, hα_cl⟩
  have hαA : α ∈ A := hclA hα_cl
  refine ⟨hαA, ?_⟩
  have hφ_slice : ∀ α ∈ A, ContDiffOn ℝ 1 (φ α) U_K := fun α hα =>
    hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => ⟨hα, hx⟩
  have hae₀ := ae_deriv_extend_eq hUK (hφ_slice α₀ hα₀A) hγ₀_lip (hg_lip α₀B) hγD'_UK
    (hg_eq α₀B)
  have haeα := ae_deriv_extend_eq hUK (hφ_slice α hαA) hγ₀_lip (hg_lip αB) hγD'_UK (hg_eq αB)
  have hae_lower : ∀ᵐ t ∂volume, t ∈ F' →
      ENNReal.ofReal (c / 2) ≤ ENNReal.ofReal |deriv (g αB) t| := by
    filter_upwards [hae₀, haeα] with t ht₀ htα htF'
    have hxK : γ₀ t ∈ K := hγD'_K ⟨t, htF'.1, rfl⟩
    obtain ⟨x, hx_tC, hxUx⟩ := mem_iUnion₂.mp (htC hxK)
    have hdiff_op : ‖dF (α, γ₀ t) - dF (α₀, γ₀ t)‖ ≤ η := by
      calc ‖dF (α, γ₀ t) - dF (α₀, γ₀ t)‖
          = ‖(dF (α, γ₀ t) - dF (α₀, x.1)) - (dF (α₀, γ₀ t) - dF (α₀, x.1))‖ := by
            congr 1; abel
        _ ≤ ‖dF (α, γ₀ t) - dF (α₀, x.1)‖ + ‖dF (α₀, γ₀ t) - dF (α₀, x.1)‖ := norm_sub_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add (hdist_K x α (mem_iInter₂.mp hαV.2 x hx_tC)
            (γ₀ t) hxUx).le (hdist_K x α₀ (hα₀Vx x) (γ₀ t) hxUx).le
        _ = η := add_halves η
    have hnorm_diff : |deriv (g αB) t - deriv (g α₀B) t| ≤ c / 2 := by
      rw [htα htF'.1, ht₀ htF'.1, ← Real.norm_eq_abs,
        ← fderiv_snd_slice hA hUK hφ hαA (hKUK hxK),
        ← fderiv_snd_slice hA hUK hφ hα₀A (hKUK hxK), ← sub_apply]
      calc ‖(dF (α, γ₀ t) - dF (α₀, γ₀ t)) (deriv γ₀ t)‖
          ≤ ‖dF (α, γ₀ t) - dF (α₀, γ₀ t)‖ * ‖deriv γ₀ t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * K₀ := mul_le_mul hdiff_op (norm_deriv_le_of_lipschitz hγ₀_lip)
            (norm_nonneg _) hη_pos.le
        _ ≤ η * max 1 (K₀ : ℝ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hη_pos.le
        _ = c / 2 := by
            have hpos_m : (0 : ℝ) < max 1 (K₀ : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            simp only [η]; field_simp [hpos_m.ne']
    have htri : |deriv (g α₀B) t| ≤ |deriv (g αB) t| + |deriv (g αB) t - deriv (g α₀B) t| := by
      have hsub := abs_sub_le (deriv (g α₀B) t) (deriv (g αB) t) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at hsub
      linarith
    exact ENNReal.ofReal_le_ofReal (by linarith [htF'.2, hnorm_diff, htri])
  have hint_pos : 0 < ∫⁻ t in D', ENNReal.ofReal |deriv (g αB) t| :=
    ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hc_pos)).ne' hk₁_pos.ne').trans_eq
      (setLIntegral_const F' _).symm).trans_le
      ((setLIntegral_mono_ae' hF'_meas hae_lower).trans (lintegral_mono_set fun _ ht => ht.1))
  have hgD'_pos := pos_image_of_lintegral_abs_deriv_pos hD'_meas (hg_lip αB) hint_pos
  rwa [hg_img αB] at hgD'_pos

/-- **Openness of the Good-Witness Condition (`prop:fixedgoodwitnessopen-genexample`)**:
for a fixed compact `K : Set (Euc d)`, open `A : Set (Euc m)`, jointly `C^1` map `φ` on an open
neighborhood `W ⊇ A ×ˢ K`, and a Borel `1`-rectifiable subset `E ⊆ K`, the set
`goodParameters φ A E` is open in `Euc m`. -/
theorem isOpen_goodParameters {d m : ℕ} {K : Set (Euc d)} (hK : IsCompact K)
    {A : Set (Euc m)} (hA : IsOpen A) {W : Set (Euc m × Euc d)} (hW : IsOpen W)
    (hAKW : A ×ˢ K ⊆ W) {φ : Euc m → Euc d → ℝ}
    (hφ : ContDiffOn ℝ 1 (fun p : Euc m × Euc d => φ p.1 p.2) W)
    {E : Set (Euc d)} (hEK : E ⊆ K) (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) :
    IsOpen (goodParameters φ A E) := by
  rw [isOpen_iff_mem_nhds]
  intro α₀ hα₀
  obtain ⟨hα₀A, hpos₀⟩ := mem_goodParameters_iff.mp hα₀
  have hsub₀ : ({α₀} : Set (Euc m)) ×ˢ K ⊆ W := by
    rintro ⟨α, x⟩ ⟨hα, hx⟩
    rw [mem_singleton_iff] at hα
    exact hAKW ⟨hα ▸ hα₀A, hx⟩
  obtain ⟨V₀, U_K, hV₀, hUK, hα₀V₀, hKUK, hVU_W⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW hsub₀
  let A₀ : Set (Euc m) := A ∩ V₀
  have hA₀ : IsOpen A₀ := hA.inter hV₀
  have hα₀A₀ : α₀ ∈ A₀ := ⟨hα₀A, hα₀V₀ (mem_singleton α₀)⟩
  have hφ₀ : ContDiffOn ℝ 1 (fun p : Euc m × Euc d => φ p.1 p.2) (A₀ ×ˢ U_K) :=
    hφ.mono (fun _ hp => hVU_W ⟨hp.1.2, hp.2⟩)
  obtain ⟨ρ₀, tK, ry, My, hρ₀, hclA, -, -, htK, hMy_lip⟩ :=
    exists_closedBall_lipschitz_cover hK hUK hKUK hA₀ hφ₀ hα₀A₀
  obtain ⟨γ₀, K₀, y₀, D', hγ₀_lip, hD'_comp, hγD'_E, hγD'_ball, hD'_pos⟩ :=
    exists_compact_rectifiable_patch_pos hEK hEm hEr htK
      (fun y => hMy_lip y α₀ (Metric.mem_closedBall_self hρ₀.le)) hpos₀
  refine (eventually_pos_image_of_compact_patch hK hUK hKUK hA₀ hφ₀ hα₀A₀ hρ₀ hclA hγ₀_lip
    hD'_comp (hγD'_E.trans hEK) hγD'_ball (hMy_lip y₀) hD'_pos).mono fun α ⟨hαA₀, hposα⟩ => ?_
  exact mem_goodParameters_iff.mpr ⟨hαA₀.1, hposα.trans_le (measure_mono (image_mono hγD'_E))⟩

end OpenGoodParameters

/-! ### Global instability and the escaping critical line counterexample -/

section EscapingCriticalLine

/-- The two-parameter escaping-critical-line family (`ex:globalinstabilityescapingcriticalline`):
`φ_{0,ε}(x, y) = x` and `φ_{1,ε}(x, y) = (1 - ε * x)^2 * y`. -/
def escapingCriticalLine (ε : ℝ) (j : Fin 2) (x : Euc 2) : ℝ :=
  ![fun x : Euc 2 => x 0, fun x : Euc 2 => (1 - ε * x 0) ^ 2 * x 1] j x

theorem escapingCriticalLine_def (ε : ℝ) (j : Fin 2) (x : Euc 2) :
    escapingCriticalLine ε j x =
      ![fun x : Euc 2 => x 0, fun x : Euc 2 => (1 - ε * x 0) ^ 2 * x 1] j x :=
  rfl

@[simp]
theorem escapingCriticalLine_zero (ε : ℝ) (x : Euc 2) :
    escapingCriticalLine ε 0 x = x 0 :=
  rfl

@[simp]
theorem escapingCriticalLine_one (ε : ℝ) (x : Euc 2) :
    escapingCriticalLine ε 1 x = (1 - ε * x 0) ^ 2 * x 1 :=
  rfl

/-- Joint smoothness (`C^∞`) of `(ε, x) ↦ escapingCriticalLine ε j x` on `ℝ × Euc 2`. -/
theorem escapingCriticalLine_contDiff (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × Euc 2 => escapingCriticalLine p.1 j p.2) := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  fin_cases j
  · exact hx0
  · exact ((contDiff_const.sub (contDiff_fst.mul hx0)).pow 2).mul hx1

/-- At `ε = 0`, the canonical encoding of `escapingCriticalLine 0` is the identity on `Euc 2`. -/
theorem escapingCriticalLine_zero_eq :
    canonicalEncoding (escapingCriticalLine 0) = id := by
  funext x; ext j; fin_cases j <;> simp [canonicalEncoding_apply]

/-- At `ε = 0`, `escapingCriticalLine 0` has empty critical set and is globally fold
non-degenerate on `Euc 2`. -/
theorem escapingCriticalLine_zero_isFoldNondegenerateOn :
    criticalSet (escapingCriticalLine 0) = ∅ ∧
      IsFoldNondegenerateOn Set.univ (escapingCriticalLine 0) := by
  have hcrit : criticalSet (escapingCriticalLine 0) = ∅ := by
    ext x
    rw [mem_criticalSet_iff, escapingCriticalLine_zero_eq, (hasFDerivAt_id x).fderiv,
      ContinuousLinearMap.coe_id, LinearMap.range_id, finrank_top, finrank_euclideanSpace_fin]
    simp
  refine ⟨hcrit, ?_⟩
  rw [isFoldNondegenerateOn_iff, hcrit, inter_empty]; intro _ h; exact h.elim

private lemma hasFDerivAt_one_sub_mul_coord0 (ε : ℝ) (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => 1 - ε * y 0)
      ((-ε) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul ε
  have hsub : HasFDerivAt (fun y : Euc 2 => 1 - ε * y 0)
      (-(ε • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := h0.const_sub 1
  exact hsub.congr_fderiv (neg_smul ε _).symm

private lemma hasFDerivAt_escapingCriticalLine_one (ε : ℝ) (x : Euc 2) :
    HasFDerivAt (escapingCriticalLine ε 1)
      ((-2 * ε * (1 - ε * x 0) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ((1 - ε * x 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have hlin := hasFDerivAt_one_sub_mul_coord0 ε x
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  rw [show escapingCriticalLine ε 1 = fun y : Euc 2 => (1 - ε * y 0) ^ 2 * y 1 from
    funext (escapingCriticalLine_one ε)]
  refine ((hlin.pow 2).mul h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, PiLp.proj_apply]
  ring

/-- Explicit formula for the Jacobian determinant `J_ε(x) = (1 - ε x₀)^2`. -/
theorem escapingCriticalLine_jacobianDet (ε : ℝ) (x : Euc 2) :
    jacobianDet (escapingCriticalLine ε) x = (1 - ε * x 0) ^ 2 := by
  have hd0 : DifferentiableAt ℝ (escapingCriticalLine ε 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hd1 : DifferentiableAt ℝ (escapingCriticalLine ε 1) x :=
    (hasFDerivAt_escapingCriticalLine_one ε x).differentiableAt
  rw [jacobianDet_eq_det_fderiv (Fin.forall_fin_two.mpr ⟨hd0, hd1⟩)]
  have hf0 : fderiv ℝ (escapingCriticalLine ε 0) x = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
  have hf1 := (hasFDerivAt_escapingCriticalLine_one ε x).fderiv
  simp [Matrix.det_fin_two, hf0, hf1, add_apply, smul_apply, PiLp.proj_apply,
    EuclideanSpace.basisFun_apply]

/-- For `ε ≠ 0`, the critical locus of `escapingCriticalLine ε` is `{p : Euc 2 | p 0 = 1 / ε}`. -/
theorem escapingCriticalLine_criticalSet {ε : ℝ} (hε : ε ≠ 0) :
    criticalSet (escapingCriticalLine ε) = {p : Euc 2 | p 0 = 1 / ε} := by
  ext p
  rw [mem_criticalSet_iff_jacobianDet_eq_zero (by norm_num),
    escapingCriticalLine_jacobianDet, mem_ofPred_eq, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => (eq_div_iff hε).mpr (by linarith), fun h => by rw [h, mul_div_cancel₀ _ hε]⟩

/-- For `ε ≠ 0`, `criticalSet (escapingCriticalLine ε)` is a `C^1` critical hypersurface on which
the tangential rank of `canonicalEncoding (escapingCriticalLine ε)` vanishes identically. -/
theorem escapingCriticalLine_tangentialRank_zero {ε : ℝ} (hε : ε ≠ 0) {p : Euc 2}
    (hp : p ∈ criticalSet (escapingCriticalLine ε)) :
    IsCriticalHypersurface (escapingCriticalLine ε) (criticalSet (escapingCriticalLine ε)) ∧
      Module.finrank ℝ (LinearMap.range
        ((fderiv ℝ (canonicalEncoding (escapingCriticalLine ε)) p).toLinearMap.domRestrict
          (tangentSubspace (criticalSet (escapingCriticalLine ε)) p))) = 0 := by
  let Jline : Euc 2 → ℝ := fun x => x 0 - 1 / ε
  have hJ_cont : ContDiff ℝ 1 Jline :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const
  have hJ_fd : ∀ x : Euc 2, fderiv ℝ Jline x = EuclideanSpace.proj (𝕜 := ℝ) 0 := fun x =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (1 / ε)).fderiv
  have hJ_reg : ∀ y ∈ {z ∈ (Set.univ : Set (Euc 2)) | Jline z = 0}, fderiv ℝ Jline y ≠ 0 :=
    fun y _ h0 => by
      have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) h0
      rw [hJ_fd] at this; simp at this
  obtain ⟨hsub, htan⟩ := regularLevelSet_submanifold_on (by norm_num : 1 ≤ 2) isOpen_univ
    hJ_cont.contDiffOn hJ_reg
  have hset : {z ∈ (Set.univ : Set (Euc 2)) | Jline z = 0} =
      criticalSet (escapingCriticalLine ε) := by
    rw [escapingCriticalLine_criticalSet hε]; ext x; simp [Jline, sub_eq_zero]
  rw [hset] at hsub htan
  refine ⟨isCriticalHypersurface_iff.mpr ⟨hsub, Subset.rfl⟩, ?_⟩
  have hp0 : p 0 = 1 / ε := by simpa [escapingCriticalLine_criticalSet hε] using hp
  have hdom0 : (fderiv ℝ (canonicalEncoding (escapingCriticalLine ε)) p).toLinearMap.domRestrict
      (tangentSubspace (criticalSet (escapingCriticalLine ε)) p) = 0 := by
    ext ⟨v, hv⟩ j
    rw [htan p hp, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hJ_fd] at hv
    have hv0 : v 0 = 0 := by simpa using hv
    have hd0 : DifferentiableAt ℝ (escapingCriticalLine ε 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hd1 : DifferentiableAt ℝ (escapingCriticalLine ε 1) p :=
      (hasFDerivAt_escapingCriticalLine_one ε p).differentiableAt
    have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (escapingCriticalLine ε i) p :=
      Fin.forall_fin_two.mpr ⟨hd0, hd1⟩
    change ((fderiv ℝ (canonicalEncoding (escapingCriticalLine ε)) p) v) j = 0
    rw [fderiv_canonicalEncoding_apply hdiff j]
    have h0 : fderiv ℝ (escapingCriticalLine ε 0) p v = 0 := by
      have hf0 : fderiv ℝ (escapingCriticalLine ε 0) p = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
      rw [hf0]; exact hv0
    have h1 : fderiv ℝ (escapingCriticalLine ε 1) p v = 0 := by
      rw [(hasFDerivAt_escapingCriticalLine_one ε p).fderiv]; simp [hp0, hε]
    fin_cases j <;> [exact h0; exact h1]
  rw [hdom0, LinearMap.range_zero, finrank_bot]

/-- For `ε ≠ 0`, `escapingCriticalLine ε` fails the tangential-immersion condition on its
critical locus. -/
theorem escapingCriticalLine_not_isTangentialImmersion {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsTangentialImmersionOn (escapingCriticalLine ε) (criticalSet (escapingCriticalLine ε)) := by
  intro htan
  have hp : WithLp.toLp 2 ![1 / ε, 0] ∈ criticalSet (escapingCriticalLine ε) := by
    rw [escapingCriticalLine_criticalSet hε]; rfl
  have hr0 := (escapingCriticalLine_tangentialRank_zero hε hp).2
  have hr1 := (isTangentialImmersionOn_iff.mp htan) _ hp
  rw [hr0] at hr1; omega

/-- For `ε ≠ 0`, `escapingCriticalLine ε` fails fold non-degeneracy at every point of its
critical locus. -/
theorem escapingCriticalLine_not_isFoldNondegenerate {ε : ℝ} (hε : ε ≠ 0) :
    (∀ p ∈ criticalSet (escapingCriticalLine ε),
        ¬ IsFoldNondegenerateAt (escapingCriticalLine ε) p) ∧
      ¬ IsFoldNondegenerateOn Set.univ (escapingCriticalLine ε) := by
  have hpt : ∀ p ∈ criticalSet (escapingCriticalLine ε),
      ¬ IsFoldNondegenerateAt (escapingCriticalLine ε) p := fun p hp hfold => by
    rw [isFoldNondegenerateAt_iff] at hfold
    have hp0 : p 0 = 1 / ε := by simpa [escapingCriticalLine_criticalSet hε] using hp
    let v : Euc 2 := EuclideanSpace.basisFun (Fin 2) ℝ 1
    have hv_ker : v ∈
        LinearMap.ker (fderiv ℝ (canonicalEncoding (escapingCriticalLine ε)) p).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      ext j
      have hd0 : DifferentiableAt ℝ (escapingCriticalLine ε 0) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have hd1 : DifferentiableAt ℝ (escapingCriticalLine ε 1) p :=
        (hasFDerivAt_escapingCriticalLine_one ε p).differentiableAt
      have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (escapingCriticalLine ε i) p :=
        Fin.forall_fin_two.mpr ⟨hd0, hd1⟩
      change ((fderiv ℝ (canonicalEncoding (escapingCriticalLine ε)) p) v) j = 0
      rw [fderiv_canonicalEncoding_apply hdiff j]
      have h0 : fderiv ℝ (escapingCriticalLine ε 0) p v = 0 := by
        have hf0 : fderiv ℝ (escapingCriticalLine ε 0) p = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
        rw [hf0]; simp [v]
      have h1 : fderiv ℝ (escapingCriticalLine ε 1) p v = 0 := by
        rw [(hasFDerivAt_escapingCriticalLine_one ε p).fderiv]; simp [hp0, hε]
      fin_cases j <;> [exact h0; exact h1]
    have hlin := hasFDerivAt_one_sub_mul_coord0 ε p
    have hdJ : fderiv ℝ (jacobianDet (escapingCriticalLine ε)) p v = 0 := by
      rw [funext (escapingCriticalLine_jacobianDet ε), (hlin.pow 2).fderiv]; simp [hp0, hε]
    exact hfold.2 v hv_ker ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1) hdJ
  refine ⟨hpt, fun hfold => ?_⟩
  let p : Euc 2 := WithLp.toLp 2 ![1 / ε, 0]
  have hp : p ∈ criticalSet (escapingCriticalLine ε) := by
    rw [escapingCriticalLine_criticalSet hε]; rfl
  exact hpt p hp (isFoldNondegenerateOn_iff.mp hfold p ⟨mem_univ p, hp⟩)

/-- For `ε ≠ 0`, the unit segment `E ε` along the critical line `x₀ = 1 / ε` is compact,
measurable, countably `1`-rectifiable with `μH[1] (E ε) = 1`, yet every coordinate projection
`escapingCriticalLine ε j '' E ε` has `μH[1]`-measure `0`. -/
theorem escapingCriticalLine_badSegment {ε : ℝ} (hε : ε ≠ 0) :
    let E : Set (Euc 2) := {WithLp.toLp 2 ![1 / ε, t] | t ∈ Icc (0 : ℝ) 1}
    IsCompact E ∧ MeasurableSet E ∧ TauCeti.CountablyRectifiable 1 E ∧
      μH[1] E = 1 ∧ ∀ j : Fin 2, μH[1] (escapingCriticalLine ε j '' E) = 0 := by
  intro E
  let γ : ℝ → Euc 2 := fun t => WithLp.toLp 2 ![1 / ε, t]
  have hE_eq : E = γ '' Icc 0 1 := by
    ext x; simp only [E, γ, mem_ofPred_eq, mem_image]
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun s t => by
    rw [EuclideanSpace.dist_eq, Real.dist_eq]
    simp only [γ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sub_self, abs_zero, zero_pow two_ne_zero, zero_add]
    exact Real.sqrt_sq (abs_nonneg _)
  have hcomp : IsCompact E := hE_eq ▸ isCompact_Icc.image hγ_iso.continuous
  have hrect : TauCeti.CountablyRectifiable 1 E := by
    rw [countablyRectifiable_one_iff_exists_lipschitzWith]
    refine ⟨fun _ => γ, fun _ => ⟨1, hγ_iso.lipschitzWith⟩, ?_⟩
    have hem : E \ ⋃ _ : ℕ, Set.range γ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, _, rfl⟩, h⟩
      exact h (mem_iUnion.mpr ⟨0, t, rfl⟩)
    rw [hem, measure_empty]
  have hlen : μH[1] E = 1 := by
    rw [hE_eq, hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hproj : ∀ j : Fin 2, μH[1] (escapingCriticalLine ε j '' E) = 0 := fun j => by
    have hns : NullSingletonClass (μH[1] : Measure ℝ) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff ℝ zero_lt_one
    fin_cases j
    · exact measure_mono_null (by rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; simp)
        (@MeasureTheory.measure_singleton ℝ _ μH[1] hns (1 / ε))
    · exact measure_mono_null (by
        rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; simp [escapingCriticalLine_one, mul_inv_cancel₀ hε])
        (@MeasureTheory.measure_singleton ℝ _ μH[1] hns 0)
  exact ⟨hcomp, hcomp.isClosed.measurableSet, hrect, hlen, hproj⟩

end EscapingCriticalLine

/-! ### Comparison with Peres--Schlag transversality -/

section PeresSchlagComparison

/-- The normalized two-point difference `(Φ α x - Φ α y) / ‖x - y‖` used in Peres--Schlag
transversality (`subsec:peresschlagcomparison-genexample`). -/
noncomputable def normalizedTwoPointDiff {P : Type*} {d : ℕ} (Φ : P → Euc d → ℝ) (α : P)
    (x y : Euc d) : ℝ :=
  (Φ α x - Φ α y) / ‖x - y‖

theorem normalizedTwoPointDiff_def {P : Type*} {d : ℕ} (Φ : P → Euc d → ℝ) (α : P)
    (x y : Euc d) :
    normalizedTwoPointDiff Φ α x y = (Φ α x - Φ α y) / ‖x - y‖ :=
  rfl

@[simp, grind =]
theorem normalizedTwoPointDiff_apply {P : Type*} {d : ℕ} (Φ : P → Euc d → ℝ) (α : P)
    (x y : Euc d) :
    normalizedTwoPointDiff Φ α x y = (Φ α x - Φ α y) / ‖x - y‖ :=
  rfl

/-- Peres--Schlag order-zero transversality at `α` on `K` (`eq:peresschlagorderzero-genexample`):
there exists `c > 0` such that whenever `x, y ∈ K` are distinct and
`|normalizedTwoPointDiff Φ α x y| ≤ c`, the parameter gradient satisfies
`c ≤ ‖fderiv ℝ (fun p => normalizedTwoPointDiff Φ p x y) α‖`. -/
def IsPeresSchlagOrderZero {d m : ℕ} (Φ : Euc m → Euc d → ℝ) (K : Set (Euc d))
    (α : Euc m) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
    |normalizedTwoPointDiff Φ α x y| ≤ c →
      c ≤ ‖fderiv ℝ (fun p => normalizedTwoPointDiff Φ p x y) α‖

theorem isPeresSchlagOrderZero_def {d m : ℕ} (Φ : Euc m → Euc d → ℝ) (K : Set (Euc d))
    (α : Euc m) :
    IsPeresSchlagOrderZero Φ K α =
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        |normalizedTwoPointDiff Φ α x y| ≤ c →
          c ≤ ‖fderiv ℝ (fun p => normalizedTwoPointDiff Φ p x y) α‖) :=
  rfl

@[simp, grind =]
theorem isPeresSchlagOrderZero_iff {d m : ℕ} {Φ : Euc m → Euc d → ℝ} {K : Set (Euc d)}
    {α : Euc m} :
    IsPeresSchlagOrderZero Φ K α ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        |normalizedTwoPointDiff Φ α x y| ≤ c →
          c ≤ ‖fderiv ℝ (fun p => normalizedTwoPointDiff Φ p x y) α‖ :=
  Iff.rfl

/-- If `K` contains two distinct points `x ≠ y` at which `Φ p x = Φ p y` for every parameter
`p`, then Peres--Schlag order-zero transversality fails at every `α`. -/
theorem not_isPeresSchlagOrderZero_of_exists_distinct_eq {d m : ℕ} {Φ : Euc m → Euc d → ℝ}
    {K : Set (Euc d)} {α : Euc m}
    (hex : ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ∀ p, Φ p x = Φ p y) :
    ¬ IsPeresSchlagOrderZero Φ K α := by
  intro hps
  rw [isPeresSchlagOrderZero_iff] at hps
  obtain ⟨c, hc, hbd⟩ := hps; obtain ⟨x, hxK, y, hyK, hne, heq⟩ := hex
  have hfun0 : (fun p => normalizedTwoPointDiff Φ p x y) = fun _ => 0 := by
    ext p; simp [normalizedTwoPointDiff, heq p]
  have hle := hbd x hxK y hyK hne (by simp [normalizedTwoPointDiff, heq α, hc.le])
  rw [hfun0, fderiv_const_apply, norm_zero] at hle
  linarith

/-- The pinned squared-distance family `Φ p x = ‖x - p‖ ^ 2` satisfies Peres--Schlag order-zero
transversality uniformly (with constant `c = 2`) on every `K : Set (Euc d)` and every `α`. -/
theorem squaredDistance_isPeresSchlagOrderZero {d : ℕ} (K : Set (Euc d)) (α : Euc d) :
    IsPeresSchlagOrderZero (fun p x : Euc d => ‖x - p‖ ^ 2) K α := by
  rw [isPeresSchlagOrderZero_iff]
  refine ⟨2, by norm_num, fun x _ y _ hxy _ => ?_⟩
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  let L : Euc d →L[ℝ] ℝ := (-2 / ‖x - y‖) • innerSL ℝ (x - y)
  have hfun : (fun p : Euc d => normalizedTwoPointDiff (fun p x => ‖x - p‖ ^ 2) p x y) =
      fun p => (‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖ + L p := by
    ext p; simp only [normalizedTwoPointDiff, L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [norm_sub_sq_real x p, norm_sub_sq_real y p, inner_sub_left]; ring
  have hfd : fderiv ℝ (fun p => normalizedTwoPointDiff (fun p x => ‖x - p‖ ^ 2) p x y) α = L := by
    have hadd := ((hasFDerivAt_const ((‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖) α).add
      L.hasFDerivAt).congr_fderiv (zero_add L)
    rw [hfun]; exact hadd.fderiv
  rw [hfd]
  simp only [L, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_norm, div_mul_cancel₀ _ hnorm_ne, le_refl]

/-- In `Euc 3`, the canonical encoding built from three collinear squared-distance pins
`p j = (j : ℝ) • e₀` has identically vanishing Jacobian determinant everywhere, admits rank-`2`
critical points (such as `e₁`), and fails `IsFoldNondegenerateAt` there. -/
theorem collinearPins3_not_isFoldNondegenerate :
    let e₀ : Euc 3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ : Euc 3 := EuclideanSpace.basisFun (Fin 3) ℝ 1
    let φ : Fin 3 → Euc 3 → ℝ := fun j x => ‖x - (j : ℝ) • e₀‖ ^ 2
    (∀ x : Euc 3, jacobianDet φ x = 0) ∧
      e₁ ∈ criticalSet φ ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap) = 2 ∧
      ¬ IsFoldNondegenerateAt φ e₁ := by
  intro e₀ e₁ φ
  have hfd_j : ∀ (j : Fin 3) (x : Euc 3),
      fderiv ℝ (φ j) x = (2 : ℝ) • innerSL ℝ (x - (j : ℝ) • e₀) := fun j x =>
    (((hasFDerivAt_id x).sub_const ((j : ℝ) • e₀)).norm_sq.congr_fderiv
      (by ext v; simp)).fderiv
  have hdiff_j : ∀ (j : Fin 3) (x : Euc 3), DifferentiableAt ℝ (φ j) x := fun j x =>
    (((hasFDerivAt_id x).sub_const ((j : ℝ) • e₀)).norm_sq).differentiableAt
  have hJ0 : ∀ x : Euc 3, jacobianDet φ x = 0 := fun x => by
    rw [jacobianDet_eq_det_fderiv (fun j => hdiff_j j x)]
    let M := Matrix.of fun i j : Fin 3 => fderiv ℝ (φ i) x (EuclideanSpace.basisFun (Fin 3) ℝ j)
    have hrow : M 2 = (2 : ℝ) • M 1 - M 0 := by
      ext k
      simp only [M, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfd_j,
        smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
        Fin.val_two, Fin.val_one, Fin.val_zero]
      norm_num; ring
    have hupd : M.updateRow 2 ((2 : ℝ) • M 1 - M 0) = M := by
      rw [← hrow, Matrix.updateRow_eq_self]
    change M.det = 0
    rw [← hupd, sub_eq_add_neg, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.det_updateRow_eq_zero (by decide : (1 : Fin 3) ≠ 2),
      ← neg_one_smul ℝ (M 0), Matrix.det_updateRow_smul,
      Matrix.det_updateRow_eq_zero (by decide : (0 : Fin 3) ≠ 2)]
    ring
  have he₀_apply : ∀ v : Euc 3, ⟪e₀, v⟫ = v 0 := fun v => by simp [e₀, PiLp.inner_apply]
  have he₁_apply : ∀ v : Euc 3, ⟪e₁, v⟫ = v 1 := fun v => by simp [e₁, PiLp.inner_apply]
  have hTe₁ : ∀ v : Euc 3, fderiv ℝ (canonicalEncoding φ) e₁ v =
      WithLp.toLp 2 ![2 * v 1, 2 * (v 1 - v 0), 2 * (v 1 - 2 * v 0)] := fun v => by
    ext j
    rw [fderiv_canonicalEncoding_apply (fun i => hdiff_j i e₁) j, hfd_j]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left,
      he₁_apply, he₀_apply]
    fin_cases j <;> simp
  have hT_e₀ : fderiv ℝ (canonicalEncoding φ) e₁ e₀ = WithLp.toLp 2 ![0, -2, -4] := by
    rw [hTe₁]; ext j; (fin_cases j <;> simp [e₀]); norm_num
  have hT_e₁ : fderiv ℝ (canonicalEncoding φ) e₁ e₁ = WithLp.toLp 2 ![2, 2, 2] := by
    rw [hTe₁]; ext j; fin_cases j <;> simp [e₁]
  have hrk_le : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap) ≤ 2 := by
    have hker : LinearMap.ker (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp (by rw [← jacobianDet_def]; exact hJ0 e₁)
    have hsum := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap
    rw [finrank_euclideanSpace_fin] at hsum
    have : 1 ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap) :=
      by by_contra h0; exact hker (Submodule.finrank_eq_zero.mp (by omega))
    omega
  have hrk_ge : 2 ≤ Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap) := by
    let u₀ : Euc 3 := WithLp.toLp 2 ![0, -2, -4]
    let u₁ : Euc 3 := WithLp.toLp 2 ![2, 2, 2]
    have hli : LinearIndependent ℝ ![u₀, u₁] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congrArg (fun z : Euc 3 => z 0) hc
      have h1 := congrArg (fun z : Euc 3 => z 1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, u₀, u₁] at h0 h1
      have hc1 : c 1 = 0 := by linarith
      have hc0 : c 0 = 0 := by linarith
      fin_cases i <;> assumption
    have hle : Submodule.span ℝ (Set.range ![u₀, u₁]) ≤
        LinearMap.range (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      fin_cases i <;> [exact ⟨e₀, hT_e₀⟩; exact ⟨e₁, hT_e₁⟩]
    exact (by rw [finrank_span_eq_card hli, Fintype.card_fin] :
      Module.finrank ℝ (Submodule.span ℝ (Set.range ![u₀, u₁])) = 2).symm.trans_le
      (Submodule.finrank_mono hle)
  have hrk_eq := le_antisymm hrk_le hrk_ge
  have hnot_fold : ¬ IsFoldNondegenerateAt φ e₁ := fun hfold => by
    rw [isFoldNondegenerateAt_iff] at hfold
    let e₂ : Euc 3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
    have he₂_ker : e₂ ∈ LinearMap.ker (fderiv ℝ (canonicalEncoding φ) e₁).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hTe₁]
      ext j; fin_cases j <;> simp [e₂]
    have hdJ0 : fderiv ℝ (jacobianDet φ) e₁ e₂ = 0 := by
      rw [show jacobianDet φ = fun _ => 0 from funext hJ0, fderiv_const_apply]; rfl
    exact hfold.2 e₂ he₂_ker ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 2) hdJ0
  exact ⟨hJ0, mem_criticalSet_iff.mpr (by omega), hrk_eq, hnot_fold⟩

end PeresSchlagComparison

end Papers.arxiv_2608_10476

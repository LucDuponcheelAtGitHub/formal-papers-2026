module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicEnergy
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2607_25691.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Stability and Uniqueness of the Extended Hyperbolic Combinatorial Yamabe Flow

Formalizes Section 6 (*Stability and uniqueness of the extended flow*, lines 985–1302) and the
global uniqueness theorem (`\label{thm:uniqueness}`, lines 246–258) of Yuerong Bian and Xu Xu,
*Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*, `arXiv:2607.25691v2`.

## Main declarations

- **Single-triangle angle Jacobian and Ricci energies**:
  `DiscreteConformal.phTriAngleJacobian`,
  `DiscreteConformal.hasFDerivAt_hyperAngle_phTriAngleJacobian`,
  `DiscreteConformal.phTriAngleJacobian_isSymm`,
  `DiscreteConformal.neg_phTriAngleJacobian_posDef`,
  `DiscreteConformal.phTriAngleJacobian_mulVec_dotProduct_neg`,
  `DiscreteConformal.phTriRicciEnergy`, `DiscreteConformal.phTriRicciEnergyExt`,
  `DiscreteConformal.contDiff_one_phTriRicciEnergyExt`,
  `DiscreteConformal.concaveOn_phTriRicciEnergyExt`,
  `DiscreteConformal.hasFDerivAt_phTriRicciEnergyExt`,
  `DiscreteConformal.strictConcaveOn_phTriRicciEnergyExt_of_subset`.
- **Exhaustion subcomplex Ricci energies and curvature monotonicity**:
  `DiscreteConformal.subcomplexAdmissibleSpace`,
  `DiscreteConformal.subcomplexRicciEnergy`,
  `DiscreteConformal.subcomplexRicciEnergyExt`,
  `DiscreteConformal.subcomplexAngleSumExt`,
  `DiscreteConformal.contDiff_one_subcomplexRicciEnergyExt`,
  `DiscreteConformal.convexOn_subcomplexRicciEnergyExt`,
  `DiscreteConformal.hasFDerivAt_subcomplexRicciEnergyExt`,
  `DiscreteConformal.fderiv_subcomplexRicciEnergyExt_of_mem_inner`,
  `DiscreteConformal.strictConvexOn_subcomplexRicciEnergyExt_of_subset`,
  `DiscreteConformal.subcomplex_extHyperCurvature_monotonicity`,
  `DiscreteConformal.tendsto_subcomplexBoundary_term_zero`,
  `DiscreteConformal.tsum_extHyperCurvature_sub_mul_nonneg`.
- **Term-by-term differentiation of absolutely continuous series**:
  `DiscreteConformal.absolutelyContinuousOnInterval_tsum_and_ae_deriv_eq`.
- **Global $\ell^2$-stability and uniqueness of the extended flow**:
  `DiscreteConformal.lp_two_sub_le_of_isExtHyperYamabeFlowGlobalSol`,
  `DiscreteConformal.tsum_sq_sub_le_of_isExtHyperYamabeFlowGlobalSol`,
  `DiscreteConformal.eq_of_isExtHyperYamabeFlowGlobalSol`,
  `DiscreteConformal.eq_of_isExtHyperYamabeFlowSol`.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Section 6 (`\label{lem: matrix}`, lines 991–1031): single-triangle angle Jacobian symmetry and
  negative definiteness (`phTriAngleJacobian`, `phTriAngleJacobian_isSymm`,
  `neg_phTriAngleJacobian_posDef`, `phTriAngleJacobian_mulVec_dotProduct_neg`), single-triangle
  Ricci energy $\mathcal{E}_{ijk}$ and $C^1$ concave extension $\widetilde{\mathcal{E}}_{ijk}$
  (`phTriRicciEnergy`, `phTriRicciEnergyExt`, `contDiff_one_phTriRicciEnergyExt`,
  `concaveOn_phTriRicciEnergyExt`, `hasFDerivAt_phTriRicciEnergyExt`,
  `strictConcaveOn_phTriRicciEnergyExt_of_subset`).
- Section 6 (lines 1013–1043,
  lines 1104–1236): subcomplex admissible space $\Omega^H_{F_n}$ and Ricci energies
  $\mathcal{E}_n, \widetilde{\mathcal{E}}_n$ (`subcomplexAdmissibleSpace`,
  `subcomplexRicciEnergy`, `subcomplexRicciEnergyExt`), finite-domain monotonicity
  (`subcomplex_extHyperCurvature_monotonicity`), boundary vanishing
  (`tendsto_subcomplexBoundary_term_zero`), and infinite-domain curvature monotonicity
  (`tsum_extHyperCurvature_sub_mul_nonneg`).
- Section 6 (`\label{lem:ac-series-diff}`, lines 1093–1103): term-by-term differentiation of
  series of absolutely continuous functions on $[0, T_1)$
  (`absolutelyContinuousOnInterval_tsum_and_ae_deriv_eq`).
- Section 6 (`\label{thm:s}`, lines 1064–1087, 1237–1293) and Section 1.2
  (`\label{thm:uniqueness}`, lines 246–258): global $\ell^2$-stability
  (`lp_two_sub_le_of_isExtHyperYamabeFlowGlobalSol`,
  `tsum_sq_sub_le_of_isExtHyperYamabeFlowGlobalSol`) and global uniqueness
  (`eq_of_isExtHyperYamabeFlowGlobalSol`, `eq_of_isExtHyperYamabeFlowSol`).

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Filter MeasureTheory Set PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Topology ContDiff Matrix ENNReal NNReal

/-! ### 1. Single-Triangle Angle Jacobian and Ricci Energies -/

section SingleTriangleRicciEnergy

variable {V : Type*}

/-- Single-triangle hyperbolic angle Jacobian matrix
$\Lambda_{ijk}^H(w) = \frac{\partial(\theta_i, \theta_j, \theta_k)}{\partial(w_0, w_1, w_2)}$ for
vertex scaling ($\varepsilon \equiv 0$) on `(i, j, k)` with background edge lengths `d₀`. -/
noncomputable def phTriAngleJacobian (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -hyperTriJacobian (fun _ ↦ 0) (phTriEta d₀ i j k) w

lemma phTriAngleJacobian_def (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) :
    phTriAngleJacobian d₀ i j k w = -hyperTriJacobian (fun _ ↦ 0) (phTriEta d₀ i j k) w := rfl

@[simp, grind =]
lemma phTriAngleJacobian_apply (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) (r s : Fin 3) :
    phTriAngleJacobian d₀ i j k w r s =
      -hyperTriJacobian (fun _ ↦ 0) (phTriEta d₀ i j k) w r s := rfl

/-- On `phTriAdmissibleSpace d₀ i j k`, the Fréchet derivative of the `r`-th interior angle
`w ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) w r` is given by row `r` of
`phTriAngleJacobian d₀ i j k w`. -/
theorem hasFDerivAt_hyperAngle_phTriAngleJacobian {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {w : Fin 3 → ℝ} (hw : w ∈ phTriAdmissibleSpace d₀ i j k) (r : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 0) (phTriEta d₀ i j k) x r)
      (∑ s : Fin 3, phTriAngleJacobian d₀ i j k w r s •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) s) w := by
  have hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w := by
    rwa [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, mem_hyperUAdm_iff] at hw
  refine (hasFDerivAt_hyperAngle (fun _ ↦ Or.inl rfl) hadm r).congr_fderiv ?_
  ext h; simp [hyperAngleFDeriv_apply, dotProduct, smul_eq_mul]

/-- The single-triangle angle Jacobian matrix `phTriAngleJacobian d₀ i j k w` is symmetric. -/
theorem phTriAngleJacobian_isSymm (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) :
    (phTriAngleJacobian d₀ i j k w).IsSymm := by
  rw [phTriAngleJacobian_def]
  exact (hyperTriJacobian_isSymm (fun _ ↦ 0) (phTriEta d₀ i j k) w).neg

/-- On `phTriAdmissibleSpace d₀ i j k` with positive background edge lengths, the negated angle
Jacobian `-phTriAngleJacobian d₀ i j k w` is strictly positive definite (`Matrix.PosDef`). -/
theorem neg_phTriAngleJacobian_posDef {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {w : Fin 3 → ℝ} (hw : w ∈ phTriAdmissibleSpace d₀ i j k) :
    (-phTriAngleJacobian d₀ i j k w).PosDef := by
  rw [phTriAngleJacobian_def, neg_neg]
  have hadm : IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) w := by
    rwa [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, mem_hyperUAdm_iff] at hw
  exact hyperTriJacobian_posDef (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hadm

/-- Negative definiteness of `phTriAngleJacobian d₀ i j k w` on `phTriAdmissibleSpace d₀ i j k`:
for every nonzero vector `x : Fin 3 → ℝ`, `(phTriAngleJacobian d₀ i j k w *ᵥ x) ⬝ᵥ x < 0`. -/
theorem phTriAngleJacobian_mulVec_dotProduct_neg {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {w : Fin 3 → ℝ} (hw : w ∈ phTriAdmissibleSpace d₀ i j k)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    dotProduct (phTriAngleJacobian d₀ i j k w *ᵥ x) x < 0 := by
  have hpos := (neg_phTriAngleJacobian_posDef hdjk hdik hdij hw).dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.neg_pos_iff] at hpos
  rwa [dotProduct_comm]

/-- Single-triangle hyperbolic Ricci energy $\mathcal{E}_{ijk}(w)$ integrated along the segment
from basepoint `w₀` to `w` for vertex scaling on `(i, j, k)` with background edge lengths `d₀`. -/
noncomputable def phTriRicciEnergy (d₀ : V → V → ℝ) (i j k : V) (w₀ w : Fin 3 → ℝ) : ℝ :=
  hyperTriEnergy (fun _ ↦ 0) (phTriEta d₀ i j k) w₀ w

lemma phTriRicciEnergy_def (d₀ : V → V → ℝ) (i j k : V) (w₀ w : Fin 3 → ℝ) :
    phTriRicciEnergy d₀ i j k w₀ w =
      hyperTriEnergy (fun _ ↦ 0) (phTriEta d₀ i j k) w₀ w := rfl

@[simp, grind =]
lemma phTriRicciEnergy_self (d₀ : V → V → ℝ) (i j k : V) (w₀ : Fin 3 → ℝ) :
    phTriRicciEnergy d₀ i j k w₀ w₀ = 0 :=
  hyperTriEnergy_self _ _ w₀

/-- Extended single-triangle hyperbolic Ricci energy $\widetilde{\mathcal{E}}_{ijk}(w)$ on
$\mathbb{R}^3$ (normalized at basepoint `0`) for vertex scaling on `(i, j, k)` with background edge
lengths `d₀`. -/
noncomputable def phTriRicciEnergyExt (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) : ℝ :=
  hyperTriEnergyExt (fun _ ↦ 0) (phTriEta d₀ i j k) w

lemma phTriRicciEnergyExt_def (d₀ : V → V → ℝ) (i j k : V) (w : Fin 3 → ℝ) :
    phTriRicciEnergyExt d₀ i j k w =
      hyperTriEnergyExt (fun _ ↦ 0) (phTriEta d₀ i j k) w := rfl

private lemma hyperBasepoint_zero_eq : hyperBasepoint (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := by
  ext r; simp

private lemma hyperUDom_zero_eq_univ : hyperUDom (fun _ : Fin 3 ↦ (0 : ℝ)) = Set.univ := by
  ext w; simp

private lemma hyperParamValid_zero (w : Fin 3 → ℝ) : HyperParamValid (fun _ ↦ 0) w := by simp

@[simp, grind =]
lemma phTriRicciEnergyExt_zero (d₀ : V → V → ℝ) (i j k : V) :
    phTriRicciEnergyExt d₀ i j k 0 = 0 := by
  rw [phTriRicciEnergyExt_def, ← hyperBasepoint_zero_eq, hyperTriEnergyExt_basepoint]

/-- On any segment contained in `phTriAdmissibleSpace d₀ i j k`, the difference of
`phTriRicciEnergyExt` recovers `phTriRicciEnergy`. -/
theorem phTriRicciEnergyExt_sub_eq_phTriRicciEnergy {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {w₀ w : Fin 3 → ℝ} (hseg : segment ℝ w₀ w ⊆ phTriAdmissibleSpace d₀ i j k) :
    phTriRicciEnergyExt d₀ i j k w - phTriRicciEnergyExt d₀ i j k w₀ =
      phTriRicciEnergy d₀ i j k w₀ w := by
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij] at hseg
  exact hyperTriEnergyExt_sub_eq_hyperTriEnergy
    (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hseg

/-- Under positive background edge lengths, `phTriRicciEnergyExt d₀ i j k` is $C^1$ smooth on all
of `Fin 3 → ℝ`. -/
theorem contDiff_one_phTriRicciEnergyExt {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    ContDiff ℝ 1 (phTriRicciEnergyExt d₀ i j k) := by
  rw [show phTriRicciEnergyExt d₀ i j k = hyperTriEnergyExt (fun _ ↦ 0) (phTriEta d₀ i j k) from
    funext (phTriRicciEnergyExt_def d₀ i j k), ← contDiffOn_univ, ← hyperUDom_zero_eq_univ]
  exact contDiffOn_hyperTriEnergyExt (hyperTriStructCond_zero_phTriEta hdjk hdik hdij)

/-- Under positive background edge lengths, `phTriRicciEnergyExt d₀ i j k` is globally concave on
`Fin 3 → ℝ`. -/
theorem concaveOn_phTriRicciEnergyExt {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    ConcaveOn ℝ Set.univ (phTriRicciEnergyExt d₀ i j k) := by
  rw [show phTriRicciEnergyExt d₀ i j k = hyperTriEnergyExt (fun _ ↦ 0) (phTriEta d₀ i j k) from
    funext (phTriRicciEnergyExt_def d₀ i j k), ← hyperUDom_zero_eq_univ]
  exact concaveOn_hyperTriEnergyExt (hyperTriStructCond_zero_phTriEta hdjk hdik hdij)

/-- Under positive background edge lengths, the Fréchet derivative of
`phTriRicciEnergyExt d₀ i j k` at every `w : Fin 3 → ℝ` has coordinates equal to the extended
interior angles `hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w`. -/
theorem hasFDerivAt_phTriRicciEnergyExt {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (w : Fin 3 → ℝ) :
    HasFDerivAt (phTriRicciEnergyExt d₀ i j k)
      (∑ r : Fin 3, hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w r •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r) w :=
  hasFDerivAt_hyperTriEnergyExt (hyperTriStructCond_zero_phTriEta hdjk hdik hdij)
    (hyperParamValid_zero w)

/-- Under positive background edge lengths, `phTriRicciEnergyExt d₀ i j k` is strictly concave on
every convex subset `S ⊆ phTriAdmissibleSpace d₀ i j k`. -/
theorem strictConcaveOn_phTriRicciEnergyExt_of_subset {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {S : Set (Fin 3 → ℝ)} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ phTriAdmissibleSpace d₀ i j k) :
    StrictConcaveOn ℝ S (phTriRicciEnergyExt d₀ i j k) := by
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij] at hS_sub
  exact strictConcaveOn_hyperTriEnergyExt_of_subset_admissible
    (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hS_conv hS_sub

/-- On any convex subset `S ⊆ phTriAdmissibleSpace d₀ i j k` containing `w₀`, `phTriRicciEnergy`
from basepoint `w₀` is strictly concave. -/
theorem strictConcaveOn_phTriRicciEnergy_of_subset {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {S : Set (Fin 3 → ℝ)} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ phTriAdmissibleSpace d₀ i j k) {w₀ : Fin 3 → ℝ} (hw₀ : w₀ ∈ S) :
    StrictConcaveOn ℝ S (phTriRicciEnergy d₀ i j k w₀) := by
  have hsc :=
    (strictConcaveOn_phTriRicciEnergyExt_of_subset hdjk hdik hdij hS_conv hS_sub).add_const
      (-phTriRicciEnergyExt d₀ i j k w₀)
  refine ⟨hS_conv, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hseg_eq : ∀ z ∈ S, phTriRicciEnergy d₀ i j k w₀ z =
      phTriRicciEnergyExt d₀ i j k z + -phTriRicciEnergyExt d₀ i j k w₀ := fun z hz ↦ by
    rw [← sub_eq_add_neg,
      phTriRicciEnergyExt_sub_eq_phTriRicciEnergy hdjk hdik hdij
        ((hS_conv.segment_subset hw₀ hz).trans hS_sub)]
  rw [hseg_eq x hx, hseg_eq y hy, hseg_eq (a • x + b • y) (hS_conv hx hy ha.le hb.le hab)]
  exact hsc.2 hx hy hne ha hb hab

private lemma hyperAngleExt_one_eq_phTriAngleExt {d₀ : V → V → ℝ} (u : V → ℝ) {a b c : V}
    (hdab : d₀ a b = d₀ b a) :
    hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ a b c) ![u a, u b, u c] 1 =
      phTriAngleExt d₀ u b a c := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hη : phTriEta d₀ a b c ∘ σ = phTriEta d₀ b a c := by
    ext m; fin_cases m <;> [rfl; rfl; skip]
    change phTriEta d₀ a b c (σ 2) = phTriEta d₀ b a c 2
    rw [hσ2, phTriEta_two, phTriEta_two, hdab]
  have hw : (![u a, u b, u c] ∘ σ) = ![u b, u a, u c] := by ext m; fin_cases m <;> rfl
  rw [← hσ0, ← hyperAngleExt_perm σ _ _ _ 0, hη, hw, phTriAngleExt_def]; rfl

private lemma hyperAngleExt_two_eq_phTriAngleExt {d₀ : V → V → ℝ} (u : V → ℝ) {a b c : V}
    (hdbc : d₀ b c = d₀ c b) (hdac : d₀ a c = d₀ c a) :
    hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ a b c) ![u a, u b, u c] 2 =
      phTriAngleExt d₀ u c a b := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hσ0 : σ 0 = 2 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hη : phTriEta d₀ a b c ∘ σ = phTriEta d₀ c a b := by
    ext m; fin_cases m
    · change phTriEta d₀ a b c (σ 0) = phTriEta d₀ c a b 0; rw [hσ0, phTriEta_two, phTriEta_zero]
    · change phTriEta d₀ a b c (σ 1) = phTriEta d₀ c a b 1
      rw [hσ1, phTriEta_zero, phTriEta_one, hdbc]
    · change phTriEta d₀ a b c (σ 2) = phTriEta d₀ c a b 2
      rw [hσ2, phTriEta_one, phTriEta_two, hdac]
  have hw : (![u a, u b, u c] ∘ σ) = ![u c, u a, u b] := by ext m; fin_cases m <;> rfl
  rw [← hσ0, ← hyperAngleExt_perm σ _ _ _ 0, hη, hw, phTriAngleExt_def]; rfl

end SingleTriangleRicciEnergy

/-! ### 2. Subcomplex Ricci Energies and Curvature Monotonicity -/

section SubcomplexRicciEnergyAndMonotonicity

variable {V : Type*}

lemma IsSubcomplexTriangle.mem_verts_toFinset_fst {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i₀ a b c : V} {n : ℕ}
    (h : IsSubcomplexTriangle T i₀ n a b c) :
    a ∈ (finite_subcomplexVerts hT i₀ n).toFinset :=
  (finite_subcomplexVerts hT i₀ n).mem_toFinset.mpr ⟨b, c, h⟩

/-- Subcomplex admissible space $\Omega^H_{F_n}$ of conformal factors on the vertex finset $V_n$
of the radius-`n` exhaustion subcomplex centered at `i₀` whose restrictions to all subcomplex
triangles lie in `phTriAdmissibleSpace`. -/
def subcomplexAdmissibleSpace {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ) :
    Set ((finite_subcomplexVerts hT i₀ n).toFinset → ℝ) :=
  {u | ∀ (a b c : V) (h : IsSubcomplexTriangle T i₀ n a b c),
    ![u ⟨a, h.mem_verts_toFinset_fst hT⟩,
      u ⟨b, h.swap_12.mem_verts_toFinset_fst hT⟩,
      u ⟨c, h.rot'.mem_verts_toFinset_fst hT⟩] ∈ phTriAdmissibleSpace d₀ a b c}

lemma subcomplexAdmissibleSpace_def {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ) :
    subcomplexAdmissibleSpace hT d₀ i₀ n =
      {u | ∀ (a b c : V) (h : IsSubcomplexTriangle T i₀ n a b c),
        ![u ⟨a, h.mem_verts_toFinset_fst hT⟩,
          u ⟨b, h.swap_12.mem_verts_toFinset_fst hT⟩,
          u ⟨c, h.rot'.mem_verts_toFinset_fst hT⟩] ∈ phTriAdmissibleSpace d₀ a b c} := rfl

@[simp, grind =]
lemma mem_subcomplexAdmissibleSpace_iff {T : AbstractSimplicialComplex V}
    {hT : IsInfTriangulatedSurface T} {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ}
    {u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ} :
    u ∈ subcomplexAdmissibleSpace hT d₀ i₀ n ↔
      ∀ (a b c : V) (h : IsSubcomplexTriangle T i₀ n a b c),
        ![u ⟨a, h.mem_verts_toFinset_fst hT⟩,
          u ⟨b, h.swap_12.mem_verts_toFinset_fst hT⟩,
          u ⟨c, h.rot'.mem_verts_toFinset_fst hT⟩] ∈ phTriAdmissibleSpace d₀ a b c := Iff.rfl

/-- Zero conformal factor belongs to `subcomplexAdmissibleSpace` for any PH metric `d₀`. -/
theorem zero_mem_subcomplexAdmissibleSpace {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ) :
    (0 : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) ∈
      subcomplexAdmissibleSpace hT d₀ i₀ n := by
  intro a b c h
  rw [phTriAdmissibleSpace_eq_hyperUAdm (hd₀.pos_23 h.1) (hd₀.pos_13 h.1) (hd₀.pos_12 h.1),
    mem_hyperUAdm_iff]
  exact isHyperTriAdmissible_zero_of_isPHMetric hd₀ h.1

/-- Nondegenerate subcomplex Ricci energy $\mathcal{E}_n(u)$ on $V_n$ from basepoint `u₀` to `u`,
defined with factor $1 / 6$ over ordered triples `(a, b, c)` of subcomplex triangles. -/
noncomputable def subcomplexRicciEnergy {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ)
    (u₀ u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) : ℝ :=
  2 * Real.pi * (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, (u v - u₀ v)) -
    (1 / 6 : ℝ) * ∑ᶠ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriRicciEnergy d₀ t.1.1 t.1.2.1 t.1.2.2
        ![u₀ ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
          u₀ ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
          u₀ ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩]
        ![u ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
          u ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
          u ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩]

lemma subcomplexRicciEnergy_def {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ)
    (u₀ u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) :
    subcomplexRicciEnergy hT d₀ i₀ n u₀ u =
      2 * Real.pi * (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, (u v - u₀ v)) -
        (1 / 6 : ℝ) * ∑ᶠ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
          phTriRicciEnergy d₀ t.1.1 t.1.2.1 t.1.2.2
            ![u₀ ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
              u₀ ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
              u₀ ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩]
            ![u ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
              u ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
              u ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩] := rfl

/-- Extended subcomplex Ricci energy $\widetilde{\mathcal{E}}_n(u)$ on $\mathbb{R}^{V_n}$:
$2\pi \sum_{v \in V_n} u_v - \frac{1}{6} \sum_{(a, b, c) \in F_n^{\mathrm{ord}}}
\widetilde{\mathcal{E}}_{abc}(u_a, u_b, u_c)$. -/
noncomputable def subcomplexRicciEnergyExt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ)
    (u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) : ℝ :=
  2 * Real.pi * (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, u v) -
    (1 / 6 : ℝ) * ∑ᶠ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2
        ![u ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
          u ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
          u ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩]

lemma subcomplexRicciEnergyExt_def {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ)
    (u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) :
    subcomplexRicciEnergyExt hT d₀ i₀ n u =
      2 * Real.pi * (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, u v) -
        (1 / 6 : ℝ) * ∑ᶠ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
          phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2
            ![u ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
              u ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
              u ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩] := rfl

@[simp, grind =]
lemma subcomplexRicciEnergyExt_zero {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ) :
    subcomplexRicciEnergyExt hT d₀ i₀ n 0 = 0 := by
  rw [subcomplexRicciEnergyExt_def]
  have hzero : ∀ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 ![0, 0, 0] = 0 := fun t ↦ by
    rw [show (![0, 0, 0] : Fin 3 → ℝ) = 0 by ext m; fin_cases m <;> rfl, phTriRicciEnergyExt_zero]
  simp [hzero]

/-- Sum of extended interior angles $\sum_{\triangle ijk \in F_n} \widetilde{\theta}_i^{jk}(u)$
incident to `i` within the radius-`n` exhaustion subcomplex centered at `i₀`, defined with factor
$1 / 2$ over oriented pairs `(j, k)` satisfying `IsSubcomplexTriangle T i₀ n i j k`. -/
noncomputable def subcomplexAngleSumExt (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (i₀ : V) (n : ℕ) (u : V → ℝ) (i : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2},
    phTriAngleExt d₀ u i p.1.1 p.1.2

lemma subcomplexAngleSumExt_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (i₀ : V) (n : ℕ) (u : V → ℝ) (i : V) :
    subcomplexAngleSumExt T d₀ i₀ n u i =
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2},
        phTriAngleExt d₀ u i p.1.1 p.1.2 := rfl

private lemma finite_subcomplexOrderedTriangles {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) (n : ℕ) :
    Finite {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} := by
  let f : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} →
      (finite_subcomplexVerts hT i₀ n).toFinset ×
      (finite_subcomplexVerts hT i₀ n).toFinset ×
      (finite_subcomplexVerts hT i₀ n).toFinset :=
    fun t ↦ (⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
      ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
      ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩)
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
  exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) hxy)
    (Prod.ext (congrArg (Subtype.val ∘ Prod.fst ∘ Prod.snd) hxy)
      (congrArg (Subtype.val ∘ Prod.snd ∘ Prod.snd) hxy))

private lemma finite_subcomplexIncidentPairs {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (i₀ : V) (n : ℕ) (i : V) :
    Finite {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2} := by
  let f : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2} →
      (finite_subcomplexVerts hT i₀ n).toFinset ×
      (finite_subcomplexVerts hT i₀ n).toFinset := fun p ↦
    (⟨p.1.1, p.2.swap_12.mem_verts_toFinset_fst hT⟩,
     ⟨p.1.2, p.2.rot'.mem_verts_toFinset_fst hT⟩)
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
  exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) hxy) (congrArg (Subtype.val ∘ Prod.snd) hxy)

/-- At every interior vertex `i ∈ subcomplexInnerVerts T i₀ n`,
`2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u i` equals `extHyperCurvature T d₀ u i`. -/
theorem two_pi_sub_subcomplexAngleSumExt_eq_extHyperCurvature
    {T : AbstractSimplicialComplex V} (d₀ : V → V → ℝ) {i₀ : V} {n : ℕ} (u : V → ℝ) {i : V}
    (hi : i ∈ subcomplexInnerVerts T i₀ n) :
    2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u i = extHyperCurvature T d₀ u i := by
  rw [subcomplexAngleSumExt_def, extHyperCurvature_def]
  congr 2
  let e : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2} ≃
      {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨fun p ↦ ⟨p.1, p.2.1⟩, fun p ↦ ⟨p.1, hi.2 p.1.1 p.1.2 p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact finsum_comp_equiv e (f := fun p ↦ phTriAngleExt d₀ u i p.1.1 p.1.2)

private noncomputable def subTriProj {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i₀ : V} {n : ℕ}
    (t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}) :
    ((finite_subcomplexVerts hT i₀ n).toFinset → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj (R := ℝ) ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
      ContinuousLinearMap.proj (R := ℝ) ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
      ContinuousLinearMap.proj (R := ℝ) ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩]

private lemma subTriProj_apply {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {i₀ : V} {n : ℕ}
    (t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2})
    (u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) :
    subTriProj hT t u =
      ![u ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩,
        u ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩,
        u ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩] := by
  ext r; fin_cases r <;> rfl

/-- On any segment contained in `subcomplexAdmissibleSpace hT d₀ i₀ n`, the difference of
`subcomplexRicciEnergyExt` equals `subcomplexRicciEnergy`. -/
theorem subcomplexRicciEnergyExt_sub_eq_subcomplexRicciEnergy
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ)
    {u₀ u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ}
    (hseg : segment ℝ u₀ u ⊆ subcomplexAdmissibleSpace hT d₀ i₀ n) :
    subcomplexRicciEnergyExt hT d₀ i₀ n u - subcomplexRicciEnergyExt hT d₀ i₀ n u₀ =
      subcomplexRicciEnergy hT d₀ i₀ n u₀ u := by
  have : Finite {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} :=
    finite_subcomplexOrderedTriangles hT i₀ n
  cases nonempty_fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}
  rw [subcomplexRicciEnergyExt_def, subcomplexRicciEnergyExt_def, subcomplexRicciEnergy_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have htri_eq : ∀ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t u) -
        phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t u₀) =
      phTriRicciEnergy d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t u₀) (subTriProj hT t u) := by
    intro t
    refine phTriRicciEnergyExt_sub_eq_phTriRicciEnergy (hd₀.pos_23 t.2.1) (hd₀.pos_13 t.2.1)
      (hd₀.pos_12 t.2.1) ?_
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hmem := hseg ⟨a, b, ha, hb, hab, rfl⟩ t.1.1 t.1.2.1 t.1.2.2 t.2
    have hlin : a • subTriProj hT t u₀ + b • subTriProj hT t u =
        subTriProj hT t (a • u₀ + b • u) := by
      rw [map_add, map_smul, map_smul]
    rwa [hlin, subTriProj_apply]
  simp_rw [← subTriProj_apply hT, ← htri_eq, Finset.sum_sub_distrib]
  ring

private lemma subcomplexRicciEnergyExt_eq_sum_fintype {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ)
    [Fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}] :
    subcomplexRicciEnergyExt hT d₀ i₀ n = fun w ↦
      2 * Real.pi * (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, w v) -
        (1 / 6 : ℝ) * ∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
          phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t w) := by
  ext w; rw [subcomplexRicciEnergyExt_def, finsum_eq_sum_of_fintype]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [subTriProj_apply]))

/-- The extended subcomplex Ricci energy `subcomplexRicciEnergyExt hT d₀ i₀ n` is $C^1$ smooth on
`(finite_subcomplexVerts hT i₀ n).toFinset → ℝ`. -/
theorem contDiff_one_subcomplexRicciEnergyExt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ) :
    ContDiff ℝ 1 (subcomplexRicciEnergyExt hT d₀ i₀ n) := by
  have := finite_subcomplexOrderedTriangles hT i₀ n
  cases nonempty_fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}
  rw [subcomplexRicciEnergyExt_eq_sum_fintype hT d₀ i₀ n]
  refine (contDiff_const.mul (ContDiff.sum fun v _ ↦
      contDiff_apply ℝ (fun _ : (finite_subcomplexVerts hT i₀ n).toFinset ↦ ℝ) v)).sub
    (contDiff_const.mul (ContDiff.sum fun t _ ↦
      (contDiff_one_phTriRicciEnergyExt (hd₀.pos_23 t.2.1) (hd₀.pos_13 t.2.1)
        (hd₀.pos_12 t.2.1)).comp (subTriProj hT t).contDiff))

/-- The extended subcomplex Ricci energy `subcomplexRicciEnergyExt hT d₀ i₀ n` is globally convex
on `(finite_subcomplexVerts hT i₀ n).toFinset → ℝ`. -/
theorem convexOn_subcomplexRicciEnergyExt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ) :
    ConvexOn ℝ Set.univ (subcomplexRicciEnergyExt hT d₀ i₀ n) := by
  have := finite_subcomplexOrderedTriangles hT i₀ n
  cases nonempty_fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [subcomplexRicciEnergyExt_eq_sum_fintype hT d₀ i₀ n, smul_eq_mul]
  have hlin : ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, (a • x + b • y) v =
      a * (∑ v, x v) + b * (∑ v, y v) := by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_ge : a * (∑ t, phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t x)) +
      b * (∑ t, phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t y)) ≤
      ∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
        phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t (a • x + b • y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    exact (concaveOn_phTriRicciEnergyExt (hd₀.pos_23 t.2.1) (hd₀.pos_13 t.2.1)
      (hd₀.pos_12 t.2.1)).2 trivial trivial ha hb hab
  rw [hlin]; linarith

/-- Fréchet derivative of `subcomplexRicciEnergyExt hT d₀ i₀ n` at any
`u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ`: its `v`-th coordinate is
`2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n (Function.extend Subtype.val u 0) v.1`. -/
theorem hasFDerivAt_subcomplexRicciEnergyExt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ)
    (u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ) :
    HasFDerivAt (subcomplexRicciEnergyExt hT d₀ i₀ n)
      (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n (Function.extend Subtype.val u 0) v.1) •
          ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : (finite_subcomplexVerts hT i₀ n).toFinset ↦ ℝ) v) u := by
  let uExt : V → ℝ := Function.extend Subtype.val u 0
  have huExt : ∀ v : (finite_subcomplexVerts hT i₀ n).toFinset, u v = uExt v.1 :=
    fun v ↦ (Subtype.val_injective.extend_apply u 0 v).symm
  have := finite_subcomplexOrderedTriangles hT i₀ n
  cases nonempty_fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}
  rw [subcomplexRicciEnergyExt_eq_sum_fintype hT d₀ i₀ n]
  have hlin : HasFDerivAt
      (fun w : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ ↦
        2 * Real.pi * ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, w v)
      ((2 * Real.pi) • ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset,
        ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : (finite_subcomplexVerts hT i₀ n).toFinset ↦ ℝ) v) u :=
    (HasFDerivAt.fun_sum fun v _ ↦
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (finite_subcomplexVerts hT i₀ n).toFinset ↦ ℝ) v).hasFDerivAt).const_mul
          (2 * Real.pi)
  have hsum : HasFDerivAt
      (fun w : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ ↦
        ∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
          phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t w))
      (∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
        (∑ r : Fin 3, hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ t.1.1 t.1.2.1 t.1.2.2)
          (subTriProj hT t u) r •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).comp
            (subTriProj hT t)) u :=
    HasFDerivAt.fun_sum fun t _ ↦
      (hasFDerivAt_phTriRicciEnergyExt (hd₀.pos_23 t.2.1) (hd₀.pos_13 t.2.1) (hd₀.pos_12 t.2.1)
        (subTriProj hT t u)).comp u (subTriProj hT t).hasFDerivAt
  refine (hlin.sub (hsum.const_mul (1 / 6 : ℝ))).congr_fderiv ?_
  ext δ
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hproj_uExt : ∀ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      subTriProj hT t u = ![uExt t.1.1, uExt t.1.2.1, uExt t.1.2.2] := fun t ↦ by
    rw [subTriProj_apply]; ext r; fin_cases r <;> exact huExt _
  have hterm : ∀ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      (∑ r : Fin 3, hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ t.1.1 t.1.2.1 t.1.2.2)
        (subTriProj hT t u) r * subTriProj hT t δ r) =
      phTriAngleExt d₀ uExt t.1.1 t.1.2.1 t.1.2.2 * δ ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩ +
        phTriAngleExt d₀ uExt t.1.2.1 t.1.1 t.1.2.2 *
          δ ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩ +
        phTriAngleExt d₀ uExt t.1.2.2 t.1.1 t.1.2.1 *
          δ ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩ := fun t ↦ by
    rw [Fin.sum_univ_three, hproj_uExt t, subTriProj_apply, ← phTriAngleExt_def,
      hyperAngleExt_one_eq_phTriAngleExt uExt (hd₀.symm _ _),
      hyperAngleExt_two_eq_phTriAngleExt uExt (hd₀.symm _ _) (hd₀.symm _ _)]
    simp
  simp_rw [hterm, Finset.sum_add_distrib]
  let f0 : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} → ℝ := fun t ↦
    phTriAngleExt d₀ uExt t.1.1 t.1.2.1 t.1.2.2 * δ ⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩
  let e12 : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} ≃
      {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} :=
    ⟨fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.swap_12⟩,
     fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.swap_12⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eRot : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} ≃
      {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} :=
    ⟨fun t ↦ ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2.rot'⟩,
     fun t ↦ ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2.rot⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs1 : (∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriAngleExt d₀ uExt t.1.2.1 t.1.1 t.1.2.2 *
        δ ⟨t.1.2.1, t.2.swap_12.mem_verts_toFinset_fst hT⟩) = ∑ t, f0 t :=
    Equiv.sum_comp e12 f0
  have hs2 : (∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
      phTriAngleExt d₀ uExt t.1.2.2 t.1.1 t.1.2.1 *
        δ ⟨t.1.2.2, t.2.rot'.mem_verts_toFinset_fst hT⟩) = ∑ t, f0 t :=
    Equiv.sum_comp eRot f0
  rw [hs1, hs2, show (∑ t, f0 t) + (∑ t, f0 t) + (∑ t, f0 t) = 3 * ∑ t, f0 t by ring]
  let _ : ∀ v : (finite_subcomplexVerts hT i₀ n).toFinset,
      Fintype {p : V × V // IsSubcomplexTriangle T i₀ n v.1 p.1 p.2} :=
    fun v ↦ @Fintype.ofFinite _ (finite_subcomplexIncidentPairs hT i₀ n v.1)
  let eSigma : (Σ v : (finite_subcomplexVerts hT i₀ n).toFinset,
      {p : V × V // IsSubcomplexTriangle T i₀ n v.1 p.1 p.2}) ≃
      {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} :=
    ⟨fun q ↦ ⟨(q.1.1, q.2.1.1, q.2.1.2), q.2.2⟩,
     fun t ↦ ⟨⟨t.1.1, t.2.mem_verts_toFinset_fst hT⟩, ⟨(t.1.2.1, t.1.2.2), t.2⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hgroup : (∑ t, f0 t) = ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset,
      (∑ᶠ p : {p : V × V // IsSubcomplexTriangle T i₀ n v.1 p.1 p.2},
        phTriAngleExt d₀ uExt v.1 p.1.1 p.1.2) * δ v := by
    rw [← Equiv.sum_comp eSigma f0, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul]; rfl
  rw [hgroup, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [uExt]; rw [subcomplexAngleSumExt_def]; ring

/-- Specialization of `hasFDerivAt_subcomplexRicciEnergyExt` to the restriction `fun v ↦ w v.1` of
a global conformal factor `w : V → ℝ`. -/
theorem hasFDerivAt_subcomplexRicciEnergyExt_restrict {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ)
    (w : V → ℝ) :
    HasFDerivAt (subcomplexRicciEnergyExt hT d₀ i₀ n)
      (∑ v : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n w v.1) •
          ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : (finite_subcomplexVerts hT i₀ n).toFinset ↦ ℝ) v)
      (fun v ↦ w v.1) := by
  let u : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ := fun v ↦ w v.1
  have hext_eq : ∀ v : (finite_subcomplexVerts hT i₀ n).toFinset,
      subcomplexAngleSumExt T d₀ i₀ n (Function.extend Subtype.val u 0) v.1 =
        subcomplexAngleSumExt T d₀ i₀ n w v.1 := by
    intro v
    rw [subcomplexAngleSumExt_def, subcomplexAngleSumExt_def]; congr 1
    refine finsum_congr fun p ↦ ?_
    have hv1 : Function.extend Subtype.val u 0 v.1 = w v.1 :=
      Subtype.val_injective.extend_apply u 0 v
    have hp1 : Function.extend Subtype.val u 0 p.1.1 = w p.1.1 :=
      Subtype.val_injective.extend_apply u 0 ⟨p.1.1, p.2.swap_12.mem_verts_toFinset_fst hT⟩
    have hp2 : Function.extend Subtype.val u 0 p.1.2 = w p.1.2 :=
      Subtype.val_injective.extend_apply u 0 ⟨p.1.2, p.2.rot'.mem_verts_toFinset_fst hT⟩
    rw [phTriAngleExt_def, phTriAngleExt_def, hv1, hp1, hp2]
  refine (hasFDerivAt_subcomplexRicciEnergyExt hT hd₀ i₀ n u).congr_fderiv ?_
  ext δ; simp [hext_eq]

/-- For any perturbation `δ` supported on interior subcomplex vertices
(`∀ x, x.1 ∉ subcomplexInnerVerts T i₀ n → δ x = 0`), the Fréchet derivative of
`subcomplexRicciEnergyExt hT d₀ i₀ n` pairs `δ` with `extHyperCurvature`. -/
theorem fderiv_subcomplexRicciEnergyExt_of_mem_inner
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {i₀ : V} {n : ℕ}
    (u δ : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ)
    (hδ : ∀ x : (finite_subcomplexVerts hT i₀ n).toFinset,
      x.1 ∉ subcomplexInnerVerts T i₀ n → δ x = 0) :
    fderiv ℝ (subcomplexRicciEnergyExt hT d₀ i₀ n) u δ =
      ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset,
        extHyperCurvature T d₀ (Function.extend Subtype.val u 0) v.1 * δ v := by
  rw [(hasFDerivAt_subcomplexRicciEnergyExt hT hd₀ i₀ n u).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v.1 ∈ subcomplexInnerVerts T i₀ n
  · rw [two_pi_sub_subcomplexAngleSumExt_eq_extHyperCurvature d₀ _ hv]
  · rw [hδ v hv, mul_zero, mul_zero]

/-- On every convex subset `S ⊆ subcomplexAdmissibleSpace hT d₀ i₀ n`, the extended subcomplex
Ricci energy `subcomplexRicciEnergyExt hT d₀ i₀ n` is strictly convex. -/
theorem strictConvexOn_subcomplexRicciEnergyExt_of_subset
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) (i₀ : V) (n : ℕ)
    {S : Set ((finite_subcomplexVerts hT i₀ n).toFinset → ℝ)} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ subcomplexAdmissibleSpace hT d₀ i₀ n) :
    StrictConvexOn ℝ S (subcomplexRicciEnergyExt hT d₀ i₀ n) := by
  have := finite_subcomplexOrderedTriangles hT i₀ n
  cases nonempty_fintype {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2}
  refine ⟨hS_conv, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [subcomplexRicciEnergyExt_eq_sum_fintype hT d₀ i₀ n, smul_eq_mul]
  have hlin : ∑ v : (finite_subcomplexVerts hT i₀ n).toFinset, (a • x + b • y) v =
      a * (∑ v, x v) + b * (∑ v, y v) := by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hex_v : ∃ v : (finite_subcomplexVerts hT i₀ n).toFinset, x v ≠ y v := by
    by_contra! hall; exact hne (funext hall)
  obtain ⟨v, hxy_v⟩ := hex_v
  obtain ⟨j, k, htri_v⟩ := (finite_subcomplexVerts hT i₀ n).mem_toFinset.mp v.2
  let t₀ : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2} := ⟨(v.1, j, k), htri_v⟩
  have ht₀_ne : subTriProj hT t₀ x ≠ subTriProj hT t₀ y := fun heq ↦
    hxy_v (by simpa [subTriProj_apply, t₀] using congrFun heq 0)
  have hsum_lt : a * (∑ t, phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t x)) +
      b * (∑ t, phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t y)) <
      ∑ t : {t : V × V × V // IsSubcomplexTriangle T i₀ n t.1 t.2.1 t.2.2},
        phTriRicciEnergyExt d₀ t.1.1 t.1.2.1 t.1.2.2 (subTriProj hT t (a • x + b • y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
    · rw [map_add, map_smul, map_smul]
      exact (concaveOn_phTriRicciEnergyExt (hd₀.pos_23 t.2.1) (hd₀.pos_13 t.2.1)
        (hd₀.pos_12 t.2.1)).2 trivial trivial ha.le hb.le hab
    · rw [map_add, map_smul, map_smul]
      have himg_sub : subTriProj hT t₀ '' S ⊆ phTriAdmissibleSpace d₀ t₀.1.1 t₀.1.2.1 t₀.1.2.2 := by
        rintro _ ⟨w, hw, rfl⟩; rw [subTriProj_apply]
        exact hS_sub hw t₀.1.1 t₀.1.2.1 t₀.1.2.2 t₀.2
      exact (strictConcaveOn_phTriRicciEnergyExt_of_subset (hd₀.pos_23 t₀.2.1)
        (hd₀.pos_13 t₀.2.1) (hd₀.pos_12 t₀.2.1)
        (hS_conv.linear_image (subTriProj hT t₀).toLinearMap) himg_sub).2
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ht₀_ne ha hb hab
  rw [hlin]; linarith

/-- Finite-domain curvature monotonicity inequality on the radius-`n` exhaustion subcomplex
centered at `i₀`, deduced from convexity and the Fréchet derivative of
`subcomplexRicciEnergyExt`. -/
theorem subcomplex_extHyperCurvature_monotonicity {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    (i₀ : V) (n : ℕ) (u v : V → ℝ) :
    0 ≤ (∑ i ∈ (finite_subcomplexInnerVerts hT i₀ n).toFinset,
          (extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i) * (u i - v i)) +
        ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
          (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
            (u i - v i) := by
  let un : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ := fun x ↦ u x.1
  let vn : (finite_subcomplexVerts hT i₀ n).toFinset → ℝ := fun x ↦ v x.1
  let fn : ℝ → ℝ := fun s ↦ subcomplexRicciEnergyExt hT d₀ i₀ n (vn + s • (un - vn))
  have hfn_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) fn := by
    refine ⟨convex_Icc 0 1, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : vn + (a * s₁ + b * s₂) • (un - vn) =
        a • (vn + s₁ • (un - vn)) + b • (vn + s₂ • (un - vn)) := by
      rw [show a • (vn + s₁ • (un - vn)) + b • (vn + s₂ • (un - vn)) =
        (a + b) • vn + (a * s₁ + b * s₂) • (un - vn) by module, hab, one_smul]
    simpa only [fn, smul_eq_mul, hpt] using
      (convexOn_subcomplexRicciEnergyExt hT hd₀ i₀ n).2 trivial trivial ha hb hab
  have hfn_hd : ∀ s : ℝ, HasDerivAt fn
      (∑ x : (finite_subcomplexVerts hT i₀ n).toFinset, (2 * Real.pi -
        subcomplexAngleSumExt T d₀ i₀ n (fun w ↦ v w + s * (u w - v w)) x.1) *
          (u x.1 - v x.1)) s := fun s ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ vn + r • (un - vn)) (un - vn) s :=
      (((hasDerivAt_id' s).smul_const (un - vn)).const_add vn).congr_deriv (one_smul _ _)
    have hrestr : vn + s • (un - vn) =
        fun x : (finite_subcomplexVerts hT i₀ n).toFinset ↦
          (fun w ↦ v w + s * (u w - v w)) x.1 := by
      ext x; simp [un, vn, smul_eq_mul]
    have hfd := hasFDerivAt_subcomplexRicciEnergyExt_restrict hT hd₀ i₀ n
      (fun w ↦ v w + s * (u w - v w))
    rw [← hrestr] at hfd
    refine (hfd.comp_hasDerivAt s hline).congr_deriv ?_
    simp [un, vn, smul_eq_mul]
  have h0_le := hfn_conv.deriv_le_slope (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one (hfn_hd 0).differentiableAt
  have hle_1 := hfn_conv.slope_le_deriv (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one (hfn_hd 1).differentiableAt
  rw [(hfn_hd 0).deriv] at h0_le
  rw [(hfn_hd 1).deriv] at hle_1
  have hdiff_nonneg : 0 ≤
      (∑ x : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u x.1) * (u x.1 - v x.1)) -
      (∑ x : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n v x.1) * (u x.1 - v x.1)) := by
    have h0_eq : (fun w ↦ v w + (0 : ℝ) * (u w - v w)) = v := by ext w; ring
    have h1_eq : (fun w ↦ v w + (1 : ℝ) * (u w - v w)) = u := by ext w; ring
    rw [h0_eq] at h0_le; rw [h1_eq] at hle_1; linarith
  have hsum_Vn :
      (∑ x : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u x.1) * (u x.1 - v x.1)) -
      (∑ x : (finite_subcomplexVerts hT i₀ n).toFinset,
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n v x.1) * (u x.1 - v x.1)) =
      ∑ i ∈ (finite_subcomplexVerts hT i₀ n).toFinset,
        ((2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u i) -
          (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n v i)) * (u i - v i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort (finite_subcomplexVerts hT i₀ n).toFinset]
    exact Finset.sum_congr rfl fun x _ ↦ (sub_mul _ _ _).symm
  rw [hsum_Vn] at hdiff_nonneg
  classical
  have hunion : (finite_subcomplexInnerVerts hT i₀ n).toFinset ∪
      (finite_subcomplexBoundaryVerts hT i₀ n).toFinset =
      (finite_subcomplexVerts hT i₀ n).toFinset := by
    ext i
    simp only [Finset.mem_union, Finite.mem_toFinset]
    exact Set.ext_iff.mp (subcomplexInnerVerts_union_boundaryVerts T i₀ n) i
  have hdisj : Disjoint (finite_subcomplexInnerVerts hT i₀ n).toFinset
      (finite_subcomplexBoundaryVerts hT i₀ n).toFinset := by
    rw [Finset.disjoint_left]
    intro i hiIn hiBn
    exact Set.disjoint_left.mp (disjoint_subcomplexInnerVerts_boundaryVerts T i₀ n)
      ((finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mp hiIn)
      ((finite_subcomplexBoundaryVerts hT i₀ n).mem_toFinset.mp hiBn)
  rw [← hunion, Finset.sum_union hdisj] at hdiff_nonneg
  have hIn_eq : (∑ i ∈ (finite_subcomplexInnerVerts hT i₀ n).toFinset,
      ((2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u i) -
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n v i)) * (u i - v i)) =
      ∑ i ∈ (finite_subcomplexInnerVerts hT i₀ n).toFinset,
        (extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i) * (u i - v i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := (finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mp hi
    rw [two_pi_sub_subcomplexAngleSumExt_eq_extHyperCurvature d₀ u hi_mem,
      two_pi_sub_subcomplexAngleSumExt_eq_extHyperCurvature d₀ v hi_mem]
  have hBn_eq : (∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
      ((2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n u i) -
        (2 * Real.pi - subcomplexAngleSumExt T d₀ i₀ n v i)) * (u i - v i)) =
      ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
        (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
          (u i - v i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hIn_eq, hBn_eq] at hdiff_nonneg

private lemma finsum_subcomplex_eq_sum_cyclic {T : AbstractSimplicialComplex V}
    {i₀ i : V} {n m : ℕ} (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s)
    [∀ a b : V, Decidable (IsSubcomplexTriangle T i₀ n i a b)] (g : V → V → ℝ) :
    (∑ᶠ p : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2}, g p.1.1 p.1.2) =
      (∑ r : Fin m, if IsSubcomplexTriangle T i₀ n i (c r) (c (cycNext (by omega) r))
          then g (c r) (c (cycNext (by omega) r)) else 0) +
        ∑ r : Fin m, if IsSubcomplexTriangle T i₀ n i (c (cycNext (by omega) r)) (c r)
          then g (c (cycNext (by omega) r)) (c r) else 0 := by
  classical
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  have htri_fwd : ∀ r : Fin m, IsTriangle T i (c r) (c (nxt r)) := fun r ↦
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))
  have hmem (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
    have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
    obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
    obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp (hr ▸ hs ▸ hp)) with rfl | rfl
    · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
    · exact Or.inr ⟨prv r, Prod.ext (by dsimp only [nxt, prv]; rw [cycNext_cycPrev, hr]) hs.symm⟩
  have hdisj (r s : Fin m) (heq : (c r, c (nxt r)) = (c (nxt s), c s)) : False :=
    cycPrev_ne_cycNext hm s <| by
      have h1 := hc_inj (congrArg Prod.fst heq); have h2 := hc_inj (congrArg Prod.snd heq)
      dsimp only [nxt] at h1 h2; rw [← h1, ← h2, cycPrev_cycNext]
  let e : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩) (fun r ↦ ⟨(c (nxt r), c r),
      (htri_fwd r).swap_23⟩), fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then
      Sum.inl h.choose else Sum.inr ((hmem p).resolve_left h).choose, fun x ↦ by
      rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
      · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
      · exact absurd ⟨r, rfl⟩ hex
      · exact absurd hex.choose_spec.symm (hdisj _ r)
      · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
          (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
     fun p ↦ Subtype.ext <| by dsimp only; split_ifs with h <;> [exact h.choose_spec.symm;
      exact ((hmem p).resolve_left h).choose_spec.symm]⟩
  let G : {p : V × V // IsTriangle T i p.1 p.2} → ℝ := fun p ↦
    if IsSubcomplexTriangle T i₀ n i p.1.1 p.1.2 then g p.1.1 p.1.2 else 0
  let emb : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2} →
      {p : V × V // IsTriangle T i p.1 p.2} := fun p ↦ ⟨p.1, p.2.1⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hcomp : (fun p : {p : V × V // IsSubcomplexTriangle T i₀ n i p.1 p.2} ↦ g p.1.1 p.1.2) =
      fun p ↦ G (emb p) := funext fun p ↦ (ite_eq_left p.2).symm
  rw [hcomp, ← finsum_mem_range hemb_inj,
    finsum_mem_inter_support_eq' G _ Set.univ (fun p hp ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      by_cases hs : IsSubcomplexTriangle T i₀ n i p.1.1 p.1.2
      · exact ⟨⟨p.1, hs⟩, rfl⟩
      · exact absurd (ite_eq_right hs) hp⟩),
    finsum_mem_univ, ← finsum_comp_equiv e (f := G), finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]
  rfl

/-- Pointwise bound $|\sum_{\triangle ijk \in F_n} \widetilde{\theta}_i^{jk}(v) -
\sum_{\triangle ijk \in F_n} \widetilde{\theta}_i^{jk}(u)| \le \deg(i)\pi$ at every vertex `i`. -/
theorem abs_subcomplexAngleSumExt_sub_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ) (u v : V → ℝ) (i : V) :
    |subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i| ≤
      (vertexDegree T i : ℝ) * Real.pi := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, _, _⟩ := exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hdeg_m : vertexDegree T i = m := by
    rw [vertexDegree_eq_vertexLink_ncard, hverts, Set.ncard_range_of_injective hc_inj, Nat.card_fin]
  rw [subcomplexAngleSumExt_def, subcomplexAngleSumExt_def,
    finsum_subcomplex_eq_sum_cyclic (i₀ := i₀) (n := n) hm c hc_inj hverts hadj
      (phTriAngleExt d₀ v i),
    finsum_subcomplex_eq_sum_cyclic (i₀ := i₀) (n := n) hm c hc_inj hverts hadj
      (phTriAngleExt d₀ u i),
    hdeg_m, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm_le (a b : V) :
      |(if IsSubcomplexTriangle T i₀ n i a b then phTriAngleExt d₀ v i a b else 0) -
        (if IsSubcomplexTriangle T i₀ n i a b then phTriAngleExt d₀ u i a b else 0)| ≤ Real.pi := by
    split_ifs
    · exact abs_sub_le_iff.mpr
        ⟨by linarith [(phTriAngleExt_mem_Icc d₀ v i a b).2, (phTriAngleExt_mem_Icc d₀ u i a b).1],
         by linarith [(phTriAngleExt_mem_Icc d₀ u i a b).2, (phTriAngleExt_mem_Icc d₀ v i a b).1]⟩
    · simp [Real.pi_nonneg]
  have hsum_pair (f : Fin m → V × V) : |∑ r : Fin m,
      ((if IsSubcomplexTriangle T i₀ n i (f r).1 (f r).2
          then phTriAngleExt d₀ v i (f r).1 (f r).2 else 0) -
        (if IsSubcomplexTriangle T i₀ n i (f r).1 (f r).2
          then phTriAngleExt d₀ u i (f r).1 (f r).2 else 0))| ≤ (m : ℝ) * Real.pi :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun r _ ↦ hterm_le _ _).trans_eq (by simp [nsmul_eq_mul])
  have hs1 := hsum_pair fun r ↦ (c r, c (cycNext (by omega) r))
  have hs2 := hsum_pair fun r ↦ (c (cycNext (by omega) r), c r)
  linarith [abs_add_le
    (∑ r : Fin m, ((if IsSubcomplexTriangle T i₀ n i (c r) (c (cycNext (by omega) r))
      then phTriAngleExt d₀ v i (c r) (c (cycNext (by omega) r)) else 0) -
      (if IsSubcomplexTriangle T i₀ n i (c r) (c (cycNext (by omega) r))
      then phTriAngleExt d₀ u i (c r) (c (cycNext (by omega) r)) else 0)))
    (∑ r : Fin m, ((if IsSubcomplexTriangle T i₀ n i (c (cycNext (by omega) r)) (c r)
      then phTriAngleExt d₀ v i (c (cycNext (by omega) r)) (c r) else 0) -
      (if IsSubcomplexTriangle T i₀ n i (c (cycNext (by omega) r)) (c r)
      then phTriAngleExt d₀ u i (c (cycNext (by omega) r)) (c r) else 0)))]

/-- Boundary-sum estimate on $\partial V_n$: the boundary term in the finite-domain monotonicity
inequality is bounded in absolute value by $\pi \sum_{i \in \partial V_n} \deg(i) |u_i - v_i|$. -/
theorem abs_subcomplexBoundary_term_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) (n : ℕ) (u v : V → ℝ) :
    |∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
        (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
          (u i - v i)| ≤
      Real.pi * ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
        (vertexDegree T i : ℝ) * |u i - v i| := by
  calc |∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
          (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
            (u i - v i)|
      ≤ ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
          |(subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
            (u i - v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
          Real.pi * ((vertexDegree T i : ℝ) * |u i - v i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, show Real.pi * ((vertexDegree T i : ℝ) * |u i - v i|) =
          ((vertexDegree T i : ℝ) * Real.pi) * |u i - v i| by ring]
        exact mul_le_mul_of_nonneg_right (abs_subcomplexAngleSumExt_sub_le hT d₀ i₀ n u v i)
          (abs_nonneg _)
    _ = Real.pi * ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
          (vertexDegree T i : ℝ) * |u i - v i| := (Finset.mul_sum _ _ _).symm

private lemma summable_degree_mul_abs_sub_of_tsum_lt_top {T : AbstractSimplicialComplex V}
    {u v : V → ℝ}
    (hsum : (∑' i : V, (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u i - v i|) < ⊤) :
    Summable (fun i : V ↦ (vertexDegree T i : ℝ) * |u i - v i|) := by
  set S := ∑' i : V, (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u i - v i|
  refine summable_of_sum_le (fun i ↦ by positivity) (c := S.toReal) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ i ∈ s, (vertexDegree T i : ℝ) * |u i - v i|) ≤ S := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    have hterm : ∀ i ∈ s, ENNReal.ofReal ((vertexDegree T i : ℝ) * |u i - v i|) =
        (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u i - v i| := fun i _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [Finset.sum_congr rfl hterm]
    exact sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal hsum.ne).mp hle

/-- Vanishing of the exhaustion boundary term as $n \to \infty$ whenever the degree-weighted
$\ell^1$ difference $\sum_{i \in V} \deg(i) |u_i - v_i|$ is finite. -/
theorem tendsto_subcomplexBoundary_term_zero {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (i₀ : V) {u v : V → ℝ}
    (hsum : (∑' i : V, (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u i - v i|) < ⊤) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ (finite_subcomplexBoundaryVerts hT i₀ n).toFinset,
        (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
          (u i - v i))
      atTop (𝓝 0) := by
  classical
  let w : V → ℝ := fun i ↦ (vertexDegree T i : ℝ) * |u i - v i|
  have hw_nn : ∀ i : V, 0 ≤ w i := fun i ↦ by positivity
  have hw_sum : Summable w := summable_degree_mul_abs_sub_of_tsum_lt_top hsum
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (Real.pi + 1) := div_pos hε (by positivity)
  obtain ⟨P, hP⟩ := (Metric.tendsto_atTop.mp hw_sum.hasSum) (ε / (Real.pi + 1)) hδ
  obtain ⟨N, hN⟩ := exists_subset_subcomplexInnerVerts_of_finite hT i₀ P.finite_toSet
  refine ⟨N, fun n hn ↦ ?_⟩
  let Bn := (finite_subcomplexBoundaryVerts hT i₀ n).toFinset
  have hdisj : Disjoint Bn P := by
    rw [Finset.disjoint_left]
    intro x hxB hxP
    exact Set.disjoint_left.mp (disjoint_subcomplexInnerVerts_boundaryVerts T i₀ n)
      (hN n hn hxP) ((finite_subcomplexBoundaryVerts hT i₀ n).mem_toFinset.mp hxB)
  have hP_dist := hP P le_rfl
  rw [Real.dist_eq, abs_lt] at hP_dist
  have hBn_lt : ∑ i ∈ Bn, w i < ε / (Real.pi + 1) := by
    have hunion_le : ∑ i ∈ P ∪ Bn, w i ≤ ∑' i : V, w i :=
      hw_sum.sum_le_tsum (P ∪ Bn) fun i _ ↦ hw_nn i
    rw [Finset.sum_union hdisj.symm] at hunion_le
    linarith [hP_dist.1]
  rw [Real.dist_eq, sub_zero]
  calc |∑ i ∈ Bn, (subcomplexAngleSumExt T d₀ i₀ n v i - subcomplexAngleSumExt T d₀ i₀ n u i) *
          (u i - v i)|
      ≤ Real.pi * ∑ i ∈ Bn, w i := abs_subcomplexBoundary_term_le hT d₀ i₀ n u v
    _ ≤ Real.pi * (ε / (Real.pi + 1)) := mul_le_mul_of_nonneg_left hBn_lt.le Real.pi_pos.le
    _ < (Real.pi + 1) * (ε / (Real.pi + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma abs_extHyperCurvature_sub_le_six_pi_deg {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) (d₀ : V → V → ℝ) (u v : V → ℝ) (i : V) :
    |extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i| ≤
      6 * Real.pi * (vertexDegree T i : ℝ) := by
  have hKu := abs_extHyperCurvature_le hT d₀ u i
  have hKv := abs_extHyperCurvature_le hT d₀ v i
  have hdeg : (1 : ℝ) ≤ (vertexDegree T i : ℝ) := by exact_mod_cast one_le_vertexDegree hT i
  calc |extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i|
      ≤ |extHyperCurvature T d₀ u i| + |extHyperCurvature T d₀ v i| := abs_sub _ _
    _ ≤ 2 * ((2 + (vertexDegree T i : ℝ)) * Real.pi) := by linarith
    _ ≤ 6 * Real.pi * (vertexDegree T i : ℝ) := by nlinarith [Real.pi_pos]

/-- Infinite-domain extended curvature monotonicity: whenever
$\sum_{i \in V} \deg(i) |u_i - v_i| < \infty$, the series
$\sum_{i \in V} (\widetilde{K}_i(u) - \widetilde{K}_i(v))(u_i - v_i)$ is summable and
nonnegative. -/
theorem tsum_extHyperCurvature_sub_mul_nonneg {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u v : V → ℝ}
    (hsum : (∑' i : V, (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u i - v i|) < ⊤) :
    Summable (fun i : V ↦ (extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i) *
        (u i - v i)) ∧
      0 ≤ ∑' i : V, (extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i) * (u i - v i) := by
  classical
  let g : V → ℝ := fun i ↦ (extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i) * (u i - v i)
  have hw_sum : Summable (fun i : V ↦ (vertexDegree T i : ℝ) * |u i - v i|) :=
    summable_degree_mul_abs_sub_of_tsum_lt_top hsum
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (hw_sum.mul_left (6 * Real.pi)) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |extHyperCurvature T d₀ u i - extHyperCurvature T d₀ v i| * |u i - v i|
        ≤ (6 * Real.pi * (vertexDegree T i : ℝ)) * |u i - v i| :=
          mul_le_mul_of_nonneg_right (abs_extHyperCurvature_sub_le_six_pi_deg hT d₀ u v i)
            (abs_nonneg _)
      _ = 6 * Real.pi * ((vertexDegree T i : ℝ) * |u i - v i|) := by ring
  refine ⟨hg_sum, ?_⟩
  obtain ⟨i₀⟩ := hT.nonempty
  have hIn_tendsto : Tendsto
      (fun n : ℕ ↦ ∑ i ∈ (finite_subcomplexInnerVerts hT i₀ n).toFinset, g i)
      atTop (𝓝 (∑' i : V, g i)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P, hP⟩ := (Metric.tendsto_atTop.mp hg_sum.hasSum) ε hε
    obtain ⟨N, hN⟩ := exists_subset_subcomplexInnerVerts_of_finite hT i₀ P.finite_toSet
    refine ⟨N, fun n hn ↦ hP _ fun x hx ↦ ?_⟩
    exact (finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mpr (hN n hn hx)
  have htot := hIn_tendsto.add (tendsto_subcomplexBoundary_term_zero hT d₀ i₀ hsum)
  rw [add_zero] at htot
  exact ge_of_tendsto' htot fun n ↦ subcomplex_extHyperCurvature_monotonicity hT hd₀ i₀ n u v

end SubcomplexRicciEnergyAndMonotonicity

/-! ### 3. Term-by-Term Differentiation of Series of Absolutely Continuous Functions -/

section ACSeriesDiff

/-- Term-by-term differentiation of a series of absolutely continuous functions on $[0, T_1)$:
if each `f k` is absolutely continuous on `[0, b]` for every `b ∈ (0, T₁)`,
$\sum_{k=0}^\infty \int_0^{T_1} |f_k'(t)|\,dt < \infty$, and $\sum_{k=0}^\infty f_k(t_0)$
converges at some $t_0 \in [0, T_1)$, then $\sum_{k=0}^\infty f_k(t)$ converges on $[0, T_1)$, is
absolutely continuous on `[0, b]` for every `b ∈ (0, T₁)`, and is differentiable almost everywhere
on `(0, T₁)` with derivative $\sum_{k=0}^\infty f_k'(t)$. -/
theorem absolutelyContinuousOnInterval_tsum_and_ae_deriv_eq {T₁ : ℝ} (hT₁ : 0 < T₁)
    {f : ℕ → ℝ → ℝ}
    (hf_ac : ∀ k : ℕ, ∀ b ∈ Set.Ioo 0 T₁, AbsolutelyContinuousOnInterval (f k) 0 b)
    (hderiv_int : (∑' k : ℕ, ∫⁻ t in Set.Ioo 0 T₁, ENNReal.ofReal |deriv (f k) t|) < ⊤)
    (hconv : ∃ t₀ ∈ Set.Ico 0 T₁, Summable (fun k : ℕ ↦ f k t₀)) :
    (∀ t ∈ Set.Ico 0 T₁, Summable (fun k : ℕ ↦ f k t)) ∧
      (∀ b ∈ Set.Ioo 0 T₁, AbsolutelyContinuousOnInterval (fun t ↦ ∑' k : ℕ, f k t) 0 b) ∧
      (∀ᵐ t ∂Measure.restrict volume (Set.Ioo 0 T₁),
        Summable (fun k : ℕ ↦ deriv (f k) t) ∧
          deriv (fun s ↦ ∑' k : ℕ, f k s) t = ∑' k : ℕ, deriv (f k) t) := by
  obtain ⟨t₀, ht₀, hsum_t₀⟩ := hconv
  simp_rw [← Real.norm_eq_abs] at hderiv_int
  have hmeas_d : ∀ k : ℕ, Measurable (deriv (f k)) := fun k ↦ measurable_deriv (f k)
  have hmeas_enorm : ∀ k : ℕ, Measurable (fun t ↦ ENNReal.ofReal ‖deriv (f k) t‖) :=
    fun k ↦ ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hmeas_d k))
  have hlint_tsum :
      (∫⁻ t in Set.Ioo 0 T₁, (∑' k : ℕ, ENNReal.ofReal ‖deriv (f k) t‖)) < ⊤ := by
    rwa [lintegral_tsum fun k ↦ (hmeas_enorm k).aemeasurable]
  have hae_fin : ∀ᵐ t ∂Measure.restrict volume (Set.Ioo 0 T₁),
      (∑' k : ℕ, ENNReal.ofReal ‖deriv (f k) t‖) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k ↦ (hmeas_enorm k).aemeasurable) hlint_tsum.ne
  have hae_norm_sum : ∀ᵐ t ∂Measure.restrict volume (Set.Ioo 0 T₁),
      Summable (fun k : ℕ ↦ ‖deriv (f k) t‖) ∧
        ENNReal.ofReal (∑' k : ℕ, ‖deriv (f k) t‖) ≤
          ∑' k : ℕ, ENNReal.ofReal ‖deriv (f k) t‖ := by
    filter_upwards [hae_fin] with t ht
    have hfin_sum : ∀ s : Finset ℕ,
        ∑ k ∈ s, ‖deriv (f k) t‖ ≤ (∑' k : ℕ, ENNReal.ofReal ‖deriv (f k) t‖).toReal := fun s ↦ by
      have hle : ENNReal.ofReal (∑ k ∈ s, ‖deriv (f k) t‖) ≤
          ∑' k : ℕ, ENNReal.ofReal ‖deriv (f k) t‖ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact sum_le_tsum s
      exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp hle
    have hsum : Summable (fun k : ℕ ↦ ‖deriv (f k) t‖) :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_sum
    exact ⟨hsum, (ENNReal.ofReal_le_iff_le_toReal ht.ne).mpr (hsum.tsum_le_of_sum_le hfin_sum)⟩
  have hB_meas : AEStronglyMeasurable (fun t ↦ ∑' k : ℕ, ‖deriv (f k) t‖)
      (Measure.restrict volume (Set.Ioo 0 T₁)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t ↦ ∑ k ∈ Finset.range N, ‖deriv (f k) t‖)
      (fun N ↦ (Finset.measurable_sum _ fun k _ ↦
        continuous_norm.measurable.comp (hmeas_d k)).aestronglyMeasurable) ?_
    filter_upwards [hae_norm_sum] with t ht
    exact ht.1.hasSum.tendsto_sum_nat
  have hB_int : IntegrableOn (fun t ↦ ∑' k : ℕ, ‖deriv (f k) t‖) (Set.Ioo 0 T₁) volume := by
    refine ⟨hB_meas, lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_tsum⟩
    filter_upwards [hae_norm_sum] with t ht
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact ht.2
  have hS_meas : AEStronglyMeasurable (fun t ↦ ∑' k : ℕ, deriv (f k) t)
      (Measure.restrict volume (Set.Ioo 0 T₁)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t ↦ ∑ k ∈ Finset.range N, deriv (f k) t)
      (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hmeas_d k).aestronglyMeasurable) ?_
    filter_upwards [hae_norm_sum] with t ht
    exact ht.1.of_norm.hasSum.tendsto_sum_nat
  have hS_int : IntegrableOn (fun t ↦ ∑' k : ℕ, deriv (f k) t) (Set.Ioo 0 T₁) volume :=
    hB_int.mono' hS_meas (by
      filter_upwards [hae_norm_sum] with t ht using norm_tsum_le_tsum_norm ht.1)
  have hB_iv_full : IntervalIntegrable (fun t ↦ ∑' k : ℕ, ‖deriv (f k) t‖) volume 0 T₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr hB_int
  have hS_iv_full : IntervalIntegrable (fun t ↦ ∑' k : ℕ, deriv (f k) t) volume 0 T₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr hS_int
  have hF_hasSum : ∀ t ∈ Set.Ico 0 T₁, HasSum (fun k : ℕ ↦ f k t)
      ((∑' k : ℕ, f k t₀) + ∫ s in t₀..t, ∑' k : ℕ, deriv (f k) s) := by
    intro t ht
    set b : ℝ := (max t₀ t + T₁) / 2 with hb_def
    have hb_mem : b ∈ Set.Ioo 0 T₁ :=
      ⟨by linarith [hb_def, ht₀.1, le_max_left t₀ t], by linarith [hb_def, max_lt ht₀.2 ht.2]⟩
    have ht₀_b : t₀ ∈ uIcc 0 b := by
      rw [uIcc_of_le hb_mem.1.le]
      exact ⟨ht₀.1, by linarith [hb_def, le_max_left t₀ t, ht₀.2]⟩
    have ht_b : t ∈ uIcc 0 b := by
      rw [uIcc_of_le hb_mem.1.le]
      exact ⟨ht.1, by linarith [hb_def, le_max_right t₀ t, ht.2]⟩
    have hsub_0T₁ : uIcc t₀ t ⊆ uIcc 0 T₁ :=
      uIcc_subset_uIcc (by rw [uIcc_of_le hT₁.le]; exact ⟨ht₀.1, ht₀.2.le⟩)
        (by rw [uIcc_of_le hT₁.le]; exact ⟨ht.1, ht.2.le⟩)
    have hsub_Ioc : uIoc t₀ t ⊆ Set.Ioo 0 T₁ := fun s hs ↦
      ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1) hs.1,
        lt_of_le_of_lt (Ioc_subset_Icc_self hs).2 (max_lt ht₀.2 ht.2)⟩
    have hae_uIoc : ∀ᵐ s ∂volume, s ∈ uIoc t₀ t → Summable (fun k : ℕ ↦ ‖deriv (f k) s‖) := by
      have hae' := hae_norm_sum
      rw [ae_restrict_iff' measurableSet_Ioo] at hae'
      filter_upwards [hae'] with s hs hs_mem using (hs (hsub_Ioc hs_mem)).1
    have hdct : HasSum (fun k : ℕ ↦ ∫ s in t₀..t, deriv (f k) s)
        (∫ s in t₀..t, ∑' k : ℕ, deriv (f k) s) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k s ↦ ‖deriv (f k) s‖)
        (fun k ↦ (hmeas_d k).aestronglyMeasurable)
        (fun _ ↦ Eventually.of_forall fun _ _ ↦ le_rfl)
        hae_uIoc (hB_iv_full.mono_set hsub_0T₁) ?_
      filter_upwards [hae_uIoc] with s hs hs_mem
      exact (hs hs_mem).of_norm.hasSum
    have hftc : ∀ k : ℕ, ∫ s in t₀..t, deriv (f k) s = f k t - f k t₀ := fun k ↦
      ((hf_ac k b hb_mem).mono (uIcc_subset_uIcc ht₀_b ht_b)).integral_deriv_eq_sub
    simp_rw [hftc] at hdct
    simpa only [add_sub_cancel] using hsum_t₀.hasSum.add hdct
  refine ⟨fun t ht ↦ (hF_hasSum t ht).summable, fun b hb ↦ ?_, ?_⟩
  · set b' : ℝ := (max t₀ b + T₁) / 2 with hb'_def
    have hb'_mem : b' ∈ Set.Ioo 0 T₁ :=
      ⟨by linarith [hb'_def, ht₀.1, le_max_left t₀ b], by linarith [hb'_def, max_lt ht₀.2 hb.2]⟩
    have ht₀_b' : t₀ ∈ uIcc 0 b' := by
      rw [uIcc_of_le hb'_mem.1.le]
      exact ⟨ht₀.1, by linarith [hb'_def, le_max_left t₀ b, ht₀.2]⟩
    have hsub_b' : uIcc 0 b ⊆ uIcc 0 b' := by
      rw [uIcc_of_le hb.1.le, uIcc_of_le hb'_mem.1.le]
      exact Icc_subset_Icc_right (by linarith [hb'_def, le_max_right t₀ b, hb.2])
    have hac_int : AbsolutelyContinuousOnInterval
        (fun t ↦ ∫ s in t₀..t, ∑' k : ℕ, deriv (f k) s) 0 b' :=
      (hS_iv_full.mono_set (by
        rw [uIcc_of_le hb'_mem.1.le, uIcc_of_le hT₁.le]
        exact Icc_subset_Icc_right hb'_mem.2.le)).absolutelyContinuousOnInterval_intervalIntegral'
          ht₀_b'
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ∑' k : ℕ, f k t₀) 0 b' :=
      (LipschitzWith.const (∑' k : ℕ, f k t₀)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ((hac_const.add hac_int).mono hsub_b').congr fun t ht ↦ ?_
    rw [uIcc_of_le hb.1.le] at ht
    exact (hF_hasSum t ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩).tsum_eq.symm
  · have hae_ldt := hS_iv_full.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_norm_sum ⊢
    filter_upwards [hae_norm_sum, hae_ldt] with t ht_sum ht_ldt ht_mem
    refine ⟨(ht_sum ht_mem).1.of_norm, ?_⟩
    have ht_uIcc : t ∈ uIcc 0 T₁ := by
      rw [uIcc_of_le hT₁.le]; exact ⟨ht_mem.1.le, ht_mem.2.le⟩
    have ht₀_uIcc : t₀ ∈ uIcc 0 T₁ := by
      rw [uIcc_of_le hT₁.le]; exact ⟨ht₀.1, ht₀.2.le⟩
    have hhd_int : HasDerivAt
        (fun x ↦ (∑' k : ℕ, f k t₀) + ∫ s in t₀..x, ∑' k : ℕ, deriv (f k) s)
        (∑' k : ℕ, deriv (f k) t) t :=
      (ht_ldt ht_uIcc t₀ ht₀_uIcc).const_add (∑' k : ℕ, f k t₀)
    have hev : (fun s ↦ ∑' k : ℕ, f k s) =ᶠ[𝓝 t]
        fun x ↦ (∑' k : ℕ, f k t₀) + ∫ s in t₀..x, ∑' k : ℕ, deriv (f k) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with x hx
      exact (hF_hasSum x ⟨hx.1.le, hx.2⟩).tsum_eq
    exact (hhd_int.congr_of_eventuallyEq hev).deriv

end ACSeriesDiff

/-! ### 4. Global $\ell^2$-Stability and Uniqueness of the Extended Flow -/

section StabilityAndUniqueness

variable {V : Type*}

private lemma lipschitzOnWith_of_isExtHyperYamabeFlowGlobalSol
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} {u : ℝ → V → ℝ} (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u) (i : V) :
    LipschitzOnWith (Real.toNNReal ((2 + (vertexDegree T i : ℝ)) * Real.pi))
      (fun s ↦ u s i) (Set.Ici 0) := by
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun s hs ↦ hu i s hs) fun s _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs,
    abs_neg]
  exact abs_extHyperCurvature_le hT d₀ (u s) i

private lemma acOnInterval_sq_sub_of_isExtHyperYamabeFlowGlobalSol
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} {u v : ℝ → V → ℝ}
    (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u) (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v)
    (i : V) {b : ℝ} (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (fun s ↦ (u s i - v s i) ^ 2) 0 b := by
  have hsub_Ici : uIcc 0 b ⊆ Set.Ici 0 := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
  have hu_ac : AbsolutelyContinuousOnInterval (fun s ↦ u s i) 0 b :=
    ((lipschitzOnWith_of_isExtHyperYamabeFlowGlobalSol hT hu i).mono
      hsub_Ici).absolutelyContinuousOnInterval
  have hv_ac : AbsolutelyContinuousOnInterval (fun s ↦ v s i) 0 b :=
    ((lipschitzOnWith_of_isExtHyperYamabeFlowGlobalSol hT hv i).mono
      hsub_Ici).absolutelyContinuousOnInterval
  have hdiff_ac := hu_ac.sub hv_ac
  exact (hdiff_ac.fun_mul hdiff_ac).congr fun s _ ↦ by simp [sq]

private lemma deriv_sq_sub_of_isExtHyperYamabeFlowGlobalSol
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {u v : ℝ → V → ℝ}
    (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u) (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v)
    (i : V) {s : ℝ} (hs : 0 < s) :
    deriv (fun r ↦ (u r i - v r i) ^ 2) s =
      -2 * ((extHyperCurvature T d₀ (u s) i - extHyperCurvature T d₀ (v s) i) *
        (u s i - v s i)) := by
  have hdu := (hu i s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hdv := (hv i s hs.le).hasDerivAt (Ici_mem_nhds hs)
  exact (((hdu.fun_sub hdv).pow 2).congr_deriv (by ring)).deriv

private lemma aemeasurable_deg_mul_abs_sub_of_isExtHyperYamabeFlowGlobalSol
    {T : AbstractSimplicialComplex V} (hT : IsInfTriangulatedSurface T)
    {d₀ : V → V → ℝ} {u v : ℝ → V → ℝ}
    (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u) (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v)
    (T₁ : ℝ) (i : V) :
    AEMeasurable (fun s ↦ (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u s i - v s i|)
      (Measure.restrict volume (Set.Ioo 0 T₁)) := by
  have hsub : Set.Ioo (0 : ℝ) T₁ ⊆ Set.Ici 0 := fun _ hs ↦ hs.1.le
  have hcont : ContinuousOn (fun s ↦ |u s i - v s i|) (Set.Ioo 0 T₁) :=
    continuous_abs.comp_continuousOn
      (((lipschitzOnWith_of_isExtHyperYamabeFlowGlobalSol hT hu i).continuousOn.mono hsub).sub
        ((lipschitzOnWith_of_isExtHyperYamabeFlowGlobalSol hT hv i).continuousOn.mono hsub))
  exact (ENNReal.measurable_ofReal.comp_aemeasurable
    (hcont.aestronglyMeasurable measurableSet_Ioo).aemeasurable).const_mul _

/-- Squared-series form of global $\ell^2$-stability for the extended hyperbolic combinatorial
Yamabe flow: if `u` and `v` are global solutions on `[0, ∞)` with `Memℓp (u 0 - v 0) 2` and
$\int_0^{T_1} \sum_{i \in V} \deg(i) |u_i(t) - v_i(t)|\,dt < \infty$ for all $T_1 > 0$, then for
every $t \ge 0$, `fun i ↦ (u t i - v t i) ^ 2` is summable and
$\sum_{i \in V} (u_i(t) - v_i(t))^2 \le \sum_{i \in V} (u_i(0) - v_i(0))^2$. -/
theorem tsum_sq_sub_le_of_isExtHyperYamabeFlowGlobalSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u v : ℝ → V → ℝ} (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u)
    (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v) (h0 : Memℓp (u 0 - v 0) 2)
    (hint : ∀ T₁ : ℝ, 0 < T₁ →
      ∫⁻ t in Set.Ioo 0 T₁,
        (∑' i : V, (vertexDegree T i : ENNReal) * ENNReal.ofReal |u t i - v t i|) < ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      Summable (fun i : V ↦ (u t i - v t i) ^ 2) ∧
        (∑' i : V, (u t i - v t i) ^ 2) ≤ ∑' i : V, (u 0 i - v 0 i) ^ 2 := by
  have h0_sum : Summable (fun i : V ↦ (u 0 i - v 0 i) ^ 2) := by
    have hs := h0.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    simpa [Real.norm_eq_abs, sq_abs] using hs
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · exact ⟨h0_sum, le_rfl⟩
  have : Countable V := hT.countable
  have : Infinite V := hT.infinite
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := V)
  let T₁ : ℝ := t + 1
  have hT₁ : 0 < T₁ := by linarith
  have ht_Ioo : t ∈ Set.Ioo 0 T₁ := ⟨ht_pos, by linarith⟩
  let f : ℕ → ℝ → ℝ := fun k s ↦ (u s (e k) - v s (e k)) ^ 2
  have hf_ac : ∀ k : ℕ, ∀ b ∈ Set.Ioo 0 T₁, AbsolutelyContinuousOnInterval (f k) 0 b :=
    fun k _ hb ↦ acOnInterval_sq_sub_of_isExtHyperYamabeFlowGlobalSol hT hu hv (e k) hb.1
  have hmeas_term : ∀ i : V,
      AEMeasurable (fun s ↦ (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u s i - v s i|)
        (Measure.restrict volume (Set.Ioo 0 T₁)) :=
    aemeasurable_deg_mul_abs_sub_of_isExtHyperYamabeFlowGlobalSol hT hu hv T₁
  have hderiv_int : (∑' k : ℕ, ∫⁻ s in Set.Ioo 0 T₁, ENNReal.ofReal |deriv (f k) s|) < ⊤ := by
    have hle_k : ∀ k : ℕ, (∫⁻ s in Set.Ioo 0 T₁, ENNReal.ofReal |deriv (f k) s|) ≤
        ENNReal.ofReal (12 * Real.pi) * ∫⁻ s in Set.Ioo 0 T₁,
          (vertexDegree T (e k) : ℝ≥0∞) * ENNReal.ofReal |u s (e k) - v s (e k)| := by
      intro k
      rw [← lintegral_const_mul'' _ (hmeas_term (e k))]
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun s hs ↦ ?_))
      rw [show deriv (f k) s = _ from
        deriv_sq_sub_of_isExtHyperYamabeFlowGlobalSol hu hv (e k) hs.1]
      have habs_le : |-2 * ((extHyperCurvature T d₀ (u s) (e k) -
            extHyperCurvature T d₀ (v s) (e k)) * (u s (e k) - v s (e k)))| ≤
          (12 * Real.pi) * ((vertexDegree T (e k) : ℝ) * |u s (e k) - v s (e k)|) := by
        rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        calc 2 * (|extHyperCurvature T d₀ (u s) (e k) - extHyperCurvature T d₀ (v s) (e k)| *
                |u s (e k) - v s (e k)|)
            ≤ 2 * ((6 * Real.pi * (vertexDegree T (e k) : ℝ)) * |u s (e k) - v s (e k)|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (abs_extHyperCurvature_sub_le_six_pi_deg hT d₀ (u s) (v s) (e k))
                  (abs_nonneg _)) zero_le_two
          _ = (12 * Real.pi) * ((vertexDegree T (e k) : ℝ) * |u s (e k) - v s (e k)|) := by ring
      calc ENNReal.ofReal |-2 * ((extHyperCurvature T d₀ (u s) (e k) -
              extHyperCurvature T d₀ (v s) (e k)) * (u s (e k) - v s (e k)))|
          ≤ ENNReal.ofReal ((12 * Real.pi) *
              ((vertexDegree T (e k) : ℝ) * |u s (e k) - v s (e k)|)) :=
            ENNReal.ofReal_le_ofReal habs_le
        _ = ENNReal.ofReal (12 * Real.pi) *
              ((vertexDegree T (e k) : ℝ≥0∞) * ENNReal.ofReal |u s (e k) - v s (e k)|) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    calc (∑' k : ℕ, ∫⁻ s in Set.Ioo 0 T₁, ENNReal.ofReal |deriv (f k) s|)
        ≤ ∑' k : ℕ, ENNReal.ofReal (12 * Real.pi) * ∫⁻ s in Set.Ioo 0 T₁,
            (vertexDegree T (e k) : ℝ≥0∞) * ENNReal.ofReal |u s (e k) - v s (e k)| :=
          tsum_le_tsum hle_k
      _ = ENNReal.ofReal (12 * Real.pi) *
            ∫⁻ s in Set.Ioo 0 T₁, ∑' k : ℕ,
              (vertexDegree T (e k) : ℝ≥0∞) * ENNReal.ofReal |u s (e k) - v s (e k)| := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum fun k ↦ hmeas_term (e k)]
      _ = ENNReal.ofReal (12 * Real.pi) *
            ∫⁻ s in Set.Ioo 0 T₁, ∑' i : V,
              (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u s i - v s i| := by
          congr 1
          exact lintegral_congr fun s ↦ e.tsum_eq
            (fun i : V ↦ (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u s i - v s i|)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint T₁ hT₁)
  have hconv0 : ∃ t₀ ∈ Set.Ico 0 T₁, Summable (fun k : ℕ ↦ f k t₀) :=
    ⟨0, ⟨le_rfl, hT₁⟩, e.summable_iff.mpr h0_sum⟩
  obtain ⟨hf_sum_all, hf_ac_tsum, hf_ae_deriv⟩ :=
    absolutelyContinuousOnInterval_tsum_and_ae_deriv_eq hT₁ hf_ac hderiv_int hconv0
  have ht_sum : Summable (fun i : V ↦ (u t i - v t i) ^ 2) :=
    e.summable_iff.mp (hf_sum_all t ⟨ht_pos.le, ht_Ioo.2⟩)
  refine ⟨ht_sum, ?_⟩
  let E : ℝ → ℝ := fun s ↦ ∑' k : ℕ, f k s
  have hE_eq : ∀ s : ℝ, E s = ∑' i : V, (u s i - v s i) ^ 2 :=
    fun s ↦ e.tsum_eq (fun i : V ↦ (u s i - v s i) ^ 2)
  have hae_wfin : ∀ᵐ s ∂Measure.restrict volume (Set.Ioo 0 T₁),
      (∑' i : V, (vertexDegree T i : ℝ≥0∞) * ENNReal.ofReal |u s i - v s i|) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_term) (hint T₁ hT₁).ne
  have hae_nonpos : ∀ᵐ s ∂Measure.restrict volume (Set.Ioo 0 T₁), deriv E s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hf_ae_deriv hae_wfin ⊢
    filter_upwards [hf_ae_deriv, hae_wfin] with s hs_d hs_w hs_mem
    rw [(hs_d hs_mem).2]
    have hmono := tsum_extHyperCurvature_sub_mul_nonneg hT hd₀ (hs_w hs_mem)
    have hderiv_eq : (∑' k : ℕ, deriv (f k) s) =
        (-2 : ℝ) * ∑' i : V,
          (extHyperCurvature T d₀ (u s) i - extHyperCurvature T d₀ (v s) i) * (u s i - v s i) := by
      have hcongr : (fun k : ℕ ↦ deriv (f k) s) = fun k : ℕ ↦
          (-2 : ℝ) * ((extHyperCurvature T d₀ (u s) (e k) - extHyperCurvature T d₀ (v s) (e k)) *
            (u s (e k) - v s (e k))) :=
        funext fun k ↦ deriv_sq_sub_of_isExtHyperYamabeFlowGlobalSol hu hv (e k) hs_mem.1
      rw [hcongr, tsum_mul_left,
        e.tsum_eq (fun i : V ↦
          (extHyperCurvature T d₀ (u s) i - extHyperCurvature T d₀ (v s) i) * (u s i - v s i))]
    rw [hderiv_eq]; linarith [hmono.2]
  have hE_ac : AbsolutelyContinuousOnInterval E 0 t := hf_ac_tsum t ht_Ioo
  have hftc : ∫ s in (0 : ℝ)..t, deriv E s = E t - E 0 := hE_ac.integral_deriv_eq_sub
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, -deriv E s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht_pos.le ?_
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_nonpos
    filter_upwards [hae_nonpos] with s hs hs_0t
    have hs_0T₁ : s ∈ Set.Ioo 0 T₁ := ⟨hs_0t.1, lt_trans hs_0t.2 ht_Ioo.2⟩
    simp only [Pi.zero_apply]; linarith [hs hs_0T₁]
  rw [intervalIntegral.integral_neg, hftc] at hint_nonneg
  rw [← hE_eq t, ← hE_eq 0]; linarith

/-- Global $\ell^2$-stability of the extended hyperbolic combinatorial Yamabe flow: if `u` and `v`
are global solutions on `[0, ∞)` associated with a PH metric `d₀` on an infinitely triangulated
surface `T` satisfying `Memℓp (u 0 - v 0) 2` and
$\int_0^{T_1} \sum_{i \in V} \deg(i) |u_i(t) - v_i(t)|\,dt < \infty$ for all $T_1 > 0$, then for
all $t \ge 0$, `u t - v t` belongs to $\ell^2(V)$ with
$\|u(t) - v(t)\|_{\ell^2(V)} \le \|u(0) - v(0)\|_{\ell^2(V)}$. -/
theorem lp_two_sub_le_of_isExtHyperYamabeFlowGlobalSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u v : ℝ → V → ℝ} (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u)
    (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v) (h0 : Memℓp (u 0 - v 0) 2)
    (hint : ∀ T₁ : ℝ, 0 < T₁ →
      ∫⁻ t in Set.Ioo 0 T₁,
        (∑' i : V, (vertexDegree T i : ENNReal) * ENNReal.ofReal |u t i - v t i|) < ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      ∃ ht : Memℓp (u t - v t) 2,
        ‖(⟨u t - v t, ht⟩ : lp (fun _ : V ↦ ℝ) 2)‖ ≤
          ‖(⟨u 0 - v 0, h0⟩ : lp (fun _ : V ↦ ℝ) 2)‖ := by
  intro t ht
  obtain ⟨ht_sum, ht_le⟩ :=
    tsum_sq_sub_le_of_isExtHyperYamabeFlowGlobalSol hT hd₀ hu hv h0 hint t ht
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have ht_lp : Memℓp (u t - v t) 2 := by
    rw [memℓp_gen_iff hp]
    simpa [Real.norm_eq_abs, sq_abs] using ht_sum
  refine ⟨ht_lp, lp.norm_le_of_tsum_le hp (lp.norm_nonneg' ⟨u 0 - v 0, h0⟩) ?_⟩
  rw [lp.norm_rpow_eq_tsum hp ⟨u 0 - v 0, h0⟩]
  simpa [Real.norm_eq_abs, sq_abs] using ht_le

/-- Global uniqueness of the extended hyperbolic combinatorial Yamabe flow: if `u` and `v` are
global solutions on `[0, ∞)` associated with a PH metric `d₀` on an infinitely triangulated surface
`T` satisfying `u 0 = v 0` and
$\int_0^{T_1} \sum_{i \in V} \deg(i) |u_i(t) - v_i(t)|\,dt < \infty$ for all $T_1 > 0$, then
`u t = v t` for all $t \ge 0$. -/
theorem eq_of_isExtHyperYamabeFlowGlobalSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u v : ℝ → V → ℝ} (hu : IsExtHyperYamabeFlowGlobalSol T d₀ u)
    (hv : IsExtHyperYamabeFlowGlobalSol T d₀ v) (h0 : u 0 = v 0)
    (hint : ∀ T₁ : ℝ, 0 < T₁ →
      ∫⁻ t in Set.Ioo 0 T₁,
        (∑' i : V, (vertexDegree T i : ENNReal) * ENNReal.ofReal |u t i - v t i|) < ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), u t = v t := by
  have h0_zero : u 0 - v 0 = 0 := sub_eq_zero.mpr h0
  have h0_lp : Memℓp (u 0 - v 0) 2 := h0_zero ▸ zero_memℓp
  intro t ht
  obtain ⟨ht_lp, hnorm_le⟩ :=
    lp_two_sub_le_of_isExtHyperYamabeFlowGlobalSol hT hd₀ hu hv h0_lp hint t ht
  have h0_elem : (⟨u 0 - v 0, h0_lp⟩ : lp (fun _ : V ↦ ℝ) 2) = 0 :=
    lp.eq_zero_iff_coeFn_eq_zero.mpr h0_zero
  rw [h0_elem, lp.norm_zero] at hnorm_le
  have hnorm_eq : ‖(⟨u t - v t, ht_lp⟩ : lp (fun _ : V ↦ ℝ) 2)‖ = 0 :=
    le_antisymm hnorm_le (lp.norm_nonneg' _)
  exact sub_eq_zero.mp
    (lp.eq_zero_iff_coeFn_eq_zero.mp (lp.norm_eq_zero_iff.mp hnorm_eq))

/-- Initial-value formulation of global uniqueness for `IsExtHyperYamabeFlowSol`: any two global
solutions with the same initial datum `u₀` satisfying the degree-weighted $L^1_t \ell^1_V$
integrability condition coincide for all $t \ge 0$. -/
theorem eq_of_isExtHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u₀ : V → ℝ} {u v : ℝ → V → ℝ}
    (hu : IsExtHyperYamabeFlowSol T d₀ u₀ u) (hv : IsExtHyperYamabeFlowSol T d₀ u₀ v)
    (hint : ∀ T₁ : ℝ, 0 < T₁ →
      ∫⁻ t in Set.Ioo 0 T₁,
        (∑' i : V, (vertexDegree T i : ENNReal) * ENNReal.ofReal |u t i - v t i|) < ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), u t = v t := by
  rw [isExtHyperYamabeFlowSol_iff] at hu hv
  exact eq_of_isExtHyperYamabeFlowGlobalSol hT hd₀ hu.1 hv.1 (hu.2.trans hv.2.symm) hint

end StabilityAndUniqueness

end DiscreteConformal

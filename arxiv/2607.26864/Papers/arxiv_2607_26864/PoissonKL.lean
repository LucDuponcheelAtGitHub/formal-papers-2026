module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "A Relaxed Gradient
   Step Denoiser for Splitting Methods in Poisson Inverse Problems", arXiv:2607.26864 (v2),
   https://arxiv.org/abs/2607.26864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Optimization.MonotoneOperator.SubspaceSplitting
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Poisson Kullback–Leibler Fidelity, Closed-Form Proximity Map, and PIDSPLIT+ Splitting

Formalizes Sections 1 and 2.1 (PIDSPLIT+ model and variational components) of
Alessandro Benfenati, *A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson Inverse
Problems*, `arXiv:2607.26864v2`:

- **Linear acquisition assumptions and nonnegative orthant**:
  `Papers.arxiv_2607_26864.IsBlurMatrix`
  (`H_{i,j} ≥ 0` and `Hᵀ 1 = 1` from `\eqref{eq:linModel}`),
  `Papers.arxiv_2607_26864.nonnegOrthant` (`ℝ^n_+`), and Euclidean orthant projection
  `Papers.arxiv_2607_26864.orthantProj` (`\mathrm{proj}_{ℝ^n_+}` = `Metric.nearestPointProj`).
- **Generalized Kullback–Leibler data fidelity** (`\eqref{eq:KL}`, `\eqref{eq:varpb}`):
  extended-real scalar `Papers.arxiv_2607_26864.poissonKLScalar` and separable vector functional
  `Papers.arxiv_2607_26864.poissonKL` with the `0 log 0 = 0` convention, exact bridge to
  `InformationTheory.klFun` on `(0, ∞)`, real-valued forward fidelity
  `Papers.arxiv_2607_26864.poissonDataFidelity H b g` on `ℝ^n_+` when `b > 0`, convexity, lower
  semicontinuity, Fréchet gradient `Hᵀ (1 - g / (H x + b))`, and proof of Remark 1's observation
  (`L392–394`) that `KL(·, g)` does not have a globally Lipschitz-continuous gradient on `(0, ∞)^m`
  whenever `g_i > 0`.
- **Three-block linear splitting operator and positive definiteness** (`L213–241`):
  `Papers.arxiv_2607_26864.SplitSpace m n`, `Papers.arxiv_2607_26864.splitOp H`,
  `Papers.arxiv_2607_26864.splitShift b`, adjoint formula
  `Papers.arxiv_2607_26864.adjoint_splitOp_apply`, positive definiteness of `Hᵀ H + 2 I`
  (`Papers.arxiv_2607_26864.posDef_transpose_mul_self_add_two`), coercivity of `splitOp H`, and
  the unique closed-form normal-equation solution `Papers.arxiv_2607_26864.pidsplitXUpdate`.
- **Closed-form KL proximity operator and PIDSPLIT+**:
  `Papers.arxiv_2607_26864.klProxScalar`, `Papers.arxiv_2607_26864.klProxVec`, exact proof that
  `klProxVec γ g` equals `VariationalAnalysis.proximalOp (fun w ↦ poissonKL w g) ⟨γ, hγ.le⟩`
  (`L231`, `L241`), and the `+ b`-repaired PIDSPLIT+ step
  (`Papers.arxiv_2607_26864.pidsplitPlusStep`) alongside the literally printed step
  (`Papers.arxiv_2607_26864.pidsplitPlusPrintedStep`).

## Main declarations

- `Papers.arxiv_2607_26864.IsBlurMatrix`, `Papers.arxiv_2607_26864.nonnegOrthant`,
  `Papers.arxiv_2607_26864.orthantProj`,
  `Papers.arxiv_2607_26864.orthantProj_eq_nearestPointProj`,
  `Papers.arxiv_2607_26864.orthantProj_eq_resolvent_normalCone`
- `Papers.arxiv_2607_26864.poissonKLScalar`, `Papers.arxiv_2607_26864.poissonKL`,
  `Papers.arxiv_2607_26864.poissonKLScalar_eq_mul_klFun`,
  `Papers.arxiv_2607_26864.isProperPotential_poissonKL`,
  `Papers.arxiv_2607_26864.convex_epigraph_poissonKL`,
  `Papers.arxiv_2607_26864.lowerSemicontinuous_poissonKL`,
  `Papers.arxiv_2607_26864.poissonDataFidelity`, `Papers.arxiv_2607_26864.poissonDataGrad`,
  `Papers.arxiv_2607_26864.hasGradientAt_poissonDataFidelity_of_pos`,
  `Papers.arxiv_2607_26864.convexOn_poissonDataFidelity`,
  `Papers.arxiv_2607_26864.not_exists_lipschitzOnWith_klGrad_Ioi`
- `Papers.arxiv_2607_26864.SplitSpace`, `Papers.arxiv_2607_26864.splitOp`,
  `Papers.arxiv_2607_26864.splitShift`, `Papers.arxiv_2607_26864.adjoint_splitOp_apply`,
  `Papers.arxiv_2607_26864.posDef_transpose_mul_self_add_two`,
  `Papers.arxiv_2607_26864.norm_le_norm_splitOp`, `Papers.arxiv_2607_26864.pidsplitXUpdate`,
  `Papers.arxiv_2607_26864.adjoint_splitOp_pidsplitXUpdate_eq_zero`,
  `Papers.arxiv_2607_26864.isMinOn_splitOp_iff_eq_pidsplitXUpdate`
- `Papers.arxiv_2607_26864.klProxScalar`, `Papers.arxiv_2607_26864.klProxVec`,
  `Papers.arxiv_2607_26864.klProxVec_eq_proximalOp`,
  `Papers.arxiv_2607_26864.klProxVec_eq_resolvent`, `Papers.arxiv_2607_26864.pidsplitPlusStep`,
  `Papers.arxiv_2607_26864.pidsplitPlusPrintedStep`

## Source correspondence

Read against `ARXIV.tex` (`arXiv:2607.26864v2`):
- `\label{eq:linModel}` (`L137–142`): `IsBlurMatrix`, `isBlurMatrix_def`, `isBlurMatrix_iff`.
- `\label{eq:varpb}`, `\label{eq:KL}` (`L144–154`, `L209–222`): `poissonKLScalar`, `poissonKL`,
  `poissonDataFidelity`, `poissonVarObjective`, `splitAugLagrangian`.
- `\label{al:pidsplit+}` (`L223–242`): `SplitSpace`, `splitOp`, `splitShift`,
  `posDef_transpose_mul_self_add_two`, `pidsplitXUpdate`, `klProxScalar`, `klProxVec`,
  `klProxVec_eq_proximalOp`, `orthantProj_eq_nearestPointProj`, `pidsplitPlusStep`,
  `pidsplitPlusPrintedStep`.
- Remark 1 (`L392–394`, KL non-global Lipschitz gradient): `not_exists_lipschitzOnWith_klGrad_Ioi`.

## Formalization Notes

Lines 214 and 229 set `w = (w₁ - b, w₂, w₃)` so `M x = w` means `H x = w₁ - b` (`w₁ = H x + b`),
whereas line 231 of Algorithm 1 omits `+ b` inside `H x^{k+1} + b + λ₁^k`
in the quadratic formula for `w₁^{k+1}` (and `λ^{k+1} = λ^k + M x^{k+1} - w^{k+1}` at line 237 uses
the shifted residual `(H x^{k+1} + b - w₁^{k+1}, x^{k+1} - w₂^{k+1}, x^{k+1} - w₃^{k+1})`).
Both the repaired update (`pidsplitPlusStep`) and the literally printed update
(`pidsplitPlusPrintedStep`) are formalized; the standing-assumption counterexample to the printed
update is proved in `Papers.arxiv_2607_26864.Errata` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26864

/-! ### 1. Linear Blur Operator Assumptions and Nonnegative Orthant Projection -/

section BlurAndOrthant

/-- Standing physical assumptions on the linear blur matrix `H ∈ ℝ^{m × n}` (`\eqref{eq:linModel}`):
entrywise nonnegativity `H i j ≥ 0` and column-stochastic normalization `Hᵀ 1 = 1`. -/
def IsBlurMatrix {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ H i j) ∧ H.transpose *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.IsBlurMatrix`. -/
theorem isBlurMatrix_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    IsBlurMatrix H = ((∀ i j, 0 ≤ H i j) ∧ H.transpose *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2607_26864.IsBlurMatrix`. -/
@[simp, grind =]
theorem isBlurMatrix_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} :
    IsBlurMatrix H ↔ (∀ i j, 0 ≤ H i j) ∧ H.transpose *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) :=
  Iff.rfl

/-- If `H` has nonnegative entries and `x` is coordinatewise nonnegative, `(H *ᵥ x) i ≥ 0`. -/
theorem mulVec_nonneg_of_isBlurMatrix {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin m) :
    0 ≤ (H *ᵥ x) i := by
  simpa only [Matrix.mulVec_zero, Pi.zero_apply] using
    Optimization.mulVec_mono_of_nonneg hH.1 (u := 0) hx i

/-- The Euclidean nonnegative orthant `ℝ^n_+ = {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 ≤ x j}`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, 0 ≤ x j}

/-- Definitional unfolding of `Papers.arxiv_2607_26864.nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 ≤ x j} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_26864.nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- `nonnegOrthant n` is nonempty (`0 ∈ nonnegOrthant n`). -/
theorem nonnegOrthant_nonempty (n : ℕ) : (nonnegOrthant n).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `nonnegOrthant n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ j : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x j} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)

/-- `nonnegOrthant n` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_nonnegOrthant (n : ℕ) : Convex ℝ (nonnegOrthant n) := fun _ hx _ hy _ _ ha hb _ j ↦
  add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Coordinatewise Euclidean projection `\mathrm{proj}_{ℝ^n_+}` onto `nonnegOrthant n`. -/
noncomputable def orthantProj {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Optimization.nonnegProj y.ofLp)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.orthantProj`. -/
theorem orthantProj_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    orthantProj y = WithLp.toLp 2 (Optimization.nonnegProj y.ofLp) :=
  rfl

@[simp, grind =]
theorem orthantProj_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (orthantProj y) j = Real.relu (y j) :=
  rfl

/-- `orthantProj y` lies in `nonnegOrthant n`. -/
theorem orthantProj_mem_nonnegOrthant {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    orthantProj y ∈ nonnegOrthant n := fun j ↦
  Real.relu_nonneg (y j)

/-- `orthantProj` coincides with `Metric.nearestPointProj (nonnegOrthant n)`. -/
theorem orthantProj_eq_nearestPointProj {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    orthantProj y = Metric.nearestPointProj (nonnegOrthant n) y := by
  symm
  rw [← (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq (nonnegOrthant_nonempty n)
    (isClosed_nonnegOrthant n) (convex_nonnegOrthant n) (v := y - orthantProj y)
    (orthantProj_mem_nonnegOrthant y)).mp]
  · abel_nf
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨orthantProj_mem_nonnegOrthant y, fun z hz ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    change (z j - Real.relu (y j)) * (y j - Real.relu (y j)) ≤ 0
    rcases le_total 0 (y j) with hy | hy
    · rw [Real.relu_of_nonneg hy, sub_self, mul_zero]
    · rw [Real.relu_of_nonpos hy, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hz j) hy

/-- For every `γ > 0`, `orthantProj` equals the `γ`-resolvent of
`convexNormalCone (nonnegOrthant n)`. -/
theorem orthantProj_eq_resolvent_normalCone {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    orthantProj y =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (nonnegOrthant n)) γ y := by
  rw [orthantProj_eq_nearestPointProj,
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n) (convex_nonnegOrthant n) hγ]

end BlurAndOrthant

/-! ### 2. Generalized Kullback–Leibler Functional (`\eqref{eq:KL}`) -/

section PoissonKL

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Extended-real scalar generalized Kullback–Leibler integrand `g log(g / u) + u - g` in
`u ∈ ℝ` for data `g ≥ 0` under the convention `0 log 0 = 0` (`\eqref{eq:KL}`, `L151–153`):
- when `g = 0`: `u` for `0 ≤ u`, and `⊤` for `u < 0`;
- when `g > 0`: `g * log (g / u) + u - g` for `0 < u`, and `⊤` for `u ≤ 0`;
- when `g < 0`: `⊤` (domain guard outside nonnegative count data). -/
noncomputable def poissonKLScalar (u g : ℝ) : EReal :=
  if g = 0 then
    if 0 ≤ u then (u : EReal) else ⊤
  else if 0 < g ∧ 0 < u then
    ((g * Real.log (g / u) + u - g : ℝ) : EReal)
  else
    ⊤

/-- Definitional unfolding of `Papers.arxiv_2607_26864.poissonKLScalar`. -/
theorem poissonKLScalar_def (u g : ℝ) :
    poissonKLScalar u g =
      if g = 0 then
        if 0 ≤ u then (u : EReal) else ⊤
      else if 0 < g ∧ 0 < u then
        ((g * Real.log (g / u) + u - g : ℝ) : EReal)
      else
        ⊤ :=
  rfl

@[simp, grind =]
theorem poissonKLScalar_zero_right_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    poissonKLScalar u 0 = (u : EReal) := by
  simp [poissonKLScalar_def, hu]

/-- Evaluation of `poissonKLScalar u g` when `0 < g` and `0 < u`. -/
theorem poissonKLScalar_of_pos {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    poissonKLScalar u g = ((g * Real.log (g / u) + u - g : ℝ) : EReal) := by
  simp [poissonKLScalar_def, hg.ne', hg, hu]

/-- Unified formula on `(0, ∞) × [0, ∞)`: when `0 < u` and `0 ≤ g`, `poissonKLScalar u g` coincides
with `((g * Real.log (g / u) + u - g : ℝ) : EReal)`. -/
theorem poissonKLScalar_of_pos_of_nonneg {u g : ℝ} (hu : 0 < u) (hg : 0 ≤ g) :
    poissonKLScalar u g = ((g * Real.log (g / u) + u - g : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · simp [poissonKLScalar_def, hu.le]
  · exact poissonKLScalar_of_pos hu hg_pos

/-- Perspective bridge to `InformationTheory.klFun`: for `0 < u`,
`u * InformationTheory.klFun (g / u) = g * Real.log (g / u) + u - g`. -/
theorem mul_klFun_div_eq {u g : ℝ} (hu : 0 < u) :
    u * InformationTheory.klFun (g / u) = g * Real.log (g / u) + u - g := by
  rw [InformationTheory.klFun]
  field_simp [hu.ne']

/-- Exact bridge between `poissonKLScalar u g` and `InformationTheory.klFun` (`0 < u`, `0 ≤ g`). -/
theorem poissonKLScalar_eq_mul_klFun {u g : ℝ} (hu : 0 < u) (hg : 0 ≤ g) :
    poissonKLScalar u g = ((u * InformationTheory.klFun (g / u) : ℝ) : EReal) := by
  rw [poissonKLScalar_of_pos_of_nonneg hu hg, mul_klFun_div_eq hu]

/-- `poissonKLScalar u g` never takes the value `⊥`. -/
theorem poissonKLScalar_ne_bot (u g : ℝ) : poissonKLScalar u g ≠ ⊥ := by
  rw [poissonKLScalar_def]
  split_ifs
  · exact EReal.coe_ne_bot u
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- Nonnegativity of `poissonKLScalar u g` for all `u : ℝ` and `g ≥ 0`. -/
theorem poissonKLScalar_nonneg (u : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (0 : EReal) ≤ poissonKLScalar u g := by
  rw [poissonKLScalar_def]
  split_ifs with hg0 hnn hpos
  · exact EReal.coe_nonneg.mpr hnn
  · exact le_top
  · rw [← mul_klFun_div_eq hpos.2]
    exact EReal.coe_nonneg.mpr
      (mul_nonneg hpos.2.le (InformationTheory.klFun_nonneg (div_nonneg hg hpos.2.le)))
  · exact le_top

/-- Epigraph convexity of `u ↦ poissonKLScalar u g` for any `g ≥ 0`. -/
theorem convex_epigraph_poissonKLScalar {g : ℝ} (hg : 0 ≤ g) :
    Convex ℝ {p : ℝ × ℝ | poissonKLScalar p.1 g ≤ p.2} := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · intro p hp q hq a b ha hb _
    change poissonKLScalar p.1 0 ≤ (p.2 : EReal) at hp
    change poissonKLScalar q.1 0 ≤ (q.2 : EReal) at hq
    change poissonKLScalar (a * p.1 + b * q.1) 0 ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    have hp0 : 0 ≤ p.1 := by
      by_contra hlt; simp [poissonKLScalar_def, hlt] at hp
    have hq0 : 0 ≤ q.1 := by
      by_contra hlt; simp [poissonKLScalar_def, hlt] at hq
    rw [poissonKLScalar_zero_right_of_nonneg hp0, EReal.coe_le_coe_iff] at hp
    rw [poissonKLScalar_zero_right_of_nonneg hq0, EReal.coe_le_coe_iff] at hq
    have hab0 : 0 ≤ a * p.1 + b * q.1 := add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0)
    rw [poissonKLScalar_zero_right_of_nonneg hab0, EReal.coe_le_coe_iff]
    nlinarith
  · have hconv_pos : ConvexOn ℝ (Ioi (0 : ℝ))
        (fun u : ℝ ↦ g * Real.log (g / u) + u - g) := by
      have hlog_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
      have hneg_log : ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ -(g * Real.log u)) := by
        have hsm := (hlog_conc.smul hg_pos.le).neg
        refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
        simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using hsm.2 hx hy ha hb hab
      have hlin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ g * Real.log g + u - g) := by
        refine ((convexOn_const (g * Real.log g) (convex_Ioi 0)).add
          (convexOn_id (convex_Ioi 0))).add (convexOn_const (-g) (convex_Ioi 0))
      refine (hneg_log.add hlin).congr fun u hu ↦ ?_
      change -(g * Real.log u) + ((g * Real.log g + u) + -g) = g * Real.log (g / u) + u - g
      rw [Real.log_div hg_pos.ne' (mem_Ioi.mp hu).ne']
      ring
    intro p hp q hq a b ha hb hab
    change poissonKLScalar p.1 g ≤ (p.2 : EReal) at hp
    change poissonKLScalar q.1 g ≤ (q.2 : EReal) at hq
    change poissonKLScalar (a * p.1 + b * q.1) g ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    have hp0 : 0 < p.1 := by
      by_contra hle; simp [poissonKLScalar_def, hg_pos.ne', hg_pos, hle] at hp
    have hq0 : 0 < q.1 := by
      by_contra hle; simp [poissonKLScalar_def, hg_pos.ne', hg_pos, hle] at hq
    rw [poissonKLScalar_of_pos hp0 hg_pos, EReal.coe_le_coe_iff] at hp
    rw [poissonKLScalar_of_pos hq0 hg_pos, EReal.coe_le_coe_iff] at hq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab
      simpa only [zero_mul, one_mul, zero_add, poissonKLScalar_of_pos hq0 hg_pos,
        EReal.coe_le_coe_iff] using hq
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab
      simpa only [zero_mul, one_mul, add_zero, poissonKLScalar_of_pos hp0 hg_pos,
        EReal.coe_le_coe_iff] using hp
    have hab_pos : 0 < a * p.1 + b * q.1 := add_pos (mul_pos ha_pos hp0) (mul_pos hb_pos hq0)
    rw [poissonKLScalar_of_pos hab_pos hg_pos, EReal.coe_le_coe_iff]
    have hj := hconv_pos.2 hp0 hq0 ha_pos.le hb_pos.le hab
    simp only [smul_eq_mul] at hj
    have hap : a * (g * Real.log (g / p.1) + p.1 - g) ≤ a * p.2 :=
      mul_le_mul_of_nonneg_left hp ha_pos.le
    have hbq : b * (g * Real.log (g / q.1) + q.1 - g) ≤ b * q.2 :=
      mul_le_mul_of_nonneg_left hq hb_pos.le
    linarith

/-- Lower semicontinuity of `u ↦ poissonKLScalar u g` on `ℝ` for every `g ≥ 0`. -/
theorem lowerSemicontinuous_poissonKLScalar {g : ℝ} (hg : 0 ≤ g) :
    LowerSemicontinuous (fun u : ℝ ↦ poissonKLScalar u g) := by
  rw [lowerSemicontinuous_iff_isClosed_epigraph, ← isSeqClosed_iff_isClosed]
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · intro s q hs hq
    rcases q with ⟨u₀, y₀⟩
    induction y₀ with
    | top => exact show poissonKLScalar u₀ 0 ≤ ⊤ from le_top
    | bot =>
      have hlim_snd : Tendsto (fun k ↦ (s k).2) atTop (𝓝 (⊥ : EReal)) :=
        (continuous_snd.tendsto _).comp hq
      obtain ⟨k, hk⟩ := (hlim_snd.eventually (isOpen_Iio.mem_nhds EReal.bot_lt_zero)).exists
      have h0 : (0 : EReal) ≤ poissonKLScalar (s k).1 0 := poissonKLScalar_nonneg _ le_rfl
      exact False.elim ((not_lt_of_ge (h0.trans (hs k))) hk)
    | coe r =>
      have hfst : Tendsto (fun k ↦ (s k).1) atTop (𝓝 u₀) := (continuous_fst.tendsto _).comp hq
      have hsnd : Tendsto (fun k ↦ (s k).2) atTop (𝓝 (r : EReal)) :=
        (continuous_snd.tendsto _).comp hq
      have hev_lt : ∀ᶠ k in atTop, (s k).2 < ((r + 1 : ℝ) : EReal) :=
        hsnd.eventually (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one r)))
      have hev_nn : ∀ᶠ k in atTop, 0 ≤ (s k).1 := by
        refine hev_lt.mono fun k hk ↦ ?_
        have hsk : poissonKLScalar (s k).1 0 ≤ (s k).2 := hs k
        by_contra hneg
        simp only [poissonKLScalar_def, ↓reduceIte, hneg] at hsk
        exact not_top_lt (lt_of_le_of_lt hsk hk)
      have hu₀ : 0 ≤ u₀ := ge_of_tendsto hfst hev_nn
      change poissonKLScalar u₀ 0 ≤ (r : EReal)
      rw [poissonKLScalar_zero_right_of_nonneg hu₀]
      have hcoe_fst : Tendsto (fun k ↦ (((s k).1 : ℝ) : EReal)) atTop (𝓝 (u₀ : EReal)) :=
        (continuous_coe_real_ereal.tendsto u₀).comp hfst
      refine le_of_tendsto_of_tendsto hcoe_fst hsnd (hev_nn.mono fun k hk ↦ ?_)
      have hsk : poissonKLScalar (s k).1 0 ≤ (s k).2 := hs k
      rwa [poissonKLScalar_zero_right_of_nonneg hk] at hsk
  · intro s q hs hq
    rcases q with ⟨u₀, y₀⟩
    induction y₀ with
    | top => exact show poissonKLScalar u₀ g ≤ ⊤ from le_top
    | bot =>
      have hlim_snd : Tendsto (fun k ↦ (s k).2) atTop (𝓝 (⊥ : EReal)) :=
        (continuous_snd.tendsto _).comp hq
      obtain ⟨k, hk⟩ := (hlim_snd.eventually (isOpen_Iio.mem_nhds EReal.bot_lt_zero)).exists
      have h0 : (0 : EReal) ≤ poissonKLScalar (s k).1 g := poissonKLScalar_nonneg _ hg_pos.le
      exact False.elim ((not_lt_of_ge (h0.trans (hs k))) hk)
    | coe r =>
      have hfst : Tendsto (fun k ↦ (s k).1) atTop (𝓝 u₀) := (continuous_fst.tendsto _).comp hq
      have hsnd : Tendsto (fun k ↦ (s k).2) atTop (𝓝 (r : EReal)) :=
        (continuous_snd.tendsto _).comp hq
      have hev_lt : ∀ᶠ k in atTop, (s k).2 < ((r + 1 : ℝ) : EReal) :=
        hsnd.eventually (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one r)))
      have hev_pos : ∀ᶠ k in atTop, 0 < (s k).1 ∧
          g * Real.log (g / (s k).1) + (s k).1 - g < r + 1 := by
        refine hev_lt.mono fun k hk ↦ ?_
        have hsk : poissonKLScalar (s k).1 g ≤ (s k).2 := hs k
        by_cases hu : 0 < (s k).1
        · rw [poissonKLScalar_of_pos hu hg_pos] at hsk
          exact ⟨hu, EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hsk hk)⟩
        · simp only [poissonKLScalar_def, hg_pos.ne', hg_pos, hu, and_false, ↓reduceIte] at hsk
          exact False.elim (not_top_lt (lt_of_le_of_lt hsk hk))
      have hu₀_nn : 0 ≤ u₀ := ge_of_tendsto hfst (hev_pos.mono fun _ hk ↦ hk.1.le)
      have hu₀_pos : 0 < u₀ := by
        rcases eq_or_lt_of_le hu₀_nn with rfl | hpos
        · exfalso
          let δ : ℝ := min g (g * Real.exp (-((r + 1 + g) / g)))
          have hδ_pos : 0 < δ := lt_min hg_pos (mul_pos hg_pos (Real.exp_pos _))
          have hev_small : ∀ᶠ k in atTop, (s k).1 < δ :=
            hfst.eventually (isOpen_Iio.mem_nhds hδ_pos)
          obtain ⟨k, ⟨hk_pos, hk_ub⟩, hk_small⟩ := (hev_pos.and hev_small).exists
          have hdiv_gt : g / δ < g / (s k).1 :=
            div_lt_div_of_pos_left hg_pos hk_pos hk_small
          have hδ_le : δ ≤ g * Real.exp (-((r + 1 + g) / g)) := min_le_right _ _
          have hexp_le : Real.exp ((r + 1 + g) / g) ≤ g / δ := by
            rw [le_div_iff₀ hδ_pos]
            calc Real.exp ((r + 1 + g) / g) * δ
                ≤ Real.exp ((r + 1 + g) / g) * (g * Real.exp (-((r + 1 + g) / g))) :=
                  mul_le_mul_of_nonneg_left hδ_le (Real.exp_pos _).le
              _ = g * (Real.exp ((r + 1 + g) / g) * Real.exp (-((r + 1 + g) / g))) := by ring
              _ = g := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          have hlog_gt : (r + 1 + g) / g < Real.log (g / (s k).1) := by
            have hlt_exp : Real.exp ((r + 1 + g) / g) < g / (s k).1 :=
              lt_of_le_of_lt hexp_le hdiv_gt
            have h1 := Real.log_lt_log (Real.exp_pos _) hlt_exp
            rwa [Real.log_exp] at h1
          have hmul_gt : r + 1 + g < g * Real.log (g / (s k).1) :=
            (div_lt_iff₀' hg_pos).mp hlog_gt
          linarith
        · exact hpos
      change poissonKLScalar u₀ g ≤ (r : EReal)
      rw [poissonKLScalar_of_pos hu₀_pos hg_pos]
      have hcont_at : ContinuousAt
          (fun u : ℝ ↦ ((g * Real.log (g / u) + u - g : ℝ) : EReal)) u₀ := by
        refine continuous_coe_real_ereal.continuousAt.comp ?_
        refine ((continuousAt_const.mul ?_).add continuousAt_id).sub continuousAt_const
        exact (Real.continuousAt_log (div_pos hg_pos hu₀_pos).ne').comp
          (continuousAt_const.div continuousAt_id hu₀_pos.ne')
      refine le_of_tendsto_of_tendsto (hcont_at.tendsto.comp hfst) hsnd
        (hev_pos.mono fun k hk ↦ ?_)
      have hsk : poissonKLScalar (s k).1 g ≤ (s k).2 := hs k
      rwa [poissonKLScalar_of_pos hk.1 hg_pos] at hsk

/-- Extended-real separable generalized Kullback–Leibler functional `KL(w, g)` (`\eqref{eq:KL}`)
on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def poissonKL {m : ℕ} (w g : EuclideanSpace ℝ (Fin m)) : EReal :=
  ∑ i : Fin m, poissonKLScalar (w i) (g i)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.poissonKL`. -/
theorem poissonKL_def {m : ℕ} (w g : EuclideanSpace ℝ (Fin m)) :
    poissonKL w g = ∑ i : Fin m, poissonKLScalar (w i) (g i) :=
  rfl

/-- Explicit finite formula for `poissonKL w g` when `w i > 0` and `g i ≥ 0` for all `i`, matching
`\eqref{eq:KL}` term-by-term. -/
theorem poissonKL_of_pos {m : ℕ} {w g : EuclideanSpace ℝ (Fin m)}
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 ≤ g i) :
    poissonKL w g =
      ((∑ i : Fin m, (g i * Real.log (g i / w i) + w i - g i) : ℝ) : EReal) := by
  rw [poissonKL_def, ereal_coe_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ poissonKLScalar_of_pos_of_nonneg (hw i) (hg i)

/-- Properness (`VariationalAnalysis.IsProperPotential`) of `w ↦ poissonKL w g` for any
nonnegative data vector `g ∈ ℝ^m_+`. -/
theorem isProperPotential_poissonKL {m : ℕ} {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) :
    VariationalAnalysis.IsProperPotential (fun w ↦ poissonKL w g) := by
  refine ⟨fun w ↦ ?_, ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_⟩⟩
  · change poissonKL w g ≠ ⊥
    rw [poissonKL_def]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : EReal) ≤ poissonKLScalar (w i) (g i) :=
      fun i _ ↦ poissonKLScalar_nonneg (w i) (hg i)
    exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Finset.sum_nonneg hnn))
  · change poissonKL (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))) g ≠ ⊤
    rw [poissonKL_of_pos (w := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))) (fun _ ↦ zero_lt_one) hg]
    exact EReal.coe_ne_top _

/-- Epigraph convexity of `w ↦ poissonKL w g` on `EuclideanSpace ℝ (Fin m)` (`g ∈ ℝ^m_+`). -/
theorem convex_epigraph_poissonKL {m : ℕ} {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | poissonKL p.1 g ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  change poissonKL p.1 g ≤ (p.2 : EReal) at hp
  change poissonKL q.1 g ≤ (q.2 : EReal) at hq
  change poissonKL (a • p.1 + b • q.1) g ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [poissonKL_def] at hp hq ⊢
  have hnot_top : ∀ {z : EuclideanSpace ℝ (Fin m)} {r : ℝ},
      ∑ i : Fin m, poissonKLScalar (z i) (g i) ≤ (r : EReal) →
        ∀ i : Fin m, poissonKLScalar (z i) (g i) ≠ ⊤ := fun {z r} hsum i htop ↦ by
    have hle_sum : poissonKLScalar (z i) (g i) ≤ ∑ j : Fin m, poissonKLScalar (z j) (g j) :=
      Finset.single_le_sum (fun j _ ↦ poissonKLScalar_nonneg (z j) (hg j)) (Finset.mem_univ i)
    rw [htop] at hle_sum
    exact (not_le_of_gt (EReal.coe_lt_top r)) (hle_sum.trans hsum)
  have hfp := hnot_top hp
  have hfq := hnot_top hq
  have hcoord : ∀ i : Fin m,
      poissonKLScalar ((a • p.1 + b • q.1) i) (g i) ≤
        ((a * (poissonKLScalar (p.1 i) (g i)).toReal +
          b * (poissonKLScalar (q.1 i) (g i)).toReal : ℝ) : EReal) := fun i ↦ by
    let p_i : ℝ × ℝ := (p.1 i, (poissonKLScalar (p.1 i) (g i)).toReal)
    let q_i : ℝ × ℝ := (q.1 i, (poissonKLScalar (q.1 i) (g i)).toReal)
    have hpi : p_i ∈ {r : ℝ × ℝ | poissonKLScalar r.1 (g i) ≤ r.2} :=
      EReal.le_coe_toReal (hfp i)
    have hqi : q_i ∈ {r : ℝ × ℝ | poissonKLScalar r.1 (g i) ≤ r.2} :=
      EReal.le_coe_toReal (hfq i)
    exact (convex_epigraph_poissonKLScalar (hg i)) hpi hqi ha hb hab
  have hsum_le : ∑ i : Fin m, poissonKLScalar ((a • p.1 + b • q.1) i) (g i) ≤
      ∑ i : Fin m, ((a * (poissonKLScalar (p.1 i) (g i)).toReal +
        b * (poissonKLScalar (q.1 i) (g i)).toReal : ℝ) : EReal) :=
    Finset.sum_le_sum fun i _ ↦ hcoord i
  have hp_real : ∑ i : Fin m, (poissonKLScalar (p.1 i) (g i)).toReal ≤ p.2 := by
    have heq : ∑ i : Fin m, poissonKLScalar (p.1 i) (g i) =
        ((∑ i : Fin m, (poissonKLScalar (p.1 i) (g i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (EReal.coe_toReal (hfp i) (poissonKLScalar_ne_bot _ _)).symm
    rwa [heq, EReal.coe_le_coe_iff] at hp
  have hq_real : ∑ i : Fin m, (poissonKLScalar (q.1 i) (g i)).toReal ≤ q.2 := by
    have heq : ∑ i : Fin m, poissonKLScalar (q.1 i) (g i) =
        ((∑ i : Fin m, (poissonKLScalar (q.1 i) (g i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (EReal.coe_toReal (hfq i) (poissonKLScalar_ne_bot _ _)).symm
    rwa [heq, EReal.coe_le_coe_iff] at hq
  refine hsum_le.trans ?_
  rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  nlinarith

/-- Lower semicontinuity of `w ↦ poissonKL w g` on `EuclideanSpace ℝ (Fin m)` (`g ∈ ℝ^m_+`). -/
theorem lowerSemicontinuous_poissonKL {m : ℕ} {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) :
    LowerSemicontinuous (fun w ↦ poissonKL w g) := by
  have hterm : ∀ i : Fin m, LowerSemicontinuous
      (fun w : EuclideanSpace ℝ (Fin m) ↦ poissonKLScalar (w i) (g i)) := fun i ↦
    (lowerSemicontinuous_poissonKLScalar (hg i)).comp (PiLp.continuous_apply 2 _ i)
  have hind : ∀ s : Finset (Fin m), LowerSemicontinuous
      (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, poissonKLScalar (w i) (g i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using lowerSemicontinuous_const
    | insert a t ha ih =>
      have hsum : (fun w : EuclideanSpace ℝ (Fin m) ↦
          ∑ i ∈ insert a t, poissonKLScalar (w i) (g i)) =
          fun w ↦ poissonKLScalar (w a) (g a) + ∑ i ∈ t, poissonKLScalar (w i) (g i) :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      refine LowerSemicontinuous.add' (hterm a) ih fun w ↦ EReal.continuousAt_add (Or.inr ?_)
        (Or.inl (poissonKLScalar_ne_bot _ _))
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (Finset.sum_nonneg fun i _ ↦ poissonKLScalar_nonneg (w i) (hg i)))
  simpa [poissonKL_def] using hind Finset.univ

/-- Real-valued forward Poisson KL data fidelity `KL(H x + b, g)`
(`\eqref{eq:varpb}`, `\eqref{eq:KL}`). -/
noncomputable def poissonDataFidelity {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, (g i * Real.log (g i / ((H *ᵥ x.ofLp) i + b)) + ((H *ᵥ x.ofLp) i + b) - g i)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.poissonDataFidelity`. -/
theorem poissonDataFidelity_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    poissonDataFidelity H b g x =
      ∑ i : Fin m, (g i * Real.log (g i / ((H *ᵥ x.ofLp) i + b)) + ((H *ᵥ x.ofLp) i + b) - g i) :=
  rfl

/-- On `nonnegOrthant n` under `IsBlurMatrix H`, `b > 0`, and `g ∈ nonnegOrthant m`, every forward
intensity `(H x)_i + b` is strictly positive and `poissonKL (H x + b) g` equals
`poissonDataFidelity H b g x`. -/
theorem coe_poissonDataFidelity_eq_poissonKL {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    ((poissonDataFidelity H b g x : ℝ) : EReal) =
      poissonKL (WithLp.toLp 2 (fun i ↦ (H *ᵥ x.ofLp) i + b)) g := by
  have hpos : ∀ i : Fin m, 0 < (H *ᵥ x.ofLp) i + b := fun i ↦
    add_pos_of_nonneg_of_pos (mulVec_nonneg_of_isBlurMatrix hH hx i) hb
  rw [poissonKL_of_pos (w := WithLp.toLp 2 (fun i ↦ (H *ᵥ x.ofLp) i + b)) hpos hg,
    poissonDataFidelity_def]

/-- Variational MAP objective `KL(H x + b, g) + β R(x) + ι_{ℝ^n_+}(x)`
(`\eqref{eq:varpb}`, `L211`). -/
noncomputable def poissonVarObjective {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (β : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  poissonKL (WithLp.toLp 2 (fun i ↦ (H *ᵥ x.ofLp) i + b)) g +
    ((β : EReal) * R x) +
    VariationalAnalysis.charIndicator (nonnegOrthant n) x

/-- Definitional unfolding of `Papers.arxiv_2607_26864.poissonVarObjective`. -/
theorem poissonVarObjective_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (β : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    poissonVarObjective H b g β R x =
      poissonKL (WithLp.toLp 2 (fun i ↦ (H *ᵥ x.ofLp) i + b)) g +
        ((β : EReal) * R x) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x :=
  rfl

/-- Euclidean gradient `∇_x KL(H x + b, g) = Hᵀ (1 - g / (H x + b))`
(`\label{prp:convpnp}`, `L277`). -/
noncomputable def poissonDataGrad {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (H.transpose *ᵥ fun i : Fin m ↦ 1 - g i / ((H *ᵥ x.ofLp) i + b))

/-- Definitional unfolding of `Papers.arxiv_2607_26864.poissonDataGrad`. -/
theorem poissonDataGrad_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    poissonDataGrad H b g x =
      WithLp.toLp 2 (H.transpose *ᵥ fun i : Fin m ↦ 1 - g i / ((H *ᵥ x.ofLp) i + b)) :=
  rfl

/-- Exact Fréchet gradient `HasGradientAt (poissonDataFidelity H b g) (poissonDataGrad H b g x) x`
whenever `(H x)_i + b > 0` for all `i : Fin m` and `g ∈ nonnegOrthant m`. -/
theorem hasGradientAt_poissonDataFidelity_of_pos {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : ∀ i : Fin m, 0 < (H *ᵥ x.ofLp) i + b) :
    HasGradientAt (poissonDataFidelity H b g) (poissonDataGrad H b g x) x := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hrow : ∀ i : Fin m,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (H *ᵥ z.ofLp) i + b)
        (innerSL ℝ (WithLp.toLp 2 (fun j : Fin n ↦ H i j))) x := fun i ↦ by
    let L_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ (H *ᵥ z.ofLp) i
          map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
          map_smul' := fun c u ↦ by simp [Matrix.mulVec_smul] }
    have hL_eq : L_i = innerSL ℝ (WithLp.toLp 2 (fun j : Fin n ↦ H i j)) := by
      ext z
      simp only [L_i, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        innerSL_apply_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    exact ((L_i.hasFDerivAt (x := x)).congr_fderiv hL_eq).add_const b
  have hscalar : ∀ i : Fin m,
      HasDerivAt (fun u : ℝ ↦ g i * Real.log (g i / u) + u - g i)
        (1 - g i / ((H *ᵥ x.ofLp) i + b)) ((H *ᵥ x.ofLp) i + b) := fun i ↦ by
    set u₀ : ℝ := (H *ᵥ x.ofLp) i + b
    have hu₀ : 0 < u₀ := hpos i
    rcases eq_or_lt_of_le (hg i) with hgi | hgi
    · rw [← hgi]
      simpa using ((hasDerivAt_id' u₀).const_add (0 : ℝ)).sub_const (0 : ℝ)
    · have hdiv : HasDerivAt (fun u : ℝ ↦ g i / u) (-(g i / u₀ ^ 2)) u₀ := by
        have h := (hasDerivAt_inv hu₀.ne').const_mul (g i)
        have hfun : (fun u : ℝ ↦ g i * u⁻¹) = fun u ↦ g i / u :=
          funext fun _ ↦ (div_eq_mul_inv ..).symm
        rw [hfun] at h
        refine h.congr_deriv ?_
        field_simp [hu₀.ne']
      have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (g i / u)) (-u₀⁻¹) u₀ := by
        have hc := (Real.hasDerivAt_log (div_pos hgi hu₀).ne').comp u₀ hdiv
        refine hc.congr_deriv ?_
        field_simp [hgi.ne', hu₀.ne']
      have hmul := ((hlog.const_mul (g i)).add (hasDerivAt_id' u₀)).sub_const (g i)
      refine hmul.congr_deriv ?_
      field_simp [hu₀.ne']
      ring
  have hterm : ∀ i : Fin m,
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          g i * Real.log (g i / ((H *ᵥ z.ofLp) i + b)) + ((H *ᵥ z.ofLp) i + b) - g i)
        ((1 - g i / ((H *ᵥ x.ofLp) i + b)) • innerSL ℝ (WithLp.toLp 2 (fun j : Fin n ↦ H i j)))
        x := fun i ↦ by
    simpa only [Function.comp_def] using (hscalar i).comp_hasFDerivAt x (hrow i)
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hterm i
  have hfn : (∑ i : Fin m, fun z : EuclideanSpace ℝ (Fin n) ↦
        g i * Real.log (g i / ((H *ᵥ z.ofLp) i + b)) + ((H *ᵥ z.ofLp) i + b) - g i) =
      poissonDataFidelity H b g := by
    funext z; simp [poissonDataFidelity_def]
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply,
    poissonDataGrad_def]
  set c : Fin m → ℝ := fun i ↦ 1 - g i / ((H *ᵥ x.ofLp) i + b)
  change (∑ i : Fin m, c i * ∑ j : Fin n, ⟪H i j, v j⟫) =
    ∑ j : Fin n, ⟪(H.transpose *ᵥ c) j, v j⟫
  have hlhs : (∑ i : Fin m, c i * ∑ j : Fin n, ⟪H i j, v j⟫) =
      ∑ i : Fin m, ∑ j : Fin n, c i * (H i j * v j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by change c i * (v j * H i j) = _; ring
  have hrhs : (∑ j : Fin n, ⟪(H.transpose *ᵥ c) j, v j⟫) =
      ∑ j : Fin n, ∑ i : Fin m, c i * (H i j * v j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v j * ∑ i : Fin m, H i j * c i = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Convexity of `poissonDataFidelity H b g` on `nonnegOrthant n` under `IsBlurMatrix H`, `b > 0`,
and `g ∈ nonnegOrthant m`. -/
theorem convexOn_poissonDataFidelity {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : IsBlurMatrix H) {b : ℝ} (hb : 0 < b) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ nonnegOrthant m) :
    ConvexOn ℝ (nonnegOrthant n) (poissonDataFidelity H b g) := by
  refine ⟨convex_nonnegOrthant n, fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hmem : a • x + c • y ∈ nonnegOrthant n := (convex_nonnegOrthant n) hx hy ha hc hac
  have h1 := coe_poissonDataFidelity_eq_poissonKL hH hb hg hx
  have h2 := coe_poissonDataFidelity_eq_poissonKL hH hb hg hy
  have h3 := coe_poissonDataFidelity_eq_poissonKL hH hb hg hmem
  let aff : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ (H *ᵥ z.ofLp) i + b)
  have haff : aff (a • x + c • y) = a • aff x + c • aff y := by
    ext i
    have hmv : (H *ᵥ (a • x + c • y).ofLp) i = a * (H *ᵥ x.ofLp) i + c * (H *ᵥ y.ofLp) i := by
      change (H *ᵥ (a • x.ofLp + c • y.ofLp)) i = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb1 : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    change (H *ᵥ (a • x + c • y).ofLp) i + b = a * ((H *ᵥ x.ofLp) i + b) + c * ((H *ᵥ y.ofLp) i + b)
    linarith
  let px : EuclideanSpace ℝ (Fin m) × ℝ := (aff x, poissonDataFidelity H b g x)
  let py : EuclideanSpace ℝ (Fin m) × ℝ := (aff y, poissonDataFidelity H b g y)
  have hpx : px ∈ {p : EuclideanSpace ℝ (Fin m) × ℝ | poissonKL p.1 g ≤ p.2} := h1.symm.le
  have hpy : py ∈ {p : EuclideanSpace ℝ (Fin m) × ℝ | poissonKL p.1 g ≤ p.2} := h2.symm.le
  have hepi := (convex_epigraph_poissonKL hg) hpx hpy ha hc hac
  change poissonKL (a • aff x + c • aff y) g ≤
    ((a * poissonDataFidelity H b g x + c * poissonDataFidelity H b g y : ℝ) : EReal) at hepi
  rw [← haff, ← h3, EReal.coe_le_coe_iff] at hepi
  simpa only [smul_eq_mul] using hepi

/-- **Non-global Lipschitz continuity of the Poisson KL gradient on its natural domain**
(Remark 1, `L392–394`): whenever `g i₀ > 0`, `w ↦ 1 - g / w` is not globally `L`-Lipschitz on
`{w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < w i}` for any `L : ℝ≥0`. -/
theorem not_exists_lipschitzOnWith_klGrad_Ioi {m : ℕ} {g : EuclideanSpace ℝ (Fin m)}
    {i₀ : Fin m} (hgi₀ : 0 < g i₀) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L
      (fun w : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (fun i ↦ 1 - g i / w i))
      {w | ∀ i, 0 < w i} := by
  rintro ⟨L, hLip⟩
  let t : ℝ := min (1 / 2) (Real.sqrt (g i₀ / (2 * ((L : ℝ) + 1))))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hgi₀ (by positivity)))
  have ht_sq : t ^ 2 ≤ g i₀ / (2 * ((L : ℝ) + 1)) := by
    have hle : t ≤ Real.sqrt (g i₀ / (2 * ((L : ℝ) + 1))) := min_le_right _ _
    calc t ^ 2 ≤ (Real.sqrt (g i₀ / (2 * ((L : ℝ) + 1)))) ^ 2 :=
          pow_le_pow_left₀ ht_pos.le hle 2
      _ = g i₀ / (2 * ((L : ℝ) + 1)) := Real.sq_sqrt (by positivity)
  classical
  let w₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then t else 1)
  let w₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 2 * t else 1)
  have hw₁ : w₁ ∈ {w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < w i} := fun i ↦ by
    simp only [w₁]; split_ifs <;> linarith
  have hw₂ : w₂ ∈ {w : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < w i} := fun i ↦ by
    simp only [w₂]; split_ifs <;> linarith
  have hdist_le := hLip.dist_le_mul w₁ hw₁ w₂ hw₂
  rw [dist_eq_norm, dist_eq_norm] at hdist_le
  have hnorm_w : ‖w₁ - w₂‖ = t := by
    have hsub : w₁ - w₂ = WithLp.toLp 2 (fun i ↦ if i = i₀ then -t else 0) := by
      ext i; simp only [w₁, w₂, PiLp.sub_apply]; split_ifs <;> ring
    rw [hsub, EuclideanSpace.norm_eq]
    simp [Finset.sum_ite_eq', ht_pos.le]
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ 1 - g i / w i)
  have hcoord : ‖(F w₁ - F w₂) i₀‖ ≤ ‖F w₁ - F w₂‖ := PiLp.norm_apply_le (F w₁ - F w₂) i₀
  have hval : ‖(F w₁ - F w₂) i₀‖ = g i₀ / (2 * t) := by
    simp only [F, PiLp.sub_apply, w₁, w₂, ↓reduceIte, Real.norm_eq_abs]
    have hdiff : (1 - g i₀ / t) - (1 - g i₀ / (2 * t)) = -(g i₀ / (2 * t)) := by
      field_simp [ht_pos.ne']; ring
    rw [hdiff, abs_neg, abs_of_pos (div_pos hgi₀ (by positivity))]
  have hineq : g i₀ / (2 * t) ≤ (L : ℝ) * t := by
    calc g i₀ / (2 * t) = ‖(F w₁ - F w₂) i₀‖ := hval.symm
      _ ≤ ‖F w₁ - F w₂‖ := hcoord
      _ ≤ (L : ℝ) * ‖w₁ - w₂‖ := hdist_le
      _ = (L : ℝ) * t := by rw [hnorm_w]
  have hmul := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp hineq
  have hlt : ((L : ℝ) + 1) * (2 * t ^ 2) ≤ g i₀ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp ht_sq
    linarith
  have hstrict : (L : ℝ) * t * (2 * t) < ((L : ℝ) + 1) * (2 * t ^ 2) := by
    have ht2 : 0 < 2 * t ^ 2 := by positivity
    nlinarith
  linarith

end PoissonKL

/-! ### 3. Three-Block Splitting Space `M x = (H x, x, x)` and Closed-Form `x`-Update -/

section SplittingAndXUpdate

/-- Ambient Euclidean `L²` product space `ℝ^m × ℝ^n × ℝ^n` for `w = (w₁, w₂, w₃)` and
`λ = (λ₁, λ₂, λ₃)` (`L213–222`). -/
abbrev SplitSpace (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) ×
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

/-- Constructor packaging `(w₁, w₂, w₃)` into `SplitSpace m n`. -/
def mkSplit {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) : SplitSpace m n :=
  WithLp.toLp 2 (w₁, WithLp.toLp 2 (w₂, w₃))

/-- First block `w₁ ∈ ℝ^m` of `w : SplitSpace m n`. -/
def splitFst {m n : ℕ} (w : SplitSpace m n) : EuclideanSpace ℝ (Fin m) :=
  w.ofLp.1

/-- Second block `w₂ ∈ ℝ^n` of `w : SplitSpace m n`. -/
def splitSnd {m n : ℕ} (w : SplitSpace m n) : EuclideanSpace ℝ (Fin n) :=
  w.ofLp.2.ofLp.1

/-- Third block `w₃ ∈ ℝ^n` of `w : SplitSpace m n`. -/
def splitTrd {m n : ℕ} (w : SplitSpace m n) : EuclideanSpace ℝ (Fin n) :=
  w.ofLp.2.ofLp.2

@[simp, grind =]
theorem splitFst_mkSplit {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) : splitFst (mkSplit w₁ w₂ w₃) = w₁ := rfl

@[simp, grind =]
theorem splitSnd_mkSplit {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) : splitSnd (mkSplit w₁ w₂ w₃) = w₂ := rfl

@[simp, grind =]
theorem splitTrd_mkSplit {m n : ℕ} (w₁ : EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : EuclideanSpace ℝ (Fin n)) : splitTrd (mkSplit w₁ w₂ w₃) = w₃ := rfl

@[simp]
theorem mkSplit_eta {m n : ℕ} (w : SplitSpace m n) :
    mkSplit (splitFst w) (splitSnd w) (splitTrd w) = w := rfl

@[ext]
theorem splitSpace_ext {m n : ℕ} {u v : SplitSpace m n}
    (h₁ : splitFst u = splitFst v) (h₂ : splitSnd u = splitSnd v) (h₃ : splitTrd u = splitTrd v) :
    u = v := by
  rw [← mkSplit_eta u, ← mkSplit_eta v, h₁, h₂, h₃]

@[simp, grind =]
theorem splitFst_add {m n : ℕ} (u v : SplitSpace m n) :
    splitFst (u + v) = splitFst u + splitFst v := rfl

@[simp, grind =]
theorem splitSnd_add {m n : ℕ} (u v : SplitSpace m n) :
    splitSnd (u + v) = splitSnd u + splitSnd v := rfl

@[simp, grind =]
theorem splitTrd_add {m n : ℕ} (u v : SplitSpace m n) :
    splitTrd (u + v) = splitTrd u + splitTrd v := rfl

@[simp, grind =]
theorem splitFst_sub {m n : ℕ} (u v : SplitSpace m n) :
    splitFst (u - v) = splitFst u - splitFst v := rfl

@[simp, grind =]
theorem splitSnd_sub {m n : ℕ} (u v : SplitSpace m n) :
    splitSnd (u - v) = splitSnd u - splitSnd v := rfl

@[simp, grind =]
theorem splitTrd_sub {m n : ℕ} (u v : SplitSpace m n) :
    splitTrd (u - v) = splitTrd u - splitTrd v := rfl

@[simp, grind =]
theorem splitFst_smul {m n : ℕ} (c : ℝ) (u : SplitSpace m n) :
    splitFst (c • u) = c • splitFst u := rfl

@[simp, grind =]
theorem splitSnd_smul {m n : ℕ} (c : ℝ) (u : SplitSpace m n) :
    splitSnd (c • u) = c • splitSnd u := rfl

@[simp, grind =]
theorem splitTrd_smul {m n : ℕ} (c : ℝ) (u : SplitSpace m n) :
    splitTrd (c • u) = c • splitTrd u := rfl

/-- Constant background shift vector `(b • 1, 0, 0) ∈ SplitSpace m n` (`L214`). -/
def splitShift {m n : ℕ} (b : ℝ) : SplitSpace m n :=
  mkSplit (WithLp.toLp 2 (fun _ ↦ b)) 0 0

/-- Definitional unfolding of `Papers.arxiv_2607_26864.splitShift`. -/
theorem splitShift_def {m n : ℕ} (b : ℝ) :
    splitShift (m := m) (n := n) b = mkSplit (WithLp.toLp 2 (fun _ ↦ b)) 0 0 :=
  rfl

@[simp, grind =]
theorem splitFst_splitShift {m n : ℕ} (b : ℝ) :
    splitFst (splitShift (m := m) (n := n) b) = WithLp.toLp 2 (fun _ ↦ b) :=
  rfl

@[simp, grind =]
theorem splitSnd_splitShift {m n : ℕ} (b : ℝ) :
    splitSnd (splitShift (m := m) (n := n) b) = 0 :=
  rfl

@[simp, grind =]
theorem splitTrd_splitShift {m n : ℕ} (b : ℝ) :
    splitTrd (splitShift (m := m) (n := n) b) = 0 :=
  rfl

/-- Continuous linear map `x ↦ H *ᵥ x` between Euclidean spaces. -/
noncomputable def blurCLM {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)

@[simp, grind =]
theorem blurCLM_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    blurCLM H x = WithLp.toLp 2 (H *ᵥ x.ofLp) := rfl

/-- Hilbert-space adjoint of `blurCLM H` is `blurCLM H.transpose`. -/
@[simp]
theorem adjoint_blurCLM {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (blurCLM H) = blurCLM H.transpose := by
  ext x j
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪ContinuousLinearMap.adjoint (blurCLM H) x, y⟫ = ⟪blurCLM H.transpose x, y⟫ := fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    simp only [blurCLM_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hlhs : (∑ i : Fin m, ⟪x i, ∑ k : Fin n, H i k * y k⟫) =
        ∑ i : Fin m, x i * ∑ k : Fin n, H i k * y k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hrhs : (∑ k : Fin n, ⟪∑ i : Fin m, H i k * x i, y k⟫) =
        ∑ k : Fin n, (∑ i : Fin m, H i k * x i) * y k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hlhs, hrhs]
    calc ∑ i : Fin m, x i * ∑ k : Fin n, H i k * y k
        = ∑ i : Fin m, ∑ k : Fin n, x i * (H i k * y k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
      _ = ∑ k : Fin n, ∑ i : Fin m, x i * (H i k * y k) := Finset.sum_comm
      _ = ∑ k : Fin n, (∑ i : Fin m, H i k * x i) * y k :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hzero : ⟪ContinuousLinearMap.adjoint (blurCLM H) x - blurCLM H.transpose x,
      ContinuousLinearMap.adjoint (blurCLM H) x - blurCLM H.transpose x⟫ = 0 := by
    rw [inner_sub_left, hinner]; ring
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp hzero)]

/-- Three-block linear splitting operator `M = (Hᵀ, I, I)ᵀ : ℝ^n →L[ℝ] SplitSpace m n` (`L213`). -/
noncomputable def splitOp {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] SplitSpace m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkSplit (blurCLM H x) x x
      map_add' := fun x y ↦ by ext <;> simp [map_add]
      map_smul' := fun c x ↦ by ext <;> simp [map_smul] }

@[simp, grind =]
theorem splitOp_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    splitOp H x = mkSplit (blurCLM H x) x x := rfl

/-- Explicit formula for `(splitOp H)* w = Hᵀ w₁ + w₂ + w₃`. -/
@[simp, grind =]
theorem adjoint_splitOp_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (w : SplitSpace m n) :
    ContinuousLinearMap.adjoint (splitOp H) w =
      blurCLM H.transpose (splitFst w) + splitSnd w + splitTrd w := by
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪ContinuousLinearMap.adjoint (splitOp H) w, x⟫ =
        ⟪blurCLM H.transpose (splitFst w) + splitSnd w + splitTrd w, x⟫ := fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      inner_add_left, inner_add_left, ← adjoint_blurCLM, ContinuousLinearMap.adjoint_inner_left]
    change ⟪splitFst w, blurCLM H x⟫ + (⟪splitSnd w, x⟫ + ⟪splitTrd w, x⟫) =
      ⟪splitFst w, blurCLM H x⟫ + ⟪splitSnd w, x⟫ + ⟪splitTrd w, x⟫
    ring
  have hzero : ⟪ContinuousLinearMap.adjoint (splitOp H) w -
      (blurCLM H.transpose (splitFst w) + splitSnd w + splitTrd w),
      ContinuousLinearMap.adjoint (splitOp H) w -
        (blurCLM H.transpose (splitFst w) + splitSnd w + splitTrd w)⟫ = 0 := by
    rw [inner_sub_left, hinner]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Scaled augmented Lagrangian functional (`L220`) for `\eqref{eq:varpb}` under
`M x = w - splitShift b`. -/
noncomputable def splitAugLagrangian {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (β γ : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (w : SplitSpace m n) (x : EuclideanSpace ℝ (Fin n)) (lam : SplitSpace m n) : EReal :=
  poissonKL (splitFst w) g + ((β : EReal) * R (splitSnd w)) +
    VariationalAnalysis.charIndicator (nonnegOrthant n) (splitTrd w) +
    ((((1 / (2 * γ)) * ‖splitOp H x - (w - splitShift b) + lam‖ ^ 2 -
      (1 / (2 * γ)) * ‖lam‖ ^ 2 : ℝ)) : EReal)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.splitAugLagrangian`. -/
theorem splitAugLagrangian_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (β γ : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (w : SplitSpace m n) (x : EuclideanSpace ℝ (Fin n)) (lam : SplitSpace m n) :
    splitAugLagrangian H b g β γ R w x lam =
      poissonKL (splitFst w) g + ((β : EReal) * R (splitSnd w)) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) (splitTrd w) +
        ((((1 / (2 * γ)) * ‖splitOp H x - (w - splitShift b) + lam‖ ^ 2 -
           (1 / (2 * γ)) * ‖lam‖ ^ 2 : ℝ)) : EReal) := rfl

private lemma two_matrix_eq_smul_one {n : ℕ} :
    (2 : Matrix (Fin n) (Fin n) ℝ) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [show (2 : Matrix (Fin n) (Fin n) ℝ) = 1 + 1 by norm_num, two_smul]

private lemma two_matrix_mulVec {n : ℕ} (v : Fin n → ℝ) :
    (2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = (2 : ℝ) • v := by
  rw [two_matrix_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Positive definiteness of `Hᵀ H + 2 I` (`L241`, `L371`)**: for every real matrix
`H ∈ ℝ^{m × n}`, `H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ)` is symmetric positive
definite (`Matrix.PosDef`). -/
theorem posDef_transpose_mul_self_add_two {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    (H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rw [two_matrix_eq_smul_one]
    simp [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm,
      mul_comm]
  · simp only [star_trivial]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, two_matrix_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hHt : x ⬝ᵥ (H.transpose *ᵥ (H *ᵥ x)) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      calc ∑ j : Fin n, x j * ∑ i : Fin m, H i j * (H *ᵥ x) i
          = ∑ j : Fin n, ∑ i : Fin m, x j * (H i j * (H *ᵥ x) i) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
        _ = ∑ i : Fin m, ∑ j : Fin n, x j * (H i j * (H *ᵥ x) i) := Finset.sum_comm
        _ = ∑ i : Fin m, (∑ j : Fin n, H i j * x j) * (H *ᵥ x) i :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hge0 : 0 ≤ (H *ᵥ x) ⬝ᵥ (H *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((H *ᵥ x) i)
    have ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have hpos_x : 0 < x ⬝ᵥ x := by
      refine lt_of_lt_of_le (mul_self_pos.mpr hj₀)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ j₀))
    rw [hHt]
    linarith

/-- Invertibility (`IsUnit`) of `Hᵀ H + 2 I` for every `H ∈ ℝ^{m × n}`. -/
theorem isUnit_transpose_mul_self_add_two {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_transpose_mul_self_add_two H).isUnit

/-- Coercivity lower bound `√2 * ‖x‖ ≤ ‖splitOp H x‖` for every `H ∈ ℝ^{m × n}` and `x ∈ ℝ^n`. -/
theorem norm_le_norm_splitOp {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt 2 * ‖x‖ ≤ ‖splitOp H x‖ := by
  have hsq : (Real.sqrt 2 * ‖x‖) ^ 2 ≤ ‖splitOp H x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, splitOp_apply, mkSplit,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change 2 * ‖x‖ ^ 2 ≤ ‖blurCLM H x‖ ^ 2 + (‖x‖ ^ 2 + ‖x‖ ^ 2)
    linarith [sq_nonneg ‖blurCLM H x‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Closed-form `x`-subproblem update (`L229`, `L262`, `L349`):
`x^{k+1} = (Hᵀ H + 2 I)⁻¹ [Hᵀ (w₁ - b - λ₁) + (w₂ - λ₂) + (w₃ - λ₃)]`. -/
noncomputable def pidsplitXUpdate {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (w lam : SplitSpace m n) : EuclideanSpace ℝ (Fin n) :=
  let rhs := blurCLM H.transpose (splitFst w - WithLp.toLp 2 (fun _ ↦ b) - splitFst lam) +
    (splitSnd w - splitSnd lam) + (splitTrd w - splitTrd lam)
  WithLp.toLp 2 ((H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ rhs.ofLp)

/-- Definitional unfolding of `Papers.arxiv_2607_26864.pidsplitXUpdate`. -/
theorem pidsplitXUpdate_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (w lam : SplitSpace m n) :
    pidsplitXUpdate H b w lam =
      let rhs := blurCLM H.transpose (splitFst w - WithLp.toLp 2 (fun _ ↦ b) - splitFst lam) +
        (splitSnd w - splitSnd lam) + (splitTrd w - splitTrd lam)
      WithLp.toLp 2 ((H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ rhs.ofLp) := rfl

/-- `pidsplitXUpdate H b w lam` solves the exact normal equation
`(splitOp H)* (splitOp H x - ((w - splitShift b) - lam)) = 0`. -/
theorem adjoint_splitOp_pidsplitXUpdate_eq_zero {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (w lam : SplitSpace m n) :
    ContinuousLinearMap.adjoint (splitOp H)
      (splitOp H (pidsplitXUpdate H b w lam) - ((w - splitShift b) - lam)) = 0 := by
  set A : Matrix (Fin n) (Fin n) ℝ := H.transpose * H + (2 : Matrix (Fin n) (Fin n) ℝ)
  have hunit : IsUnit A := isUnit_transpose_mul_self_add_two H
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det _ |>.mp hunit)
  set rhs : EuclideanSpace ℝ (Fin n) :=
    blurCLM H.transpose (splitFst w - WithLp.toLp 2 (fun _ ↦ b) - splitFst lam) +
      (splitSnd w - splitSnd lam) + (splitTrd w - splitTrd lam)
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A⁻¹ *ᵥ rhs.ofLp)
  change ContinuousLinearMap.adjoint (splitOp H)
    (splitOp H x - ((w - splitShift b) - lam)) = 0
  have hmulA : ∀ j : Fin n,
      (A *ᵥ x.ofLp) j = (H.transpose *ᵥ (H *ᵥ x.ofLp)) j + 2 * x j := fun j ↦ by
    have hadd : A *ᵥ x.ofLp = H.transpose *ᵥ (H *ᵥ x.ofLp) + (2 : ℝ) • x.ofLp := by
      calc A *ᵥ x.ofLp
          = (H.transpose * H) *ᵥ x.ofLp + (2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp :=
            Matrix.add_mulVec _ _ _
        _ = H.transpose *ᵥ (H *ᵥ x.ofLp) + (2 : ℝ) • x.ofLp := by
            rw [← Matrix.mulVec_mulVec, two_matrix_mulVec]
    exact congrFun hadd j
  have hlhs : ContinuousLinearMap.adjoint (splitOp H)
      (splitOp H x - ((w - splitShift b) - lam)) =
      WithLp.toLp 2 (A *ᵥ x.ofLp) - rhs := by
    ext j
    have hrw :
        (ContinuousLinearMap.adjoint (splitOp H)
          (splitOp H x - ((w - splitShift b) - lam))) j =
        (H.transpose *ᵥ (H *ᵥ x.ofLp -
          ((splitFst w).ofLp - (fun _ ↦ b) - (splitFst lam).ofLp))) j +
        (x j - ((splitSnd w) j - 0 - (splitSnd lam) j)) +
        (x j - ((splitTrd w) j - 0 - (splitTrd lam) j)) := by
      simp only [adjoint_splitOp_apply, splitOp_apply, splitShift, splitFst_sub, splitSnd_sub,
        splitTrd_sub, splitFst_mkSplit, splitSnd_mkSplit, splitTrd_mkSplit, blurCLM_apply,
        PiLp.add_apply]
      rfl
    have hrhs_j : (WithLp.toLp 2 (A *ᵥ x.ofLp) - rhs) j =
        (A *ᵥ x.ofLp) j -
          ((H.transpose *ᵥ ((splitFst w).ofLp - (fun _ ↦ b) - (splitFst lam).ofLp)) j +
            ((splitSnd w) j - (splitSnd lam) j) + ((splitTrd w) j - (splitTrd lam) j)) := by
      simp only [rhs, blurCLM_apply, PiLp.sub_apply, PiLp.add_apply]
      rfl
    rw [hrw, hrhs_j, hmulA j, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [hlhs]
  have hAx : A *ᵥ x.ofLp = rhs.ofLp := by
    change A *ᵥ (A⁻¹ *ᵥ rhs.ofLp) = rhs.ofLp
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  ext j
  simp [hAx]

/-- Uniqueness and optimality of the `x`-update (`L241`): `x` minimizes
`y ↦ ‖splitOp H y - ((w - splitShift b) - lam)‖ ^ 2` over `ℝ^n` if and only if
`x = pidsplitXUpdate H b w lam`. -/
theorem isMinOn_splitOp_iff_eq_pidsplitXUpdate {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (w lam : SplitSpace m n) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖splitOp H y - ((w - splitShift b) - lam)‖ ^ 2) univ x ↔
      x = pidsplitXUpdate H b w lam := by
  let z := (w - splitShift b) - lam
  obtain ⟨x₀, _, huniq⟩ :=
    PaperLib.MonotoneOperator.existsUnique_isMinOn_norm_apply_sub_sq_of_mul_norm_le_norm
      (Real.sqrt_pos.mpr zero_lt_two) (norm_le_norm_splitOp H) z
  have hp_min : IsMinOn (fun y ↦ ‖splitOp H y - z‖ ^ 2) univ (pidsplitXUpdate H b w lam) :=
    (PaperLib.MonotoneOperator.isMinOn_norm_apply_sub_sq_iff_adjoint_eq_zero (splitOp H) _ z).mpr
      (adjoint_splitOp_pidsplitXUpdate_eq_zero H b w lam)
  have hx₀_eq : pidsplitXUpdate H b w lam = x₀ := huniq _ hp_min
  exact ⟨fun hx ↦ (huniq x hx).trans hx₀_eq.symm, fun h ↦ h ▸ hp_min⟩

end SplittingAndXUpdate

/-! ### 4. Closed-Form KL Proximity Operator and PIDSPLIT+ -/

section KLProxAndPIDSplit

/-- Closed-form scalar KL proximity map (`L231`, `L264`, `L351`):
`klProxScalar γ g y = ((y - γ) + √((y - γ)² + 4 γ g)) / 2`. -/
noncomputable def klProxScalar (γ g y : ℝ) : ℝ :=
  ((y - γ) + Real.sqrt ((y - γ) ^ 2 + 4 * γ * g)) / 2

/-- Definitional unfolding of `Papers.arxiv_2607_26864.klProxScalar`. -/
theorem klProxScalar_def (γ g y : ℝ) :
    klProxScalar γ g y = ((y - γ) + Real.sqrt ((y - γ) ^ 2 + 4 * γ * g)) / 2 := rfl

@[simp]
theorem klProxScalar_zero_data (γ y : ℝ) :
    klProxScalar γ 0 y = Real.relu (y - γ) := by
  rw [klProxScalar_def, mul_zero, add_zero, Real.sqrt_sq_eq_abs, Real.relu_def]
  rcases le_total 0 (y - γ) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

/-- Nonnegativity of `klProxScalar γ g y` for `γ ≥ 0` and `g ≥ 0`. -/
theorem klProxScalar_nonneg {γ g : ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ g) (y : ℝ) :
    0 ≤ klProxScalar γ g y := by
  rw [klProxScalar_def]
  have hle : |y - γ| ≤ Real.sqrt ((y - γ) ^ 2 + 4 * γ * g) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hγ hg])
  linarith [neg_abs_le (y - γ)]

/-- Strict positivity and exact first-order optimality of `klProxScalar γ g y` when `γ > 0` and
`g > 0`. -/
theorem klProxScalar_pos_and_subgrad {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g) (y : ℝ) :
    0 < klProxScalar γ g y ∧
      γ⁻¹ * (y - klProxScalar γ g y) = 1 - g / klProxScalar γ g y := by
  set p := klProxScalar γ g y
  have hdisc_gt : (y - γ) ^ 2 < (y - γ) ^ 2 + 4 * γ * g := by linarith [mul_pos hγ hg]
  have hsqrt_gt : |y - γ| < Real.sqrt ((y - γ) ^ 2 + 4 * γ * g) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  have hp_pos : 0 < p := by
    change 0 < ((y - γ) + Real.sqrt ((y - γ) ^ 2 + 4 * γ * g)) / 2
    linarith [neg_abs_le (y - γ)]
  refine ⟨hp_pos, ?_⟩
  have h2p : 2 * p - (y - γ) = Real.sqrt ((y - γ) ^ 2 + 4 * γ * g) := by
    change 2 * (((y - γ) + Real.sqrt ((y - γ) ^ 2 + 4 * γ * g)) / 2) - (y - γ) = _
    ring
  have hsq : (2 * p - (y - γ)) ^ 2 = (y - γ) ^ 2 + 4 * γ * g := by
    rw [h2p, Real.sq_sqrt (by positivity)]
  have hquad : p * (y - p) = γ * (p - g) := by nlinarith
  field_simp [hγ.ne', hp_pos.ne']
  linarith

/-- Componentwise closed-form KL proximity vector `klProxVec γ g y` on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def klProxVec {m : ℕ} (γ : ℝ) (g y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ klProxScalar γ (g i) (y i))

@[simp, grind =]
theorem klProxVec_apply {m : ℕ} (γ : ℝ) (g y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (klProxVec γ g y) i = klProxScalar γ (g i) (y i) := rfl

/-- Subdifferential optimality of `klProxVec γ g y` for `w ↦ poissonKL w g` (`γ > 0`, `g ∈ ℝ^m_+`):
`γ⁻¹ • (y - klProxVec γ g y) ∈ ∂(poissonKL · g)(klProxVec γ g y)`. -/
theorem smul_sub_klProxVec_mem_subdifferential {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) (y : EuclideanSpace ℝ (Fin m)) :
    γ⁻¹ • (y - klProxVec γ g y) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun w ↦ poissonKL w g) (klProxVec γ g y) := by
  set p := klProxVec γ g y
  have hp_coord_top : ∀ i : Fin m, poissonKLScalar (p i) (g i) ≠ ⊤ := fun i ↦ by
    change poissonKLScalar (klProxScalar γ (g i) (y i)) (g i) ≠ ⊤
    rcases eq_or_lt_of_le (hg i) with hgi | hgi
    · rw [← hgi, klProxScalar_zero_data,
        poissonKLScalar_zero_right_of_nonneg (Real.relu_nonneg _)]
      exact EReal.coe_ne_top _
    · obtain ⟨hpos, _⟩ := klProxScalar_pos_and_subgrad hγ hgi (y i)
      rw [poissonKLScalar_of_pos hpos hgi]
      exact EReal.coe_ne_top _
  have hp_bot : poissonKL p g ≠ ⊥ := (isProperPotential_poissonKL hg).ne_bot p
  have hp_top : poissonKL p g ≠ ⊤ := by
    rw [poissonKL_def]
    have heq : ∑ i : Fin m, poissonKLScalar (p i) (g i) =
        ((∑ i : Fin m, (poissonKLScalar (p i) (g i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (EReal.coe_toReal (hp_coord_top i) (poissonKLScalar_ne_bot _ _)).symm
    rw [heq]; exact EReal.coe_ne_top _
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hp_bot, hp_top, fun z ↦ ?_⟩
  by_cases hz_top : poissonKL z g = ⊤
  · rw [hz_top]; exact le_top
  have hz_coord_top : ∀ i : Fin m, poissonKLScalar (z i) (g i) ≠ ⊤ := fun i htop ↦ hz_top <| by
    rw [poissonKL_def]
    exact top_le_iff.mp (htop ▸ Finset.single_le_sum
      (fun j _ ↦ poissonKLScalar_nonneg (z j) (hg j)) (Finset.mem_univ i))
  have hcoord : ∀ i : Fin m,
      (poissonKLScalar (p i) (g i)).toReal + γ⁻¹ * (y i - p i) * (z i - p i) ≤
        (poissonKLScalar (z i) (g i)).toReal := fun i ↦ by
    rcases eq_or_lt_of_le (hg i) with hgi | hgi
    · have hp_eq : p i = Real.relu (y i - γ) := by
        change klProxScalar γ (g i) (y i) = Real.relu (y i - γ)
        rw [← hgi, klProxScalar_zero_data]
      have hz_nn : 0 ≤ z i := by
        have hzt := hz_coord_top i
        by_contra hneg
        simp only [← hgi, poissonKLScalar_def, ↓reduceIte, hneg] at hzt
        exact hzt rfl
      rw [← hgi, poissonKLScalar_zero_right_of_nonneg (hp_eq ▸ Real.relu_nonneg _),
        poissonKLScalar_zero_right_of_nonneg hz_nn, EReal.toReal_coe, EReal.toReal_coe, hp_eq]
      rcases le_total 0 (y i - γ) with hyγ | hyγ
      · rw [Real.relu_of_nonneg hyγ]
        have h1 : γ⁻¹ * (y i - (y i - γ)) = 1 := by
          rw [show y i - (y i - γ) = γ by ring, inv_mul_cancel₀ hγ.ne']
        rw [h1]; linarith
      · rw [Real.relu_of_nonpos hyγ, sub_zero, sub_zero]
        have hle1 : γ⁻¹ * y i ≤ 1 := (inv_mul_le_iff₀ hγ).mpr (by linarith)
        nlinarith
    · obtain ⟨hp_pos, hsub⟩ := klProxScalar_pos_and_subgrad hγ hgi (y i)
      have hzt := hz_coord_top i
      have hz_pos : 0 < z i := by
        by_contra hnp
        simp only [poissonKLScalar_def, hgi.ne', hgi, hnp, and_false, ↓reduceIte] at hzt
        exact hzt rfl
      have hp_pi : p i = klProxScalar γ (g i) (y i) := rfl
      rw [hp_pi, poissonKLScalar_of_pos hp_pos hgi, poissonKLScalar_of_pos hz_pos hgi,
        EReal.toReal_coe, EReal.toReal_coe, hsub]
      have hlog_le : Real.log (z i / klProxScalar γ (g i) (y i)) ≤
          z i / klProxScalar γ (g i) (y i) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hz_pos hp_pos)
      have hlog_diff : Real.log (g i / z i) - Real.log (g i / klProxScalar γ (g i) (y i)) =
          -Real.log (z i / klProxScalar γ (g i) (y i)) := by
        rw [Real.log_div hgi.ne' hz_pos.ne', Real.log_div hgi.ne' hp_pos.ne',
          Real.log_div hz_pos.ne' hp_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hlog_le hgi.le
      have halg : g i * (z i / klProxScalar γ (g i) (y i) - 1) =
          (g i / klProxScalar γ (g i) (y i)) * (z i - klProxScalar γ (g i) (y i)) := by
        field_simp [hp_pos.ne']
      have hlog_mul : g i * Real.log (g i / z i) -
          g i * Real.log (g i / klProxScalar γ (g i) (y i)) =
          -(g i * Real.log (z i / klProxScalar γ (g i) (y i))) := by
        linarith [show g i * (Real.log (g i / z i) -
          Real.log (g i / klProxScalar γ (g i) (y i))) =
          g i * Real.log (g i / z i) - g i * Real.log (g i / klProxScalar γ (g i) (y i)) by ring,
          congrArg (g i * ·) hlog_diff]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hcoord i
  rw [Finset.sum_add_distrib] at hsum
  have hp_sum : poissonKL p g =
      ((∑ i : Fin m, (poissonKLScalar (p i) (g i)).toReal : ℝ) : EReal) := by
    rw [poissonKL_def, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (EReal.coe_toReal (hp_coord_top i) (poissonKLScalar_ne_bot _ _)).symm
  have hz_sum : poissonKL z g =
      ((∑ i : Fin m, (poissonKLScalar (z i) (g i)).toReal : ℝ) : EReal) := by
    rw [poissonKL_def, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (EReal.coe_toReal (hz_coord_top i) (poissonKLScalar_ne_bot _ _)).symm
  have hinner_eq : (innerₗ (EuclideanSpace ℝ (Fin m)) (z - p)) (γ⁻¹ • (y - p)) =
      ∑ i : Fin m, γ⁻¹ * (y i - p i) * (z i - p i) := by
    rw [innerₗ_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (γ⁻¹ * (y i - p i)) * (z i - p i) = γ⁻¹ * (y i - p i) * (z i - p i)
    ring
  change poissonKL p g + ((innerₗ (EuclideanSpace ℝ (Fin m)) (z - p)) (γ⁻¹ • (y - p)) : EReal) ≤
    poissonKL z g
  rw [hp_sum, hz_sum, hinner_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hsum

/-- **Exact closed-form KL proximity theorem (`L231`, `L241`)**: for `γ > 0` and
`g ∈ nonnegOrthant m`, `klProxVec γ g` equals
`VariationalAnalysis.proximalOp (fun w ↦ poissonKL w g) ⟨γ, hγ.le⟩`. -/
theorem klProxVec_eq_proximalOp {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) (y : EuclideanSpace ℝ (Fin m)) :
    klProxVec γ g y =
      VariationalAnalysis.proximalOp (fun w ↦ poissonKL w g) ⟨γ, hγ.le⟩ y := by
  have hτ : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := hγ
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_poissonKL hg) (convex_epigraph_poissonKL hg)
    (lowerSemicontinuous_poissonKL hg) hτ]
  exact smul_sub_klProxVec_mem_subdifferential hγ hg y

/-- Resolvent bridge: `klProxVec γ g` equals the `γ`-resolvent of `∂(poissonKL · g)`. -/
theorem klProxVec_eq_resolvent {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin m)} (hg : g ∈ nonnegOrthant m) (y : EuclideanSpace ℝ (Fin m)) :
    klProxVec γ g y =
      MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (fun w ↦ poissonKL w g))
        γ y := by
  let τ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hτ : 0 < τ := hγ
  have heq := MonotoneOperator.resolvent_subdifferential_eq_proximalOp
    (isProperPotential_poissonKL hg) (convex_epigraph_poissonKL hg)
    (lowerSemicontinuous_poissonKL hg) hτ y
  exact (klProxVec_eq_proximalOp hγ hg y).trans heq.symm

/-- One step `(w^k, λ^k) ↦ (x^{k+1}, w^{k+1}, λ^{k+1})` of **PIDSPLIT+**
with the background shift `+ b` consistently retained (`w₁ = H x + b`). -/
noncomputable def pidsplitPlusStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ β : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  let xNext := pidsplitXUpdate H b w lam
  let y₁ := blurCLM H xNext + WithLp.toLp 2 (fun _ ↦ b) + splitFst lam
  let w₁Next := klProxVec γ g y₁
  let w₂Next := VariationalAnalysis.proximalOp R (Real.toNNReal (γ * β)) (xNext + splitSnd lam)
  let w₃Next := orthantProj (xNext + splitTrd lam)
  let wNext := mkSplit w₁Next w₂Next w₃Next
  let lamNext := lam + (splitOp H xNext + splitShift b) - wNext
  (xNext, wNext, lamNext)

/-- Literally printed one-step formula of `\label{al:pidsplit+}` (`L229–237`, omitting `+ b` in
`w₁^{k+1}` and in the `λ^{k+1}` residual). -/
noncomputable def pidsplitPlusPrintedStep {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (b : ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (γ β : ℝ) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (w lam : SplitSpace m n) :
    EuclideanSpace ℝ (Fin n) × SplitSpace m n × SplitSpace m n :=
  let xNext := pidsplitXUpdate H b w lam
  let w₁Next := klProxVec γ g (blurCLM H xNext + splitFst lam)
  let w₂Next := VariationalAnalysis.proximalOp R (Real.toNNReal (γ * β)) (xNext + splitSnd lam)
  let w₃Next := orthantProj (xNext + splitTrd lam)
  let wNext := mkSplit w₁Next w₂Next w₃Next
  let lamNext := lam + splitOp H xNext - wNext
  (xNext, wNext, lamNext)

end KLProxAndPIDSplit

end Papers.arxiv_2607_26864

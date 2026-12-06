module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Xu, Jie Ren, Xingye Yue, "A
   Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation",
   arXiv:2601.10977 (v1), https://arxiv.org/abs/2601.10977. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_10977.InterpolationAndTaylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Time Calculus Bridges for Convergence Proofs

This module provides reusable space-time calculus bridges on `(x, y, t) ∈ ℝ × ℝ × ℝ` for the
numerical analysis of `arXiv:2601.10977v1`:

1. **Slice and coordinate derivative bounds**: `abs_partialXX_le`, `abs_partialXY_le`,
   `abs_partialYY_le`, `iteratedDeriv_two_sliceX`, `iteratedDeriv_two_sliceY`,
   `abs_iteratedDeriv_two_sliceT_le`, `norm_iteratedFDeriv_sliceXY_le`, and
   `norm_iteratedFDeriv_partialT_sliceXY_le`.
2. **Convex-box Lipschitz, symmetry, and Neumann Taylor estimates**: `convex_spaceTimeBox`,
   `abs_sub_le_of_convex_grad`, `abs_sub_le_of_spaceTimeBox_grad`, `partialXY_eq_deriv_partialX`,
   `abs_partialX_sub_linear_le`, `abs_partialY_sub_linear_le`, and
   `abs_partialXY_sub_le_of_convex`.

## Main declarations

- `Papers.arxiv_2601_10977.rpow_three_halves_eq`.
- `Papers.arxiv_2601_10977.abs_partialXX_le`, `Papers.arxiv_2601_10977.abs_partialXY_le`,
  `Papers.arxiv_2601_10977.abs_partialYY_le`,
  `Papers.arxiv_2601_10977.abs_iteratedDeriv_two_sliceT_le`.
- `Papers.arxiv_2601_10977.norm_iteratedFDeriv_sliceXY_le`,
  `Papers.arxiv_2601_10977.norm_iteratedFDeriv_partialT_sliceXY_le`.
- `Papers.arxiv_2601_10977.partialXY_eq_deriv_partialX`,
  `Papers.arxiv_2601_10977.abs_partialX_sub_linear_le`,
  `Papers.arxiv_2601_10977.abs_partialY_sub_linear_le`,
  `Papers.arxiv_2601_10977.abs_partialXY_sub_le_of_convex`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1–2.3,
  multivariate coordinate and slice derivative estimates supporting the consistency proofs).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

private abbrev uncurry3 (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := f p.1 p.2.1 p.2.2

private lemma hasDerivAt_sliceX {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun u ↦ f u y t) (fderiv ℝ (uncurry3 f) (x, y, t) (1, 0, 0)) x := by
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hcomp := (hf.hasFDerivAt.comp x hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma hasDerivAt_sliceY {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun v ↦ f x v t) (fderiv ℝ (uncurry3 f) (x, y, t) (0, 1, 0)) y := by
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v, t))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const x y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  have hcomp := (hf.hasFDerivAt.comp y hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma hasDerivAt_sliceT {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    HasDerivAt (fun s ↦ f x y s) (fderiv ℝ (uncurry3 f) (x, y, t) (0, 0, 1)) t := by
  have hl : HasFDerivAt (fun s : ℝ ↦ (x, y, s))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
    (hasFDerivAt_const x t).prodMk ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))
  have hcomp := (hf.hasFDerivAt.comp t hl).hasDerivAt
  simpa [Function.comp_def, uncurry3] using hcomp

private lemma partialX_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialX f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (1, 0, 0) :=
  (hasDerivAt_sliceX hf).deriv

private lemma partialY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialY f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (0, 1, 0) :=
  (hasDerivAt_sliceY hf).deriv

private lemma partialT_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (x, y, t)) :
    partialT f x y t = fderiv ℝ (uncurry3 f) (x, y, t) (0, 0, 1) :=
  (hasDerivAt_sliceT hf).deriv

private lemma partialXX_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialXX f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (1, 0, 0) (1, 0, 0) := by
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y, t)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialX f u y t) =ᶠ[nhds x]
      fun u ↦ fderiv ℝ (uncurry3 f) (u, y, t) (1, 0, 0) :=
    hev.mono fun u hu ↦ partialX_eq_fderiv hu
  rw [partialXX_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma partialYY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialYY f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (0, 1, 0) (0, 1, 0) := by
  have ht : ContinuousAt (fun v : ℝ ↦ (x, v, t)) y := by fun_prop
  have hev : ∀ᶠ v in nhds y, DifferentiableAt ℝ (uncurry3 f) (x, v, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun v ↦ partialY f x v t) =ᶠ[nhds y]
      fun v ↦ fderiv ℝ (uncurry3 f) (x, v, t) (0, 1, 0) :=
    hev.mono fun v hv ↦ partialY_eq_fderiv hv
  rw [partialYY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v, t))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const x y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp y
    (hdf.hasFDerivAt.comp y hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma partialXY_eq_fderiv {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t)) :
    partialXY f x y t = fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (1, 0, 0) (0, 1, 0) := by
  have ht : ContinuousAt (fun u : ℝ ↦ (u, y, t)) x := by fun_prop
  have hev : ∀ᶠ u in nhds x, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun u ↦ partialY f u y t) =ᶠ[nhds x]
      fun u ↦ fderiv ℝ (uncurry3 f) (u, y, t) (0, 1, 0) :=
    hev.mono fun u hu ↦ partialY_eq_fderiv hu
  rw [partialXY_def, heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun u : ℝ ↦ (u, y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const t x))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp x
    (hdf.hasFDerivAt.comp x hl)
  simpa [Function.comp_def] using hclm.hasDerivAt.deriv

private lemma norm_iteratedFDeriv_comp_clm_add_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} (L : E →L[ℝ] F) (a : F) {x : E} {k : ℕ}
    (hg : ContDiffAt ℝ k g (L x + a)) :
    ‖iteratedFDeriv ℝ k (fun p : E ↦ g (L p + a)) x‖ ≤
      ‖L‖ ^ k * ‖iteratedFDeriv ℝ k g (L x + a)‖ := by
  obtain ⟨u, hu, hcu⟩ := hg.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu with ⟨s, hsu, hs_open, hxs⟩
  have hcs : ContDiffOn ℝ k g s := hcu.mono hsu
  let gShift : F → G := fun z ↦ g (z + a)
  let sShift : Set F := (fun z ↦ z + a) ⁻¹' s
  have hsShift_open : IsOpen sShift := hs_open.preimage (continuous_id.add continuous_const)
  have hcShift : ContDiffOn ℝ k gShift sShift := by
    simpa [gShift, Function.comp_def] using
      hcs.comp (contDiffOn_id.add contDiffOn_const) (fun z hz ↦ hz : MapsTo (· + a) sShift s)
  let sPre : Set E := L ⁻¹' sShift
  have hsPre_open : IsOpen sPre := hsShift_open.preimage L.continuous
  have hcomp_eq := L.iteratedFDerivWithin_comp_right hcShift hsShift_open.uniqueDiffOn
    hsPre_open.uniqueDiffOn hxs le_rfl
  rw [show iteratedFDerivWithin ℝ k (gShift ∘ L) sPre x =
      iteratedFDeriv ℝ k (fun p : E ↦ g (L p + a)) x from by
        simpa [gShift, Function.comp_def] using
          iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (n := k) (f := gShift ∘ L) hsPre_open hxs,
    show iteratedFDerivWithin ℝ k gShift sShift (L x) = iteratedFDeriv ℝ k g (L x + a) from by
      rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (n := k) (f := gShift) hsShift_open hxs]
      simpa [gShift] using iteratedFDeriv_comp_add_right k a (L x)] at hcomp_eq
  rw [hcomp_eq]
  have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k g (L x + a)) (fun _ : Fin k ↦ L)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using hle

private lemma abs_second_fderiv_apply_le {g : ℝ × ℝ × ℝ → ℝ} {p a b : ℝ × ℝ × ℝ} {M₂ : ℝ}
    (hb₂ : ‖iteratedFDeriv ℝ 2 g p‖ ≤ M₂) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ g) p a b| ≤ M₂ := by
  have hop := (iteratedFDeriv ℝ 2 g p).le_opNorm ![a, b]
  rw [iteratedFDeriv_two_apply] at hop
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at hop
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans hb₂
  calc
    |fderiv ℝ (fderiv ℝ g) p a b| ≤ ‖iteratedFDeriv ℝ 2 g p‖ * (‖a‖ * ‖b‖) := hop
    _ ≤ M₂ * (1 * 1) := by gcongr
    _ = M₂ := by ring

/-- Bounds `|∂_{xx} f|` by the operator norm of the full second Fréchet derivative. -/
theorem abs_partialXX_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M₂ : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t))
    (hb₂ : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t)‖ ≤ M₂) :
    |partialXX f x y t| ≤ M₂ := by
  rw [partialXX_eq_fderiv hf]
  exact abs_second_fderiv_apply_le hb₂ (by simp [Prod.norm_def]) (by simp [Prod.norm_def])

/-- Bounds `|∂_{xy} f|` by the operator norm of the full second Fréchet derivative. -/
theorem abs_partialXY_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M₂ : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t))
    (hb₂ : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t)‖ ≤ M₂) :
    |partialXY f x y t| ≤ M₂ := by
  rw [partialXY_eq_fderiv hf]
  exact abs_second_fderiv_apply_le hb₂ (by simp [Prod.norm_def]) (by simp [Prod.norm_def])

/-- Bounds `|∂_{yy} f|` by the operator norm of the full second Fréchet derivative. -/
theorem abs_partialYY_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M₂ : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t))
    (hb₂ : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t)‖ ≤ M₂) :
    |partialYY f x y t| ≤ M₂ := by
  rw [partialYY_eq_fderiv hf]
  exact abs_second_fderiv_apply_le hb₂ (by simp [Prod.norm_def]) (by simp [Prod.norm_def])

/-- Identifies `iteratedDeriv 2` along the `x`-slice with `partialXX`. -/
theorem iteratedDeriv_two_sliceX (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    iteratedDeriv 2 (fun u ↦ f u y t) x = partialXX f x y t := by
  rw [iteratedDeriv_succ, partialXX_def]
  congr 1; ext u; rw [iteratedDeriv_one, partialX_def]

/-- Identifies `iteratedDeriv 2` along the `y`-slice with `partialYY`. -/
theorem iteratedDeriv_two_sliceY (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    iteratedDeriv 2 (fun v ↦ f x v t) y = partialYY f x y t := by
  rw [iteratedDeriv_succ, partialYY_def]
  congr 1; ext v; rw [iteratedDeriv_one, partialY_def]

/-- Bounds `|iteratedDeriv 2|` along the `t`-slice by `‖iteratedFDeriv ℝ 2 f‖`. -/
theorem abs_iteratedDeriv_two_sliceT_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M₂ : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t))
    (hb₂ : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (x, y, t)‖ ≤ M₂) :
    |iteratedDeriv 2 (fun s ↦ f x y s) t| ≤ M₂ := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
    simp [L, Prod.norm_def]
  have hpt : L t + (x, y, 0) = (x, y, t) := by ext <;> simp [L]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (L t + (x, y, 0)) := by rw [hpt]; exact hf
  have hnorm : |iteratedDeriv 2 (fun s ↦ f x y s) t| =
      ‖iteratedFDeriv ℝ 2 (fun s : ℝ ↦ (uncurry3 f) (L s + (x, y, 0))) t‖ := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    congr 2; funext s; simp [L, uncurry3]
  rw [hnorm]
  refine (norm_iteratedFDeriv_comp_clm_add_le L (x, y, 0) hf').trans ?_
  have hp : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans hb₂
  calc
    ‖L‖ ^ 2 * ‖iteratedFDeriv ℝ 2 (uncurry3 f) (L t + (x, y, 0))‖
        ≤ 1 * ‖iteratedFDeriv ℝ 2 (uncurry3 f) (L t + (x, y, 0))‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ 2 (uncurry3 f) (x, y, t)‖ := by rw [one_mul, hpt]
    _ ≤ M₂ := hb₂

/-- Convexity of the closed space-time box `g.spaceTimeBox`. -/
theorem convex_spaceTimeBox (g : SpaceTimeGrid) : Convex ℝ g.spaceTimeBox := by
  rw [SpaceTimeGrid.spaceTimeBox_def]
  exact (convex_Icc g.x₀ g.xₘ₁).prod ((convex_Icc g.y₀ g.yₘ₂).prod (convex_Icc (0 : ℝ) g.T))

/-- Mean value increment bound on any convex set `S ⊆ ℝ × ℝ × ℝ`. -/
theorem abs_sub_le_of_convex_grad {f : ℝ → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ × ℝ)} (hS : Convex ℝ S)
    {M₁ : ℝ} (hf : ∀ p ∈ S, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hb₁ : ∀ p ∈ S, ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    {p₁ p₂ : ℝ × ℝ × ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤ M₁ * ‖p₂ - p₁‖ := by
  have hdiff : ∀ p ∈ S, DifferentiableAt ℝ (uncurry3 f) p :=
    fun p hp ↦ (hf p hp).differentiableAt (by norm_num)
  have hfd : ∀ p ∈ S, ‖fderiv ℝ (uncurry3 f) p‖ ≤ M₁ := fun p hp ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hb₁ p hp
  exact hS.norm_image_sub_le_of_norm_fderiv_le hdiff hfd hp₁ hp₂

/-- Mean value increment bound on `g.spaceTimeBox`. -/
theorem abs_sub_le_of_spaceTimeBox_grad {f : ℝ → ℝ → ℝ → ℝ} (g : SpaceTimeGrid) {M₁ : ℝ}
    (hf : ∀ p ∈ g.spaceTimeBox, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    {p₁ p₂ : ℝ × ℝ × ℝ} (hp₁ : p₁ ∈ g.spaceTimeBox) (hp₂ : p₂ ∈ g.spaceTimeBox) :
    |f p₂.1 p₂.2.1 p₂.2.2 - f p₁.1 p₁.2.1 p₁.2.2| ≤ M₁ * ‖p₂ - p₁‖ :=
  abs_sub_le_of_convex_grad (convex_spaceTimeBox g) hf hb₁ hp₁ hp₂

/-- Rewrite `x ^ (3/2) = x * √x` for `x > 0`. -/
theorem rpow_three_halves_eq {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Spatial slice iterated derivative bound from the full space-time iterated derivative bound. -/
theorem norm_iteratedFDeriv_sliceXY_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t))
    (hb : ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ f q.1 q.2 t) (x, y)‖ ≤ M := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simp [L, Prod.norm_def]
  have hpt : L (x, y) + (0, 0, t) = (x, y, t) := by ext <;> simp [L]
  have hf' : ContDiffAt ℝ k (uncurry3 f) (L (x, y) + (0, 0, t)) := by rw [hpt]; exact hf
  have heq_fn : (fun q : ℝ × ℝ ↦ f q.1 q.2 t) = fun q : ℝ × ℝ ↦ (uncurry3 f) (L q + (0, 0, t)) := by
    ext q; simp [L, uncurry3]
  rw [heq_fn]
  refine (norm_iteratedFDeriv_comp_clm_add_le L (0, 0, t) hf').trans ?_
  have hpow : ‖L‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
  calc
    ‖L‖ ^ k * ‖iteratedFDeriv ℝ k (uncurry3 f) (L (x, y) + (0, 0, t))‖
        ≤ 1 * ‖iteratedFDeriv ℝ k (uncurry3 f) (L (x, y) + (0, 0, t))‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ k (uncurry3 f) (x, y, t)‖ := by rw [one_mul, hpt]
    _ ≤ M := hb

/-- Spatial iterated derivative bound on `partialT f · · t` from `‖iteratedFDeriv ℝ (k + 1) f‖`. -/
theorem norm_iteratedFDeriv_partialT_sliceXY_le {f : ℝ → ℝ → ℝ → ℝ} {x y t M : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t))
    (hb : ‖iteratedFDeriv ℝ (k + 1) (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ partialT f q.1 q.2 t) (x, y)‖ ≤ M := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simp [L, Prod.norm_def]
  have hpt : L (x, y) + (0, 0, t) = (x, y, t) := by ext <;> simp [L]
  have ht : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, q.2, t)) (x, y) := by fun_prop
  have hev : ∀ᶠ q : ℝ × ℝ in nhds (x, y), DifferentiableAt ℝ (uncurry3 f) (q.1, q.2, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun q : ℝ × ℝ ↦ partialT f q.1 q.2 t) =ᶠ[nhds (x, y)]
      fun q : ℝ × ℝ ↦ (fderiv ℝ (uncurry3 f) (L q + (0, 0, t))) (0, 0, 1) :=
    hev.mono fun q hq ↦ by simpa [L] using partialT_eq_fderiv hq
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq k).eq_of_nhds]
  have hf_fd : ContDiffAt ℝ k (fderiv ℝ (uncurry3 f)) (L (x, y) + (0, 0, t)) := by
    rw [hpt]; exact hf.fderiv_right (m := k) (by norm_num)
  have hcd : ContDiffAt ℝ k (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry3 f) (L q + (0, 0, t))) (x, y) :=
    hf_fd.comp (x, y) (L.contDiff.contDiffAt.add contDiffAt_const)
  refine (norm_iteratedFDeriv_clm_apply_const hcd le_rfl).trans ?_
  have he3 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [he3, one_mul]
  refine (norm_iteratedFDeriv_comp_clm_add_le L (0, 0, t) hf_fd).trans ?_
  rw [hpt, norm_iteratedFDeriv_fderiv]
  have hpow : ‖L‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
  calc
    ‖L‖ ^ k * ‖iteratedFDeriv ℝ (k + 1) (uncurry3 f) (x, y, t)‖
        ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) (uncurry3 f) (x, y, t)‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ (k + 1) (uncurry3 f) (x, y, t)‖ := one_mul _
    _ ≤ M := hb

/-- Symmetry of mixed partial derivatives: `partialXY f x y t = ∂_y (partialX f) (x, y, t)`. -/
theorem partialXY_eq_deriv_partialX {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)) :
    partialXY f x y t = deriv (fun v ↦ partialX f x v t) y := by
  have ht : ContinuousAt (fun v : ℝ ↦ (x, v, t)) y := by fun_prop
  have hev : ∀ᶠ v in nhds y, DifferentiableAt ℝ (uncurry3 f) (x, v, t) :=
    ht.tendsto.eventually
      ((hf.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have heq : (fun v ↦ partialX f x v t) =ᶠ[nhds y] fun v ↦ fderiv ℝ (uncurry3 f) (x, v, t)
      (1, 0, 0) := hev.mono fun v hv ↦ partialX_eq_fderiv hv
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasFDerivAt (fun v : ℝ ↦ (x, v, t))
      ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const x y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
  have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp y
    (hdf.hasFDerivAt.comp y hl)
  have hsymm : fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (0, 1, 0) (1, 0, 0) =
      fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (1, 0, 0) (0, 1, 0) := by
    have hev2 : ∀ᶠ q in nhds (x, y, t), HasFDerivAt (uncurry3 f) (fderiv ℝ (uncurry3 f) q) q :=
      (hf.eventually (by norm_num)).mono fun q hq ↦
        (hq.differentiableAt (by norm_num)).hasFDerivAt
    exact second_derivative_symmetric_of_eventually hev2 hdf.hasFDerivAt (0, 1, 0) (1, 0, 0)
  rw [Filter.EventuallyEq.deriv_eq heq,
    show deriv (fun v ↦ fderiv ℝ (uncurry3 f) (x, v, t) (1, 0, 0)) y =
      fderiv ℝ (fderiv ℝ (uncurry3 f)) (x, y, t) (0, 1, 0) (1, 0, 0) by
        simpa [Function.comp_def] using hclm.hasDerivAt.deriv, hsymm, ← partialXY_eq_fderiv hf]

/-- One-dimensional Taylor remainder bound for `partialX f · y t` along `[x₁, x₂]`. -/
theorem abs_partialX_sub_linear_le {f : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ y t M₃ : ℝ}
    (hf : ∀ s ∈ uIcc x₁ x₂, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t))
    (hb₃ : ∀ s ∈ uIcc x₁ x₂,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (s, y, t)‖ ≤ M₃) :
    |partialX f x₂ y t - (partialX f x₁ y t + partialXX f x₁ y t * (x₂ - x₁))| ≤
      M₃ / 2 * (x₂ - x₁) ^ 2 := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
    simp [L, Prod.norm_def]
  have hslice : ∀ s ∈ uIcc x₁ x₂, ContDiffAt ℝ 2 (fun u ↦ partialX f u y t) s := fun s hs ↦ by
    have hs3 := hf s hs
    have hev : ∀ᶠ u in nhds s, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        ((hs3.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
    have hcd : ContDiffAt ℝ 2 (fun u ↦ fderiv ℝ (uncurry3 f) (u, y, t) (1, 0, 0)) s :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0, 0)).contDiff.contDiffAt.comp s
        ((hs3.fderiv_right (m := 2) (by norm_num)).comp s
          (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)))
    exact hcd.congr_of_eventuallyEq (hev.mono fun u hu ↦ partialX_eq_fderiv hu)
  have hbd2 : ∀ s ∈ uIoo x₁ x₂, |iteratedDeriv 2 (fun u ↦ partialX f u y t) s| ≤ M₃ := by
    intro s hs
    have hs3 := hf s (uIoo_subset_uIcc_self hs)
    have hpt : L s + (0, y, t) = (s, y, t) := by ext <;> simp [L]
    have hev : ∀ᶠ u in nhds s, DifferentiableAt ℝ (uncurry3 f) (u, y, t) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        ((hs3.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
    have heq : (fun u ↦ partialX f u y t) =ᶠ[nhds s]
        fun u ↦ fderiv ℝ (uncurry3 f) (L u + (0, y, t)) (1, 0, 0) :=
      hev.mono fun u hu ↦ by simpa [L] using partialX_eq_fderiv hu
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      (Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds]
    have hfd_at : ContDiffAt ℝ 2 (fderiv ℝ (uncurry3 f)) (L s + (0, y, t)) := by
      rw [hpt]; exact hs3.fderiv_right (m := 2) (by norm_num)
    have hfd : ContDiffAt ℝ 2 (fun u ↦ fderiv ℝ (uncurry3 f) (L u + (0, y, t))) s :=
      hfd_at.comp s (L.contDiff.contDiffAt.add contDiffAt_const)
    refine (norm_iteratedFDeriv_clm_apply_const hfd le_rfl).trans ?_
    have he1 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [he1, one_mul]
    refine (norm_iteratedFDeriv_comp_clm_add_le L (0, y, t) hfd_at).trans ?_
    rw [hpt, norm_iteratedFDeriv_fderiv]
    have hpow : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
    calc
      ‖L‖ ^ 2 * ‖iteratedFDeriv ℝ 3 (uncurry3 f) (s, y, t)‖
          ≤ 1 * ‖iteratedFDeriv ℝ 3 (uncurry3 f) (s, y, t)‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ 3 (uncurry3 f) (s, y, t)‖ := one_mul _
      _ ≤ M₃ := hb₃ s (uIoo_subset_uIcc_self hs)
  simpa [partialXX_def] using abs_sub_linear_taylor_le hslice hbd2

/-- One-dimensional Taylor remainder bound for `partialY f x · t` along `[y₁, y₂]`. -/
theorem abs_partialY_sub_linear_le {f : ℝ → ℝ → ℝ → ℝ} {x y₁ y₂ t M₃ : ℝ}
    (hf : ∀ s ∈ uIcc y₁ y₂, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, s, t))
    (hb₃ : ∀ s ∈ uIcc y₁ y₂,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, s, t)‖ ≤ M₃) :
    |partialY f x y₂ t - (partialY f x y₁ t + partialYY f x y₁ t * (y₂ - y₁))| ≤
      M₃ / 2 * (y₂ - y₁) ^ 2 := by
  let L : ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
    simp [L, Prod.norm_def]
  have hslice : ∀ s ∈ uIcc y₁ y₂, ContDiffAt ℝ 2 (fun v ↦ partialY f x v t) s := fun s hs ↦ by
    have hs3 := hf s hs
    have hev : ∀ᶠ v in nhds s, DifferentiableAt ℝ (uncurry3 f) (x, v, t) :=
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).tendsto.eventually
        ((hs3.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
    have hcd : ContDiffAt ℝ 2 (fun v ↦ fderiv ℝ (uncurry3 f) (x, v, t) (0, 1, 0)) s :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1, 0)).contDiff.contDiffAt.comp s
        ((hs3.fderiv_right (m := 2) (by norm_num)).comp s
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
    exact hcd.congr_of_eventuallyEq (hev.mono fun v hv ↦ partialY_eq_fderiv hv)
  have hbd2 : ∀ s ∈ uIoo y₁ y₂, |iteratedDeriv 2 (fun v ↦ partialY f x v t) s| ≤ M₃ := by
    intro s hs
    have hs3 := hf s (uIoo_subset_uIcc_self hs)
    have hpt : L s + (x, 0, t) = (x, s, t) := by ext <;> simp [L]
    have hev : ∀ᶠ v in nhds s, DifferentiableAt ℝ (uncurry3 f) (x, v, t) :=
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).tendsto.eventually
        ((hs3.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
    have heq : (fun v ↦ partialY f x v t) =ᶠ[nhds s]
        fun v ↦ fderiv ℝ (uncurry3 f) (L v + (x, 0, t)) (0, 1, 0) :=
      hev.mono fun v hv ↦ by simpa [L] using partialY_eq_fderiv hv
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      (Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds]
    have hfd_at : ContDiffAt ℝ 2 (fderiv ℝ (uncurry3 f)) (L s + (x, 0, t)) := by
      rw [hpt]; exact hs3.fderiv_right (m := 2) (by norm_num)
    have hfd : ContDiffAt ℝ 2 (fun v ↦ fderiv ℝ (uncurry3 f) (L v + (x, 0, t))) s :=
      hfd_at.comp s (L.contDiff.contDiffAt.add contDiffAt_const)
    refine (norm_iteratedFDeriv_clm_apply_const hfd le_rfl).trans ?_
    have he2 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [he2, one_mul]
    refine (norm_iteratedFDeriv_comp_clm_add_le L (x, 0, t) hfd_at).trans ?_
    rw [hpt, norm_iteratedFDeriv_fderiv]
    have hpow : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
    calc
      ‖L‖ ^ 2 * ‖iteratedFDeriv ℝ 3 (uncurry3 f) (x, s, t)‖
          ≤ 1 * ‖iteratedFDeriv ℝ 3 (uncurry3 f) (x, s, t)‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ 3 (uncurry3 f) (x, s, t)‖ := one_mul _
      _ ≤ M₃ := hb₃ s (uIoo_subset_uIcc_self hs)
  simpa [partialYY_def] using abs_sub_linear_taylor_le hslice hbd2

/-- Lipschitz bound on `partialXY f` over any convex set `S ⊆ ℝ × ℝ × ℝ` via `‖D³ f‖ ≤ M₃`. -/
theorem abs_partialXY_sub_le_of_convex {f : ℝ → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ × ℝ)} (hS : Convex ℝ S)
    {M₃ : ℝ} (hf : ∀ p ∈ S, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hb₃ : ∀ p ∈ S, ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {p₁ p₂ : ℝ × ℝ × ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    |partialXY f p₂.1 p₂.2.1 p₂.2.2 - partialXY f p₁.1 p₁.2.1 p₁.2.2| ≤ M₃ * ‖p₂ - p₁‖ := by
  let evalXY : (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1, 0)).comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ →L[ℝ] ℝ) ((1 : ℝ), 0, 0))
  have heval_norm : ‖evalXY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    have hop1 := T.le_opNorm ((1 : ℝ), 0, 0)
    have hop2 := (T (1, 0, 0)).le_opNorm ((0 : ℝ), 1, 0)
    have he1 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have he2 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    simpa [evalXY, he1, he2, Real.norm_eq_abs] using hop2.trans (by simpa [he1] using hop1)
  let gXY : ℝ × ℝ × ℝ → ℝ := fun q ↦ evalXY (fderiv ℝ (fderiv ℝ (uncurry3 f)) q)
  have hg_diff : ∀ p ∈ S, DifferentiableAt ℝ gXY p := fun p hp ↦
    evalXY.differentiableAt.comp p
      (((hf p hp).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
        |>.differentiableAt (by norm_num))
  have hg_bd : ∀ p ∈ S, ‖fderiv ℝ gXY p‖ ≤ M₃ := fun p hp ↦ by
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (uncurry3 f))) p :=
      (((hf p hp).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))
        |>.differentiableAt (by norm_num)
    have hcomp := (evalXY.hasFDerivAt.comp p hdf2.hasFDerivAt).fderiv
    change ‖fderiv ℝ (evalXY ∘ fderiv ℝ (fderiv ℝ (uncurry3 f))) p‖ ≤ M₃
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uncurry3 f))) p‖ ≤ M₃ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
      exact hb₃ p hp
    calc
      ‖evalXY‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uncurry3 f))) p‖
          ≤ 1 * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uncurry3 f))) p‖ :=
            mul_le_mul_of_nonneg_right heval_norm (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uncurry3 f))) p‖ := one_mul _
      _ ≤ M₃ := h3
  have hmvt := hS.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bd hp₁ hp₂
  have he1 := partialXY_eq_fderiv ((hf p₁ hp₁).of_le (by norm_num))
  have he2 := partialXY_eq_fderiv ((hf p₂ hp₂).of_le (by norm_num))
  simpa [gXY, evalXY, he1, he2, Real.norm_eq_abs] using hmvt

end Papers.arxiv_2601_10977

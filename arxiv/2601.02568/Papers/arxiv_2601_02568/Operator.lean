module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DriftSecondOrder.Comparison
public import PaperLib.Analysis.ODE.DriftSecondOrder.Kernel
public import PaperLib.Analysis.ODE.DriftSecondOrder.WeightedCompactness
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import Papers.arxiv_2601_02568.Lower

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weighted Operator `T`, Invariance on `Γ̃`, Continuity, and Compactness

Weighted Banach space `χ = C_μ(ℝ, ℝ³)` (`ovtSpace`), profile sets `Γ` (`ovtGamma`) and
`Γ̃ = {(B, I, V) ∈ Γ : I ≤ B}` (`ovtGammaTilde`), integral operators `T₁, T₂, T₃, T`, refutation
of `T : Γ → Γ` (`main.tex:1733-1739`), invariance `T : Γ̃ → Γ̃`, continuity in `‖·‖_μ` on `Γ` and
`Γ̃`, and precompactness of `T(Γ)` and `T(Γ̃)`.

## Main declarations

* `ovtSpace`, `ovtGamma`, `ovtGammaTilde`, `ovtGammaTilde_nonempty`, `isClosed_ovtGammaTilde`,
  `convex_ovtGammaTilde`.
* `ovtOp1`, `ovtOp2`, `ovtOp3`, `ovtOpBCF`, `ovtOp`.
* `ovtOp_gamma_not_invariant`, `ovtOp_gamma_counterexample` (`main.tex:1733-1739`).
* `mapsTo_ovtOp_ovtGammaTilde`, `continuousOn_ovtOp_ovtGamma`,
  `continuousOn_ovtOp_ovtGammaTilde`, `isCompact_closure_ovtOp_ovtGamma_image`,
  `isCompact_closure_ovtOp_image`.

## Source correspondence

* `main.tex:1644-2030`: weighted norm
  `\eqref{norm_definition}`, set `Γ`, operator `T` (`1688-1728`), Lemma 4.1
  (`main.tex:1733-1739`, invariance), Lemma 4.2 (`main.tex:1865`, continuity in `‖·‖_μ`), and
  Lemma 4.3 (`main.tex:1961`, compactness).

## Formalization notes

* `main.tex:1733-1739`: `T : Γ → Γ` fails at `(0, Ī, V̄) ∈ Γ` (`ovtOp_gamma_not_invariant`,
  `ovtOp_gamma_counterexample`). Restricting to `Γ̃` (`I ≤ B`) restores endomorphism invariance
  (`mapsTo_ovtOp_ovtGammaTilde`), continuity (`continuousOn_ovtOp_ovtGammaTilde`), and
  compactness (`isCompact_closure_ovtOp_image`) as a self-map `Γ̃ → Γ̃`; viewed as maps `Γ → χ`,
  continuity (`continuousOn_ovtOp_ovtGamma`) and precompactness
  (`isCompact_closure_ovtOp_ovtGamma_image`) hold on all of `Γ` without `I ≤ B`.
* `main.tex:1742`: the bound `F₁(B, I, V) ≤ α B - B + I + V` fails at `(B, I, V) = (1, 0, 0) ∈ Γ`;
  applying `ovtF1_mono_of_le` first (`F₁(B, I, V) ≤ F₁(B̄, Ī, V̄)`) avoids it.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2601_02568

/-! ### 1. Weighted Space `χ` and Profile Sets `Γ`, `Γ̃` -/

/-- Weighted Banach space `χ = C_μ(ℝ, ℝ³)` with weighted supremum norm
`‖Φ‖_μ = sup_{ξ ∈ ℝ} e^{-μ|ξ|} max {|Φ₁(ξ)|, |Φ₂(ξ)|, |Φ₃(ξ)|}` (`main.tex:1648-1660`). -/
abbrev ovtSpace (μ : ℝ) : Type := Dynamics.ExpWeightedMap μ (ℝ × ℝ × ℝ)

/-- Profile interval `Γ = { Φ ∈ χ : (B̲, I̲, V̲) ≤ Φ ≤ (B̄, Ī, V̄) }` (`main.tex:1671-1676`). -/
def ovtGamma (D a γ θ ρ ε κ μ : ℝ) : Set (ovtSpace μ) :=
  { Φ | let c := speedCurve D a γ θ ρ
        let c_eps := speedCurve D a γ θ (ρ + ε)
        ∀ ξ : ℝ,
          lowerB ξ ≤ (Φ ξ).1 ∧ (Φ ξ).1 ≤ upperB D a c ρ ξ ∧
          lowerI D a c c_eps ρ ε κ ξ ≤ (Φ ξ).2.1 ∧ (Φ ξ).2.1 ≤ upperI D a c ρ ξ ∧
          lowerV ρ ε κ ξ ≤ (Φ ξ).2.2 ∧ (Φ ξ).2.2 ≤ upperV γ θ ρ ξ }

theorem ovtGamma_def (D a γ θ ρ ε κ μ : ℝ) :
    ovtGamma D a γ θ ρ ε κ μ =
      { Φ | let c := speedCurve D a γ θ ρ
            let c_eps := speedCurve D a γ θ (ρ + ε)
            ∀ ξ : ℝ,
              lowerB ξ ≤ (Φ ξ).1 ∧ (Φ ξ).1 ≤ upperB D a c ρ ξ ∧
              lowerI D a c c_eps ρ ε κ ξ ≤ (Φ ξ).2.1 ∧ (Φ ξ).2.1 ≤ upperI D a c ρ ξ ∧
              lowerV ρ ε κ ξ ≤ (Φ ξ).2.2 ∧ (Φ ξ).2.2 ≤ upperV γ θ ρ ξ } :=
  (rfl)

theorem mem_ovtGamma_iff {D a γ θ ρ ε κ μ : ℝ} {Φ : ovtSpace μ} :
    Φ ∈ ovtGamma D a γ θ ρ ε κ μ ↔
      let c := speedCurve D a γ θ ρ
      let c_eps := speedCurve D a γ θ (ρ + ε)
      ∀ ξ : ℝ,
        lowerB ξ ≤ (Φ ξ).1 ∧ (Φ ξ).1 ≤ upperB D a c ρ ξ ∧
        lowerI D a c c_eps ρ ε κ ξ ≤ (Φ ξ).2.1 ∧ (Φ ξ).2.1 ≤ upperI D a c ρ ξ ∧
        lowerV ρ ε κ ξ ≤ (Φ ξ).2.2 ∧ (Φ ξ).2.2 ≤ upperV γ θ ρ ξ :=
  Iff.rfl

/-- Repaired invariant subset `Γ̃ = { Φ ∈ Γ : ∀ ξ, I(ξ) ≤ B(ξ) }` (meaning `C + I ≤ 1`). -/
def ovtGammaTilde (D a γ θ ρ ε κ μ : ℝ) : Set (ovtSpace μ) :=
  { Φ | Φ ∈ ovtGamma D a γ θ ρ ε κ μ ∧ ∀ ξ : ℝ, (Φ ξ).2.1 ≤ (Φ ξ).1 }

theorem ovtGammaTilde_def (D a γ θ ρ ε κ μ : ℝ) :
    ovtGammaTilde D a γ θ ρ ε κ μ =
      { Φ | Φ ∈ ovtGamma D a γ θ ρ ε κ μ ∧ ∀ ξ : ℝ, (Φ ξ).2.1 ≤ (Φ ξ).1 } :=
  (rfl)

theorem mem_ovtGammaTilde_iff {D a γ θ ρ ε κ μ : ℝ} {Φ : ovtSpace μ} :
    Φ ∈ ovtGammaTilde D a γ θ ρ ε κ μ ↔
      Φ ∈ ovtGamma D a γ θ ρ ε κ μ ∧ ∀ ξ : ℝ, (Φ ξ).2.1 ≤ (Φ ξ).1 :=
  Iff.rfl

private lemma norm_prod3_le {x : ℝ × ℝ × ℝ} {M : ℝ} (h1 : |x.1| ≤ M) (h2 : |x.2.1| ≤ M)
    (h3 : |x.2.2| ≤ M) : ‖x‖ ≤ M := by
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) ≤ M
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h1 (max_le h2 h3)

private lemma continuous_eval_ovtSpace {μ : ℝ} (ξ : ℝ) :
    Continuous fun Φ : ovtSpace μ ↦ Φ ξ := by
  refine continuous_iff_continuousAt.mpr fun Φ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  have hexp : 0 < Real.exp (μ * |ξ|) := Real.exp_pos _
  refine ⟨δ / Real.exp (μ * |ξ|), div_pos hδ hexp, fun {Ψ} hdist ↦ ?_⟩
  calc
    dist (Ψ ξ) (Φ ξ) ≤ Real.exp (μ * |ξ|) * dist Ψ Φ :=
      Dynamics.ExpWeightedMap.dist_apply_le_exp_mul_dist Ψ Φ ξ
    _ < Real.exp (μ * |ξ|) * (δ / Real.exp (μ * |ξ|)) := mul_lt_mul_of_pos_left hdist hexp
    _ = δ := mul_div_cancel₀ δ hexp.ne'

private def mkBoundedOvtSpace {μ : ℝ} (hμ : 0 ≤ μ) (f : ℝ → ℝ × ℝ × ℝ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ ξ : ℝ, ‖f ξ‖ ≤ M) : ovtSpace μ :=
  Dynamics.ExpWeightedMap.mkOfBound f hf (max M 0) fun t ↦ by
    have hexp : Real.exp (-μ * |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg t))
    calc
      Real.exp (-μ * |t|) * ‖f t‖ ≤ 1 * M :=
        mul_le_mul hexp (hM t) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
      _ ≤ max M 0 := le_max_left M 0

theorem ovtGamma_bounds {D a γ θ ρ ε κ μ : ℝ}
    {Φ : ovtSpace μ} (hΦ : Φ ∈ ovtGamma D a γ θ ρ ε κ μ) (ξ : ℝ) :
    0 ≤ (Φ ξ).1 ∧ (Φ ξ).1 ≤ 1 ∧ 0 ≤ (Φ ξ).2.1 ∧ (Φ ξ).2.1 ≤ 1 ∧
      0 ≤ (Φ ξ).2.2 ∧ (Φ ξ).2.2 ≤ θ / γ := by
  have hmem := (mem_ovtGamma_iff.mp hΦ) ξ
  have hB0 : 0 ≤ (Φ ξ).1 := by simpa [lowerB_apply] using hmem.1
  have hB1 : (Φ ξ).1 ≤ 1 := hmem.2.1.trans (upperB_le_one D a (speedCurve D a γ θ ρ) ρ ξ)
  have hI0 : 0 ≤ (Φ ξ).2.1 :=
    (lowerI_nonneg D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε κ ξ).trans
      hmem.2.2.1
  have hI1 : (Φ ξ).2.1 ≤ 1 := hmem.2.2.2.1.trans (upperI_le_one D a (speedCurve D a γ θ ρ) ρ ξ)
  have hV0 : 0 ≤ (Φ ξ).2.2 := (lowerV_nonneg ρ ε κ ξ).trans hmem.2.2.2.2.1
  have hV1 : (Φ ξ).2.2 ≤ θ / γ := hmem.2.2.2.2.2.trans (upperV_le_div γ θ ρ ξ)
  exact ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩

private lemma ovtGamma_bddAbove_norm {D a γ θ ρ ε κ μ : ℝ}
    {Φ : ovtSpace μ} (hΦ : Φ ∈ ovtGamma D a γ θ ρ ε κ μ) :
    BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖) := by
  refine ⟨max 1 (θ / γ), ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := ovtGamma_bounds hΦ t
  refine norm_prod3_le ?_ ?_ ?_
  · rw [abs_of_nonneg hB0]; exact hB1.trans (le_max_left 1 (θ / γ))
  · rw [abs_of_nonneg hI0]; exact hI1.trans (le_max_left 1 (θ / γ))
  · rw [abs_of_nonneg hV0]; exact hV1.trans (le_max_right 1 (θ / γ))

theorem ovtGammaTilde_nonempty {D a γ θ ρ ε κ μ : ℝ} (hD : 0 < D) (ha : 0 < a) (hγ : 0 < γ)
    (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ))
    (hκ0 : 0 < κ) (hκ1 : κ < min 1 (lowerB2 D a (speedCurve D a γ θ (ρ + ε)) ρ ε /
      upperA2 D a (speedCurve D a γ θ ρ) ρ))
    (hκ_A2 : κ * upperA2 D a (speedCurve D a γ θ ρ) ρ ≤ 1) (hκ_θγ : κ ≤ θ / γ)
    (hμ : 0 ≤ μ) :
    (ovtGammaTilde D a γ θ ρ ε κ μ).Nonempty := by
  set c := speedCurve D a γ θ ρ
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hf : Continuous fun ξ ↦ (upperB D a c ρ ξ, upperI D a c ρ ξ, upperV γ θ ρ ξ) :=
    (continuous_upperB D a c ρ).prodMk
      ((continuous_upperI D a c ρ).prodMk (continuous_upperV γ θ ρ))
  let Φbar : ovtSpace μ := mkBoundedOvtSpace hμ
    (fun ξ ↦ (upperB D a c ρ ξ, upperI D a c ρ ξ, upperV γ θ ρ ξ)) hf (max 1 (θ / γ)) fun ξ ↦ by
    refine norm_prod3_le ?_ ?_ ?_
    · rw [abs_of_nonneg (upperB_pos hA1 ξ).le]
      exact (upperB_le_one D a c ρ ξ).trans (le_max_left _ _)
    · rw [abs_of_nonneg (upperI_pos (upperA2_pos hD ha hγ hθ hρ) ξ).le]
      exact (upperI_le_one D a c ρ ξ).trans (le_max_left _ _)
    · rw [abs_of_nonneg (upperV_pos hγ hθ0 ρ ξ).le]
      exact (upperV_le_div γ θ ρ ξ).trans (le_max_right _ _)
  refine ⟨Φbar, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have hB0 : lowerB ξ ≤ upperB D a c ρ ξ := by
      rw [lowerB_apply]; exact (upperB_pos hA1 ξ).le
    have hI_le := lowerI_le_upperI hD ha hγ hθ hρ hε hκ0 hκ1 hκ_A2 ξ
    have hκ_lt1 : κ < 1 := lt_of_lt_of_le hκ1 (min_le_left _ _)
    have hV_le := lowerV_le_upperV hγ hθ0 hρ.1 hε.1 hκ0 hκ_lt1 hκ_θγ ξ
    exact ⟨hB0, le_rfl, hI_le, le_rfl, hV_le, le_rfl⟩
  · exact upperI_le_upperB hD ha hγ hθ hρ ξ

theorem isClosed_ovtGamma (D a γ θ ρ ε κ μ : ℝ) :
    IsClosed (ovtGamma D a γ θ ρ ε κ μ) := by
  have heq : ovtGamma D a γ θ ρ ε κ μ = ⋂ ξ : ℝ,
      { Φ : ovtSpace μ |
        lowerB ξ ≤ (Φ ξ).1 ∧ (Φ ξ).1 ≤ upperB D a (speedCurve D a γ θ ρ) ρ ξ ∧
        lowerI D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε κ ξ ≤ (Φ ξ).2.1 ∧
        (Φ ξ).2.1 ≤ upperI D a (speedCurve D a γ θ ρ) ρ ξ ∧
        lowerV ρ ε κ ξ ≤ (Φ ξ).2.2 ∧ (Φ ξ).2.2 ≤ upperV γ θ ρ ξ } := by
    ext Φ; simp [mem_ovtGamma_iff]
  rw [heq]
  refine isClosed_iInter fun ξ ↦ ?_
  have h1 : Continuous fun Φ : ovtSpace μ ↦ (Φ ξ).1 :=
    continuous_fst.comp (continuous_eval_ovtSpace ξ)
  have h2 : Continuous fun Φ : ovtSpace μ ↦ (Φ ξ).2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_eval_ovtSpace ξ))
  have h3 : Continuous fun Φ : ovtSpace μ ↦ (Φ ξ).2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_eval_ovtSpace ξ))
  exact (isClosed_le continuous_const h1).inter <|
    (isClosed_le h1 continuous_const).inter <|
    (isClosed_le continuous_const h2).inter <|
    (isClosed_le h2 continuous_const).inter <|
    (isClosed_le continuous_const h3).inter (isClosed_le h3 continuous_const)

theorem isClosed_ovtGammaTilde (D a γ θ ρ ε κ μ : ℝ) :
    IsClosed (ovtGammaTilde D a γ θ ρ ε κ μ) := by
  have hle : IsClosed { Φ : ovtSpace μ | ∀ ξ : ℝ, (Φ ξ).2.1 ≤ (Φ ξ).1 } := by
    have heq : { Φ : ovtSpace μ | ∀ ξ : ℝ, (Φ ξ).2.1 ≤ (Φ ξ).1 } =
        ⋂ ξ : ℝ, { Φ : ovtSpace μ | (Φ ξ).2.1 ≤ (Φ ξ).1 } := by
      ext Φ; simp
    rw [heq]
    refine isClosed_iInter fun ξ ↦ isClosed_le ?_ ?_
    · exact continuous_fst.comp (continuous_snd.comp (continuous_eval_ovtSpace ξ))
    · exact continuous_fst.comp (continuous_eval_ovtSpace ξ)
  exact (isClosed_ovtGamma D a γ θ ρ ε κ μ).inter hle

theorem convex_ovtGammaTilde (D a γ θ ρ ε κ μ : ℝ) :
    Convex ℝ (ovtGammaTilde D a γ θ ρ ε κ μ) := by
  intro Φ hΦ Ψ hΨ s t hs ht hst
  have hc_bnd : ∀ {l x y u : ℝ}, l ≤ x → x ≤ u → l ≤ y → y ≤ u →
      l ≤ s * x + t * y ∧ s * x + t * y ≤ u := fun {l x y u} hlx hxu hly hyu ↦ by
    constructor
    · calc
        l = s * l + t * l := by linear_combination -l * hst
        _ ≤ s * x + t * y := add_le_add (mul_le_mul_of_nonneg_left hlx hs)
            (mul_le_mul_of_nonneg_left hly ht)
    · calc
        s * x + t * y ≤ s * u + t * u := add_le_add (mul_le_mul_of_nonneg_left hxu hs)
            (mul_le_mul_of_nonneg_left hyu ht)
        _ = u := by linear_combination u * hst
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := (mem_ovtGamma_iff.mp hΦ.1) ξ
    obtain ⟨hB0', hB1', hI0', hI1', hV0', hV1'⟩ := (mem_ovtGamma_iff.mp hΨ.1) ξ
    have h1 := hc_bnd hB0 hB1 hB0' hB1'
    have h2 := hc_bnd hI0 hI1 hI0' hI1'
    have h3 := hc_bnd hV0 hV1 hV0' hV1'
    simpa only [Dynamics.ExpWeightedMap.add_apply, Dynamics.ExpWeightedMap.smul_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · have hΦIB := hΦ.2 ξ
    have hΨIB := hΨ.2 ξ
    simpa only [Dynamics.ExpWeightedMap.add_apply, Dynamics.ExpWeightedMap.smul_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      add_le_add (mul_le_mul_of_nonneg_left hΦIB hs) (mul_le_mul_of_nonneg_left hΨIB ht)

/-! ### 2. Integral Operator `T = (T₁, T₂, T₃)` and `Γ` Counterexample -/

/-- First integral operator component `T₁[(B, I, V)]` (`main.tex:1688-1690`). -/
def ovtOp1 (α c D : ℝ) (B I V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ODE.driftResolvent (-c / D) (α / D) (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) ξ

theorem ovtOp1_def (α c D : ℝ) (B I V : ℝ → ℝ) :
    ovtOp1 α c D B I V =
      ODE.driftResolvent (-c / D) (α / D) (fun t ↦ ovtF1 α (B t) (I t) (V t) / D) :=
  (rfl)

/-- Second integral operator component `T₂[(B, I, V)]` (`main.tex:1699-1701`). -/
def ovtOp2 (a α c D : ℝ) (B I V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ODE.driftResolvent (-c / D) (α / D) (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) ξ

theorem ovtOp2_def (a α c D : ℝ) (B I V : ℝ → ℝ) :
    ovtOp2 a α c D B I V =
      ODE.driftResolvent (-c / D) (α / D) (fun t ↦ ovtF2 a α (B t) (I t) (V t) / D) :=
  (rfl)

/-- Third integral operator component `T₃[(B, I, V)]` (`main.tex:1710-1712`). -/
def ovtOp3 (γ θ α c : ℝ) (I V : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ODE.driftResolvent (-c) α (fun t ↦ ovtF3 γ θ α (I t) (V t)) ξ

theorem ovtOp3_def (γ θ α c : ℝ) (I V : ℝ → ℝ) :
    ovtOp3 γ θ α c I V =
      ODE.driftResolvent (-c) α (fun t ↦ ovtF3 γ θ α (I t) (V t)) :=
  (rfl)

private def ovtF1BCF (α D : ℝ) (f : ℝ →ᵇ ℝ × ℝ × ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF1 α (f t).1 (f t).2.1 (f t).2.2 / D)
    (by
      have h1 := continuous_fst.comp f.continuous
      have h2 := continuous_fst.comp (continuous_snd.comp f.continuous)
      have h3 := continuous_snd.comp (continuous_snd.comp f.continuous)
      have heq : (fun t ↦ ovtF1 α (f t).1 (f t).2.1 (f t).2.2 / D) =
          fun t ↦ (α * (f t).1 + (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
            (f t).1 * (f t).2.2 + (f t).2.1 + (f t).2.2)) / D := by
        ext t; rw [ovtF1_def, ovtSmallF1_def]
      rw [heq]
      refine Continuous.div_const ?_ D
      exact (continuous_const.mul h1).add (((((h1.neg.add (h1.pow 2)).sub (h1.mul h2)).sub
        (h1.mul h3)).add h2).add h3))
    (((|α| + 1) * ‖f‖ + 3 * ‖f‖ ^ 2 + 2 * ‖f‖) / |D| + 1) fun t ↦ by
      have hB : |(f t).1| ≤ ‖f‖ :=
        (le_max_left ‖(f t).1‖ (max ‖(f t).2.1‖ ‖(f t).2.2‖)).trans (f.norm_coe_le_norm t)
      have hI : |(f t).2.1| ≤ ‖f‖ :=
        ((le_max_left _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      have hV : |(f t).2.2| ≤ ‖f‖ :=
        ((le_max_right _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      rw [Real.norm_eq_abs, ovtF1_def, ovtSmallF1_def, abs_div]
      have hnum : |α * (f t).1 + (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
            (f t).1 * (f t).2.2 + (f t).2.1 + (f t).2.2)| ≤
          (|α| + 1) * ‖f‖ + 3 * ‖f‖ ^ 2 + 2 * ‖f‖ := by
        calc
          |α * (f t).1 + (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
              (f t).1 * (f t).2.2 + (f t).2.1 + (f t).2.2)|
              ≤ |α * (f t).1| + (|-(f t).1| + |(f t).1 ^ 2| + |(f t).1 * (f t).2.1| +
                  |(f t).1 * (f t).2.2| + |(f t).2.1| + |(f t).2.2|) := by
                have h_add0 := abs_add_le (α * (f t).1)
                  (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
                    (f t).1 * (f t).2.2 + (f t).2.1 + (f t).2.2)
                have h_add1 := abs_add_le (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
                  (f t).1 * (f t).2.2 + (f t).2.1) (f t).2.2
                have h_add2 := abs_add_le (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1 -
                  (f t).1 * (f t).2.2) (f t).2.1
                have h_sub3 := abs_sub (-(f t).1 + (f t).1 ^ 2 - (f t).1 * (f t).2.1)
                  ((f t).1 * (f t).2.2)
                have h_sub4 := abs_sub (-(f t).1 + (f t).1 ^ 2) ((f t).1 * (f t).2.1)
                have h_add5 := abs_add_le (-(f t).1) ((f t).1 ^ 2)
                linarith
          _ ≤ |α| * ‖f‖ + (‖f‖ + ‖f‖ ^ 2 + ‖f‖ * ‖f‖ + ‖f‖ * ‖f‖ + ‖f‖ + ‖f‖) := by
            rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_mul]
            have h1sq : |(f t).1| ^ 2 ≤ ‖f‖ ^ 2 := by nlinarith [abs_nonneg (f t).1]
            have h12 : |(f t).1| * |(f t).2.1| ≤ ‖f‖ * ‖f‖ :=
              mul_le_mul hB hI (abs_nonneg _) (norm_nonneg f)
            have h13 : |(f t).1| * |(f t).2.2| ≤ ‖f‖ * ‖f‖ :=
              mul_le_mul hB hV (abs_nonneg _) (norm_nonneg f)
            have haB : |α| * |(f t).1| ≤ |α| * ‖f‖ := mul_le_mul_of_nonneg_left hB (abs_nonneg α)
            linarith
          _ = (|α| + 1) * ‖f‖ + 3 * ‖f‖ ^ 2 + 2 * ‖f‖ := by ring
      exact (div_le_div_of_nonneg_right hnum (abs_nonneg D)).trans
        (le_add_of_nonneg_right zero_le_one)

private def ovtF2BCF (a α D : ℝ) (f : ℝ →ᵇ ℝ × ℝ × ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF2 a α (f t).1 (f t).2.1 (f t).2.2 / D)
    (by
      have h1 := continuous_fst.comp f.continuous
      have h2 := continuous_fst.comp (continuous_snd.comp f.continuous)
      have h3 := continuous_snd.comp (continuous_snd.comp f.continuous)
      have heq : (fun t ↦ ovtF2 a α (f t).1 (f t).2.1 (f t).2.2 / D) =
          fun t ↦ (α * (f t).2.1 + (-a * (f t).2.1 + (1 - (f t).1) * (f t).2.2)) / D := by
        ext t; rw [ovtF2_def, ovtSmallF2_def]
      rw [heq]
      exact (((continuous_const.mul h2).add ((continuous_const.mul h2).add
        ((continuous_const.sub h1).mul h3))).div_const D))
    (((|α| + |a| + 1 + ‖f‖) * ‖f‖) / |D| + 1) fun t ↦ by
      have hB : |(f t).1| ≤ ‖f‖ :=
        (le_max_left ‖(f t).1‖ (max ‖(f t).2.1‖ ‖(f t).2.2‖)).trans (f.norm_coe_le_norm t)
      have hI : |(f t).2.1| ≤ ‖f‖ :=
        ((le_max_left _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      have hV : |(f t).2.2| ≤ ‖f‖ :=
        ((le_max_right _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      rw [Real.norm_eq_abs, ovtF2_def, ovtSmallF2_def, abs_div]
      have h1B : |1 - (f t).1| ≤ 1 + ‖f‖ := (abs_sub 1 (f t).1).trans (by
        rw [abs_one]; linarith)
      have hnum : |α * (f t).2.1 + (-a * (f t).2.1 + (1 - (f t).1) * (f t).2.2)| ≤
          (|α| + |a| + 1 + ‖f‖) * ‖f‖ := by
        calc
          |α * (f t).2.1 + (-a * (f t).2.1 + (1 - (f t).1) * (f t).2.2)|
              ≤ |α * (f t).2.1| + (|-a * (f t).2.1| + |(1 - (f t).1) * (f t).2.2|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
          _ ≤ |α| * ‖f‖ + (|a| * ‖f‖ + (1 + ‖f‖) * ‖f‖) := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg α))
              (add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg a))
                (mul_le_mul h1B hV (abs_nonneg _) (by positivity)))
          _ = (|α| + |a| + 1 + ‖f‖) * ‖f‖ := by ring
      have hdiv_le : |α * (f t).2.1 + (-a * (f t).2.1 + (1 - (f t).1) * (f t).2.2)| / |D| ≤
          ((|α| + |a| + 1 + ‖f‖) * ‖f‖) / |D| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg D)
      linarith

private def ovtF3BCF (γ θ α : ℝ) (f : ℝ →ᵇ ℝ × ℝ × ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ ovtF3 γ θ α (f t).2.1 (f t).2.2)
    (by
      have h2 := continuous_fst.comp (continuous_snd.comp f.continuous)
      have h3 := continuous_snd.comp (continuous_snd.comp f.continuous)
      have heq : (fun t ↦ ovtF3 γ θ α (f t).2.1 (f t).2.2) =
          fun t ↦ α * (f t).2.2 + (θ * (f t).2.1 - γ * (f t).2.2) := by
        ext t; rw [ovtF3_def, ovtSmallF3_def]
      rw [heq]
      exact (continuous_const.mul h3).add
        ((continuous_const.mul h2).sub (continuous_const.mul h3)))
    ((|α| + |θ| + |γ|) * ‖f‖) fun t ↦ by
      have hI : |(f t).2.1| ≤ ‖f‖ :=
        ((le_max_left _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      have hV : |(f t).2.2| ≤ ‖f‖ :=
        ((le_max_right _ _).trans (le_max_right ‖(f t).1‖ _)).trans (f.norm_coe_le_norm t)
      rw [Real.norm_eq_abs, ovtF3_def, ovtSmallF3_def]
      calc
        |α * (f t).2.2 + (θ * (f t).2.1 - γ * (f t).2.2)|
            ≤ |α * (f t).2.2| + (|θ * (f t).2.1| + |γ * (f t).2.2|) :=
              (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ ≤ |α| * ‖f‖ + (|θ| * ‖f‖ + |γ| * ‖f‖) := by
          rw [abs_mul, abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg α))
            (add_le_add (mul_le_mul_of_nonneg_left hI (abs_nonneg θ))
              (mul_le_mul_of_nonneg_left hV (abs_nonneg γ)))
        _ = (|α| + |θ| + |γ|) * ‖f‖ := by ring

/-- Bounded-continuous-function realization of `T` on `ℝ →ᵇ (ℝ × ℝ × ℝ)`. -/
def ovtOpBCF (a γ θ c α D : ℝ) (hD : 0 < D) (hα : 0 < α)
    (f : ℝ →ᵇ ℝ × ℝ × ℝ) : ℝ →ᵇ ℝ × ℝ × ℝ :=
  let hαD : 0 < α / D := div_pos hα hD
  let u₁ := ODE.driftResolventBCF (-c / D) (α / D) hαD (ovtF1BCF α D f)
  let u₂ := ODE.driftResolventBCF (-c / D) (α / D) hαD (ovtF2BCF a α D f)
  let u₃ := ODE.driftResolventBCF (-c) α hα (ovtF3BCF γ θ α f)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ ↦ (u₁ ξ, u₂ ξ, u₃ ξ))
    (u₁.continuous.prodMk (u₂.continuous.prodMk u₃.continuous))
    (max ‖u₁‖ (max ‖u₂‖ ‖u₃‖)) fun ξ ↦
      norm_prod3_le
        (by rw [← Real.norm_eq_abs]; exact (u₁.norm_coe_le_norm ξ).trans (le_max_left _ _))
        (by rw [← Real.norm_eq_abs]
            exact (u₂.norm_coe_le_norm ξ).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (by rw [← Real.norm_eq_abs]
            exact (u₃.norm_coe_le_norm ξ).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem ovtOpBCF_apply (a γ θ c α D : ℝ) (hD : 0 < D) (hα : 0 < α)
    (f : ℝ →ᵇ ℝ × ℝ × ℝ) (ξ : ℝ) :
    ovtOpBCF a γ θ c α D hD hα f ξ =
      (ovtOp1 α c D (fun t ↦ (f t).1) (fun t ↦ (f t).2.1) (fun t ↦ (f t).2.2) ξ,
       ovtOp2 a α c D (fun t ↦ (f t).1) (fun t ↦ (f t).2.1) (fun t ↦ (f t).2.2) ξ,
       ovtOp3 γ θ α c (fun t ↦ (f t).2.1) (fun t ↦ (f t).2.2) ξ) := by
  rfl

/-- Total operator `T : ovtSpace μ → ovtSpace μ`, agreeing with `(ovtOp1, ovtOp2, ovtOp3)` on all
bounded curves in `χ` (in particular on `ovtGamma` and `ovtGammaTilde`). -/
def ovtOp (a γ θ c α D μ : ℝ) (hD : 0 < D) (hα : 0 < α) (hμ : 0 ≤ μ)
    (Φ : ovtSpace μ) : ovtSpace μ :=
  by
    classical
    exact if h : BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖) then
      let f : ℝ →ᵇ ℝ × ℝ × ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup Φ Φ.continuous_toFun
          (Classical.choose h) fun t ↦ Classical.choose_spec h ⟨t, rfl⟩
      let g := ovtOpBCF a γ θ c α D hD hα f
      mkBoundedOvtSpace hμ g g.continuous ‖g‖ fun t ↦ g.norm_coe_le_norm t
    else 0

theorem ovtOp_apply_of_bdd {a γ θ c α D μ : ℝ} (hD : 0 < D) (hα : 0 < α) (hμ : 0 ≤ μ)
    {Φ : ovtSpace μ} (hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖)) (ξ : ℝ) :
    ovtOp a γ θ c α D μ hD hα hμ Φ ξ =
      (ovtOp1 α c D (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ,
       ovtOp2 a α c D (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ,
       ovtOp3 γ θ α c (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ) := by
  classical
  rw [ovtOp]
  split_ifs
  rfl

/-! ### 2.5 Refutation of `T : Γ → Γ` (`main.tex:1733-1739`) -/

/-- Source discrepancy (`main.tex:1733-1739`): `T : Γ → Γ` fails at `(0, Ī, V̄) ∈ Γ`, where for
large `ξ` we have `T₂[(0, Ī, V̄)](ξ) > 1 = Ī(ξ)` whenever `a * γ < θ`. -/
theorem ovtOp_gamma_not_invariant {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ))
    (hκ0 : 0 < κ) (hκ1 : κ < min 1 (lowerB2 D a (speedCurve D a γ θ (ρ + ε)) ρ ε /
      upperA2 D a (speedCurve D a γ θ ρ) ρ))
    (hκ_A2 : κ * upperA2 D a (speedCurve D a γ θ ρ) ρ ≤ 1) (hκ_θγ : κ ≤ θ / γ)
    (hα : alphaMin a γ θ ≤ α) (hμ : 0 ≤ μ) :
    let c := speedCurve D a γ θ ρ
    ∃ Φ ∈ ovtGamma D a γ θ ρ ε κ μ,
      ovtOp a γ θ c α D μ hD (lt_of_lt_of_le (alphaMin_pos hγ (lt_trans (mul_pos ha hγ) hθ)) hα)
        hμ Φ ∉ ovtGamma D a γ θ ρ ε κ μ := by
  intro c
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ hθ0) hα
  have hα_a : a ≤ α := (le_alphaMin_a a γ θ).trans hα
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hf : Continuous fun ξ : ℝ ↦ ((0 : ℝ), upperI D a c ρ ξ, upperV γ θ ρ ξ) :=
    continuous_const.prodMk ((continuous_upperI D a c ρ).prodMk (continuous_upperV γ θ ρ))
  let Φ₀ : ovtSpace μ := mkBoundedOvtSpace hμ
    (fun ξ ↦ (0, upperI D a c ρ ξ, upperV γ θ ρ ξ)) hf (max 1 (θ / γ)) fun ξ ↦ by
    refine norm_prod3_le ?_ ?_ ?_
    · rw [abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · rw [abs_of_nonneg (upperI_pos hA2 ξ).le]
      exact (upperI_le_one D a c ρ ξ).trans (le_max_left _ _)
    · rw [abs_of_nonneg (upperV_pos hγ hθ0 ρ ξ).le]
      exact (upperV_le_div γ θ ρ ξ).trans (le_max_right _ _)
  have hΦ₀ : Φ₀ ∈ ovtGamma D a γ θ ρ ε κ μ := fun ξ ↦ by
    have hB0 : lowerB ξ ≤ (0 : ℝ) := by rw [lowerB_apply]
    have hB1 : (0 : ℝ) ≤ upperB D a c ρ ξ := (upperB_pos (upperA1_pos hD ha hγ hθ hρ) ξ).le
    have hI := lowerI_le_upperI hD ha hγ hθ hρ hε hκ0 hκ1 hκ_A2 ξ
    have hV := lowerV_le_upperV hγ hθ0 hρ.1 hε.1 hκ0 (lt_of_lt_of_le hκ1 (min_le_left _ _))
      hκ_θγ ξ
    exact ⟨hB0, hB1, hI, le_rfl, hV, le_rfl⟩
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖Φ₀ t‖) := ovtGamma_bddAbove_norm hΦ₀
  have hαD : 0 < α / D := div_pos hα_pos hD
  have hlim : Tendsto (fun L : ℝ ↦ ∫ r in -L..L, ODE.driftGreenKernel (-c / D) (α / D) r)
      atTop (𝓝 (D / α)) := by
    have hker := ODE.integrable_driftGreenKernel (v := -c / D) hαD
    have hint := ODE.integral_driftGreenKernel (v := -c / D) hαD
    rw [inv_div] at hint
    rw [← hint]
    exact MeasureTheory.intervalIntegral_tendsto_integral hker tendsto_neg_atTop_atBot tendsto_id
  set A₀ : ℝ := (α + θ / γ - a) / D
  have hA₀_gt : 1 < (α + θ / γ - a) / α := by
    have hsub : 0 < θ / γ - a := sub_pos.mpr ((lt_div_iff₀ hγ).mpr hθ)
    rw [one_lt_div hα_pos]
    linarith
  have hlim_prod : Tendsto (fun L : ℝ ↦ A₀ * ∫ r in -L..L, ODE.driftGreenKernel (-c / D) (α / D) r)
      atTop (𝓝 ((α + θ / γ - a) / α)) := by
    have hmul : A₀ * (D / α) = (α + θ / γ - a) / α := by
      dsimp only [A₀]; field_simp [hD.ne', hα_pos.ne']
    rw [← hmul]
    exact hlim.const_mul A₀
  obtain ⟨L, hL0, hL_gt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim_prod.eventually (Ioi_mem_nhds hA₀_gt))).exists
  set ξ : ℝ := max (upperXi2 D a c ρ) (upperXi3 γ θ ρ + L) + 1
  have hξ_ge2 : upperXi2 D a c ρ ≤ ξ := (le_max_left _ _).trans (by linarith)
  have hIbar_eq : upperI D a c ρ ξ = 1 := upperI_eq_one_of_ge hA2 hρ.1 hξ_ge2
  let hfn : ℝ → ℝ := fun t ↦ ovtF2 a α (Φ₀ t).1 (Φ₀ t).2.1 (Φ₀ t).2.2 / D
  have hfn_eq : ∀ t : ℝ, hfn t = ((α - a) * upperI D a c ρ t + upperV γ θ ρ t) / D := fun t ↦ by
    dsimp only [hfn, Φ₀, mkBoundedOvtSpace]
    rw [Dynamics.ExpWeightedMap.mkOfBound_apply, ovtF2_def, ovtSmallF2_def]
    ring
  have hfn_nn : ∀ t : ℝ, 0 ≤ hfn t := fun t ↦ by
    rw [hfn_eq t]
    have h1 := mul_nonneg (sub_nonneg.mpr hα_a) (upperI_pos hA2 t).le
    have h2 := (upperV_pos hγ hθ0 ρ t).le
    exact div_nonneg (add_nonneg h1 h2) hD.le
  have hfn_const : ∀ t ∈ Icc (ξ - L) (ξ + L), hfn t = A₀ := fun t ht ↦ by
    have ht3 : upperXi3 γ θ ρ ≤ t := by
      have : upperXi3 γ θ ρ + L ≤ ξ := (le_max_right _ _).trans (by linarith)
      linarith [ht.1]
    have ht2 : upperXi2 D a c ρ ≤ t := (upperXi2_lt_upperXi3 hD ha hγ hθ hρ).le.trans ht3
    rw [hfn_eq t, upperI_eq_one_of_ge hA2 hρ.1 ht2, upperV_eq_const_of_ge hγ hθ0 hρ.1 ht3]
    dsimp only [A₀]; ring
  have hfn_bdd : ∃ M : ℝ, ∀ t : ℝ, |hfn t| ≤ M := by
    refine ⟨((α - a) + θ / γ) / D, fun t ↦ ?_⟩
    rw [abs_of_nonneg (hfn_nn t), hfn_eq t]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h1 : (α - a) * upperI D a c ρ t ≤ (α - a) * 1 :=
      mul_le_mul_of_nonneg_left (upperI_le_one D a c ρ t) (sub_nonneg.mpr hα_a)
    have h2 : upperV γ θ ρ t ≤ θ / γ := upperV_le_div γ θ ρ t
    linarith
  obtain ⟨M, hM⟩ := hfn_bdd
  have hcont_hfn : Continuous hfn := by
    have : hfn = fun t ↦ ((α - a) * upperI D a c ρ t + upperV γ θ ρ t) / D := funext hfn_eq
    rw [this]
    exact (((continuous_const.mul (continuous_upperI D a c ρ)).add
      (continuous_upperV γ θ ρ)).div_const D)
  have hint_all : Integrable (fun t : ℝ ↦ ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t) :=
    ODE.integrable_driftGreenKernel_mul_of_bound hαD hcont_hfn.aestronglyMeasurable hM ξ
  have hT2_ge : A₀ * (∫ r in -L..L, ODE.driftGreenKernel (-c / D) (α / D) r) ≤
      ovtOp2 a α c D (fun t ↦ (Φ₀ t).1) (fun t ↦ (Φ₀ t).2.1) (fun t ↦ (Φ₀ t).2.2) ξ := by
    have hge0 : ∀ t : ℝ, 0 ≤ ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t := fun t ↦
      mul_nonneg (ODE.driftGreenKernel_nonneg _ _ _) (hfn_nn t)
    have hle_set : (∫ t in Icc (ξ - L) (ξ + L),
          ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t) ≤
        ∫ t : ℝ, ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t :=
      MeasureTheory.setIntegral_le_integral hint_all (ae_of_all _ hge0)
    have hsub_le : ξ - L ≤ ξ + L := by linarith
    have hIcc_eq : (∫ t in Icc (ξ - L) (ξ + L),
          ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t) =
        ∫ t in (ξ - L)..(ξ + L), ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsub_le]
    have hcongr : Set.EqOn (fun t ↦ ODE.driftGreenKernel (-c / D) (α / D) (ξ - t) * hfn t)
        (fun t ↦ A₀ * ODE.driftGreenKernel (-c / D) (α / D) (ξ - t)) (uIcc (ξ - L) (ξ + L)) :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hsub_le] at ht
        dsimp only; rw [hfn_const t ht, mul_comm]
    have hinterval : (∫ t in (ξ - L)..(ξ + L),
          A₀ * ODE.driftGreenKernel (-c / D) (α / D) (ξ - t)) =
        A₀ * ∫ r in -L..L, ODE.driftGreenKernel (-c / D) (α / D) r := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun r ↦ ODE.driftGreenKernel (-c / D) (α / D) r) ξ]
      rw [show ξ - (ξ + L) = -L by ring, show ξ - (ξ - L) = L by ring]
    rw [ovtOp2_def, ODE.driftResolvent_apply, ← hinterval,
      intervalIntegral.integral_congr hcongr.symm, ← hIcc_eq]
    exact hle_set
  refine ⟨Φ₀, hΦ₀, fun hmem ↦ ?_⟩
  have hle_Ibar := ((mem_ovtGamma_iff.mp hmem) ξ).2.2.2.1
  rw [ovtOp_apply_of_bdd hD hα_pos hμ hbdd ξ, hIbar_eq] at hle_Ibar
  linarith [hL_gt, hT2_ge]

/-- Concrete witness refuting `T : Γ → Γ` (`main.tex:1733-1739`) at `(D, a, γ, θ) = (1, 1, 1, 2)`
and `α = alphaMin 1 1 2 = 4`. -/
theorem ovtOp_gamma_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * 1 < 2 ∧
    ∃ ρ ∈ Ioo 0 (admissibleRhoBar 1 1 1 2),
      admissibleSpeedBar 1 1 1 2 < speedCurve 1 1 1 2 ρ ∧
      ∃ ε ∈ Ioo 0 (min (admissibleRhoBar 1 1 1 2 - ρ) ρ),
        speedCurve 1 1 1 2 (ρ + ε) < speedCurve 1 1 1 2 ρ ∧
        ∃ κ ∈ Ioo 0 (min 1 (lowerB2 1 1 (speedCurve 1 1 1 2 (ρ + ε)) ρ ε /
            upperA2 1 1 (speedCurve 1 1 1 2 ρ) ρ)),
          κ * upperA2 1 1 (speedCurve 1 1 1 2 ρ) ρ ≤ 1 ∧ κ ≤ (2 : ℝ) / 1 ∧
          ∃ (μ : ℝ) (hμ : 0 < μ),
            μ < ODE.driftDecayRate (-(speedCurve 1 1 1 2 ρ) / 1) (alphaMin 1 1 2 / 1) ∧
            μ < ODE.driftDecayRate (-(speedCurve 1 1 1 2 ρ)) (alphaMin 1 1 2) ∧
            ∃ Φ ∈ ovtGamma 1 1 1 2 ρ ε κ μ,
              ovtOp 1 1 2 (speedCurve 1 1 1 2 ρ) (alphaMin 1 1 2) 1 μ
                zero_lt_one (alphaMin_pos zero_lt_one (by norm_num)) hμ.le Φ ∉
                ovtGamma 1 1 1 2 ρ ε κ μ := by
  have hD : (0 : ℝ) < 1 := zero_lt_one
  have hθ : (1 : ℝ) * 1 < 2 := by norm_num
  have hc : admissibleSpeedBar 1 1 1 2 < admissibleSpeedBar 1 1 1 2 + 1 := by linarith
  obtain ⟨ρ, hρ, hceq, hgt⟩ := exists_rho_eps_of_gt_admissibleSpeedBar hD hD hD hθ hc
  have hc_gt : admissibleSpeedBar 1 1 1 2 < speedCurve 1 1 1 2 ρ := by linarith
  set ε : ℝ := min ((admissibleRhoBar 1 1 1 2 - ρ) / 2) (ρ / 2)
  have hε : ε ∈ Ioo 0 (min (admissibleRhoBar 1 1 1 2 - ρ) ρ) :=
    ⟨lt_min (half_pos (sub_pos.mpr hρ.2)) (half_pos hρ.1),
      lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hρ.2)))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ.1))⟩
  have hε_adm : ε ∈ Ioo 0 (admissibleRhoBar 1 1 1 2 - ρ) :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hc_lt : speedCurve 1 1 1 2 (ρ + ε) < speedCurve 1 1 1 2 ρ := by
    linarith [(hgt ε hε_adm).2, hceq]
  obtain ⟨κ, hκ0, hκ1, hκ_A2, hκ_θγ, _⟩ := exists_tight_kappa hD hD hD hθ hρ hε hc_lt
  set c := speedCurve 1 1 1 2 ρ; set α := alphaMin 1 1 2
  set r₁ := ODE.driftDecayRate (-c / 1) (α / 1); set r₃ := ODE.driftDecayRate (-c) α
  have hα_pos : 0 < α := alphaMin_pos hD (by norm_num)
  have hr : 0 < min r₁ r₃ :=
    lt_min (ODE.driftDecayRate_pos (by positivity)) (ODE.driftDecayRate_pos hα_pos)
  refine ⟨hD, hD, hD, hθ, ρ, hρ, hc_gt, ε, hε, hc_lt, κ, ⟨hκ0, hκ1⟩, hκ_A2, hκ_θγ,
    min r₁ r₃ / 2, half_pos hr, (half_lt_self hr).trans_le (min_le_left _ _),
    (half_lt_self hr).trans_le (min_le_right _ _), ?_⟩
  exact ovtOp_gamma_not_invariant hD hD hD hθ hρ hε_adm hκ0 hκ1 hκ_A2 hκ_θγ le_rfl
    (half_pos hr).le

/-! ### 3. Repaired Invariance `T : Γ̃ → Γ̃` -/

theorem mapsTo_ovtOp_ovtGammaTilde {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hρ : ρ ∈ Ioo 0 (admissibleRhoBar D a γ θ))
    (hε : ε ∈ Ioo 0 (min (admissibleRhoBar D a γ θ - ρ) ρ))
    (hc_lt : speedCurve D a γ θ (ρ + ε) < speedCurve D a γ θ ρ)
    (hκ0 : 0 < κ) (hκ1 : κ < min 1 (lowerB2 D a (speedCurve D a γ θ (ρ + ε)) ρ ε /
      upperA2 D a (speedCurve D a γ θ ρ) ρ))
    (hκ_A2 : κ * upperA2 D a (speedCurve D a γ θ ρ) ρ ≤ 1) (hκ_θγ : κ ≤ θ / γ)
    (hR_bound : upperA1 D a (speedCurve D a γ θ ρ) ρ * Real.exp (ρ * lowerXi3 ε κ) ≤
      lowerRatioR D a (speedCurve D a γ θ ρ) (speedCurve D a γ θ (ρ + ε)) ρ ε - 1)
    (hα : alphaMin a γ θ ≤ α) (hμ : 0 ≤ μ) :
    let c := speedCurve D a γ θ ρ
    MapsTo (ovtOp a γ θ c α D μ hD (lt_of_lt_of_le (alphaMin_pos hγ
      (lt_trans (mul_pos ha hγ) hθ)) hα) hμ)
      (ovtGammaTilde D a γ θ ρ ε κ μ) (ovtGammaTilde D a γ θ ρ ε κ μ) := by
  intro c Φ hΦ
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ hθ0) hα
  have hαD : 0 < α / D := div_pos hα_pos hD
  have hα_γ : γ ≤ α := (le_alphaMin_gamma a γ θ).trans hα
  have hα_a : a ≤ α := (le_alphaMin_a a γ θ).trans hα
  have hα_θγ : 2 + θ / γ ≤ α := (two_add_div_le_alphaMin a γ θ).trans hα
  have hα_ge1 : 1 ≤ α := by
    have : (0 : ℝ) < θ / γ := div_pos hθ0 hγ
    linarith
  have hα_ge_θγ : θ / γ ≤ α := by linarith
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖) := ovtGamma_bddAbove_norm hΦ.1
  let f : ℝ →ᵇ ℝ × ℝ × ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Φ Φ.continuous_toFun
      (Classical.choose hbdd) fun t ↦ Classical.choose_spec hbdd ⟨t, rfl⟩
  let h₁ := ovtF1BCF α D f
  let h₂ := ovtF2BCF a α D f
  let h₃ := ovtF3BCF γ θ α f
  have hT_eq : ∀ ξ : ℝ, ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ =
      (ODE.driftResolventBCF (-c / D) (α / D) hαD h₁ ξ,
       ODE.driftResolventBCF (-c / D) (α / D) hαD h₂ ξ,
       ODE.driftResolventBCF (-c) α hα_pos h₃ ξ) := fun ξ ↦ by
    rw [ovtOp_apply_of_bdd hD hα_pos hμ hbdd ξ]
    rfl
  set c_eps := speedCurve D a γ θ (ρ + ε)
  have hε_adm : ε ∈ Ioo 0 (admissibleRhoBar D a γ θ - ρ) :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hρε : ρ + ε ∈ Ioo 0 (admissibleRhoBar D a γ θ) :=
    ⟨by linarith [hρ.1, hε.1], by linarith [hε_adm.2]⟩
  have hA1 := upperA1_pos hD ha hγ hθ hρ
  have hA2 := upperA2_pos hD ha hγ hθ hρ
  have hB2 := lowerB2_pos hD ha hγ hθ hρε
  obtain ⟨huB, huI, huV⟩ := upper_condition_lemma hD ha hγ hθ hρ
  obtain ⟨hlB, hlI, hlV⟩ := lower_condition_lemma hD ha hγ hθ hρ hε_adm hc_lt hκ0
  have hlI_sharp := lower_condition_I_sharp hD ha hγ hθ hρ hε hc_lt hκ0 hR_bound
  have hB1_le : ∀ ξ : ℝ, 0 ≤ (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).1 := fun ξ ↦ by
    rw [hT_eq ξ]
    have h0 : (0 : ℝ) = ODE.driftResolventBCF (-c / D) (α / D) hαD 0 ξ := by simp
    rw [h0]
    refine ODE.driftResolventBCF_mono hαD (fun t ↦ ?_) ξ
    obtain ⟨hB0, hB1, hI0, _, hV0, _⟩ := ovtGamma_bounds hΦ.1 t
    change 0 ≤ ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D
    exact div_nonneg (ovtF1_nonneg hα_ge1 hB0 hB1 hI0 hV0) hD.le
  have hT2_le_T1 : ∀ ξ : ℝ, (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).2.1 ≤
      (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).1 := fun ξ ↦ by
    rw [hT_eq ξ]
    refine ODE.driftResolventBCF_mono hαD (fun t ↦ ?_) ξ
    obtain ⟨hB0, _, hI0, _, _, _⟩ := ovtGamma_bounds hΦ.1 t
    have hIB := hΦ.2 t
    have hdiff := ovtF1_sub_ovtF2_eq a α (Φ t).1 (Φ t).2.1 (Φ t).2.2
    have hpos1 : 0 ≤ (α - 1 + (Φ t).1) * ((Φ t).1 - (Φ t).2.1) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hIB)
    have hpos2 : 0 ≤ a * (Φ t).2.1 := mul_nonneg ha.le hI0
    have hle : ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 ≤
        ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 := by linarith
    change ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D ≤
      ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D
    exact div_le_div_of_nonneg_right hle hD.le
  have hT1_le_Bbar : ∀ ξ : ℝ,
      (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).1 ≤ upperB D a c ρ ξ := fun ξ ↦ by
    rw [hT_eq ξ]
    have hbddB : BddBelow (Set.range (upperB D a c ρ)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (upperB_pos hA1 t).le⟩
    refine ODE.driftResolventBCF_le_of_piecewise hαD h₁ {upperXi1 D a c ρ}
      (continuous_upperB D a c ρ) hbddB (fun x hxF ↦ ?_) (fun z hzF _ ↦ ?_) ξ
    · have hne : x ≠ upperXi1 D a c ρ := by simpa using hxF
      have hp := (upperB_piecewise_props hA1 hρ.1).1 x hne
      refine ⟨hp.1, hp.2, fun _ ↦ ?_⟩
      obtain ⟨hB0, _, _, _, _, _⟩ := ovtGamma_bounds hΦ.1 x
      have hm := (mem_ovtGamma_iff.mp hΦ.1) x
      have hF1_mono : ovtF1 α (Φ x).1 (Φ x).2.1 (Φ x).2.2 ≤
          ovtF1 α (upperB D a c ρ x) (upperI D a c ρ x) (upperV γ θ ρ x) :=
        ovtF1_mono_of_le hα_θγ hB0 hm.2.1 (upperB_le_one D a c ρ x)
          hm.2.2.2.1 (upperI_le_one D a c ρ x) hm.2.2.2.2.2 (upperV_le_div γ θ ρ x)
      have h_ineq : ovtF1 α (Φ x).1 (Φ x).2.1 (Φ x).2.2 ≤
          α * upperB D a c ρ x + c * deriv (upperB D a c ρ) x -
            D * deriv (deriv (upperB D a c ρ)) x := by
        have huBx := huB x hne
        simp only [ovtF1_def] at hF1_mono ⊢
        linarith
      have h1x : h₁ x = ovtF1 α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D := rfl
      rw [h1x, ODE.driftEllipticOp_apply]
      calc
        ovtF1 α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D
            ≤ (α * upperB D a c ρ x + c * deriv (upperB D a c ρ) x -
                D * deriv (deriv (upperB D a c ρ)) x) / D :=
              div_le_div_of_nonneg_right h_ineq hD.le
        _ = -deriv (deriv (upperB D a c ρ)) x -
              (-c / D) * deriv (upperB D a c ρ) x + (α / D) * upperB D a c ρ x := by
            field_simp [hD.ne']; ring
    · have hz : z = upperXi1 D a c ρ := by simpa using hzF
      subst hz
      have hp := (upperB_piecewise_props hA1 hρ.1).2
      exact ⟨ρ, 0, hp.1, hp.2, Or.inl hρ.1⟩
  have hT2_le_Ibar : ∀ ξ : ℝ,
      (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).2.1 ≤ upperI D a c ρ ξ := fun ξ ↦ by
    rw [hT_eq ξ]
    have hbddI : BddBelow (Set.range (upperI D a c ρ)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (upperI_pos hA2 t).le⟩
    refine ODE.driftResolventBCF_le_of_piecewise hαD h₂ {upperXi2 D a c ρ}
      (continuous_upperI D a c ρ) hbddI (fun x hxF ↦ ?_) (fun z hzF _ ↦ ?_) ξ
    · have hne : x ≠ upperXi2 D a c ρ := by simpa using hxF
      have hp := (upperI_piecewise_props hA2 hρ.1).1 x hne
      refine ⟨hp.1, hp.2, fun _ ↦ ?_⟩
      obtain ⟨hB0, _, hI0, hI1, hV0, hV1⟩ := ovtGamma_bounds hΦ.1 x
      have hm := (mem_ovtGamma_iff.mp hΦ.1) x
      have h_ineq : ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 ≤
          α * upperI D a c ρ x + c * deriv (upperI D a c ρ) x -
            D * deriv (deriv (upperI D a c ρ)) x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hx3 : x ≤ upperXi3 γ θ ρ := hlt.le.trans (upperXi2_lt_upperXi3 hD ha hγ hθ hρ).le
          have hI_eq : upperI D a c ρ x = upperA2 D a c ρ * Real.exp (ρ * x) :=
            upperI_eq_exp_of_le hA2 hρ.1 hlt.le
          have hV_eq : upperV γ θ ρ x = Real.exp (ρ * x) :=
            upperV_eq_exp_of_le hγ hθ0 hρ.1 hx3
          have hd1_eq : deriv (upperI D a c ρ) x = ρ * upperA2 D a c ρ * Real.exp (ρ * x) := by
            have hev : upperI D a c ρ =ᶠ[𝓝 x] fun t ↦ upperA2 D a c ρ * Real.exp (ρ * t) := by
              filter_upwards [Iio_mem_nhds hlt] with t ht
              exact upperI_eq_exp_of_le hA2 hρ.1 ht.le
            have hd1 : HasDerivAt (fun t ↦ upperA2 D a c ρ * Real.exp (ρ * t))
                (ρ * upperA2 D a c ρ * Real.exp (ρ * x)) x := by
              refine (((hasDerivAt_id x).const_mul ρ).exp.const_mul
                (upperA2 D a c ρ)).congr_deriv ?_
              dsimp only [id_eq]; ring
            exact (hd1.congr_of_eventuallyEq hev).deriv
          have hd2_eq : deriv (deriv (upperI D a c ρ)) x =
              ρ ^ 2 * upperA2 D a c ρ * Real.exp (ρ * x) := by
            have hdeq : deriv (upperI D a c ρ) =ᶠ[𝓝 x]
                fun t ↦ ρ * upperA2 D a c ρ * Real.exp (ρ * t) := by
              filter_upwards [Iio_mem_nhds hlt] with t ht
              have hevt : upperI D a c ρ =ᶠ[𝓝 t] fun s ↦ upperA2 D a c ρ * Real.exp (ρ * s) := by
                filter_upwards [Iio_mem_nhds ht] with s hs
                exact upperI_eq_exp_of_le hA2 hρ.1 hs.le
              have hd1 : HasDerivAt (fun s ↦ upperA2 D a c ρ * Real.exp (ρ * s))
                  (ρ * upperA2 D a c ρ * Real.exp (ρ * t)) t := by
                refine (((hasDerivAt_id t).const_mul ρ).exp.const_mul
                  (upperA2 D a c ρ)).congr_deriv ?_
                dsimp only [id_eq]; ring
              exact (hd1.congr_of_eventuallyEq hevt).deriv
            have hd2 : HasDerivAt (fun t ↦ ρ * upperA2 D a c ρ * Real.exp (ρ * t))
                (ρ ^ 2 * upperA2 D a c ρ * Real.exp (ρ * x)) x := by
              refine (((hasDerivAt_id x).const_mul ρ).exp.const_mul
                (ρ * upperA2 D a c ρ)).congr_deriv ?_
              dsimp only [id_eq]; ring
            exact (hd2.congr_of_eventuallyEq hdeq).deriv
          have h1 := (adm_bounds_of_lt_bar hD ha hγ hθ hρ).1
          change 0 < c * ρ + a - D * ρ ^ 2 at h1
          have hA2_eq : (c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ = 1 := by
            rw [upperA2_def, one_div, mul_inv_cancel₀ h1.ne']
          have hlin : (α - a) * upperI D a c ρ x + upperV γ θ ρ x =
              α * upperI D a c ρ x + c * deriv (upperI D a c ρ) x -
                D * deriv (deriv (upperI D a c ρ)) x := by
            rw [hI_eq, hV_eq, hd1_eq, hd2_eq]
            calc
              (α - a) * (upperA2 D a c ρ * Real.exp (ρ * x)) + Real.exp (ρ * x)
                  = (α - a) * (upperA2 D a c ρ * Real.exp (ρ * x)) +
                      ((c * ρ + a - D * ρ ^ 2) * upperA2 D a c ρ) * Real.exp (ρ * x) := by
                    rw [hA2_eq, one_mul]
              _ = α * (upperA2 D a c ρ * Real.exp (ρ * x)) +
                    c * (ρ * upperA2 D a c ρ * Real.exp (ρ * x)) -
                    D * (ρ ^ 2 * upperA2 D a c ρ * Real.exp (ρ * x)) := by ring
          have hF2_le := ovtF2_le_of_le hα_a hB0 hm.2.2.2.1 hV0 hm.2.2.2.2.2
          linarith
        · have hev : upperI D a c ρ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with t ht
            exact upperI_eq_one_of_ge hA2 hρ.1 ht.le
          have hd1_eq : deriv (upperI D a c ρ) x = 0 :=
            ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev).deriv
          have hdeq : deriv (upperI D a c ρ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with t ht
            have hevt : upperI D a c ρ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds ht] with s hs
              exact upperI_eq_one_of_ge hA2 hρ.1 hs.le
            exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hevt).deriv
          have hd2_eq : deriv (deriv (upperI D a c ρ)) x = 0 :=
            ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hdeq).deriv
          have hI_eq : upperI D a c ρ x = 1 := upperI_eq_one_of_ge hA2 hρ.1 hgt.le
          have hF2_le := ovtF2_le_alpha_of_le ha.le hα_ge_θγ (hΦ.2 x) hI0 hI1 hV0 hV1
          rw [hI_eq, hd1_eq, hd2_eq]
          linarith
      have h2x : h₂ x = ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D := rfl
      rw [h2x, ODE.driftEllipticOp_apply]
      calc
        ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D
            ≤ (α * upperI D a c ρ x + c * deriv (upperI D a c ρ) x -
                D * deriv (deriv (upperI D a c ρ)) x) / D :=
              div_le_div_of_nonneg_right h_ineq hD.le
        _ = -deriv (deriv (upperI D a c ρ)) x -
              (-c / D) * deriv (upperI D a c ρ) x + (α / D) * upperI D a c ρ x := by
            field_simp [hD.ne']; ring
    · have hz : z = upperXi2 D a c ρ := by simpa using hzF
      subst hz
      have hp := (upperI_piecewise_props hA2 hρ.1).2
      exact ⟨ρ, 0, hp.1, hp.2, Or.inl hρ.1⟩
  have hT3_le_Vbar : ∀ ξ : ℝ,
      (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).2.2 ≤ upperV γ θ ρ ξ := fun ξ ↦ by
    rw [hT_eq ξ]
    have hbddV : BddBelow (Set.range (upperV γ θ ρ)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (upperV_pos hγ hθ0 ρ t).le⟩
    refine ODE.driftResolventBCF_le_of_piecewise hα_pos h₃ {upperXi3 γ θ ρ}
      (continuous_upperV γ θ ρ) hbddV (fun x hxF ↦ ?_) (fun z hzF _ ↦ ?_) ξ
    · have hne : x ≠ upperXi3 γ θ ρ := by simpa using hxF
      have hp := (upperV_piecewise_props hγ hθ0 hρ.1).1 x hne
      refine ⟨hp.1, hp.2, fun _ ↦ ?_⟩
      have hm := (mem_ovtGamma_iff.mp hΦ.1) x
      have hF3_mono : ovtF3 γ θ α (Φ x).2.1 (Φ x).2.2 ≤
          ovtF3 γ θ α (upperI D a c ρ x) (upperV γ θ ρ x) :=
        ovtF3_mono hα_γ hθ0.le hm.2.2.2.1 hm.2.2.2.2.2
      have huVx := huV x hne
      have h3x : h₃ x = ovtF3 γ θ α (Φ x).2.1 (Φ x).2.2 := rfl
      rw [h3x, ODE.driftEllipticOp_apply]
      simp only [ovtF3_def] at hF3_mono ⊢
      linarith
    · have hz : z = upperXi3 γ θ ρ := by simpa using hzF
      subst hz
      have hp := (upperV_piecewise_props hγ hθ0 hρ.1).2
      exact ⟨ρ * (θ / γ), 0, hp.1, hp.2, Or.inl (mul_pos hρ.1 (div_pos hθ0 hγ))⟩
  have hIunder_le_T2 : ∀ ξ : ℝ,
      lowerI D a c c_eps ρ ε κ ξ ≤ (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).2.1 := fun ξ ↦ by
    rw [hT_eq ξ]
    have hbddI : BddAbove (Set.range (lowerI D a c c_eps ρ ε κ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hle := lowerI_le_upperI hD ha hγ hθ hρ hε_adm hκ0 hκ1 hκ_A2 t
      exact hle.trans (upperI_le_one D a (speedCurve D a γ θ ρ) ρ t)
    refine ODE.le_driftResolventBCF_of_piecewise hαD h₂ {lowerXi2 D a c c_eps ρ ε κ}
      (continuous_lowerI D a c c_eps ρ ε κ) hbddI (fun x hxF ↦ ?_) (fun z hzF _ ↦ ?_) ξ
    · have hne : x ≠ lowerXi2 D a c c_eps ρ ε κ := by simpa using hxF
      have hp := (lowerI_piecewise_props hA2 hB2 hε.1 hκ0).1 x hne
      refine ⟨hp.1, hp.2, fun _ ↦ ?_⟩
      have hm := (mem_ovtGamma_iff.mp hΦ.1) x
      have hVu0 : 0 ≤ lowerV ρ ε κ x := lowerV_nonneg ρ ε κ x
      have hF2_ge := ovtF2_ge_of_le hα_a hm.2.1 (upperB_le_one D a c ρ x)
        hm.2.2.1 hVu0 hm.2.2.2.2.1
      have hlIs := hlI_sharp x hne
      have h_ineq : α * lowerI D a c c_eps ρ ε κ x +
            c * deriv (lowerI D a c c_eps ρ ε κ) x -
            D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) x ≤
          ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 := by
        linarith
      have h2x : h₂ x = ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D := rfl
      rw [h2x, ODE.driftEllipticOp_apply]
      calc
        -deriv (deriv (lowerI D a c c_eps ρ ε κ)) x -
            (-c / D) * deriv (lowerI D a c c_eps ρ ε κ) x +
            (α / D) * lowerI D a c c_eps ρ ε κ x
            = (α * lowerI D a c c_eps ρ ε κ x + c * deriv (lowerI D a c c_eps ρ ε κ) x -
                D * deriv (deriv (lowerI D a c c_eps ρ ε κ)) x) / D := by
              field_simp [hD.ne']; ring
        _ ≤ ovtF2 a α (Φ x).1 (Φ x).2.1 (Φ x).2.2 / D :=
            div_le_div_of_nonneg_right h_ineq hD.le
    · have hz : z = lowerXi2 D a c c_eps ρ ε κ := by simpa using hzF
      subst hz
      obtain ⟨dL, hdL, hpL, hpR⟩ := (lowerI_piecewise_props hA2 hB2 hε.1 hκ0).2
      exact ⟨dL, 0, hpL, hpR, Or.inl hdL⟩
  have hVunder_le_T3 : ∀ ξ : ℝ,
      lowerV ρ ε κ ξ ≤ (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).2.2 := fun ξ ↦ by
    rw [hT_eq ξ]
    have hbddV : BddAbove (Set.range (lowerV ρ ε κ)) :=
      ⟨θ / γ, by rintro _ ⟨t, rfl⟩; exact (lowerV_le_upperV hγ hθ0 hρ.1 hε.1 hκ0
        (lt_of_lt_of_le hκ1 (min_le_left _ _)) hκ_θγ t).trans (upperV_le_div γ θ ρ t)⟩
    refine ODE.le_driftResolventBCF_of_piecewise hα_pos h₃ {lowerXi3 ε κ}
      (continuous_lowerV ρ ε κ) hbddV (fun x hxF ↦ ?_) (fun z hzF _ ↦ ?_) ξ
    · have hne : x ≠ lowerXi3 ε κ := by simpa using hxF
      have hp := (lowerV_piecewise_props (ρ := ρ) hε.1 hκ0).1 x hne
      refine ⟨hp.1, hp.2, fun _ ↦ ?_⟩
      have hm := (mem_ovtGamma_iff.mp hΦ.1) x
      have hF3_ge := ovtF3_mono hα_γ hθ0.le hm.2.2.1 hm.2.2.2.2.1
      have hlVx := hlV x hne
      have h3x : h₃ x = ovtF3 γ θ α (Φ x).2.1 (Φ x).2.2 := rfl
      rw [h3x, ODE.driftEllipticOp_apply]
      simp only [ovtF3_def] at hF3_ge ⊢
      linarith
    · have hz : z = lowerXi3 ε κ := by simpa using hzF
      subst hz
      obtain ⟨dL, hdL, hpL, hpR⟩ := (lowerV_piecewise_props (ρ := ρ) hε.1 hκ0).2
      exact ⟨dL, 0, hpL, hpR, Or.inl hdL⟩
  refine ⟨fun ξ ↦ ?_, hT2_le_T1⟩
  have hB0 : lowerB ξ ≤ (ovtOp a γ θ c α D μ hD hα_pos hμ Φ ξ).1 := by
    rw [lowerB_apply]; exact hB1_le ξ
  exact ⟨hB0, hT1_le_Bbar ξ, hIunder_le_T2 ξ, hT2_le_Ibar ξ, hVunder_le_T3 ξ, hT3_le_Vbar ξ⟩

/-! ### 4. Weighted Continuity and Precompactness -/

private lemma weighted_driftResolventBCF_le_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ0 : 0 ≤ μ) (hμ : μ < ODE.driftDecayRate v α) {h : ℝ →ᵇ ℝ}
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    Real.exp (-μ * |x|) * |ODE.driftResolventBCF v α hα h x| ≤
      C * ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|) := by
  have hC : 0 ≤ C := by
    have h0 := hbdd 0
    simpa using (abs_nonneg (h 0)).trans h0
  have hint_ker : Integrable (fun t : ℝ ↦
      ODE.driftGreenKernel v α (x - t) * Real.exp (μ * |x - t|)) :=
    (ODE.integrable_driftGreenKernel_mul_exp_abs hμ).comp_sub_left x
  have hint_dom : Integrable (fun t : ℝ ↦
      (C * Real.exp (μ * |x|)) *
        (ODE.driftGreenKernel v α (x - t) * Real.exp (μ * |x - t|))) :=
    hint_ker.const_mul _
  have hint_h : Integrable (fun t : ℝ ↦ ODE.driftGreenKernel v α (x - t) * h t) :=
    ODE.integrable_driftGreenKernel_mul_of_bound hα h.continuous.aestronglyMeasurable
      (fun t ↦ h.norm_coe_le_norm t) x
  have htri : ∀ t : ℝ, |t| ≤ |x| + |x - t| := fun t ↦ by
    calc |t| = |x - (x - t)| := by ring_nf
      _ ≤ |x| + |x - t| := abs_sub x (x - t)
  have hle : (∫ t : ℝ, ‖ODE.driftGreenKernel v α (x - t) * h t‖) ≤
      ∫ t : ℝ, (C * Real.exp (μ * |x|)) *
        (ODE.driftGreenKernel v α (x - t) * Real.exp (μ * |x - t|)) := by
    refine integral_mono hint_h.norm hint_dom fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ODE.driftGreenKernel_nonneg v α (x - t))]
    have hexp : |h t| ≤ C * Real.exp (μ * |x|) * Real.exp (μ * |x - t|) := by
      calc
        |h t| ≤ C * Real.exp (μ * |t|) := hbdd t
        _ ≤ C * Real.exp (μ * |x| + μ * |x - t|) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          have := mul_le_mul_of_nonneg_left (htri t) hμ0
          linarith
        _ = C * Real.exp (μ * |x|) * Real.exp (μ * |x - t|) := by rw [Real.exp_add, mul_assoc]
    calc
      ODE.driftGreenKernel v α (x - t) * |h t|
          ≤ ODE.driftGreenKernel v α (x - t) *
              (C * Real.exp (μ * |x|) * Real.exp (μ * |x - t|)) :=
        mul_le_mul_of_nonneg_left hexp (ODE.driftGreenKernel_nonneg v α (x - t))
      _ = (C * Real.exp (μ * |x|)) *
            (ODE.driftGreenKernel v α (x - t) * Real.exp (μ * |x - t|)) := by ring
  have habs : |ODE.driftResolventBCF v α hα h x| ≤
      C * Real.exp (μ * |x|) * ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|) := by
    rw [ODE.driftResolventBCF_apply, ODE.driftResolvent_apply]
    calc
      |∫ t : ℝ, ODE.driftGreenKernel v α (x - t) * h t|
          ≤ ∫ t : ℝ, ‖ODE.driftGreenKernel v α (x - t) * h t‖ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : ℝ ↦ ODE.driftGreenKernel v α (x - t) * h t)
      _ ≤ ∫ t : ℝ, (C * Real.exp (μ * |x|)) *
            (ODE.driftGreenKernel v α (x - t) * Real.exp (μ * |x - t|)) := hle
      _ = C * Real.exp (μ * |x|) *
            ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun r ↦ ODE.driftGreenKernel v α r * Real.exp (μ * |r|)) volume x]
  calc
    Real.exp (-μ * |x|) * |ODE.driftResolventBCF v α hα h x|
        ≤ Real.exp (-μ * |x|) *
            (C * Real.exp (μ * |x|) * ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|)) :=
      mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    _ = C * ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|) := by
      have hid : Real.exp (-μ * |x|) * Real.exp (μ * |x|) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [show Real.exp (-μ * |x|) * (C * Real.exp (μ * |x|) *
            ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|)) =
          C * (Real.exp (-μ * |x|) * Real.exp (μ * |x|)) *
            ∫ r : ℝ, ODE.driftGreenKernel v α r * Real.exp (μ * |r|) by ring, hid, mul_one]

/-- Continuity of `T` as a map `Γ → χ` with respect to `‖·‖_μ` (Lemma 4.2,
`main.tex:1865-1959`) for sufficiently small `μ`, namely
`0 < μ < min (driftDecayRate (-c/D) (α/D)) (driftDecayRate (-c) α)`, without assuming `I ≤ B`. -/
theorem continuousOn_ovtOp_ovtGamma {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hα : alphaMin a γ θ ≤ α) (hμ0 : 0 < μ)
    (hμ1 : μ < ODE.driftDecayRate (-speedCurve D a γ θ ρ / D) (α / D))
    (hμ2 : μ < ODE.driftDecayRate (-speedCurve D a γ θ ρ) α) :
    let c := speedCurve D a γ θ ρ
    let hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ (lt_trans (mul_pos ha hγ) hθ)) hα
    ContinuousOn (ovtOp a γ θ c α D μ hD hα_pos hμ0.le) (ovtGamma D a γ θ ρ ε κ μ) := by
  intro c hα_pos
  have hαD : 0 < α / D := div_pos hα_pos hD
  set I₁ := ∫ r : ℝ, ODE.driftGreenKernel (-c / D) (α / D) r * Real.exp (μ * |r|)
  set I₃ := ∫ r : ℝ, ODE.driftGreenKernel (-c) α r * Real.exp (μ * |r|)
  have hI1_nn : 0 ≤ I₁ :=
    integral_nonneg fun r ↦ mul_nonneg (ODE.driftGreenKernel_nonneg _ _ r) (Real.exp_pos _).le
  have hI3_nn : 0 ≤ I₃ :=
    integral_nonneg fun r ↦ mul_nonneg (ODE.driftGreenKernel_nonneg _ _ r) (Real.exp_pos _).le
  set K₁ : ℝ := (|α - 1| + 3 + θ / γ + 2) / D
  set K₂ : ℝ := (|α - a| + 1 + θ / γ) / D
  set K₃ : ℝ := |α - γ| + |θ|
  set L : ℝ := max (K₁ * I₁) (max (K₂ * I₁) (K₃ * I₃))
  have hθγ_nn : 0 ≤ θ / γ := div_nonneg (lt_trans (mul_pos ha hγ) hθ).le hγ.le
  have hK1_nn : 0 ≤ K₁ := div_nonneg (by positivity) hD.le
  have hK2_nn : 0 ≤ K₂ := div_nonneg (by positivity) hD.le
  have hK3_nn : 0 ≤ K₃ := by positivity
  have hL_nn : 0 ≤ L := le_max_of_le_left (mul_nonneg hK1_nn hI1_nn)
  set K : ℝ≥0 := ⟨L, hL_nn⟩
  refine (LipschitzOnWith.continuousOn (K := K) ?_)
  intro Φ hΦ Ψ hΨ
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    show (K : ℝ) = L from rfl, ← ENNReal.ofReal_mul hL_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbddΦ : BddAbove (Set.range fun t : ℝ ↦ ‖Φ t‖) := ovtGamma_bddAbove_norm hΦ
  have hbddΨ : BddAbove (Set.range fun t : ℝ ↦ ‖Ψ t‖) := ovtGamma_bddAbove_norm hΨ
  let fΦ : ℝ →ᵇ ℝ × ℝ × ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Φ Φ.continuous_toFun
      (Classical.choose hbddΦ) fun t ↦ Classical.choose_spec hbddΦ ⟨t, rfl⟩
  let fΨ : ℝ →ᵇ ℝ × ℝ × ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Ψ Ψ.continuous_toFun
      (Classical.choose hbddΨ) fun t ↦ Classical.choose_spec hbddΨ ⟨t, rfl⟩
  have hdiff_comp : ∀ t : ℝ,
      |(Φ t).1 - (Ψ t).1| ≤ Real.exp (μ * |t|) * dist Φ Ψ ∧
      |(Φ t).2.1 - (Ψ t).2.1| ≤ Real.exp (μ * |t|) * dist Φ Ψ ∧
      |(Φ t).2.2 - (Ψ t).2.2| ≤ Real.exp (μ * |t|) * dist Φ Ψ := fun t ↦ by
    have hd : dist (Φ t) (Ψ t) ≤ Real.exp (μ * |t|) * dist Φ Ψ :=
      Dynamics.ExpWeightedMap.dist_apply_le_exp_mul_dist Φ Ψ t
    have hnorm : dist (Φ t) (Ψ t) =
        max |(Φ t).1 - (Ψ t).1| (max |(Φ t).2.1 - (Ψ t).2.1| |(Φ t).2.2 - (Ψ t).2.2|) := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [hnorm] at hd
    exact ⟨(le_max_left _ _).trans hd,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hd,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hd⟩
  have hF1_bdd : ∀ t : ℝ, |(ovtF1BCF α D fΦ - ovtF1BCF α D fΨ) t| ≤
      (K₁ * dist Φ Ψ) * Real.exp (μ * |t|) := fun t ↦ by
    obtain ⟨d1, d2, d3⟩ := hdiff_comp t
    obtain ⟨hB0, hB1, _, _, _, _⟩ := ovtGamma_bounds hΦ t
    obtain ⟨hB0', hB1', hI0', hI1', hV0', hV1'⟩ := ovtGamma_bounds hΨ t
    have heq : ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 -
          ovtF1 α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2 =
        ((Φ t).1 - (Ψ t).1) * (α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1 - (Ψ t).2.2) +
          ((Φ t).2.1 - (Ψ t).2.1) * (1 - (Φ t).1) +
          ((Φ t).2.2 - (Ψ t).2.2) * (1 - (Φ t).1) := by
      rw [ovtF1_def, ovtF1_def, ovtSmallF1_def, ovtSmallF1_def]; ring
    have hc1 : |α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1 - (Ψ t).2.2| ≤ |α - 1| + 3 + θ / γ := by
      have htri : |α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1 - (Ψ t).2.2| ≤
          |α - 1| + |(Φ t).1| + |(Ψ t).1| + |(Ψ t).2.1| + |(Ψ t).2.2| := by
        linarith [abs_sub (α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1) (Ψ t).2.2,
          abs_sub (α - 1 + (Φ t).1 + (Ψ t).1) (Ψ t).2.1,
          abs_add_le (α - 1 + (Φ t).1) (Ψ t).1,
          abs_add_le (α - 1) (Φ t).1]
      rw [abs_of_nonneg hB0, abs_of_nonneg hB0', abs_of_nonneg hI0', abs_of_nonneg hV0'] at htri
      linarith
    have hc2 : |1 - (Φ t).1| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hB1)]
      linarith
    rw [FunLike.coe_sub, Pi.sub_apply]
    change |ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D -
        ovtF1 α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2 / D| ≤ (K₁ * dist Φ Ψ) * Real.exp (μ * |t|)
    rw [← sub_div, abs_div, abs_of_pos hD]
    have hnum : |ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 -
        ovtF1 α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2| ≤
        (|α - 1| + 3 + θ / γ + 2) * (Real.exp (μ * |t|) * dist Φ Ψ) := by
      rw [heq]
      have htri := (abs_add_le
          (((Φ t).1 - (Ψ t).1) * (α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1 - (Ψ t).2.2) +
            ((Φ t).2.1 - (Ψ t).2.1) * (1 - (Φ t).1))
          (((Φ t).2.2 - (Ψ t).2.2) * (1 - (Φ t).1))).trans
        (add_le_add
          (abs_add_le
            (((Φ t).1 - (Ψ t).1) * (α - 1 + (Φ t).1 + (Ψ t).1 - (Ψ t).2.1 - (Ψ t).2.2))
            (((Φ t).2.1 - (Ψ t).2.1) * (1 - (Φ t).1)))
          le_rfl)
      rw [abs_mul, abs_mul, abs_mul] at htri
      have hsum := add_le_add (add_le_add (mul_le_mul d1 hc1 (abs_nonneg _) (by positivity))
        (mul_le_mul d2 hc2 (abs_nonneg _) (by positivity)))
        (mul_le_mul d3 hc2 (abs_nonneg _) (by positivity))
      exact htri.trans (hsum.trans_eq (by ring))
    exact (div_le_div_of_nonneg_right hnum hD.le).trans_eq (by dsimp only [K₁]; ring)
  have hF2_bdd : ∀ t : ℝ, |(ovtF2BCF a α D fΦ - ovtF2BCF a α D fΨ) t| ≤
      (K₂ * dist Φ Ψ) * Real.exp (μ * |t|) := fun t ↦ by
    obtain ⟨d1, d2, d3⟩ := hdiff_comp t
    obtain ⟨hB0, hB1, _, _, _, _⟩ := ovtGamma_bounds hΦ t
    obtain ⟨_, _, _, _, hV0', hV1'⟩ := ovtGamma_bounds hΨ t
    have heq : ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 -
          ovtF2 a α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2 =
        (α - a) * ((Φ t).2.1 - (Ψ t).2.1) + (1 - (Φ t).1) * ((Φ t).2.2 - (Ψ t).2.2) -
          ((Φ t).1 - (Ψ t).1) * (Ψ t).2.2 := by
      rw [ovtF2_def, ovtF2_def, ovtSmallF2_def, ovtSmallF2_def]; ring
    have hc2 : |1 - (Φ t).1| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hB1)]; linarith
    have hc3 : |(Ψ t).2.2| ≤ θ / γ := by rw [abs_of_nonneg hV0']; exact hV1'
    rw [FunLike.coe_sub, Pi.sub_apply]
    change |ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D -
        ovtF2 a α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2 / D| ≤ (K₂ * dist Φ Ψ) * Real.exp (μ * |t|)
    rw [← sub_div, abs_div, abs_of_pos hD]
    have hnum : |ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 -
        ovtF2 a α (Ψ t).1 (Ψ t).2.1 (Ψ t).2.2| ≤
        (|α - a| + 1 + θ / γ) * (Real.exp (μ * |t|) * dist Φ Ψ) := by
      rw [heq]
      have htri := (abs_sub
          ((α - a) * ((Φ t).2.1 - (Ψ t).2.1) + (1 - (Φ t).1) * ((Φ t).2.2 - (Ψ t).2.2))
          (((Φ t).1 - (Ψ t).1) * (Ψ t).2.2)).trans
        (add_le_add
          (abs_add_le
            ((α - a) * ((Φ t).2.1 - (Ψ t).2.1))
            ((1 - (Φ t).1) * ((Φ t).2.2 - (Ψ t).2.2)))
          le_rfl)
      rw [abs_mul, abs_mul, abs_mul] at htri
      have hsum := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left d2 (abs_nonneg (α - a)))
        (mul_le_mul hc2 d3 (abs_nonneg _) zero_le_one))
        (mul_le_mul d1 hc3 (abs_nonneg _) (by positivity))
      exact htri.trans (hsum.trans_eq (by ring))
    exact (div_le_div_of_nonneg_right hnum hD.le).trans_eq (by dsimp only [K₂]; ring)
  have hF3_bdd : ∀ t : ℝ, |(ovtF3BCF γ θ α fΦ - ovtF3BCF γ θ α fΨ) t| ≤
      (K₃ * dist Φ Ψ) * Real.exp (μ * |t|) := fun t ↦ by
    obtain ⟨_, d2, d3⟩ := hdiff_comp t
    have heq : ovtF3 γ θ α (Φ t).2.1 (Φ t).2.2 -
          ovtF3 γ θ α (Ψ t).2.1 (Ψ t).2.2 =
        (α - γ) * ((Φ t).2.2 - (Ψ t).2.2) + θ * ((Φ t).2.1 - (Ψ t).2.1) := by
      rw [ovtF3_def, ovtF3_def, ovtSmallF3_def, ovtSmallF3_def]; ring
    rw [FunLike.coe_sub, Pi.sub_apply]
    change |ovtF3 γ θ α (Φ t).2.1 (Φ t).2.2 - ovtF3 γ θ α (Ψ t).2.1 (Ψ t).2.2| ≤
        (K₃ * dist Φ Ψ) * Real.exp (μ * |t|)
    rw [heq]
    have htri := abs_add_le ((α - γ) * ((Φ t).2.2 - (Ψ t).2.2)) (θ * ((Φ t).2.1 - (Ψ t).2.1))
    rw [abs_mul, abs_mul] at htri
    calc
      |(α - γ) * ((Φ t).2.2 - (Ψ t).2.2) + θ * ((Φ t).2.1 - (Ψ t).2.1)|
          ≤ |α - γ| * |(Φ t).2.2 - (Ψ t).2.2| + |θ| * |(Φ t).2.1 - (Ψ t).2.1| := htri
      _ ≤ |α - γ| * (Real.exp (μ * |t|) * dist Φ Ψ) +
            |θ| * (Real.exp (μ * |t|) * dist Φ Ψ) :=
          add_le_add (mul_le_mul_of_nonneg_left d3 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left d2 (abs_nonneg _))
      _ = (K₃ * dist Φ Ψ) * Real.exp (μ * |t|) := by dsimp only [K₃]; ring
  rw [dist_eq_norm, Dynamics.ExpWeightedMap.norm_le]
  intro ξ
  have hTΦ :=
    ovtOp_apply_of_bdd (a := a) (γ := γ) (θ := θ) (c := c) hD hα_pos hμ0.le hbddΦ ξ
  have hTΨ :=
    ovtOp_apply_of_bdd (a := a) (γ := γ) (θ := θ) (c := c) hD hα_pos hμ0.le hbddΨ ξ
  have hb1 : Real.exp (-μ * |ξ|) * |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).1 -
      (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).1| ≤ L * dist Φ Ψ := by
    rw [hTΦ, hTΨ, show
        ovtOp1 α c D (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ -
          ovtOp1 α c D (fun t ↦ (Ψ t).1) (fun t ↦ (Ψ t).2.1) (fun t ↦ (Ψ t).2.2) ξ =
        ODE.driftResolventBCF (-c / D) (α / D) hαD (ovtF1BCF α D fΦ - ovtF1BCF α D fΨ) ξ by
      rw [ODE.driftResolventBCF_sub]; rfl]
    exact ((weighted_driftResolventBCF_le_of_abs_le_exp hαD hμ0.le hμ1 hF1_bdd ξ).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hb2 : Real.exp (-μ * |ξ|) * |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).2.1 -
      (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).2.1| ≤ L * dist Φ Ψ := by
    rw [hTΦ, hTΨ, show
        ovtOp2 a α c D (fun t ↦ (Φ t).1) (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ -
          ovtOp2 a α c D (fun t ↦ (Ψ t).1) (fun t ↦ (Ψ t).2.1) (fun t ↦ (Ψ t).2.2) ξ =
        ODE.driftResolventBCF (-c / D) (α / D) hαD (ovtF2BCF a α D fΦ - ovtF2BCF a α D fΨ) ξ by
      rw [ODE.driftResolventBCF_sub]; rfl]
    exact ((weighted_driftResolventBCF_le_of_abs_le_exp hαD hμ0.le hμ1 hF2_bdd ξ).trans_eq
      (by ring)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  have hb3 : Real.exp (-μ * |ξ|) * |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).2.2 -
      (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).2.2| ≤ L * dist Φ Ψ := by
    rw [hTΦ, hTΨ, show
        ovtOp3 γ θ α c (fun t ↦ (Φ t).2.1) (fun t ↦ (Φ t).2.2) ξ -
          ovtOp3 γ θ α c (fun t ↦ (Ψ t).2.1) (fun t ↦ (Ψ t).2.2) ξ =
        ODE.driftResolventBCF (-c) α hα_pos (ovtF3BCF γ θ α fΦ - ovtF3BCF γ θ α fΨ) ξ by
      rw [ODE.driftResolventBCF_sub]; rfl]
    exact ((weighted_driftResolventBCF_le_of_abs_le_exp hα_pos hμ0.le hμ2 hF3_bdd ξ).trans_eq
      (by ring)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
  rw [Dynamics.ExpWeightedMap.sub_apply,
    show ‖ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ -
          ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ‖ =
        max |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).1 -
            (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).1|
          (max |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).2.1 -
              (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).2.1|
            |(ovtOp a γ θ c α D μ hD hα_pos hμ0.le Φ ξ).2.2 -
              (ovtOp a γ θ c α D μ hD hα_pos hμ0.le Ψ ξ).2.2|) from rfl,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le hb1 (max_le hb2 hb3)

/-- Continuity of `T` on the invariant subset `Γ̃` with respect to `‖·‖_μ` (Lemma 4.2,
`main.tex:1865-1959`, restricted to `Γ̃` since `T : Γ → Γ` fails by `ovtOp_gamma_not_invariant`),
deduced from `continuousOn_ovtOp_ovtGamma`. -/
theorem continuousOn_ovtOp_ovtGammaTilde {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hα : alphaMin a γ θ ≤ α) (hμ0 : 0 < μ)
    (hμ1 : μ < ODE.driftDecayRate (-speedCurve D a γ θ ρ / D) (α / D))
    (hμ2 : μ < ODE.driftDecayRate (-speedCurve D a γ θ ρ) α) :
    let c := speedCurve D a γ θ ρ
    let hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ (lt_trans (mul_pos ha hγ) hθ)) hα
    ContinuousOn (ovtOp a γ θ c α D μ hD hα_pos hμ0.le) (ovtGammaTilde D a γ θ ρ ε κ μ) :=
  (continuousOn_ovtOp_ovtGamma hD ha hγ hθ hα hμ0 hμ1 hμ2).mono fun _ h ↦ h.1

private lemma abs_expWeight_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    |ODE.expWeight μ x - ODE.expWeight μ y| ≤ μ * |x - y| := by
  rw [ODE.expWeight_apply, ODE.expWeight_apply]
  wlog hle : |x| ≤ |y| generalizing x y
  · rw [abs_sub_comm (Real.exp _), abs_sub_comm x y]
    exact this y x (le_of_not_ge hle)
  have hsub : 0 ≤ |y| - |x| := sub_nonneg.mpr hle
  have hexp_ge : 1 - μ * (|y| - |x|) ≤ Real.exp (-(μ * (|y| - |x|))) := by
    linarith [Real.add_one_le_exp (-(μ * (|y| - |x|)))]
  have hexp_le1 : Real.exp (-μ * |x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg x))
  have hprod : Real.exp (-μ * |x|) * Real.exp (-(μ * (|y| - |x|))) = Real.exp (-μ * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hid : Real.exp (-μ * |x|) - Real.exp (-μ * |y|) =
      Real.exp (-μ * |x|) * (1 - Real.exp (-(μ * (|y| - |x|)))) := by
    linarith [hprod]
  have hnonneg : 0 ≤ Real.exp (-μ * |x|) - Real.exp (-μ * |y|) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  rw [abs_of_nonneg hnonneg, hid]
  calc
    Real.exp (-μ * |x|) * (1 - Real.exp (-(μ * (|y| - |x|))))
        ≤ 1 * (μ * (|y| - |x|)) := mul_le_mul hexp_le1 (by linarith)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ hsub))))
          zero_le_one
    _ = μ * (|(|x| - |y|)|) := by rw [one_mul, ← abs_of_nonneg hsub, abs_sub_comm]
    _ ≤ μ * |x - y| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hμ

private lemma isCompact_closure_weighted_driftResolvent_image {v α μ B M : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (H : Set (ℝ →ᵇ ℝ)) (hH : ∀ h ∈ H, ∀ t : ℝ, |h t| ≤ M) :
    IsCompact (closure { g : ℝ →ᵇ ℝ | ∃ h ∈ H,
      ∀ x : ℝ, g x = ODE.expWeight μ x * ODE.driftResolventBCF v α hα h x }) := by
  set Bnd : ℝ := max (M / α) B
  have hBnd : 0 ≤ Bnd := le_max_of_le_right hB
  set L₀ : ℝ := (2 / ODE.driftGap v α) * M
  have hL0 : 0 ≤ L₀ := mul_nonneg (div_nonneg zero_le_two (ODE.driftGap_nonneg v α)) hM
  set L : ℝ := L₀ + μ * Bnd
  have hL : 0 ≤ L := add_nonneg hL0 (mul_nonneg hμ.le hBnd)
  refine ODE.isCompact_closure_of_expDecay_of_lipschitz _ hμ (M := Bnd) (L := ⟨L, hL⟩)
    (fun g hg x ↦ ?_) (fun g hg ↦ ?_)
  · rcases hg with ⟨h, hh, hgeq⟩
    rw [hgeq x, abs_mul, abs_of_pos (ODE.expWeight_pos μ x), mul_comm]
    have hu : |ODE.driftResolventBCF v α hα h x| ≤ M / α := by
      rw [ODE.driftResolventBCF_apply]
      exact ODE.abs_driftResolvent_le_of_bound hα h.continuous.aestronglyMeasurable (hH h hh) x
    exact mul_le_mul_of_nonneg_right (hu.trans (le_max_left _ _)) (ODE.expWeight_pos μ x).le
  · rcases hg with ⟨h, hh, hgeq⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, hgeq x, hgeq y]
    have hu_bd : ∀ z : ℝ, |ODE.driftResolventBCF v α hα h z| ≤ Bnd := fun z ↦ by
      rw [ODE.driftResolventBCF_apply]
      exact (ODE.abs_driftResolvent_le_of_bound hα h.continuous.aestronglyMeasurable
        (hH h hh) z).trans (le_max_left _ _)
    have hnorm_h : ‖h‖ ≤ M := (BoundedContinuousFunction.norm_le hM).mpr fun t ↦ by
      simpa [Real.norm_eq_abs] using hH h hh t
    have hlip_u : dist (ODE.driftResolventBCF v α hα h x)
        (ODE.driftResolventBCF v α hα h y) ≤ L₀ * |x - y| := by
      have hl := (ODE.lipschitzWith_driftResolventBCF_apply v α hα h).dist_le_mul x y
      have hL_le : (2 / ODE.driftGap v α) * ‖h‖ ≤ L₀ :=
        mul_le_mul_of_nonneg_left hnorm_h (div_nonneg zero_le_two (ODE.driftGap_nonneg v α))
      exact hl.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)
    have hlip_w : |ODE.expWeight μ x - ODE.expWeight μ y| ≤ μ * |x - y| :=
      abs_expWeight_sub_le hμ.le x y
    have hid : ODE.expWeight μ x * ODE.driftResolventBCF v α hα h x -
          ODE.expWeight μ y * ODE.driftResolventBCF v α hα h y =
        ODE.expWeight μ x * (ODE.driftResolventBCF v α hα h x -
            ODE.driftResolventBCF v α hα h y) +
          (ODE.expWeight μ x - ODE.expWeight μ y) * ODE.driftResolventBCF v α hα h y := by ring
    rw [hid]
    calc
      |ODE.expWeight μ x * (ODE.driftResolventBCF v α hα h x -
            ODE.driftResolventBCF v α hα h y) +
          (ODE.expWeight μ x - ODE.expWeight μ y) * ODE.driftResolventBCF v α hα h y|
          ≤ ODE.expWeight μ x * |ODE.driftResolventBCF v α hα h x -
              ODE.driftResolventBCF v α hα h y| +
            |ODE.expWeight μ x - ODE.expWeight μ y| * |ODE.driftResolventBCF v α hα h y| := by
        have := abs_add_le
          (ODE.expWeight μ x * (ODE.driftResolventBCF v α hα h x -
            ODE.driftResolventBCF v α hα h y))
          ((ODE.expWeight μ x - ODE.expWeight μ y) * ODE.driftResolventBCF v α hα h y)
        rwa [abs_mul, abs_mul, abs_of_pos (ODE.expWeight_pos μ x)] at this
      _ ≤ 1 * (L₀ * |x - y|) + (μ * |x - y|) * Bnd :=
        add_le_add
          (mul_le_mul (ODE.expWeight_le_one hμ.le x)
            (by simpa [Real.dist_eq] using hlip_u) (abs_nonneg _) zero_le_one)
          (mul_le_mul hlip_w (hu_bd y) (abs_nonneg _) (mul_nonneg hμ.le (abs_nonneg _)))
      _ = L * |x - y| := by dsimp only [L]; ring

/-- Precompactness of `T(Γ)` in `χ` with respect to `‖·‖_μ` for any `μ > 0` (Lemma 4.3,
`main.tex:1961-2030`), proved as a map `Γ → χ` without assuming `I ≤ B`. -/
theorem isCompact_closure_ovtOp_ovtGamma_image {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hα : alphaMin a γ θ ≤ α) (hμ : 0 < μ) :
    let c := speedCurve D a γ θ ρ
    let hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ (lt_trans (mul_pos ha hγ) hθ)) hα
    IsCompact (closure (ovtOp a γ θ c α D μ hD hα_pos hμ.le '' ovtGamma D a γ θ ρ ε κ μ)) := by
  intro c hα_pos
  have hαD : 0 < α / D := div_pos hα_pos hD
  have hθ0 : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  let h_prod_equiv :
      ovtSpace μ ≃ₜ (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) :=
    let e1 := (Dynamics.ExpWeightedMap.prodLinearIsometryEquiv μ ℝ (ℝ × ℝ)).toHomeomorph
    let e2 := Homeomorph.prodCongr
      (Dynamics.ExpWeightedMap.toWeightedBCF μ ℝ).toHomeomorph
      ((Dynamics.ExpWeightedMap.prodLinearIsometryEquiv μ ℝ ℝ).toHomeomorph.trans
        (Homeomorph.prodCongr
          (Dynamics.ExpWeightedMap.toWeightedBCF μ ℝ).toHomeomorph
          (Dynamics.ExpWeightedMap.toWeightedBCF μ ℝ).toHomeomorph))
    e1.trans e2
  set M₁ : ℝ := (α + 3 + θ / γ) / D
  set M₂ : ℝ := (α + a + θ / γ) / D
  set M₃ : ℝ := (α + γ) * (θ / γ) + θ
  have hM1 : 0 ≤ M₁ := div_nonneg (by have : 0 ≤ θ / γ := div_nonneg hθ0.le hγ.le; positivity) hD.le
  have hM2 : 0 ≤ M₂ := div_nonneg (by have : 0 ≤ θ / γ := div_nonneg hθ0.le hγ.le; positivity) hD.le
  have hM3 : 0 ≤ M₃ := by have : 0 ≤ θ / γ := div_nonneg hθ0.le hγ.le; positivity
  let H₁ : Set (ℝ →ᵇ ℝ) := { h | ∀ t : ℝ, |h t| ≤ M₁ }
  let H₂ : Set (ℝ →ᵇ ℝ) := { h | ∀ t : ℝ, |h t| ≤ M₂ }
  let H₃ : Set (ℝ →ᵇ ℝ) := { h | ∀ t : ℝ, |h t| ≤ M₃ }
  let S₁ : Set (ℝ →ᵇ ℝ) := { g | ∃ h ∈ H₁,
    ∀ x : ℝ, g x = ODE.expWeight μ x * ODE.driftResolventBCF (-c / D) (α / D) hαD h x }
  let S₂ : Set (ℝ →ᵇ ℝ) := { g | ∃ h ∈ H₂,
    ∀ x : ℝ, g x = ODE.expWeight μ x * ODE.driftResolventBCF (-c / D) (α / D) hαD h x }
  let S₃ : Set (ℝ →ᵇ ℝ) := { g | ∃ h ∈ H₃,
    ∀ x : ℝ, g x = ODE.expWeight μ x * ODE.driftResolventBCF (-c) α hα_pos h x }
  have hK1 : IsCompact (closure S₁) :=
    isCompact_closure_weighted_driftResolvent_image hαD hμ le_rfl hM1 H₁ fun _ hh ↦ hh
  have hK2 : IsCompact (closure S₂) :=
    isCompact_closure_weighted_driftResolvent_image hαD hμ le_rfl hM2 H₂ fun _ hh ↦ hh
  have hK3 : IsCompact (closure S₃) :=
    isCompact_closure_weighted_driftResolvent_image hα_pos hμ le_rfl hM3 H₃ fun _ hh ↦ hh
  have hK_prod : IsCompact (closure S₁ ×ˢ closure S₂ ×ˢ closure S₃) :=
    hK1.prod (hK2.prod hK3)
  have hsub : h_prod_equiv ''
      (ovtOp a γ θ c α D μ hD hα_pos hμ.le '' ovtGamma D a γ θ ρ ε κ μ) ⊆
      S₁ ×ˢ S₂ ×ˢ S₃ := by
    rintro _ ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
    have hbdd := ovtGamma_bddAbove_norm hΦ
    let f : ℝ →ᵇ ℝ × ℝ × ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup Φ Φ.continuous_toFun
        (Classical.choose hbdd) fun t ↦ Classical.choose_spec hbdd ⟨t, rfl⟩
    have hf1 : ovtF1BCF α D f ∈ H₁ := fun t ↦ by
      obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := ovtGamma_bounds hΦ t
      change |ovtF1 α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D| ≤ M₁
      rw [abs_div, abs_of_pos hD, ovtF1_def, ovtSmallF1_def]
      refine div_le_div_of_nonneg_right ?_ hD.le
      have hid : α * (Φ t).1 +
            (-(Φ t).1 + (Φ t).1 ^ 2 - (Φ t).1 * (Φ t).2.1 - (Φ t).1 * (Φ t).2.2 +
              (Φ t).2.1 + (Φ t).2.2) =
          α * (Φ t).1 + (1 - (Φ t).1) * (-(Φ t).1 + (Φ t).2.1 + (Φ t).2.2) := by ring
      rw [hid]
      have h1 : |α * (Φ t).1| ≤ α := by
        rw [abs_mul, abs_of_pos hα_pos, abs_of_nonneg hB0]; nlinarith
      have h2 : |(1 - (Φ t).1) * (-(Φ t).1 + (Φ t).2.1 + (Φ t).2.2)| ≤ 2 + θ / γ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hB1)]
        have htri : |-(Φ t).1 + (Φ t).2.1 + (Φ t).2.2| ≤ 2 + θ / γ := by
          have h12 := abs_add_le (-(Φ t).1 + (Φ t).2.1) (Φ t).2.2
          have h01 := abs_add_le (-(Φ t).1) (Φ t).2.1
          rw [abs_neg, abs_of_nonneg hB0, abs_of_nonneg hI0] at h01
          rw [abs_of_nonneg hV0] at h12
          linarith
        exact (mul_le_mul (by linarith) htri (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (abs_add_le _ _).trans (by linarith)
    have hf2 : ovtF2BCF a α D f ∈ H₂ := fun t ↦ by
      obtain ⟨hB0, hB1, hI0, hI1, hV0, hV1⟩ := ovtGamma_bounds hΦ t
      change |ovtF2 a α (Φ t).1 (Φ t).2.1 (Φ t).2.2 / D| ≤ M₂
      rw [abs_div, abs_of_pos hD, ovtF2_def, ovtSmallF2_def]
      refine div_le_div_of_nonneg_right ?_ hD.le
      have h1B : |1 - (Φ t).1| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hB1)]; linarith
      have h1BV : |(1 - (Φ t).1) * (Φ t).2.2| ≤ θ / γ := by
        rw [abs_mul, abs_of_nonneg hV0]
        exact (mul_le_mul h1B hV1 hV0 zero_le_one).trans_eq (one_mul _)
      have hαI : |α * (Φ t).2.1| ≤ α := by
        rw [abs_mul, abs_of_pos hα_pos, abs_of_nonneg hI0]; nlinarith
      have haI : |-a * (Φ t).2.1| ≤ a := by
        rw [abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg hI0]; nlinarith
      have htri := (abs_add_le (α * (Φ t).2.1) (-a * (Φ t).2.1 + (1 - (Φ t).1) * (Φ t).2.2)).trans
        (add_le_add le_rfl (abs_add_le (-a * (Φ t).2.1) ((1 - (Φ t).1) * (Φ t).2.2)))
      exact htri.trans (by linarith)
    have hf3 : ovtF3BCF γ θ α f ∈ H₃ := fun t ↦ by
      obtain ⟨_, _, hI0, hI1, hV0, hV1⟩ := ovtGamma_bounds hΦ t
      change |ovtF3 γ θ α (Φ t).2.1 (Φ t).2.2| ≤ M₃
      rw [ovtF3_def, ovtSmallF3_def]
      have htri := (abs_add_le (α * (Φ t).2.2) (θ * (Φ t).2.1 - γ * (Φ t).2.2)).trans
        (add_le_add le_rfl (abs_sub (θ * (Φ t).2.1) (γ * (Φ t).2.2)))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hθ0, abs_of_pos hγ,
        abs_of_nonneg hI0, abs_of_nonneg hV0] at htri
      have hαV : α * (Φ t).2.2 ≤ α * (θ / γ) := mul_le_mul_of_nonneg_left hV1 hα_pos.le
      have hθI : θ * (Φ t).2.1 ≤ θ := by nlinarith
      have hγV : γ * (Φ t).2.2 ≤ γ * (θ / γ) := mul_le_mul_of_nonneg_left hV1 hγ.le
      dsimp only [M₃]
      exact htri.trans (by linarith)
    have h_prod_apply : ∀ (Ψ : ovtSpace μ) (x : ℝ),
        (h_prod_equiv Ψ).1 x = ODE.expWeight μ x * (Ψ x).1 ∧
        (h_prod_equiv Ψ).2.1 x = ODE.expWeight μ x * (Ψ x).2.1 ∧
        (h_prod_equiv Ψ).2.2 x = ODE.expWeight μ x * (Ψ x).2.2 := by
      intro Ψ x
      simp [h_prod_equiv, Dynamics.ExpWeightedMap.toWeightedBCF_apply, ODE.expWeight_apply,
        smul_eq_mul]
    refine ⟨⟨ovtF1BCF α D f, hf1, fun x ↦ ?_⟩,
      ⟨ovtF2BCF a α D f, hf2, fun x ↦ ?_⟩,
      ⟨ovtF3BCF γ θ α f, hf3, fun x ↦ ?_⟩⟩
    · rw [(h_prod_apply _ x).1, ovtOp_apply_of_bdd hD hα_pos hμ.le hbdd x]; rfl
    · rw [(h_prod_apply _ x).2.1, ovtOp_apply_of_bdd hD hα_pos hμ.le hbdd x]; rfl
    · rw [(h_prod_apply _ x).2.2, ovtOp_apply_of_bdd hD hα_pos hμ.le hbdd x]; rfl
  have hcl_sub : closure (h_prod_equiv ''
      (ovtOp a γ θ c α D μ hD hα_pos hμ.le '' ovtGamma D a γ θ ρ ε κ μ)) ⊆
      closure S₁ ×ˢ closure S₂ ×ˢ closure S₃ :=
    (closure_mono hsub).trans (by rw [closure_prod_eq, closure_prod_eq])
  have hK_img : IsCompact (closure (h_prod_equiv ''
      (ovtOp a γ θ c α D μ hD hα_pos hμ.le '' ovtGamma D a γ θ ρ ε κ μ))) :=
    hK_prod.of_isClosed_subset isClosed_closure hcl_sub
  rw [← Homeomorph.image_closure] at hK_img
  exact (h_prod_equiv.isCompact_image).mp hK_img

/-- Precompactness of `T(Γ̃)` in `χ` with respect to `‖·‖_μ` (Lemma 4.3,
`main.tex:1961-2030`, restricted to the invariant subset `Γ̃` since `T : Γ → Γ` fails by
`ovtOp_gamma_not_invariant`), deduced from `isCompact_closure_ovtOp_ovtGamma_image`. -/
theorem isCompact_closure_ovtOp_image {D a γ θ ρ ε κ α μ : ℝ} (hD : 0 < D) (ha : 0 < a)
    (hγ : 0 < γ) (hθ : a * γ < θ) (hα : alphaMin a γ θ ≤ α) (hμ : 0 < μ) :
    let c := speedCurve D a γ θ ρ
    let hα_pos : 0 < α := lt_of_lt_of_le (alphaMin_pos hγ (lt_trans (mul_pos ha hγ) hθ)) hα
    IsCompact (closure (ovtOp a γ θ c α D μ hD hα_pos hμ.le '' ovtGammaTilde D a γ θ ρ ε κ μ)) :=
  (isCompact_closure_ovtOp_ovtGamma_image hD ha hγ hθ hα hμ).of_isClosed_subset
    isClosed_closure (closure_mono (Set.image_mono fun _ h ↦ h.1))

end Papers.arxiv_2601_02568

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_19068.AprioriCheck
public import Papers.arxiv_2604_19068.LogNormTube
public import Papers.arxiv_2604_19068.Scaffold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor Tube Enclosures and Direct Method Combination

Formalization of Section 4 of *Taylor Tube Method for Validated IVP* (also re-exporting
`AprioriCheck` and `Scaffold`):

1. **Taylor Tube Enclosures** (`taylorTubeRadius`, `taylorTubeFullSet`,
   `taylorTube_endEnclosure`, `taylorTube_fullEnclosure`, Theorem 1):
   for an admissible triple `(E₀, h, F₁)` with `E₀ = Metric.closedBall q₀ r₀`, step size
   `0 < hbar ≤ min h (hTaylor p h Mbar μbar δ)`, logarithmic-norm bound `μbar` on `F₁`, and
   derivative bound `Mbar ≥ ‖f^{[p+1]}(F₁)‖`:
   * (a) `Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)` is an
     end-enclosure of `(E₀, h)`;
   * (b) `taylorCurve f p q₀ hbar '' Set.Icc 0 h + IntervalBox.centered 0 r` with
     `r = δ + max r₀ (r₀ * Real.exp (μbar * h))` is a full-enclosure of `(E₀, h)`.
2. **Direct Method and Combined Enclosures** (`directPoint`, `directPointError`,
   `directRangeError`, `directEnclosure`, `directFullEnclosure`, Section 4,
   `combinedEndEnclosure`, `combinedTermwiseBoxEndEnclosure`, `combinedFullEnclosure`):
   Nedialkov–Jackson–Corliss Taylor-series enclosure formula with Jacobian
   range term, soundness inclusions (`endSet_subset_directEnclosure`,
   `imageSet_subset_directFullEnclosure`), hybrid intersection enclosure `E₁(h)` combining the
   Direct Method with the Taylor Tube, soundness of the literal termwise `IntervalBox` formula for
   `0 < h ≤ hbar` (`combinedTermwiseBoxEndEnclosure_isEndEnclosure`), and counterexample showing
   unsoundness of the literal `p = k - 1` termwise formula when `h > hbar`
   (`literalTermwiseEndEnclosure_not_isEndEnclosure_of_gt`).

## Main declarations

* `Papers.«arxiv-2604.19068».taylorTubeRadius`, `Papers.«arxiv-2604.19068».taylorTubeFullSet`,
  `Papers.«arxiv-2604.19068».taylorTube_endEnclosure`,
  `Papers.«arxiv-2604.19068».taylorTube_fullEnclosure`.
* `Papers.«arxiv-2604.19068».directPoint`, `Papers.«arxiv-2604.19068».directPointError`,
  `Papers.«arxiv-2604.19068».directRangeError`, `Papers.«arxiv-2604.19068».directEnclosure`,
  `Papers.«arxiv-2604.19068».directFullEnclosure`,
  `Papers.«arxiv-2604.19068».endSet_subset_directEnclosure`,
  `Papers.«arxiv-2604.19068».imageSet_subset_directFullEnclosure`.
* `Papers.«arxiv-2604.19068».combinedEndEnclosure`,
  `Papers.«arxiv-2604.19068».combinedTermwiseBoxEndEnclosure`,
  `Papers.«arxiv-2604.19068».combinedFullEnclosure`,
  `Papers.«arxiv-2604.19068».combinedEndEnclosure_isEndEnclosure`,
  `Papers.«arxiv-2604.19068».combinedTermwiseBoxEndEnclosure_isEndEnclosure`,
  `Papers.«arxiv-2604.19068».literalTermwiseEndEnclosure_not_isEndEnclosure_of_gt`,
  `Papers.«arxiv-2604.19068».combinedFullEnclosure_isFullEnclosure`.

## Source correspondence

* `inc/4-algo.tex` (`Section 4: Refining End- and Full-Enclosures
  with Taylor Tubes`, Direct Method, Theorem 1, combined enclosure `E₁(h)`) ->
  `directEnclosure`, `taylorTube_endEnclosure`, `taylorTube_fullEnclosure`,
  `combinedEndEnclosure`, `combinedTermwiseBoxEndEnclosure`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-! ### 1. Taylor Tube Enclosures (Theorem 1) -/

section TaylorTubeTheorem

/-- Full-enclosure box half-width `r = δ + max r₀ (r₀ * exp(μbar * h))` from Theorem 1(b). -/
@[expose] def taylorTubeRadius (r₀ μbar h δ : ℝ) : ℝ :=
  δ + max r₀ (r₀ * Real.exp (μbar * h))

/-- Defining formula for `taylorTubeRadius`. -/
theorem taylorTubeRadius_def (r₀ μbar h δ : ℝ) :
    taylorTubeRadius r₀ μbar h δ = δ + max r₀ (r₀ * Real.exp (μbar * h)) := rfl

/-- Nonnegativity of `taylorTubeRadius` when `0 ≤ r₀` and `0 ≤ δ`. -/
theorem taylorTubeRadius_nonneg {r₀ μbar h δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) :
    0 ≤ taylorTubeRadius r₀ μbar h δ := by
  unfold taylorTubeRadius
  have : 0 ≤ max r₀ (r₀ * Real.exp (μbar * h)) := le_max_of_le_left hr₀
  linarith

/-- Pointwise upper bound `r₀ * exp(μbar * t) + δ ≤ taylorTubeRadius r₀ μbar h δ` for all
`t ∈ [0, h]` when `0 ≤ r₀`. -/
theorem mul_exp_add_le_taylorTubeRadius {r₀ μbar h δ t : ℝ}
    (hr₀ : 0 ≤ r₀) (ht : t ∈ Set.Icc 0 h) :
    r₀ * Real.exp (μbar * t) + δ ≤ taylorTubeRadius r₀ μbar h δ := by
  unfold taylorTubeRadius
  have hexp_le : r₀ * Real.exp (μbar * t) ≤ max r₀ (r₀ * Real.exp (μbar * h)) := by
    rcases le_total μbar 0 with hμ | hμ
    · have h1 : Real.exp (μbar * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ ht.1)
      exact le_max_of_le_left (by nlinarith)
    · have h1 : Real.exp (μbar * t) ≤ Real.exp (μbar * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ)
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left h1 hr₀)
  linarith

/-- Exact supremum characterization `sSup {r₀ * exp(μbar * t) + δ | t ∈ [0, h]} =
taylorTubeRadius r₀ μbar h δ` for `0 ≤ r₀` and `0 ≤ h` (Theorem 1(b)). -/
theorem taylorTubeRadius_eq_sSup {r₀ μbar h δ : ℝ} (hr₀ : 0 ≤ r₀) (hh : 0 ≤ h) :
    sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) =
      taylorTubeRadius r₀ μbar h δ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨r₀ * Real.exp (μbar * 0) + δ, 0, ⟨le_rfl, hh⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_exp_add_le_taylorTubeRadius hr₀ ht
  · have hbdd : BddAbove ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
      ⟨taylorTubeRadius r₀ μbar h δ, by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_exp_add_le_taylorTubeRadius hr₀ ht⟩
    have h0 : r₀ + δ ≤ sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) := by
      have hm : r₀ * Real.exp (μbar * 0) + δ ≤
          sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
        le_csSup hbdd ⟨0, ⟨le_rfl, hh⟩, rfl⟩
      simpa using hm
    have hh_le : r₀ * Real.exp (μbar * h) + δ ≤
        sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
      le_csSup hbdd ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    unfold taylorTubeRadius
    rcases le_total r₀ (r₀ * Real.exp (μbar * h)) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith

/-- Full-enclosure Minkowski-sum set `T^p_{q₀, hbar}([0, h]) + [-r, r]^n` from Theorem 1(b). -/
@[expose] def taylorTubeFullSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : ℕ) (q₀ : EuclideanSpace ℝ (Fin n)) (hbar h r₀ μbar δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (taylorCurve f p q₀ hbar '' Set.Icc 0 h) +
    ((IntervalBox.centered 0 (taylorTubeRadius r₀ μbar h δ) : IntervalBox n) :
      Set (EuclideanSpace ℝ (Fin n)))

/-- Defining formula for `taylorTubeFullSet`. -/
theorem taylorTubeFullSet_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : ℕ) (q₀ : EuclideanSpace ℝ (Fin n)) (hbar h r₀ μbar δ : ℝ) :
    taylorTubeFullSet f p q₀ hbar h r₀ μbar δ =
      (taylorCurve f p q₀ hbar '' Set.Icc 0 h) +
        ((IntervalBox.centered 0 (taylorTubeRadius r₀ μbar h δ) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Trajectory-to-Taylor-curve error bound `‖x t - taylorCurve f p q₀ hbar t‖ ≤
r₀ * exp(μbar * t) + δ` for any IVP solution `x` starting in `Metric.closedBall q₀ r₀`. -/
theorem norm_sub_taylorCurve_le_of_mem_closedBall {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁)
    (hx : IsIVPSolution f (Metric.closedBall q₀ r₀) h x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖x t - taylorCurve f p q₀ hbar t‖ ≤ r₀ * Real.exp (μbar * t) + δ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hp)
  have hq₀_mem : q₀ ∈ Metric.closedBall q₀ r₀ := Metric.mem_closedBall_self hr₀
  let x₀ := ivpSol hwp hq₀_mem
  have hx₀_sol : IsIVPSolution f {q₀} h x₀ :=
    ⟨ivpSol_zero hwp hq₀_mem, (ivpSol_isIVPSolution hwp hq₀_mem).2⟩
  have hF₁_q₀ : IsFullEnclosure f {q₀} h F₁ :=
    hF₁.mono_init (Set.singleton_subset_iff.mpr hq₀_mem)
  have hxF₁ : ∀ s ∈ Set.Icc 0 h, x s ∈ F₁ := fun s hs ↦ hF₁.mem_of_isIVPSolution hx hs
  have hx₀F₁ : ∀ s ∈ Set.Icc 0 h, x₀ s ∈ F₁ := fun s hs ↦ hF₁_q₀.mem_of_isIVPSolution hx₀_sol hs
  have hsep : ‖x t - x₀ t‖ ≤ r₀ * Real.exp (μbar * t) :=
    norm_sub_le_r_mul_exp_of_mem_closedBall hf1 hF₁c hx hx₀_sol hxF₁ hx₀F₁ hμ ht
  have htube : InTubeRegion x₀ h δ (taylorCurve f p q₀ hbar) :=
    taylorCurve_inTubeRegion hp hh hhbar hδ hf hF₁c hx₀_sol hF₁_q₀ hμ hM hhbar_le himg
  have hct : ‖taylorCurve f p q₀ hbar t - x₀ t‖ ≤ δ := (inTubeRegion_iff _ _ _ _).mp htube t ht
  calc ‖x t - taylorCurve f p q₀ hbar t‖
      ≤ ‖x t - x₀ t‖ + ‖x₀ t - taylorCurve f p q₀ hbar t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖x t - x₀ t‖ + ‖taylorCurve f p q₀ hbar t - x₀ t‖ := by
        rw [norm_sub_rev (x₀ t) (taylorCurve f p q₀ hbar t)]
    _ ≤ r₀ * Real.exp (μbar * t) + δ := add_le_add hsep hct

/-- **Theorem 1(a) (Section 4)**: under the Taylor Tube hypotheses on an
admissible triple `(Metric.closedBall q₀ r₀, h, F₁)`, the Euclidean ball
`Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)` is an
end-enclosure of `endSet f (Metric.closedBall q₀ r₀) h`. -/
theorem taylorTube_endEnclosure {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁) :
    IsEndEnclosure f (Metric.closedBall q₀ r₀) h
      (Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)) := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_taylorCurve_le_of_mem_closedBall hp hr₀ hh hhbar hδ hf hF₁c hwp hF₁
    hμ hM hhbar_le himg hx ⟨hh.le, le_rfl⟩

/-- **Theorem 1(b) (Section 4)**: under the Taylor Tube hypotheses on an
admissible triple `(Metric.closedBall q₀ r₀, h, F₁)`, the Minkowski sum
`taylorCurve f p q₀ hbar '' Set.Icc 0 h + IntervalBox.centered 0 r` with
`r = δ + max r₀ (r₀ * Real.exp (μbar * h))` is a full-enclosure of
`imageSet f (Metric.closedBall q₀ r₀) h`. -/
theorem taylorTube_fullEnclosure {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁) :
    IsFullEnclosure f (Metric.closedBall q₀ r₀) h
      (taylorTubeFullSet f p q₀ hbar h r₀ μbar δ) := by
  rintro z ⟨x, hx, t, ht, rfl⟩
  have hnorm : ‖x t - taylorCurve f p q₀ hbar t‖ ≤ taylorTubeRadius r₀ μbar h δ :=
    (norm_sub_taylorCurve_le_of_mem_closedBall hp hr₀ hh hhbar hδ hf hF₁c hwp hF₁
      hμ hM hhbar_le himg hx ht).trans (mul_exp_add_le_taylorTubeRadius hr₀ ht)
  have hdiff_mem : x t - taylorCurve f p q₀ hbar t ∈
      ((IntervalBox.centered 0 (taylorTubeRadius r₀ μbar h δ) : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
      (taylorTubeRadius r₀ μbar h δ)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  refine ⟨taylorCurve f p q₀ hbar t, ⟨t, ht, rfl⟩,
    x t - taylorCurve f p q₀ hbar t, hdiff_mem, ?_⟩
  abel_nf

end TaylorTubeTheorem

/-! ### 2. Direct Method and Combined Enclosures (Section 4) -/

section DirectAndCombined

/-- Point term `∑_{i=0}^{k-1} h^i f^{[i]}(m(E₀)) = T^{k-1}_{m(E₀)}(h)` of the Direct Method
(Section 4). -/
@[expose] def directPoint {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) : EuclideanSpace ℝ (Fin n) :=
  taylorPoly f (k - 1) E₀.mid h

/-- Defining formula for `directPoint`. -/
theorem directPoint_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) :
    directPoint f k E₀ h = taylorPoly f (k - 1) E₀.mid h := rfl

/-- Point error set `h^k f^{[k]}(F₁)` of the Direct Method (Section 4). -/
@[expose] def directPointError {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ y ∈ F₁, v = h ^ k • normalizedTaylorCoeff f k y}

/-- Defining formula for `directPointError`. -/
theorem directPointError_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    directPointError f k F₁ h =
      {v | ∃ y ∈ F₁, v = h ^ k • normalizedTaylorCoeff f k y} := rfl

/-- Membership characterization for `directPointError`. -/
theorem mem_directPointError_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ directPointError f k F₁ h ↔ ∃ y ∈ F₁, v = h ^ k • normalizedTaylorCoeff f k y :=
  Iff.rfl

/-- Jacobian range-enclosure set `(∫_0^1 D(T^{k-1}_{·}(h))(m(E₀) + u (x₀ - m(E₀))) du) (x₀ - m(E₀))`
for `x₀ ∈ E₀` (Section 4). -/
@[expose] def directRangeError {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ x₀ ∈ (E₀ : Set (EuclideanSpace ℝ (Fin n))),
    v = (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (E₀.mid + u • (x₀ - E₀.mid)))
      (x₀ - E₀.mid)}

/-- Defining formula for `directRangeError`. -/
theorem directRangeError_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) :
    directRangeError f k E₀ h =
      {v | ∃ x₀ ∈ (E₀ : Set (EuclideanSpace ℝ (Fin n))),
        v = (∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (E₀.mid + u • (x₀ - E₀.mid)))
          (x₀ - E₀.mid)} := rfl

/-- Membership characterization for `directRangeError`. -/
theorem mem_directRangeError_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ directRangeError f k E₀ h ↔
      ∃ x₀ ∈ (E₀ : Set (EuclideanSpace ℝ (Fin n))),
        v = (∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (E₀.mid + u • (x₀ - E₀.mid)))
          (x₀ - E₀.mid) := Iff.rfl

/-- Direct Method end-enclosure `Direct(E₀, h, F₁)` (Section 4). -/
@[expose] def directEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {directPoint f k E₀ h} + closedConvexHull ℝ (directPointError f k F₁ h) +
    directRangeError f k E₀ h

/-- Defining formula for `directEnclosure`. -/
theorem directEnclosure_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    directEnclosure f k E₀ F₁ h =
      {directPoint f k E₀ h} + closedConvexHull ℝ (directPointError f k F₁ h) +
        directRangeError f k E₀ h := rfl

/-- Direct Method full-enclosure `Direct(E₀, [0, h], F₁)` (Section 4). -/
@[expose] def directFullEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ s ∈ Set.Icc 0 h, directEnclosure f k E₀ F₁ s

/-- Defining formula for `directFullEnclosure`. -/
theorem directFullEnclosure_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    directFullEnclosure f k E₀ F₁ h =
      ⋃ s ∈ Set.Icc 0 h, directEnclosure f k E₀ F₁ s := rfl

private lemma contDiff_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {m : ℕ} (hf : ContDiff ℝ (m : ℕ∞ω) f) (h : ℝ) :
    ContDiff ℝ 1 (fun y ↦ taylorPoly f m y h) := by
  have hfun : (fun y ↦ taylorPoly f m y h) =
      fun y ↦
        ∑ i ∈ Finset.range (m + 1), (h ^ i / (i.factorial : ℝ)) • ODE.autonomousJet f i y := by
    ext y
    rfl
  rw [hfun]
  have hsub : ∀ i ∈ Finset.range (m + 1),
      ContDiff ℝ 1 (fun y ↦ (h ^ i / (i.factorial : ℝ)) • ODE.autonomousJet f i y) := by
    intro i hi
    have him : (i : ℕ∞ω) ≤ (m : ℕ∞ω) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hr : (1 : ℕ∞ω) + (i : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 := by
      rw [add_comm]
      exact add_le_add_left him 1
    have hj : ContDiff ℝ 1 (ODE.autonomousJet f i) := ODE.contDiff_autonomousJet hf hr
    exact hj.const_smul _
  revert hsub
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty =>
    intro _
    simpa using contDiff_const
  | insert a s ha ih =>
    intro hsub
    simp only [Finset.sum_insert ha]
    exact (hsub a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))

private lemma directRangeError_integral_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (x₀ q : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (q + u • (x₀ - q))) (x₀ - q) =
      taylorPoly f (k - 1) x₀ h - taylorPoly f (k - 1) q h := by
  have hkm : ((k - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.sub_le k 1
  have hpoly_c1 : ContDiff ℝ 1 (fun y ↦ taylorPoly f (k - 1) y h) :=
    contDiff_taylorPoly (hf.of_le hkm) h
  have hf_diff : Differentiable ℝ (fun y ↦ taylorPoly f (k - 1) y h) :=
    hpoly_c1.differentiable one_ne_zero
  have hf_cont : Continuous (fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h)) :=
    hpoly_c1.continuous_fderiv one_ne_zero
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ q + u • (x₀ - q)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (x₀ - q) u := fun u ↦ by
    dsimp [γ]
    simpa using ((hasDerivAt_id u).smul_const (x₀ - q)).const_add q
  have hint_deriv : IntervalIntegrable
      (fun u : ℝ ↦ fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q)) volume 0 1 :=
    ((hf_cont.comp hγ_cont).clm_apply continuous_const).intervalIntegrable 0 1
  have hint_op : IntervalIntegrable
      (fun u : ℝ ↦ fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) volume 0 1 :=
    (hf_cont.comp hγ_cont).intervalIntegrable 0 1
  have hftc : ∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) =
      taylorPoly f (k - 1) (γ 1) h - taylorPoly f (k - 1) (γ 0) h :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hf_diff (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)) hint_deriv
  have happ : (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) (x₀ - q) =
      ∫ u in (0 : ℝ)..1,
        fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (x₀ - q)).intervalIntegral_comp_comm
      hint_op).symm
  calc (∫ u in (0 : ℝ)..1,
        fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (q + u • (x₀ - q))) (x₀ - q)
      = (∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) (x₀ - q) := rfl
    _ = ∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) := happ
    _ = taylorPoly f (k - 1) (γ 1) h - taylorPoly f (k - 1) (γ 0) h := hftc
    _ = taylorPoly f (k - 1) x₀ h - taylorPoly f (k - 1) q h := by simp [γ]

/-- Soundness of the Direct Method end-enclosure (Section 4): for `k ≥ 1`, `0 ≤ h`,
`f ∈ C^k`, and any full-enclosure `F₁` of `(E₀, h)`, `Direct(E₀, h, F₁)` is an end-enclosure
for `(E₀, h)`. -/
theorem endSet_subset_directEnclosure {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hk : 1 ≤ k) (hh : 0 ≤ h) (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (hF₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directEnclosure f k E₀ F₁ h) := by
  rintro z ⟨x, hx, rfl⟩
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hfp : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f :=
    hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hrem := sub_autonomousTaylorStep_mem_of_isIVPSolution (p := k - 1) hx hfp le_rfl hh
    (by linarith) (convex_closedConvexHull (𝕜 := ℝ)) isClosed_closedConvexHull
    subset_closedConvexHull
  rw [zero_add, hk_eq] at hrem
  rcases hrem with ⟨w, hw, hweq⟩
  have hrem_sub : x h - taylorPoly f (k - 1) (x 0) h ∈
      closedConvexHull ℝ (directPointError f k F₁ h) := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (h ^ k / (k.factorial : ℝ)) • ContinuousLinearMap.id ℝ _
    have hL_img : L '' (ODE.autonomousJet f k '' (x '' Set.Icc 0 h)) ⊆
        directPointError f k F₁ h := by
      rintro _ ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x s, hF₁.mem_of_isIVPSolution hx hs, ?_⟩
      simp only [L, smul_apply, ContinuousLinearMap.id_apply,
        normalizedTaylorCoeff_def, smul_smul, div_eq_mul_inv]
    have hL_conv : L '' convexHull ℝ (ODE.autonomousJet f k '' (x '' Set.Icc 0 h)) ⊆
        convexHull ℝ (directPointError f k F₁ h) := by
      rw [IsLinearMap.image_convexHull
        (⟨fun u v ↦ map_add L u v, fun c u ↦ map_smul L c u⟩ : IsLinearMap ℝ L)]
      exact convexHull_mono hL_img
    rw [closedConvexHull_eq_closure_convexHull] at hw ⊢
    have hLw : L w ∈ closure (convexHull ℝ (directPointError f k F₁ h)) :=
      closure_mono hL_conv (image_closure_subset_closure_image L.continuous ⟨w, hw, rfl⟩)
    simpa [L, taylorPoly_def, hweq] using hLw
  have hrng : taylorPoly f (k - 1) (x 0) h - directPoint f k E₀ h ∈
      directRangeError f k E₀ h := by
    refine ⟨x 0, hx.1, ?_⟩
    exact (directRangeError_integral_eq hf (x 0) E₀.mid h).symm
  refine ⟨directPoint f k E₀ h + (x h - taylorPoly f (k - 1) (x 0) h),
    ⟨directPoint f k E₀ h, Set.mem_singleton _,
      x h - taylorPoly f (k - 1) (x 0) h, hrem_sub, rfl⟩,
    taylorPoly f (k - 1) (x 0) h - directPoint f k E₀ h, hrng, ?_⟩
  abel_nf

/-- Soundness of the Direct Method full-enclosure (Section 4): for `k ≥ 1`,
`f ∈ C^k`, and any admissible pair `(E₀, h, F₁)`, `Direct(E₀, [0, h], F₁)` is a full-enclosure
for `(E₀, h)`. -/
theorem imageSet_subset_directFullEnclosure {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hk : 1 ≤ k) (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (hwp : IsIVPWellPosed f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h)
    (hF₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁) :
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directFullEnclosure f k E₀ F₁ h) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hk)
  rintro z ⟨x, hx, s, hs, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
  exact endSet_subset_directEnclosure hk hs.1 hf
    (hF₁.mono_time hwp hf1.locallyLipschitz hs.2)
    ⟨x, hx.restrict_Icc hs.2, rfl⟩

/-- Combined end-enclosure `E₁(h)` (Section 4), intersecting `Direct(E₀, h, F₁)` with the
Taylor Tube ball `Ball_{T^p_{q₀, hbar}(h)}(r₀ e^{μbar h} + δ)` when `p ≠ k - 1`, and with the
sum of `T^p_{m(E₀), hbar}(h)` (which equals `T^{k-1}_{m(E₀)}(h)` when `h ≤ hbar`) and the `δ`-
and `r₀ e^{μbar h}`-boxes when `p = k - 1`. -/
@[expose] def combinedEndEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if p ≠ k - 1 then
    directEnclosure f k E₀ F₁ h ∩
      Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ)
  else
    directEnclosure f k E₀ F₁ h ∩
      ({taylorCurve f p E₀.mid hbar h} +
        ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))))

/-- Defining formula for `combinedEndEnclosure`. -/
theorem combinedEndEnclosure_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) :
    combinedEndEnclosure f k p E₀ F₁ h hbar r₀ μbar δ =
      if p ≠ k - 1 then
        directEnclosure f k E₀ F₁ h ∩
          Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ)
      else
        directEnclosure f k E₀ F₁ h ∩
          ({taylorCurve f p E₀.mid hbar h} +
            ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) +
            ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
              Set (EuclideanSpace ℝ (Fin n)))) := rfl

/-- Branch characterization of `combinedEndEnclosure` when `p ≠ k - 1`. -/
theorem combinedEndEnclosure_of_ne {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {k p : ℕ} (hpk : p ≠ k - 1) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) :
    combinedEndEnclosure f k p E₀ F₁ h hbar r₀ μbar δ =
      directEnclosure f k E₀ F₁ h ∩
        Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ) := by
  simp [combinedEndEnclosure_def, hpk]

/-- Branch characterization of `combinedEndEnclosure` when `p = k - 1`. -/
theorem combinedEndEnclosure_of_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {k p : ℕ} (hpk : p = k - 1) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) :
    combinedEndEnclosure f k p E₀ F₁ h hbar r₀ μbar δ =
      directEnclosure f k E₀ F₁ h ∩
        ({taylorCurve f p E₀.mid hbar h} +
          ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) +
          ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n)))) := by
  simp [combinedEndEnclosure_def, hpk]

/-- When `p = k - 1` and `0 ≤ h < hbar`, `taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h`,
so the second term in `combinedEndEnclosure` reduces to `{directPoint f k E₀ h} + Box(δ) +
Box(r₀ e^{μbar h})`. -/
theorem taylorCurve_eq_directPoint_of_lt {n k p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) {h hbar : ℝ} (hp : p = k - 1) (hh : 0 ≤ h) (hlt : h < hbar) :
    taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h := by
  have hfloor : Nat.floor (h / hbar) = 0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_le_of_lt hh hlt)).mpr hlt)
  simp [taylorCurve_def, directPoint, hp, hfloor]

/-- When `p = k - 1` and `0 ≤ h ≤ hbar` with `0 < hbar`,
`taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h`. -/
theorem taylorCurve_eq_directPoint_of_le {n k p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) {h hbar : ℝ} (hp : p = k - 1) (hh : 0 ≤ h) (hhbar : 0 < hbar)
    (hle : h ≤ hbar) :
    taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h := by
  rcases hle.eq_or_lt with rfl | hlt
  · have h1 : h = (1 : ℕ) * h := by simp
    calc taylorCurve f p E₀.mid h h
        = taylorCurve f p E₀.mid h ((1 : ℕ) * h) := congrArg (taylorCurve f p E₀.mid h) h1
      _ = taylorSeq f p E₀.mid h 1 := taylorCurve_nat_mul hhbar 1
      _ = taylorPoly f p E₀.mid h := rfl
      _ = directPoint f k E₀ h := by simp [directPoint, hp]
  · exact taylorCurve_eq_directPoint_of_lt f E₀ hp hh hlt

/-- Literal termwise `IntervalBox` formula for the `p = k - 1` branch of `E₁(h)`
(`inc/4-algo.tex:77-89`):
`T^{k-1}_{m(E₀)}(h) + (PE_box ∩ Box(δ)) + (RE_box ∩ Box(r₀ e^{μbar h}))`. -/
@[expose] def combinedTermwiseBoxEndEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ PE_box RE_box : IntervalBox n) (h r₀ μbar δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {directPoint f k E₀ h} +
    ((PE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
      ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n)))) +
    ((RE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
      ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n))))

/-- Defining formula for `combinedTermwiseBoxEndEnclosure`. -/
theorem combinedTermwiseBoxEndEnclosure_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ PE_box RE_box : IntervalBox n) (h r₀ μbar δ : ℝ) :
    combinedTermwiseBoxEndEnclosure f k E₀ PE_box RE_box h r₀ μbar δ =
      {directPoint f k E₀ h} +
        ((PE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
          ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n)))) +
        ((RE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
          ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n)))) := rfl

private lemma exp_sub_one_le_half_mul_of_neg_ge_neg_one {x : ℝ}
    (hx_ge : -1 ≤ x) (hx_lt : x < 0) :
    Real.exp x - 1 ≤ x / 2 := by
  have h1 : Real.exp x ≤ 1 / (1 - x) := by
    have hpos : 0 < 1 - x := by linarith
    rw [le_div_iff₀ hpos]
    have h := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hle : 1 / (1 - x) - 1 ≤ x / 2 := by
    rw [div_sub_one hpos.ne', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hx_ge, hx_lt]
  linarith

private lemma mul_pow_le_delta_of_le_hTaylor {p : ℕ} {h hbar M μ δ : ℝ}
    (hp : 1 ≤ p) (hh : 0 < h) (hhbar : 0 < hbar) (hh_le : h ≤ hbar) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hle : hbar ≤ hTaylor p h M μ δ) :
    M * h ^ (p + 1) ≤ δ := by
  have hM_pos : 0 < M := by
    rcases hM.eq_or_lt with rfl | hpos
    · exfalso
      have hp_inv : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      have hzero : hTaylor p h 0 μ δ = 0 := by
        rw [hTaylor_def]
        split_ifs with h1 h2
        · simp [Real.zero_rpow hp_inv]
        · simp [Real.zero_rpow hp_inv]
        · have hneg : μ < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
          have hpos_neg : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hneg.le
          simp [Real.zero_rpow hp_inv, min_eq_left hpos_neg]
      linarith
    · exact hpos
  have hpow_le : h ^ p ≤ hbar ^ p := pow_le_pow_left₀ hh.le hh_le p
  have hbar_pow : ∀ {A : ℝ}, 0 ≤ A → hbar ≤ A ^ ((p : ℝ)⁻¹) → hbar ^ p ≤ A := by
    intro A hA hA_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    calc hbar ^ p = (hbar : ℝ) ^ (p : ℝ) := (Real.rpow_natCast hbar p).symm
      _ ≤ (A ^ ((p : ℝ)⁻¹)) ^ (p : ℝ) := Real.rpow_le_rpow hhbar.le hA_le hp_pos.le
      _ = A := by rw [← Real.rpow_mul hA, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · rw [hTaylor_of_neg hμ_neg] at hle
    have hle1 : hbar ≤ (μ * δ / (2 * M * (Real.exp (μ * h) - 1))) ^ ((p : ℝ)⁻¹) :=
      hle.trans (min_le_left _ _)
    have hle2 : hbar ≤ -1 / μ := hle.trans (min_le_right _ _)
    have hexp_neg : Real.exp (μ * h) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hμ_neg hh))
    have hden_neg : 2 * M * (Real.exp (μ * h) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hexp_neg
    have hA_nonneg : 0 ≤ μ * δ / (2 * M * (Real.exp (μ * h) - 1)) :=
      div_nonneg_of_nonpos (mul_neg_of_neg_of_pos hμ_neg hδ).le hden_neg.le
    have hp_le := hpow_le.trans (hbar_pow hA_nonneg hle1)
    have hμh_lt : μ * h < 0 := mul_neg_of_neg_of_pos hμ_neg hh
    have hμh_ge : -1 ≤ μ * h := by
      have h1 : μ * h ≥ μ * hbar := mul_le_mul_of_nonpos_left hh_le hμ_neg.le
      have h2 : μ * hbar ≥ μ * (-1 / μ) := mul_le_mul_of_nonpos_left hle2 hμ_neg.le
      have h3 : μ * (-1 / μ) = -1 := by field_simp [hμ_neg.ne]
      linarith
    have hexp_half : Real.exp (μ * h) - 1 ≤ (μ * h) / 2 :=
      exp_sub_one_le_half_mul_of_neg_ge_neg_one hμh_ge hμh_lt
    have hmul_le : h ^ p * (2 * M * (Real.exp (μ * h) - 1)) ≤
        h ^ p * (M * (μ * h)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh.le p)
      nlinarith [hM_pos, hexp_half]
    have h2 : μ * δ ≤ h ^ p * (2 * M * (Real.exp (μ * h) - 1)) := by
      have hm := mul_le_mul_of_nonpos_right hp_le hden_neg.le
      rwa [div_mul_cancel₀ _ hden_neg.ne] at hm
    have h3 : μ * δ ≤ μ * (M * h ^ (p + 1)) := by
      calc μ * δ ≤ h ^ p * (2 * M * (Real.exp (μ * h) - 1)) := h2
        _ ≤ h ^ p * (M * (μ * h)) := hmul_le
        _ = μ * (M * h ^ (p + 1)) := by rw [pow_succ]; ring
    have h4 := mul_le_mul_of_nonpos_left h3 (inv_nonpos.mpr hμ_neg.le)
    simp only [← mul_assoc, inv_mul_cancel₀ hμ_neg.ne, one_mul] at h4
    exact h4
  · rw [hTaylor_of_zero] at hle
    have hp_le := hpow_le.trans (hbar_pow (div_nonneg hδ.le (by positivity)) hle)
    rw [le_div_iff₀ (by positivity)] at hp_le
    calc M * h ^ (p + 1) = h ^ p * (M * h) := by rw [pow_succ]; ring
      _ ≤ δ := hp_le
  · rw [hTaylor_of_pos hμ_pos] at hle
    have hexp_pos : 0 < Real.exp (μ * h) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hh))
    have hden_pos : 0 < M * (Real.exp (μ * h) - 1) := mul_pos hM_pos hexp_pos
    have hp_le := hpow_le.trans
      (hbar_pow (div_nonneg (mul_pos hμ_pos hδ).le hden_pos.le) hle)
    rw [le_div_iff₀ hden_pos] at hp_le
    have hlin : μ * h ≤ Real.exp (μ * h) - 1 := by linarith [Real.add_one_le_exp (μ * h)]
    have h1 : h ^ p * (M * (μ * h)) ≤ μ * δ := by
      calc h ^ p * (M * (μ * h)) ≤ h ^ p * (M * (Real.exp (μ * h) - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin hM_pos.le)
              (pow_nonneg hh.le p)
        _ ≤ μ * δ := hp_le
    have h2 : μ * (M * h ^ (p + 1)) ≤ μ * δ := by
      calc μ * (M * h ^ (p + 1)) = h ^ p * (M * (μ * h)) := by rw [pow_succ]; ring
        _ ≤ μ * δ := h1
    exact le_of_mul_le_mul_of_pos_left h2 hμ_pos

/-- Soundness of the literal termwise `IntervalBox` formula for the `p = k - 1` branch of `E₁(h)`
(`inc/4-algo.tex:77-89`) in the single-step regime `0 < h ≤ hbar` when `PE_box` and `RE_box` are
`IntervalBox` enclosures of `directPointError f k F₁ h` and `directRangeError f k E₀ h`. -/
theorem combinedTermwiseBoxEndEnclosure_isEndEnclosure {n k p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ PE_box RE_box : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hpk : p = k - 1)
    (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hh_le : h ≤ hbar) (hδ : 0 < δ)
    (hf_k : ContDiff ℝ (k : ℕ∞ω) f)
    (hF₁c : Convex ℝ F₁)
    (hE₀_ball : (E₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall E₀.mid r₀)
    (hwp : IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (hPE : directPointError f k F₁ h ⊆ (PE_box : Set (EuclideanSpace ℝ (Fin n))))
    (hRE : directRangeError f k E₀ h ⊆ (RE_box : Set (EuclideanSpace ℝ (Fin n)))) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (combinedTermwiseBoxEndEnclosure f k E₀ PE_box RE_box h r₀ μbar δ) := by
  have hk_eq : p + 1 = k := by omega
  have hpk_le : (p : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast (by omega : p ≤ k)
  have hf_p : ContDiff ℝ (p : ℕ∞ω) f := hf_k.of_le hpk_le
  have hf1 : ContDiff ℝ 1 f := hf_k.of_le (by exact_mod_cast hk)
  have hq₀_mem : E₀.mid ∈ Metric.closedBall E₀.mid r₀ := Metric.mem_closedBall_self hr₀
  let x₀ := ivpSol hwp hq₀_mem
  have hx₀_sol : IsIVPSolution f {E₀.mid} h x₀ :=
    ⟨ivpSol_zero hwp hq₀_mem, (ivpSol_isIVPSolution hwp hq₀_mem).2⟩
  have hF₁_q₀ : IsFullEnclosure f {E₀.mid} h F₁ :=
    hF₁.mono_init (Set.singleton_subset_iff.mpr hq₀_mem)
  have hx₀F₁ : ∀ s ∈ Set.Icc 0 h, x₀ s ∈ F₁ := fun s hs ↦ hF₁_q₀.mem_of_isIVPSolution hx₀_sol hs
  have hM_nonneg : 0 ≤ Mbar := (norm_nonneg _).trans (hM _ (hx₀F₁ 0 ⟨le_rfl, hh.le⟩))
  have hMh_le : Mbar * h ^ (p + 1) ≤ δ :=
    mul_pow_le_delta_of_le_hTaylor hp hh hhbar hh_le hδ hM_nonneg hhbar_le
  have hPE_sub_box : directPointError f k F₁ h ⊆
      ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro v ⟨y, hy, rfl⟩
    apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) δ
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hh.le k), ← hk_eq]
    calc h ^ (p + 1) * ‖normalizedTaylorCoeff f (p + 1) y‖
        = ‖normalizedTaylorCoeff f (p + 1) y‖ * h ^ (p + 1) := by rw [mul_comm]
      _ ≤ Mbar * h ^ (p + 1) := mul_le_mul_of_nonneg_right (hM y hy) (pow_nonneg hh.le _)
      _ ≤ δ := hMh_le
  have hPE_ne : (((PE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
      ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))))).Nonempty :=
    ⟨h ^ k • normalizedTaylorCoeff f k (x₀ 0),
      hPE ⟨x₀ 0, hx₀F₁ 0 ⟨le_rfl, hh.le⟩, rfl⟩,
      hPE_sub_box ⟨x₀ 0, hx₀F₁ 0 ⟨le_rfl, hh.le⟩, rfl⟩⟩
  let A' : IntervalBox n := IntervalBox.inter PE_box (IntervalBox.centered 0 δ) hPE_ne
  have hA'_coe : (A' : Set (EuclideanSpace ℝ (Fin n))) =
      (PE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
        ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) :=
    IntervalBox.coe_inter _ _ hPE_ne
  have hPE_hull : closedConvexHull ℝ (directPointError f k F₁ h) ⊆
      (A' : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact A'.closedConvexHull_subset (fun v hv ↦ hA'_coe.symm ▸ ⟨hPE hv, hPE_sub_box hv⟩)
  have hRE_ne : (((RE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
      ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n))))).Nonempty := by
    refine ⟨0, hRE ⟨E₀.mid, E₀.mid_mem, by simp⟩, ?_⟩
    exact IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) _
      (Metric.mem_closedBall_self (mul_nonneg hr₀ (Real.exp_nonneg _)))
  have hF₁_E₀ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁ :=
    hF₁.mono_init hE₀_ball
  have hdir : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directEnclosure f k E₀ F₁ h) :=
    endSet_subset_directEnclosure hk hh.le hf_k hF₁_E₀
  let P_box : IntervalBox n := IntervalBox.centered (directPoint f k E₀ h) 0 + A'
  have hP_coe : (P_box : Set (EuclideanSpace ℝ (Fin n))) =
      {directPoint f k E₀ h} + (A' : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [IntervalBox.coe_add]
    have hsing : ((IntervalBox.centered (directPoint f k E₀ h) 0 : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n))) = {directPoint f k E₀ h} := by
      ext z
      rw [SetLike.mem_coe, IntervalBox.mem_centered_iff le_rfl]
      constructor
      · intro hz
        rw [Set.mem_singleton_iff]
        ext i
        exact sub_eq_zero.mp (abs_nonpos_iff.mp (hz i))
      · rintro rfl i
        simp
    rw [hsing]
  have hdist : ((P_box : Set (EuclideanSpace ℝ (Fin n))) + (RE_box : Set _)) ∩
      ((P_box : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) : Set _)) =
      (P_box : Set (EuclideanSpace ℝ (Fin n))) +
        ((RE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
          ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) : Set _)) :=
    IntervalBox.add_inter_add_eq P_box RE_box
      (IntervalBox.centered 0 (r₀ * Real.exp (μbar * h))) hRE_ne
  rintro z ⟨x, hx, rfl⟩
  have hmem_dir : x h ∈ (P_box : Set (EuclideanSpace ℝ (Fin n))) + (RE_box : Set _) := by
    have hz := hdir ⟨x, hx, rfl⟩
    rw [directEnclosure] at hz
    rcases hz with ⟨u, ⟨dp, hdp, pe, hpe, rfl⟩, re, hre, hsum⟩
    rw [← hsum]
    refine ⟨dp + pe, ?_, re, hRE hre, rfl⟩
    rw [hP_coe]
    exact ⟨dp, hdp, pe, hPE_hull hpe, rfl⟩
  have hmem_tube : x h ∈ (P_box : Set (EuclideanSpace ℝ (Fin n))) +
      ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) : Set _) := by
    have hx_ball : IsIVPSolution f (Metric.closedBall E₀.mid r₀) h x := hx.mono_init hE₀_ball
    have hxF₁ : ∀ s ∈ Set.Icc 0 h, x s ∈ F₁ := fun s hs ↦ hF₁.mem_of_isIVPSolution hx_ball hs
    have hsep : ‖x h - x₀ h‖ ≤ r₀ * Real.exp (μbar * h) :=
      norm_sub_le_r_mul_exp_of_mem_closedBall hf1 hF₁c hx_ball hx₀_sol hxF₁ hx₀F₁ hμ
        ⟨hh.le, le_rfl⟩
    have hrem_x₀ : x₀ h - directPoint f k E₀ h ∈ (A' : Set (EuclideanSpace ℝ (Fin n))) := by
      have hfp_k : ContDiff ℝ (p : ℕ∞ω) f := hf_p
      have hrem := sub_autonomousTaylorStep_mem_of_isIVPSolution (p := p) hx₀_sol hfp_k le_rfl hh.le
        (by linarith) (convex_closedConvexHull (𝕜 := ℝ)) isClosed_closedConvexHull
        subset_closedConvexHull
      rw [zero_add, hk_eq] at hrem
      rcases hrem with ⟨w, hw, hweq⟩
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (h ^ k / (k.factorial : ℝ)) • ContinuousLinearMap.id ℝ _
      have hL_img : L '' (ODE.autonomousJet f k '' (x₀ '' Set.Icc 0 h)) ⊆
          directPointError f k F₁ h := by
        rintro _ ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        refine ⟨x₀ s, hx₀F₁ s hs, ?_⟩
        simp only [L, smul_apply, ContinuousLinearMap.id_apply,
          normalizedTaylorCoeff_def, smul_smul, div_eq_mul_inv]
      have hL_conv : L '' convexHull ℝ (ODE.autonomousJet f k '' (x₀ '' Set.Icc 0 h)) ⊆
          convexHull ℝ (directPointError f k F₁ h) := by
        rw [IsLinearMap.image_convexHull
          (⟨fun u v ↦ map_add L u v, fun c u ↦ map_smul L c u⟩ : IsLinearMap ℝ L)]
        exact convexHull_mono hL_img
      rw [closedConvexHull_eq_closure_convexHull] at hw
      have hLw : L w ∈ closedConvexHull ℝ (directPointError f k F₁ h) := by
        rw [closedConvexHull_eq_closure_convexHull]
        exact closure_mono hL_conv (image_closure_subset_closure_image L.continuous ⟨w, hw, rfl⟩)
      have hdp_eq : ODE.autonomousTaylorStep f p (x₀ 0) h = directPoint f k E₀ h := by
        have hx00 : x₀ 0 = E₀.mid := hx₀_sol.1
        simp [directPoint, taylorPoly_def, hpk, hx00]
      have hLw_eq : L w = x₀ h - directPoint f k E₀ h := by
        simpa [L, hdp_eq] using hweq
      rw [← hLw_eq]
      exact hPE_hull hLw
    have hbox_r : x h - x₀ h ∈
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
        (r₀ * Real.exp (μbar * h))
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsep
    refine ⟨directPoint f k E₀ h + (x₀ h - directPoint f k E₀ h), ?_, x h - x₀ h, hbox_r, ?_⟩
    · rw [hP_coe]
      exact ⟨directPoint f k E₀ h, Set.mem_singleton _, x₀ h - directPoint f k E₀ h, hrem_x₀, rfl⟩
    · abel_nf
  have hinter : x h ∈ (P_box : Set (EuclideanSpace ℝ (Fin n))) +
      ((RE_box : Set (EuclideanSpace ℝ (Fin n))) ∩
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) : Set _)) :=
    hdist ▸ ⟨hmem_dir, hmem_tube⟩
  simpa [combinedTermwiseBoxEndEnclosure, hP_coe, hA'_coe] using hinter

/-- Counterexample showing that the literal `p = k - 1` termwise formula in `inc/4-algo.tex:77-89`
is unsound when `h > hbar`, even when all hypotheses of `combinedEndEnclosure_isEndEnclosure`
hold (`f = id` on `EuclideanSpace ℝ (Fin 1)`, `k = 2`, `p = 1`, `E₀ = {1}`, `F₁ = [1, 3]`,
`h = 1`, `hbar = 1 / 16`, `δ = 1 / 4`, `Mbar = 3 / 2`, `μbar = 1`). -/
theorem literalTermwiseEndEnclosure_not_isEndEnclosure_of_gt :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (E₀ F₁_box : IntervalBox 1) (k p : ℕ) (r₀ h hbar Mbar μbar δ : ℝ),
      1 ≤ k ∧ 1 ≤ p ∧ p = k - 1 ∧ 0 ≤ r₀ ∧ 0 < h ∧ 0 < hbar ∧ hbar < h ∧ 0 < δ ∧
      ContDiff ℝ (k : ℕ∞ω) f ∧ ContDiff ℝ (p : ℕ∞ω) f ∧
      Convex ℝ (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (E₀ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.closedBall E₀.mid r₀ ∧
      IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h ∧
      IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h
        (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsLogNormBound f (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) μbar ∧
      (∀ y ∈ (F₁_box : Set (EuclideanSpace ℝ (Fin 1))),
        ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar) ∧
      hbar ≤ hTaylor p h Mbar μbar δ ∧
      (∀ i ≤ Nat.floor (h / hbar),
        IsIVPWellPosed f {taylorSeq f p E₀.mid hbar i} hbar ∧
          imageSet f {taylorSeq f p E₀.mid hbar i} hbar ⊆
            (F₁_box : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      ¬ IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin 1))) h
          ({directPoint f k E₀ h} +
            (closedConvexHull ℝ (directPointError f k
              (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) h) ∩
              ((IntervalBox.centered 0 δ : IntervalBox 1) :
                Set (EuclideanSpace ℝ (Fin 1)))) +
            (directRangeError f k E₀ h ∩
              ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox 1) :
                Set (EuclideanSpace ℝ (Fin 1))))) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let qF : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let E₀ : IntervalBox 1 := IntervalBox.centered q₀ 0
  let F₁_box : IntervalBox 1 := IntervalBox.centered qF 1
  have hmid_E₀ : E₀.mid = q₀ := IntervalBox.mid_centered q₀ 0
  have hE₀_sing : (E₀ : Set (EuclideanSpace ℝ (Fin 1))) = {q₀} := by
    ext x
    rw [SetLike.mem_coe, IntervalBox.mem_centered_iff le_rfl, Set.mem_singleton_iff]
    constructor
    · intro hx; ext i; exact sub_eq_zero.mp (abs_nonpos_iff.mp (hx i))
    · rintro rfl i; simp
  have hf_top : ContDiff ℝ (⊤ : ℕ∞ω) f := contDiff_id
  have hsol_exp : ∀ (p₀ : EuclideanSpace ℝ (Fin 1)) (T : ℝ),
      IsIVPSolution f {p₀} T (fun t ↦ Real.exp t • p₀) := fun p₀ T ↦ by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s • p₀) (Real.exp t • p₀) t := by
      simpa using (Real.hasDerivAt_exp t).smul_const p₀
    exact hd.hasDerivWithinAt
  have hwp_all : ∀ (B : Set (EuclideanSpace ℝ (Fin 1))) {T : ℝ}, 0 < T →
      IsIVPWellPosed f B T := fun B T hT ↦ by
    refine ⟨hT, fun p₀ _ ↦ ⟨fun t ↦ Real.exp t • p₀, hsol_exp p₀ T, fun y hy ↦ ?_⟩⟩
    exact eqOn_of_isIVPSolution (hf_top.of_le le_top).locallyLipschitz hy (hsol_exp p₀ T)
  have h_norm_e1 : ∀ (u : EuclideanSpace ℝ (Fin 1)), ‖u‖ = |u 0| := fun u ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have hq₀_norm : ‖q₀‖ = 1 := by
    rw [h_norm_e1]
    simp [q₀]
  have hF₁_iff : ∀ u : EuclideanSpace ℝ (Fin 1),
      u ∈ (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) ↔ 1 ≤ u 0 ∧ u 0 ≤ 3 := fun u ↦ by
    rw [SetLike.mem_coe, IntervalBox.mem_centered_iff zero_le_one]
    constructor
    · intro hu
      have h0 := abs_le.mp (hu 0)
      have hq : qF.ofLp 0 = 2 := rfl
      exact ⟨by linarith, by linarith⟩
    · intro hu i
      fin_cases i
      change |u.ofLp 0 - qF.ofLp 0| ≤ 1
      have hq : qF.ofLp 0 = 2 := rfl
      rw [hq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_1_16 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 16 : ℝ))
      linarith
    have h2 : Real.exp (1 / 16 : ℝ) * (15 / 16 : ℝ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 16 : ℝ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
    linarith
  have hexp1_lt : Real.exp 1 < 3 := by
    have hpow : Real.exp 1 = (Real.exp (1 / 16 : ℝ)) ^ (16 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc Real.exp 1 = (Real.exp (1 / 16 : ℝ)) ^ 16 := hpow
      _ ≤ (16 / 15 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1_16 16
      _ < 3 := by norm_num
  have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hseq_eq : ∀ i : ℕ, taylorSeq f 1 q₀ (1 / 16) i = ((17 / 16 : ℝ) ^ i) • q₀ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [taylorSeq_succ, ih, taylorPoly_eq_sum_normalizedTaylorCoeff]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        one_smul, normalizedTaylorCoeff_zero, pow_one, normalizedTaylorCoeff_one, f, id_eq]
      rw [smul_smul, ← add_smul, pow_succ]
      congr 1
      ring
  refine ⟨f, E₀, F₁_box, 2, 1, 0, 1, 1 / 16, 3 / 2, 1, 1 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hf_top.of_le le_top, hf_top.of_le le_top, F₁_box.convex_coe, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hE₀_sing, hmid_E₀]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Metric.mem_closedBall_self le_rfl
  · exact hwp_all _ one_pos
  · rw [hmid_E₀]
    rintro z ⟨x, hx, t, ht, rfl⟩
    have hball : (Metric.closedBall q₀ 0 : Set (EuclideanSpace ℝ (Fin 1))) = {q₀} :=
      Metric.closedBall_zero
    have hx' : IsIVPSolution f {q₀} 1 x := hball ▸ hx
    have heq := eqOn_of_isIVPSolution (hf_top.of_le le_top).locallyLipschitz hx' (hsol_exp q₀ 1) ht
    rw [heq, hF₁_iff]
    change 1 ≤ Real.exp t * q₀.ofLp 0 ∧ Real.exp t * q₀.ofLp 0 ≤ 3
    have hq0 : q₀.ofLp 0 = 1 := rfl
    rw [hq0, mul_one]
    exact ⟨Real.one_le_exp ht.1, (Real.exp_le_exp.mpr ht.2).trans hexp1_lt.le⟩
  · intro x _
    have hfd : fderiv ℝ f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      fderiv_fun_id
    rw [hfd]
    rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    refine csSup_le ⟨1, q₀, by simp [hq₀_norm], by simp [hq₀_norm]⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    simp [hv1]
  · intro y hy
    rw [hF₁_iff] at hy
    have hjet : ODE.autonomousJet f 2 y = y := by
      rw [ODE.autonomousJet_two]
      simp [f]
    rw [normalizedTaylorCoeff_def, hjet, norm_smul, Real.norm_eq_abs, h_norm_e1]
    have hy0 : 0 ≤ y 0 := by linarith [hy.1]
    rw [abs_of_nonneg hy0, abs_of_nonneg (by positivity)]
    norm_num
    linarith [hy.2]
  · rw [hTaylor_of_pos one_pos]
    simp only [Nat.cast_one, inv_one, Real.rpow_one, one_mul]
    have hexp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp1_gt
    rw [le_div_iff₀ (mul_pos (by norm_num) hexp_pos)]
    linarith
  · intro i hi
    refine ⟨hwp_all _ (by norm_num), ?_⟩
    rw [hmid_E₀, hseq_eq i]
    rintro z ⟨x, hx, t, ht, rfl⟩
    have heq := eqOn_of_isIVPSolution (hf_top.of_le le_top).locallyLipschitz hx
      (hsol_exp (((17 / 16 : ℝ) ^ i) • q₀) (1 / 16)) ht
    rw [heq, hF₁_iff]
    change 1 ≤ Real.exp t * ((17 / 16 : ℝ) ^ i * q₀.ofLp 0) ∧
      Real.exp t * ((17 / 16 : ℝ) ^ i * q₀.ofLp 0) ≤ 3
    have hq0 : q₀.ofLp 0 = 1 := rfl
    rw [hq0, mul_one]
    have hi16 : i ≤ 16 := by
      have hf16 : Nat.floor ((1 : ℝ) / (1 / 16)) = 16 := by norm_num
      linarith
    have hpow_ge : (1 : ℝ) ≤ (17 / 16 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have hpow_le : (17 / 16 : ℝ) ^ i ≤ (16 / 15 : ℝ) ^ 16 := by
      have h1 : (17 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by
        have h := Real.add_one_le_exp (1 / 16 : ℝ)
        linarith
      calc (17 / 16 : ℝ) ^ i ≤ (Real.exp (1 / 16 : ℝ)) ^ i :=
            pow_le_pow_left₀ (by norm_num) h1 i
        _ ≤ (16 / 15 : ℝ) ^ i := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1_16 i
        _ ≤ (16 / 15 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) hi16
    have hexp_t_ge : 1 ≤ Real.exp t := Real.one_le_exp ht.1
    have hexp_t_le : Real.exp t ≤ Real.exp (1 / 16 : ℝ) := Real.exp_le_exp.mpr ht.2
    refine ⟨one_le_mul_of_one_le_of_one_le hexp_t_ge hpow_ge, ?_⟩
    calc Real.exp t * (17 / 16 : ℝ) ^ i ≤ Real.exp (1 / 16 : ℝ) * (16 / 15 : ℝ) ^ 16 :=
          mul_le_mul hexp_t_le hpow_le (by positivity) (by positivity)
      _ ≤ (16 / 15 : ℝ) * (16 / 15 : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_right hexp_1_16 (by positivity)
      _ = (16 / 15 : ℝ) ^ 17 := by ring
      _ ≤ 3 := by norm_num
  · intro h_end
    have hmem : Real.exp 1 • q₀ ∈ endSet f (E₀ : Set (EuclideanSpace ℝ (Fin 1))) 1 := by
      refine ⟨fun t ↦ Real.exp t • q₀, ?_, rfl⟩
      exact (hsol_exp q₀ 1).mono_init (by rw [hE₀_sing])
    have hsub := h_end hmem
    have hpe_empty : closedConvexHull ℝ
        (directPointError f 2 (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) 1) ∩
        ((IntervalBox.centered 0 (1 / 4) : IntervalBox 1) :
          Set (EuclideanSpace ℝ (Fin 1))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hv_hull, hv_box⟩
      let S_half : IntervalBox 1 := IntervalBox.centered (WithLp.toLp 2 ![1]) (1 / 2)
      have hPE_sub_S : directPointError f 2 (F₁_box : Set (EuclideanSpace ℝ (Fin 1))) 1 ⊆
          (S_half : Set (EuclideanSpace ℝ (Fin 1))) := by
        rintro w ⟨y, hy, rfl⟩
        rw [hF₁_iff] at hy
        rw [SetLike.mem_coe, IntervalBox.mem_centered_iff (by norm_num)]
        intro j
        fin_cases j
        have hjet : ODE.autonomousJet f 2 y = y := by rw [ODE.autonomousJet_two]; simp [f]
        simp only [normalizedTaylorCoeff_def, hjet, one_pow, one_smul, Nat.factorial_two,
          Nat.cast_ofNat]
        change |(2⁻¹ : ℝ) * y.ofLp 0 - 1| ≤ 1 / 2
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [closedConvexHull_eq_closure_convexHull] at hv_hull
      have hv_S := S_half.closedConvexHull_subset hPE_sub_S hv_hull
      rw [SetLike.mem_coe, IntervalBox.mem_centered_iff (by norm_num)] at hv_S
      rw [SetLike.mem_coe, IntervalBox.mem_centered_iff (by norm_num)] at hv_box
      have h0_S := abs_le.mp (hv_S 0)
      have h0_box := abs_le.mp (hv_box 0)
      have hmid1 : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 := rfl
      have h0_zero : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
      rw [hmid1] at h0_S
      rw [h0_zero] at h0_box
      linarith
    rw [hpe_empty, Set.add_empty, Set.empty_add] at hsub
    exact Set.notMem_empty _ hsub

/-- Combined full-enclosure `E₁([0, h]) ∩ F₁` (`inc/4-algo.tex`). -/
@[expose] def combinedFullEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋃ s ∈ Set.Icc 0 h, combinedEndEnclosure f k p E₀ F₁ s hbar r₀ μbar δ) ∩ F₁

/-- Defining formula for `combinedFullEnclosure`. -/
theorem combinedFullEnclosure_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) :
    combinedFullEnclosure f k p E₀ F₁ h hbar r₀ μbar δ =
      (⋃ s ∈ Set.Icc 0 h, combinedEndEnclosure f k p E₀ F₁ s hbar r₀ μbar δ) ∩ F₁ := rfl

/-- Soundness of the combined end-enclosure `E₁(h)` (Section 4) in both branches
(`p ≠ k - 1` and `p = k - 1`). -/
theorem combinedEndEnclosure_isEndEnclosure {n k p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf_k : ContDiff ℝ (k : ℕ∞ω) f) (hf_p : ContDiff ℝ (p : ℕ∞ω) f)
    (hF₁c : Convex ℝ F₁)
    (hE₀_ball : (E₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall E₀.mid r₀)
    (hwp : IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p E₀.mid hbar i} hbar ∧
        imageSet f {taylorSeq f p E₀.mid hbar i} hbar ⊆ F₁) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (combinedEndEnclosure f k p E₀ F₁ h hbar r₀ μbar δ) := by
  have hF₁_E₀ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁ :=
    hF₁.mono_init hE₀_ball
  have hdir : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directEnclosure f k E₀ F₁ h) :=
    endSet_subset_directEnclosure hk hh.le hf_k hF₁_E₀
  have htube : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ)) :=
    (taylorTube_endEnclosure hp hr₀ hh hhbar hδ hf_p hF₁c hwp hF₁ hμ hM hhbar_le himg).mono_init
      hE₀_ball
  unfold combinedEndEnclosure
  split_ifs with hne
  · rintro z hz
    exact ⟨hdir hz, htube hz⟩
  · rintro z ⟨x, hx, rfl⟩
    refine ⟨hdir ⟨x, hx, rfl⟩, ?_⟩
    have hf1 : ContDiff ℝ 1 f := hf_p.of_le (by exact_mod_cast hp)
    have hq₀_mem : E₀.mid ∈ Metric.closedBall E₀.mid r₀ := Metric.mem_closedBall_self hr₀
    let x₀ := ivpSol hwp hq₀_mem
    have hx₀_sol : IsIVPSolution f {E₀.mid} h x₀ :=
      ⟨ivpSol_zero hwp hq₀_mem, (ivpSol_isIVPSolution hwp hq₀_mem).2⟩
    have hF₁_q₀ : IsFullEnclosure f {E₀.mid} h F₁ :=
      hF₁.mono_init (Set.singleton_subset_iff.mpr hq₀_mem)
    have hx_ball : IsIVPSolution f (Metric.closedBall E₀.mid r₀) h x := hx.mono_init hE₀_ball
    have hxF₁ : ∀ s ∈ Set.Icc 0 h, x s ∈ F₁ := fun s hs ↦ hF₁.mem_of_isIVPSolution hx_ball hs
    have hx₀F₁ : ∀ s ∈ Set.Icc 0 h, x₀ s ∈ F₁ := fun s hs ↦ hF₁_q₀.mem_of_isIVPSolution hx₀_sol hs
    have hsep : ‖x h - x₀ h‖ ≤ r₀ * Real.exp (μbar * h) :=
      norm_sub_le_r_mul_exp_of_mem_closedBall hf1 hF₁c hx_ball hx₀_sol hxF₁ hx₀F₁ hμ
        ⟨hh.le, le_rfl⟩
    have htube_c : InTubeRegion x₀ h δ (taylorCurve f p E₀.mid hbar) :=
      taylorCurve_inTubeRegion hp hh hhbar hδ hf_p hF₁c hx₀_sol hF₁_q₀ hμ hM hhbar_le himg
    have hct : ‖x₀ h - taylorCurve f p E₀.mid hbar h‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (inTubeRegion_iff _ _ _ _).mp htube_c h ⟨hh.le, le_rfl⟩
    have hbox_δ : x₀ h - taylorCurve f p E₀.mid hbar h ∈
        ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) := by
      apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) δ
      simpa [Metric.mem_closedBall, dist_eq_norm] using hct
    have hbox_r : x h - x₀ h ∈
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
        (r₀ * Real.exp (μbar * h))
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsep
    refine ⟨taylorCurve f p E₀.mid hbar h + (x₀ h - taylorCurve f p E₀.mid hbar h),
      ⟨taylorCurve f p E₀.mid hbar h, Set.mem_singleton _,
        x₀ h - taylorCurve f p E₀.mid hbar h, hbox_δ, rfl⟩,
      x h - x₀ h, hbox_r, ?_⟩
    abel_nf

private lemma hTaylor_antitone_time {p : ℕ} {s h M μ δ : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hsh : s ≤ h) (hδ : 0 < δ) (hM : 0 ≤ M) :
    hTaylor p h M μ δ ≤ hTaylor p s M μ δ := by
  have hh : 0 < h := lt_of_lt_of_le hs hsh
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hp_inv : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hz : ∀ t, hTaylor p t 0 μ δ = 0 := fun t ↦ by
      rw [hTaylor_def]
      split_ifs with h1 h2
      · simp [Real.zero_rpow hp_inv]
      · simp [Real.zero_rpow hp_inv]
      · have hneg : μ < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
        have hpos_neg : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hneg.le
        simp [Real.zero_rpow hp_inv, min_eq_left hpos_neg]
    rw [hz h, hz s]
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · rw [hTaylor_of_neg hμ_neg, hTaylor_of_neg hμ_neg]
    refine min_le_min ?_ le_rfl
    have hexp_s_neg : Real.exp (μ * s) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hμ_neg hs))
    have hexp_le : Real.exp (μ * h) - 1 ≤ Real.exp (μ * s) - 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsh hμ_neg.le)]
    have hden_s_neg : 2 * M * (Real.exp (μ * s) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hexp_s_neg
    have hden_h_neg : 2 * M * (Real.exp (μ * h) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_lt hexp_le hexp_s_neg)
    have hq : μ * δ / (2 * M * (Real.exp (μ * h) - 1)) ≤
        μ * δ / (2 * M * (Real.exp (μ * s) - 1)) := by
      rw [div_le_iff_of_neg hden_h_neg, div_mul_eq_mul_div, div_le_iff_of_neg hden_s_neg]
      have hden_le : 2 * M * (Real.exp (μ * h) - 1) ≤ 2 * M * (Real.exp (μ * s) - 1) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact mul_le_mul_of_nonpos_left hden_le (mul_neg_of_neg_of_pos hμ_neg hδ).le
    exact Real.rpow_le_rpow
      (div_nonneg_of_nonpos (mul_neg_of_neg_of_pos hμ_neg hδ).le hden_h_neg.le) hq hp_nonneg
  · rw [hTaylor_of_zero, hTaylor_of_zero]
    refine Real.rpow_le_rpow (div_nonneg hδ.le (mul_pos hM_pos hh).le) ?_ hp_nonneg
    exact div_le_div_of_nonneg_left hδ.le (mul_pos hM_pos hs)
      (mul_le_mul_of_nonneg_left hsh hM_pos.le)
  · rw [hTaylor_of_pos hμ_pos, hTaylor_of_pos hμ_pos]
    have hexp_s_pos : 0 < Real.exp (μ * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hs))
    have hexp_h_pos : 0 < Real.exp (μ * h) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hh))
    have hexp_le : Real.exp (μ * s) - 1 ≤ Real.exp (μ * h) - 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsh hμ_pos.le)]
    refine Real.rpow_le_rpow
      (div_nonneg (mul_pos hμ_pos hδ).le (mul_pos hM_pos hexp_h_pos).le) ?_ hp_nonneg
    exact div_le_div_of_nonneg_left (mul_pos hμ_pos hδ).le
      (mul_pos hM_pos hexp_s_pos) (mul_le_mul_of_nonneg_left hexp_le hM_pos.le)

/-- Soundness of the combined full-enclosure `E₁([0, h]) ∩ F₁` (`inc/4-algo.tex`). -/
theorem combinedFullEnclosure_isFullEnclosure {n k p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf_k : ContDiff ℝ (k : ℕ∞ω) f) (hf_p : ContDiff ℝ (p : ℕ∞ω) f)
    (hF₁c : Convex ℝ F₁)
    (hE₀_ball : (E₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall E₀.mid r₀)
    (hwp : IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p E₀.mid hbar i} hbar ∧
        imageSet f {taylorSeq f p E₀.mid hbar i} hbar ⊆ F₁) :
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (combinedFullEnclosure f k p E₀ F₁ h hbar r₀ μbar δ) := by
  have hf1 : ContDiff ℝ 1 f := hf_p.of_le (by exact_mod_cast hp)
  have hF₁_E₀ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁ :=
    hF₁.mono_init hE₀_ball
  rintro z ⟨x, hx, s, hs, rfl⟩
  refine ⟨Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩, hF₁_E₀.mem_of_isIVPSolution hx hs⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · have hF₁_0 : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) 0 F₁ := by
      rintro w ⟨y, hy, t, ht, rfl⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have hsol := (ivpSol_isIVPSolution hwp (hE₀_ball hy.1)).mono_init
        (Set.singleton_subset_iff.mpr (hE₀_ball hy.1))
      have hmem := hF₁.mem_of_isIVPSolution hsol ⟨le_rfl, hh.le⟩
      rwa [ivpSol_zero hwp (hE₀_ball hy.1)] at hmem
    have hdir0 : x 0 ∈ directEnclosure f k E₀ F₁ 0 :=
      endSet_subset_directEnclosure hk le_rfl hf_k hF₁_0 ⟨x, hx.restrict_Icc hs.2, rfl⟩
    have hcurve0 : taylorCurve f p E₀.mid hbar 0 = E₀.mid := by
      simpa using taylorCurve_nat_mul (f := f) (p := p) (q₀ := E₀.mid) hhbar 0
    have hnorm0 : ‖x 0 - taylorCurve f p E₀.mid hbar 0‖ ≤ r₀ := by
      rw [hcurve0, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp (hE₀_ball hx.1)
    unfold combinedEndEnclosure
    split_ifs with hne
    · refine ⟨hdir0, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, mul_zero, Real.exp_zero, mul_one]
      linarith
    · refine ⟨hdir0, ?_⟩
      have h0_δ : (0 : EuclideanSpace ℝ (Fin n)) ∈
          ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) :=
        IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) δ
          (Metric.mem_closedBall_self hδ.le)
      have hbox_r0 : x 0 - taylorCurve f p E₀.mid hbar 0 ∈
          ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * 0)) : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mul_zero, Real.exp_zero, mul_one]
        apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) r₀
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm0
      refine ⟨taylorCurve f p E₀.mid hbar 0 + 0,
        ⟨taylorCurve f p E₀.mid hbar 0, Set.mem_singleton _, 0, h0_δ, rfl⟩,
        x 0 - taylorCurve f p E₀.mid hbar 0, hbox_r0, ?_⟩
      abel_nf
  · have hfloor_le : Nat.floor (s / hbar) ≤ Nat.floor (h / hbar) :=
      Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hhbar.le)
    have hM_nonneg : 0 ≤ Mbar := by
      have hq₀_mem : E₀.mid ∈ Metric.closedBall E₀.mid r₀ := Metric.mem_closedBall_self hr₀
      have hq₀ : E₀.mid ∈ F₁ := by
        have hsol := (ivpSol_isIVPSolution hwp hq₀_mem).mono_init
          (Set.singleton_subset_iff.mpr hq₀_mem)
        have hm := hF₁.mem_of_isIVPSolution hsol ⟨le_rfl, hh.le⟩
        rwa [ivpSol_zero hwp hq₀_mem] at hm
      exact (norm_nonneg _).trans (hM E₀.mid hq₀)
    have hhbar_s : hbar ≤ hTaylor p s Mbar μbar δ :=
      hhbar_le.trans (hTaylor_antitone_time hp hs_pos hs.2 hδ hM_nonneg)
    exact combinedEndEnclosure_isEndEnclosure hk hp hr₀ hs_pos hhbar hδ hf_k hf_p hF₁c
      hE₀_ball (hwp.mono_time_of_contDiff hf1 hs_pos hs.2)
      (hF₁.mono_time hwp hf1.locallyLipschitz hs.2) hμ hM hhbar_s
      (fun i hi ↦ himg i (hi.trans hfloor_le))
      ⟨x, hx.restrict_Icc hs.2, rfl⟩

end DirectAndCombined

end

end Papers.arxiv_2604_19068

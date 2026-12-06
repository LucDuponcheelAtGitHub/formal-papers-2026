module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.ContinuousModel
public import Papers.arxiv_2610_13355.KernelBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pointwise Peridynamic Equations, Solution Correspondence, and Spatial Regularity

This module formalizes the pointwise bounded measurable formulation of the non-linear bond-based
peridynamic evolution equations on $C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega; \mathbb{R}^d))$,
the canonical surjection correspondence with the $L^\infty(\Omega)^d$ continuous solution, the
two-basepoint hyperbolic-cosine Volterra–Grönwall growth estimate, preservation of spatial
continuity and local/global Lipschitz continuity, and the explicit zero-force Lipschitz slope
constant from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free
Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage Criterion*
(`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».ptwEvalZero`, `Papers.«arxiv-2610.13355».ptwHistStretch`,
  `Papers.«arxiv-2610.13355».abs_min_ptwHistStretch_sub_basepoint_le`,
  `Papers.«arxiv-2610.13355».abs_damageFunc_ptwHistStretch_sub_basepoint_le`: pointwise current
  displacement, historical supremum stretch, and two-basepoint damage difference bounds.
- `Papers.«arxiv-2610.13355».ptwForceDensity`, `Papers.«arxiv-2610.13355».ptwOperator`,
  `Papers.«arxiv-2610.13355».lipschitzWith_ptwOperator`,
  `Papers.«arxiv-2610.13355».existsUnique_ptwReducedSol`,
  `Papers.«arxiv-2610.13355».existsUnique_ptwSecondOrderSol`: the pointwise peridynamic operator
  $F^{\mathrm{ptw}}$, its global Lipschitz continuity, and well-posedness.
- `Papers.«arxiv-2610.13355».iotaPushforwardCLM`, `Papers.«arxiv-2610.13355».iotaForcingCLM`,
  `Papers.«arxiv-2610.13355».iotaRestrictCLM_ptwOperator_eq`,
  `Papers.«arxiv-2610.13355».iotaRestrictCLM_ptwSol_eq`: canonical quotient correspondence
  $\iota \circ F^{\mathrm{ptw}} = F \circ \iota_*$ and pointwise solution representation.
- `Papers.«arxiv-2610.13355».regConstCI`, `Papers.«arxiv-2610.13355».regConstCII`,
  `Papers.«arxiv-2610.13355».norm_ptwOperator_apply_sub_le`,
  `Papers.«arxiv-2610.13355».norm_ptwSol_sub_le_cosh_rho`,
  `Papers.«arxiv-2610.13355».norm_ptwSol_sub_le_cosh`: spatial regularity constants, two-basepoint
  operator difference estimate, and hyperbolic-cosine Volterra–Grönwall bound.
- `Papers.«arxiv-2610.13355».continuousAt_ptwSol`,
  `Papers.«arxiv-2610.13355».lipschitzOnWith_ptwSol`,
  `Papers.«arxiv-2610.13355».locallyLipschitz_ptwSol`,
  `Papers.«arxiv-2610.13355».lipschitzWith_ptwSol`,
  `Papers.«arxiv-2610.13355».exists_ptwRep_of_contSol`,
  `Papers.«arxiv-2610.13355».zeroForceLipConst`,
  `Papers.«arxiv-2610.13355».norm_ptwSol_sub_le_zeroForceLipConst`: preservation of continuity and
  local/global Lipschitz continuity and the explicit zero-force Lipschitz bound.

## Source correspondence

- Pointwise well-posedness (`\label{ass:contexptw}`, `\label{eqn:conteqptw}`) and canonical
  correspondence (`\label{eqn:corresp}`): Section 5 (`cnt/propcontsol.tex`, lines 5–52).
- Two-basepoint damage difference (`\label{eqn:bndcontcontMu}`), spatial constants
  (`\label{eqn:defCICII}`), hyperbolic-cosine Grönwall bound (`\label{eqn:fingroenregcontsol}`),
  and spatial regularity (`\label{prop:contcontsol}`): Section 5 (`cnt/propcontsol.tex`,
  lines 78–197).
- Explicit zero-force Lipschitz constant (`\label{eqn:bnd2dexpl}`): Section 6 (`cnt/num.tex`,
  lines 23–28).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Pointwise historical stretch and two-basepoint damage bounds -/

private noncomputable def evalLinftyPtwCLM {A : Type*} [MeasurableSpace A] {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (a : A) : LinftyPtw A B →L[ℝ] B :=
  LinearMap.mkContinuous ⟨⟨fun f ↦ f a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun f ↦ by
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using LinftyPtw.norm_apply_le f a

private noncomputable def evalDiffCLM {A : Type*} [MeasurableSpace A] {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (x xHat : A) : LinftyPtw A B →L[ℝ] B :=
  evalLinftyPtwCLM x - evalLinftyPtwCLM xHat

private theorem min_sSup_range_eq {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    {g : ι → ℝ} (hg : Continuous g) (M : ℝ) :
    min (sSup (Set.range g)) M = sSup (Set.range fun i ↦ min (g i) M) := by
  obtain ⟨i₀, _, hi₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  rw [le_antisymm (csSup_le (Set.range_nonempty g) (by rintro _ ⟨i, rfl⟩; exact hi₀ trivial))
    (le_csSup (isCompact_range hg).bddAbove ⟨i₀, rfl⟩)]
  exact le_antisymm (le_csSup (isCompact_range (hg.min continuous_const)).bddAbove ⟨i₀, rfl⟩)
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact min_le_min_right M (hi₀ trivial)))

private theorem abs_sSup_range_sub_le {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [Nonempty ι] {f₁ f₂ : ι → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {B : ℝ}
    (hB : ∀ i, |f₁ i - f₂ i| ≤ B) : |sSup (Set.range f₁) - sSup (Set.range f₂)| ≤ B := by
  have hle {g₁ g₂ : ι → ℝ} (hg₂ : Continuous g₂) (h : ∀ i, g₁ i - g₂ i ≤ B) :
      sSup (Set.range g₁) - sSup (Set.range g₂) ≤ B := by
    have hsup : sSup (Set.range g₁) ≤ sSup (Set.range g₂) + B := csSup_le (Set.range_nonempty g₁)
      (by rintro _ ⟨i, rfl⟩; linarith [le_csSup (isCompact_range hg₂).bddAbove ⟨i, rfl⟩, h i])
    linarith
  exact abs_sub_le_iff.mpr ⟨hle hf₂ fun i ↦ (abs_le.mp (hB i)).2,
    hle hf₁ fun i ↦ by linarith [(abs_le.mp (hB i)).1]⟩

private theorem continuous_bondStretch_extZero {T : ℝ} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) (x' x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : Set.Icc (-T) (0 : ℝ) ↦
      bondStretch (LinftyPtw.extZeroCLM hΩ (u s)) x' x) := by
  have hc (y : EuclideanSpace ℝ (Fin d)) : Continuous (fun s : Set.Icc (-T) (0 : ℝ) ↦
      LinftyPtw.extZeroCLM hΩ (u s) y) := (evalLinftyPtwCLM (B := Fin d → ℝ) y).continuous.comp
    ((LinftyPtw.extZeroCLM hΩ).continuous.comp u.continuous)
  rw [show (fun s : Set.Icc (-T) (0 : ℝ) ↦ bondStretch (LinftyPtw.extZeroCLM hΩ (u s)) x' x) =
    fun s ↦ ‖WithLp.toLp 2 (LinftyPtw.extZeroCLM hΩ (u s) x' -
      LinftyPtw.extZeroCLM hΩ (u s) x) + (x' - x)‖ / ‖x' - x‖ - 1 from
    funext fun _ ↦ (bondStretch_def _ x' x).trans (vecStretch_def _ _)]
  exact (((((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    ((hc x').sub (hc x))).add continuous_const).norm).div_const ‖x' - x‖).sub continuous_const

private theorem continuous_norm_extZero_sub {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x xHat : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : Set.Icc (-T) (0 : ℝ) ↦
      ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖) :=
  ((evalDiffCLM (B := Fin d → ℝ) x xHat).continuous.comp
    ((LinftyPtw.extZeroCLM hΩ).continuous.comp u.continuous)).norm

/-- Time-zero evaluation $\mathbf{u}(0) \in L^\infty_{\mathrm{ptw}}(\Omega)^d$ of a pointwise
memory trajectory $\mathbf{u} \in C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d)$, returning $0$
when $T < 0$. -/
noncomputable def ptwEvalZero {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) : LinftyPtw Ω (Fin d → ℝ) :=
  if hT : 0 ≤ T then u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ else 0

/-- Explicit unfolding formula for `ptwEvalZero`. -/
theorem ptwEvalZero_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    ptwEvalZero u = if hT : 0 ≤ T then u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ else 0 := by rfl

/-- When $0 \le T$, `ptwEvalZero u` evaluates `u` at $0 \in [-T, 0]$. -/
@[simp]
theorem ptwEvalZero_of_nonneg {T : ℝ} (hT : 0 ≤ T) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    ptwEvalZero u = u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ := by
  rw [ptwEvalZero_def, dite_eq_left_of_eq_true (eq_true hT)]

/-- Time-zero evaluation of the zero pointwise trajectory is zero. -/
@[simp]
theorem ptwEvalZero_zero {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    ptwEvalZero (0 : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) = 0 := by
  rw [ptwEvalZero_def]; split_ifs <;> rfl

/-- Linearity of `ptwEvalZero` with respect to subtraction. -/
theorem ptwEvalZero_sub {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u v : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    ptwEvalZero (u - v) = ptwEvalZero u - ptwEvalZero v := by
  rw [ptwEvalZero_def, ptwEvalZero_def, ptwEvalZero_def]; split_ifs <;> simp

/-- Norm bound $\|\mathbf{u}(0)\|_{L^\infty_{\mathrm{ptw}}(\Omega)^d} \le \|\mathbf{u}\|_{C^0}$. -/
theorem norm_ptwEvalZero_le {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) : ‖ptwEvalZero u‖ ≤ ‖u‖ := by
  rw [ptwEvalZero_def]; split_ifs; exacts [u.norm_coe_le_norm _, by simp [norm_nonneg u]]

/-- Time-zero evaluation of a shifted history $\mathbf{a}_t$ recovers $\mathbf{a}(t)$. -/
@[simp]
theorem ptwEvalZero_historyShift {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (a : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ))) (t : Set.Icc (0 : ℝ) T) :
    ptwEvalZero (historyShift a t) = a t := by
  rw [ptwEvalZero_of_nonneg (t.2.1.trans t.2.2), historyShift_apply_zero]

/-- Pointwise historical maximum stretch $\sup_{s \in [-T, 0]} \mathcal{S}(\mathbf{u}(s), x', x)$
evaluated via the zero-extension of $\mathbf{u}(s)$ to $\mathbb{R}^d$. -/
noncomputable def ptwHistStretch {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x' x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
    bondStretch (LinftyPtw.extZeroCLM hΩ (u s)) x' x)

/-- Explicit unfolding formula for `ptwHistStretch`. -/
theorem ptwHistStretch_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ptwHistStretch hΩ u x' x = sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
      bondStretch (LinftyPtw.extZeroCLM hΩ (u s)) x' x) := by rfl

/-- Trajectory Lipschitz bound for `ptwHistStretch` and its truncation at any cap $M$ when
$0 \le T$ and $x' \ne x$. -/
theorem abs_min_ptwHistStretch_sub_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u v : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) (M : ℝ) :
    |min (ptwHistStretch hΩ u x' x) M - min (ptwHistStretch hΩ v x' x) M| ≤
        2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ ∧
      |ptwHistStretch hΩ u x' x - ptwHistStretch hΩ v x' x| ≤
        2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
  have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT, le_rfl⟩⟩
  have hdiff : |ptwHistStretch hΩ u x' x - ptwHistStretch hΩ v x' x| ≤
      2 * Real.sqrt d / ‖x' - x‖ * ‖u - v‖ := by
    refine abs_sSup_range_sub_le (continuous_bondStretch_extZero hΩ u x' x)
      (continuous_bondStretch_extZero hΩ v x' x) fun s ↦ ?_
    have hdu := abs_vecStretch_sub_le
      (du₁ := LinftyPtw.extZeroCLM hΩ (u s) x' - LinftyPtw.extZeroCLM hΩ (u s) x)
      (du₂ := LinftyPtw.extZeroCLM hΩ (v s) x' - LinftyPtw.extZeroCLM hΩ (v s) x)
      (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)
    rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero, ← bondStretch_def,
      ← bondStretch_def] at hdu
    have hrew : (LinftyPtw.extZeroCLM hΩ (u s) x' - LinftyPtw.extZeroCLM hΩ (u s) x) -
        (LinftyPtw.extZeroCLM hΩ (v s) x' - LinftyPtw.extZeroCLM hΩ (v s) x) =
        LinftyPtw.extZeroCLM hΩ ((u - v) s) x' - LinftyPtw.extZeroCLM hΩ ((u - v) s) x := by
      simp only [ContinuousMap.sub_apply, map_sub, LinftyPtw.sub_apply]; abel
    have hpt (y : EuclideanSpace ℝ (Fin d)) : ‖LinftyPtw.extZeroCLM hΩ ((u - v) s) y‖ ≤ ‖u - v‖ :=
      (LinftyPtw.norm_apply_le _ y).trans
        ((LinftyPtw.norm_extZeroCLM hΩ _).le.trans ((u - v).norm_coe_le_norm s))
    rw [hrew] at hdu
    have hdu_norm : ‖LinftyPtw.extZeroCLM hΩ ((u - v) s) x' -
        LinftyPtw.extZeroCLM hΩ ((u - v) s) x‖ ≤ 2 * ‖u - v‖ :=
      (norm_sub_le _ _).trans (by linarith [hpt x', hpt x])
    exact hdu.trans ((mul_le_mul_of_nonneg_left hdu_norm (by positivity)).trans_eq (by ring))
  have hmin_lip : |min (ptwHistStretch hΩ u x' x) M - min (ptwHistStretch hΩ v x' x) M| ≤
      |ptwHistStretch hΩ u x' x - ptwHistStretch hΩ v x' x| := by
    simpa [Real.dist_eq] using (LipschitzWith.id.min (LipschitzWith.const M)).dist_le_mul
      (ptwHistStretch hΩ u x' x) (ptwHistStretch hΩ v x' x)
  exact ⟨hmin_lip.trans hdiff, hdiff⟩

/-- Truncated two-basepoint historical stretch difference bound with $\|x' - x\|_2^{-1}$ weight for
any cap $M \ge -1$ and $0 \le T$. -/
theorem abs_min_ptwHistStretch_sub_basepoint_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    {M : ℝ} (hM : -1 ≤ M) :
    |min (ptwHistStretch hΩ u x' x) M - min (ptwHistStretch hΩ u x' xHat) M| ≤
      Real.sqrt d / ‖x' - x‖ *
        (sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
            ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖) +
          (M + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT, le_rfl⟩⟩
  rw [ptwHistStretch_def, ptwHistStretch_def,
    min_sSup_range_eq (continuous_bondStretch_extZero hΩ u x' x) M,
    min_sSup_range_eq (continuous_bondStretch_extZero hΩ u x' xHat) M]
  refine abs_sSup_range_sub_le ((continuous_bondStretch_extZero hΩ u x' x).min continuous_const)
    ((continuous_bondStretch_extZero hΩ u x' xHat).min continuous_const) fun s ↦
    (abs_min_bondStretch_sub_basepoint_le (LinftyPtw.extZeroCLM hΩ (u s)) hx hxHat hM).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_csSup (isCompact_range
        (continuous_norm_extZero_sub hΩ u x xHat)).bddAbove ⟨s, rfl⟩) le_rfl) (by positivity))

/-- Truncated two-basepoint historical stretch difference bound with $\|x' - \hat{x}\|_2^{-1}$
weight for any cap $M \ge -1$ and $0 \le T$. -/
theorem abs_min_ptwHistStretch_sub_basepoint_le_right {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat)
    {M : ℝ} (hM : -1 ≤ M) :
    |min (ptwHistStretch hΩ u x' x) M - min (ptwHistStretch hΩ u x' xHat) M| ≤
      Real.sqrt d / ‖x' - xHat‖ *
        (sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
            ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖) +
          (M + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have hbx : ‖WithLp.ofLp (xHat - x)‖ = ‖WithLp.ofLp (x - xHat)‖ := by
    rw [show WithLp.ofLp (xHat - x) = -WithLp.ofLp (x - xHat) by simp [sub_eq_add_neg], norm_neg]
  have hsup : (fun s : Set.Icc (-T) (0 : ℝ) ↦ ‖LinftyPtw.extZeroCLM hΩ (u s) xHat -
      LinftyPtw.extZeroCLM hΩ (u s) x‖) = fun s ↦
      ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖ :=
    funext fun _ ↦ norm_sub_rev _ _
  rw [abs_sub_comm, ← hbx, ← hsup]
  exact abs_min_ptwHistStretch_sub_basepoint_le hT hΩ u hxHat hx hM

/-- Two-basepoint difference bound for the bond-damage function
$\mu(\sup_{s \in [-T, 0]} \mathcal{S}(\mathbf{u}(s), x', \cdot))$ with $\|x' - x\|_2^{-1}$
weight. -/
theorem abs_damageFunc_ptwHistStretch_sub_basepoint_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |damageFunc th (ptwHistStretch hΩ u x' x) - damageFunc th (ptwHistStretch hΩ u x' xHat)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - x‖) *
        (sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
            ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖) +
          (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have hm : |damageFunc th (ptwHistStretch hΩ u x' x) -
      damageFunc th (ptwHistStretch hΩ u x' xHat)| ≤ constitutiveLipConst th *
        |min (ptwHistStretch hΩ u x' x) th.sPos1 - min (ptwHistStretch hΩ u x' xHat) th.sPos1| := by
    simpa [damageFunc_min_sPos1] using abs_damageFunc_sub_le th
      (min (ptwHistStretch hΩ u x' x) th.sPos1) (min (ptwHistStretch hΩ u x' xHat) th.sPos1)
  exact (hm.trans (mul_le_mul_of_nonneg_left
    (abs_min_ptwHistStretch_sub_basepoint_le hT hΩ u hx hxHat th.neg_one_lt_sPos1.le)
    (constitutiveLipConst_pos th).le)).trans_eq (by ring)

/-- Two-basepoint difference bound for the bond-damage function
$\mu(\sup_{s \in [-T, 0]} \mathcal{S}(\mathbf{u}(s), x', \cdot))$ with $\|x' - \hat{x}\|_2^{-1}$
weight. -/
theorem abs_damageFunc_ptwHistStretch_sub_basepoint_le_right {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (th : StretchThresholds)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x xHat : EuclideanSpace ℝ (Fin d)} (hx : x' ≠ x) (hxHat : x' ≠ xHat) :
    |damageFunc th (ptwHistStretch hΩ u x' x) - damageFunc th (ptwHistStretch hΩ u x' xHat)| ≤
      constitutiveLipConst th * (Real.sqrt d / ‖x' - xHat‖) *
        (sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
            ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖) +
          (th.sPos1 + 2) * ‖WithLp.ofLp (x - xHat)‖) := by
  have hbx : ‖WithLp.ofLp (xHat - x)‖ = ‖WithLp.ofLp (x - xHat)‖ := by
    rw [show WithLp.ofLp (xHat - x) = -WithLp.ofLp (x - xHat) by simp [sub_eq_add_neg], norm_neg]
  have hsup : (fun s : Set.Icc (-T) (0 : ℝ) ↦ ‖LinftyPtw.extZeroCLM hΩ (u s) xHat -
      LinftyPtw.extZeroCLM hΩ (u s) x‖) = fun s ↦
      ‖LinftyPtw.extZeroCLM hΩ (u s) x - LinftyPtw.extZeroCLM hΩ (u s) xHat‖ :=
    funext fun _ ↦ norm_sub_rev _ _
  rw [abs_sub_comm, ← hbx, ← hsup]
  exact abs_damageFunc_ptwHistStretch_sub_basepoint_le hT hΩ th u hxHat hx

/-! ### 2. Pointwise peridynamic operator and pointwise well-posedness -/

/-- Pointwise pairwise peridynamic force density $\mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})$
evaluating current displacement and historical maximum stretch on zero-extended profiles. -/
noncomputable def ptwForceDensity {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x' x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  bondForceDensity th ω (LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)) (ptwHistStretch hΩ u) x' x

/-- Explicit unfolding formula for `ptwForceDensity`. -/
theorem ptwForceDensity_def {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ptwForceDensity hΩ th ω u x' x = bondForceDensity th ω
      (LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)) (ptwHistStretch hΩ u) x' x := by rfl

/-- At coinciding points $x' = x$, `ptwForceDensity` vanishes. -/
@[simp]
theorem ptwForceDensity_self {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) (x : EuclideanSpace ℝ (Fin d)) :
    ptwForceDensity hΩ th ω u x x = 0 := bondForceDensity_self th ω _ _ x

/-- Pointwise $\ell^\infty$ bound
$\|\mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})\|_\infty \le |\omega(\|x' - x\|_2)|\,g^+$. -/
theorem norm_ptwForceDensity_le {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (th : StretchThresholds) (ω : ℝ → ℝ)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (x' x : EuclideanSpace ℝ (Fin d)) :
    ‖ptwForceDensity hΩ th ω u x' x‖ ≤ |ω ‖x' - x‖| * forceScalarMax th :=
  norm_bondForceDensity_le th ω _ _ x' x

/-- Pointwise $\ell^\infty$ bound
$\|\mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})\|_\infty \le \omega(\|x' - x\|_2)\,g^+$ for
$x' \ne x$ under `IsKernelIntegrable`. -/
theorem norm_ptwForceDensity_le_of_ne {T : ℝ} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    {x' x : EuclideanSpace ℝ (Fin d)} (hne : x' ≠ x) :
    ‖ptwForceDensity hΩ th ω u x' x‖ ≤ ω ‖x' - x‖ * forceScalarMax th :=
  norm_bondForceDensity_le_of_ne th hω _ _ hne

private theorem measurable_ptwHistStretch {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ptwHistStretch hΩ u p.1 p.2) := by
  have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT, le_rfl⟩⟩
  obtain ⟨J, cJ, dJ⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (-T) (0 : ℝ))
  let f (s : Set.Icc (-T) (0 : ℝ)) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    bondStretch (LinftyPtw.extZeroCLM hΩ (u s)) p.1 p.2
  have hf_meas (s : Set.Icc (-T) (0 : ℝ)) : Measurable (f s) := by
    let w := LinftyPtw.extZeroCLM hΩ (u s)
    have hw := w.stronglyMeasurable.measurable
    have hdu := (hw.comp measurable_fst).sub (hw.comp measurable_snd)
    have hdx : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 - p.2) := measurable_fst.sub measurable_snd
    rw [show f s = fun p ↦ ‖WithLp.toLp 2 (w p.1 - w p.2) + (p.1 - p.2)‖ / ‖p.1 - p.2‖ - 1 from
      funext fun p ↦ (bondStretch_def w p.1 p.2).trans (vecStretch_def _ _)]
    exact (((((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hdu).add
      hdx).norm).div hdx.norm).sub_const 1
  refine measurable_of_Iic fun c ↦ ?_
  have hpre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ptwHistStretch hΩ u p.1 p.2) ⁻¹' Set.Iic c = ⋂ s ∈ J, {p | f s p ≤ c} := by
    ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq,
      ptwHistStretch_def]
    have hcont := continuous_bondStretch_extZero hΩ u p.1 p.2
    refine ⟨fun hc_le s _ ↦ (le_csSup (isCompact_range hcont).bddAbove ⟨s, rfl⟩).trans hc_le,
      fun hJ ↦ csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨s, rfl⟩
    exact ((isClosed_le hcont continuous_const).closure_subset_iff.mpr fun t ht ↦ hJ t ht)
      (dJ.closure_eq.symm ▸ trivial)
  rw [hpre]
  exact MeasurableSet.biInter cJ fun s _ ↦ measurableSet_le (hf_meas s) measurable_const

/-- Joint strong measurability of $(x', x) \mapsto \mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})$
on $\mathbb{R}^d \times \mathbb{R}^d$ for $0 \le T$. -/
theorem stronglyMeasurable_ptwForceDensity {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (th : StretchThresholds)
    {ω : ℝ → ℝ} (hω : Measurable ω) (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ptwForceDensity hΩ th ω u p.1 p.2) :=
  stronglyMeasurable_bondForceDensity th hω
    (LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)).stronglyMeasurable (measurable_ptwHistStretch hT hΩ u)

/-- Everywhere spatial integrability of $x' \mapsto \mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})$
over any bounded measurable domain $\Omega$ for $x \in \Omega$ and $0 \le T$. -/
theorem integrableOn_ptwForceDensity {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (th : StretchThresholds) {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : IntegrableOn (fun x' ↦ ptwForceDensity hΩ th ω u x' x) Ω := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [Subsingleton.elim _ x, ptwForceDensity_self]; exact integrableOn_zero
  · have : NeZero d := ⟨hd⟩
    obtain ⟨R, _, hR_sub⟩ := hΩ_bdd.subset_ball_lt 0 x
    have hint_ker := (integrableOn_ball_center_kernel hω x R).mono_set hR_sub
    have hsm := (stronglyMeasurable_ptwForceDensity hT hΩ th hω.measurable u).comp_measurable
      (measurable_id.prodMk (measurable_const (a := x)))
    exact (hint_ker.mul_const (forceScalarMax th)).mono' hsm.aestronglyMeasurable
      ((ae_restrict_of_ae (ae_iff.mpr (by simp))).mono fun x' hx' ↦
        norm_ptwForceDensity_le_of_ne hΩ th hω u hx')

/-- Pointwise peridynamic operator
$F^{\mathrm{ptw}} : C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d) \to
L^\infty_{\mathrm{ptw}}(\Omega)^d$ mapping $\mathbf{u}$ to
$x \mapsto \int_\Omega \mathbf{f}^{\mathrm{ptw}}(x', x, \mathbf{u})\,\mathrm{d}x'$. -/
noncomputable def ptwOperator {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) : LinftyPtw Ω (Fin d → ℝ) where
  toFun x := ∫ x' in Ω, ptwForceDensity hΩ th ω u x' x.1
  stronglyMeasurable' :=
    (((stronglyMeasurable_ptwForceDensity hT.le hΩ th hω.measurable u).comp_measurable
      measurable_swap).integral_prod_right' (ν := MeasureTheory.volume.restrict Ω)).comp_measurable
      measurable_subtype_coe
  bddAbove_range_nnnorm' := by
    obtain ⟨R, hR_pos, hR_sub⟩ := hΩ_bdd.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin d))
    refine ⟨(forceScalarMax th * ((2 * R) * kernelConstL d ω)).toNNReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hB_nn : 0 ≤ forceScalarMax th * ((2 * R) * kernelConstL d ω) := mul_nonneg
      (forceScalarMax_pos th).le (mul_nonneg (by positivity)
        (kernelConstL_nonneg hω.toIsKernelIntegrable))
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB_nn]
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [Subsingleton.elim _ x.1, ptwForceDensity_self, integral_zero, norm_zero]
      exact hB_nn
    · have : NeZero d := ⟨hd⟩
      have hsub_x : Ω ⊆ Metric.ball x.1 (2 * R) := fun x' hx' ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x'‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hR_sub hx'
        have h2 : ‖x.1‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hR_sub x.2
        linarith [norm_sub_le x' x.1]
      have hint_ball := integrableOn_ball_center_kernel hω.toIsKernelIntegrable x.1 (2 * R)
      have hne_Ω : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume.restrict Ω, x' ≠ x.1 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_B : ∀ᵐ x' : EuclideanSpace ℝ (Fin d)
          ∂MeasureTheory.volume.restrict (Metric.ball x.1 (2 * R)), x' ≠ x.1 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      calc ‖∫ x' in Ω, ptwForceDensity hΩ th ω u x' x.1‖
          ≤ ∫ x' in Ω, ‖ptwForceDensity hΩ th ω u x' x.1‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x' in Ω, ω ‖x' - x.1‖ * forceScalarMax th :=
            integral_mono_ae (integrableOn_ptwForceDensity hT.le hΩ hΩ_bdd th
              hω.toIsKernelIntegrable u x.2).norm ((hint_ball.mono_set hsub_x).mul_const _)
              (hne_Ω.mono fun x' hne ↦
                norm_ptwForceDensity_le_of_ne hΩ th hω.toIsKernelIntegrable u hne)
        _ ≤ (∫ x' in Metric.ball x.1 (2 * R), ω ‖x' - x.1‖) * forceScalarMax th := by
            rw [integral_mul_const]
            exact mul_le_mul_of_nonneg_right (setIntegral_mono_set hint_ball
              (hne_B.mono fun x' hne ↦
                hω.nonneg ‖x' - x.1‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
              (Eventually.of_forall hsub_x)) (forceScalarMax_pos th).le
        _ ≤ forceScalarMax th * ((2 * R) * kernelConstL d ω) :=
            (mul_le_mul_of_nonneg_right
              (setIntegral_ball_center_kernel_le hω.toIsKernelIntegrable x.1 (by positivity))
              (forceScalarMax_pos th).le).trans_eq (mul_comm _ _)

/-- Pointwise evaluation formula for `ptwOperator`. -/
@[simp]
theorem ptwOperator_apply {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) (x : Ω) :
    ptwOperator th hω hT hΩ hΩ_bdd u x = ∫ x' in Ω, ptwForceDensity hΩ th ω u x' x.1 := by rfl

/-- At the zero trajectory, the pointwise peridynamic operator vanishes identically. -/
@[simp]
theorem ptwOperator_zero {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ptwOperator th hω hT hΩ hΩ_bdd 0 = 0 := by
  ext x; rw [ptwOperator_apply, LinftyPtw.zero_apply]
  have hzero (x' : EuclideanSpace ℝ (Fin d)) : ptwForceDensity hΩ th ω
      (0 : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) x' x.1 = 0 := by
    rw [ptwForceDensity_def, ptwEvalZero_zero, map_zero]
    exact bondForceDensity_zero_disp th ω _ x' x.1
  simp [hzero]

/-- Global Lipschitz difference estimate
$\|F^{\mathrm{ptw}}(\mathbf{u}) - F^{\mathrm{ptw}}(\mathbf{v})\|_{L^\infty_{\mathrm{ptw}}(\Omega)^d}
\le L_F \|\mathbf{u} - \mathbf{v}\|_{C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d)}$ for the
pointwise peridynamic operator. -/
theorem norm_ptwOperator_sub_le {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u v : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    ‖ptwOperator th hω hT hΩ hΩ_bdd u - ptwOperator th hω hT hΩ hΩ_bdd v‖ ≤
      contLipConst d th ω * ‖u - v‖ := by
  have hRHS_nn := mul_nonneg (contLipConst_nonneg th hω.toIsKernelIntegrable) (norm_nonneg (u - v))
  refine LinftyPtw.norm_le hRHS_nn fun x ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Subsingleton.elim ((ptwOperator th hω hT hΩ hΩ_bdd u -
      ptwOperator th hω hT hΩ hΩ_bdd v) x) 0, norm_zero]; exact hRHS_nn
  · have : NeZero d := ⟨hd⟩
    let Cfac : ℝ := 2 * Real.sqrt d * (constitutiveLipConst th +
      forceScalarMax th * constitutiveLipConst th + 2 * forceScalarMax th / (th.sNeg1 + 1)) *
      ‖u - v‖
    have hCfac_nn : 0 ≤ Cfac := by
      have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
      have := th.sNeg1_add_one_pos; positivity
    have hu_int := integrableOn_ptwForceDensity hT.le hΩ hΩ_bdd th hω.toIsKernelIntegrable u x.2
    have hv_int := integrableOn_ptwForceDensity hT.le hΩ hΩ_bdd th hω.toIsKernelIntegrable v x.2
    rw [LinftyPtw.sub_apply, ptwOperator_apply, ptwOperator_apply, ← integral_sub hu_int hv_int]
    have hmp : MeasurePreserving (fun x' : EuclideanSpace ℝ (Fin d) ↦ x' - x.1) volume volume := by
      simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x.1)
    have hdom_int := (hmp.integrable_comp_of_integrable hω.integrable).const_mul Cfac
    have hne_ae : ∀ᵐ x' : EuclideanSpace ℝ (Fin d) ∂MeasureTheory.volume, x' ≠ x.1 :=
      ae_iff.mpr (by simp)
    have hptw : ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω,
        ‖ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω v x' x.1‖ ≤
          Cfac * (ω ‖x' - x.1‖ / ‖x' - x.1‖) := by
      filter_upwards [ae_restrict_of_ae hne_ae] with x' hne
      have hdx : x' - x.1 ≠ 0 := sub_ne_zero.mpr hne
      have hω_nn : 0 ≤ ω ‖x' - x.1‖ := hω.nonneg ‖x' - x.1‖ (norm_pos_iff.mpr hdx)
      let u0 := LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)
      let v0 := LinftyPtw.extZeroCLM hΩ (ptwEvalZero v)
      have hdu_le : ‖(u0 x' - u0 x.1) - (v0 x' - v0 x.1)‖ ≤ 2 * ‖u - v‖ := by
        have hpt (y : EuclideanSpace ℝ (Fin d)) : ‖u0 y - v0 y‖ ≤ ‖u - v‖ := by
          rw [show u0 y - v0 y = LinftyPtw.extZeroCLM hΩ (ptwEvalZero (u - v)) y by
            simp [u0, v0, ptwEvalZero_sub]]
          exact (LinftyPtw.norm_apply_le _ y).trans
            ((LinftyPtw.norm_extZeroCLM hΩ _).le.trans (norm_ptwEvalZero_le (u - v)))
        rw [show (u0 x' - u0 x.1) - (v0 x' - v0 x.1) = (u0 x' - v0 x') - (u0 x.1 - v0 x.1) by abel]
        exact (norm_sub_le _ _).trans (by linarith [hpt x', hpt x.1])
      have hmin_le := (abs_min_ptwHistStretch_sub_le hT.le hΩ u v hne th.sPos1).1
      have hterm := norm_bondForceTerm_sub_le th (du₁ := u0 x' - u0 x.1) (du₂ := v0 x' - v0 x.1)
        hdx hdx (ptwHistStretch hΩ u x' x.1) (ptwHistStretch hΩ v x' x.1)
      rw [sub_self, WithLp.ofLp_zero, norm_zero, mul_zero, add_zero] at hterm
      have hterm' : ‖(forceScalar th (bondStretch u0 x' x.1) *
          damageFunc th (ptwHistStretch hΩ u x' x.1)) • bondDir u0 x' x.1 -
        (forceScalar th (bondStretch v0 x' x.1) *
          damageFunc th (ptwHistStretch hΩ v x' x.1)) • bondDir v0 x' x.1‖ ≤ Cfac / ‖x' - x.1‖ := by
        have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
        have h3 := th.sNeg1_add_one_pos
        rw [bondStretch_def, bondStretch_def, bondDir_def, bondDir_def]
        refine (hterm.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hdu_le (by positivity))
          (mul_le_mul_of_nonneg_left hmin_le (by positivity)))
          (mul_le_mul_of_nonneg_left hdu_le (by positivity)))).trans_eq ?_
        dsimp [Cfac]; field_simp [h3.ne', norm_ne_zero_iff.mpr hdx]
      have hfactor : ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω v x' x.1 =
          ω ‖x' - x.1‖ • ((forceScalar th (bondStretch u0 x' x.1) *
            damageFunc th (ptwHistStretch hΩ u x' x.1)) • bondDir u0 x' x.1 -
          (forceScalar th (bondStretch v0 x' x.1) *
            damageFunc th (ptwHistStretch hΩ v x' x.1)) • bondDir v0 x' x.1) := by
        ext i; simp [ptwForceDensity_def, bondForceDensity_def, u0, v0]; ring
      rw [hfactor, norm_smul, Real.norm_of_nonneg hω_nn]
      exact (mul_le_mul_of_nonneg_left hterm' hω_nn).trans_eq (by ring)
    have hint_eq : (∫ x' : EuclideanSpace ℝ (Fin d), ω ‖x' - x.1‖ / ‖x' - x.1‖) =
        kernelConstL d ω := by
      rw [kernelConstL_def]
      exact hmp.integral_comp (Homeomorph.subRight x.1).measurableEmbedding (fun ζ ↦ ω ‖ζ‖ / ‖ζ‖)
    calc ‖∫ x' in Ω, (ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω v x' x.1)‖
        ≤ ∫ x' in Ω, ‖ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω v x' x.1‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x' in Ω, Cfac * (ω ‖x' - x.1‖ / ‖x' - x.1‖) :=
          integral_mono_ae (hu_int.sub hv_int).norm hdom_int.integrableOn hptw
      _ ≤ ∫ x' : EuclideanSpace ℝ (Fin d), Cfac * (ω ‖x' - x.1‖ / ‖x' - x.1‖) :=
          setIntegral_le_integral hdom_int (hne_ae.mono fun x' hne ↦ mul_nonneg hCfac_nn
            (div_nonneg (hω.nonneg ‖x' - x.1‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
              (norm_nonneg _)))
      _ = contLipConst d th ω * ‖u - v‖ := by
          rw [integral_const_mul, hint_eq, contLipConst_def]; dsimp [Cfac]; ring

/-- Global Lipschitz continuity of $F^{\mathrm{ptw}}$ on
$C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ with Lipschitz constant `contLipConst d th ω`. -/
theorem lipschitzWith_ptwOperator {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    LipschitzWith (contLipConst d th ω).toNNReal (ptwOperator th hω hT hΩ hΩ_bdd) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ (contLipConst_nonneg th hω.toIsKernelIntegrable)]
      using norm_ptwOperator_sub_le th hω hT hΩ hΩ_bdd u v

/-- Existence and uniqueness of the order-reduced solution
$U_{\mathrm{ptw}} \in C^1([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d \times
L^\infty_{\mathrm{ptw}}(\Omega)^d)$ to the pointwise peridynamic initial-value problem. -/
theorem existsUnique_ptwReducedSol {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ))) (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) :
    ∃! U : C1Space T (LinftyPtw Ω (Fin d → ℝ) × LinftyPtw Ω (Fin d → ℝ)),
      IsReducedMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ U :=
  existsUnique_reducedMemorySol hT hρ (lipschitzWith_ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀

/-- Well-posedness of the pointwise peridynamic evolution equations: for $\rho > 0$, $T > 0$,
pointwise initial data $u_0, v_0 \in L^\infty_{\mathrm{ptw}}(\Omega)^d$, and external body force
$\mathbf{b} \in C^0([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$, there exists a unique solution
$\mathbf{u}_{\mathrm{ptw}} \in C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$. -/
theorem existsUnique_ptwSecondOrderSol {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ))) (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) :
    ∃! u : C2Space T (LinftyPtw Ω (Fin d → ℝ)),
      IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u :=
  existsUnique_secondOrderMemorySol hT hρ (lipschitzWith_ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀

/-! ### 3. Canonical surjection correspondence between pointwise and $L^\infty$ solutions -/

private noncomputable def postcompIotaCLM (X : Type*) [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) :
    C(X, LinftyPtw Ω (Fin d → ℝ)) →L[ℝ] C(X, SpatialLp d Ω) :=
  let ι := LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (B := Fin d → ℝ)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (⟨ι, ι.continuous⟩ : C(_, _)).comp u
      map_add' := fun u v ↦ ContinuousMap.ext fun s ↦ ι.map_add (u s) (v s)
      map_smul' := fun c u ↦ ContinuousMap.ext fun s ↦ ι.map_smul c (u s) }
    1 fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      exact fun s ↦ (LinftyPtw.norm_iotaRestrictCLM_apply_le hΩ volume (u s)).trans
        (u.norm_coe_le_norm s)

/-- Bounded linear post-composition operator
$\iota_* : C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d) \to C^0([-T, 0], L^\infty(\Omega)^d)$
induced by `LinftyPtw.iotaRestrictCLM`. -/
noncomputable def iotaPushforwardCLM (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) :
    C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)) →L[ℝ] C(Set.Icc (-T) (0 : ℝ), SpatialLp d Ω) :=
  postcompIotaCLM (Set.Icc (-T) (0 : ℝ)) hΩ

/-- Evaluation of `iotaPushforwardCLM` at time $s \in [-T, 0]$. -/
@[simp]
theorem iotaPushforwardCLM_apply (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ)))
    (s : Set.Icc (-T) (0 : ℝ)) :
    iotaPushforwardCLM T hΩ u s = LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (u s) := by rfl

/-- The operator norm of `iotaPushforwardCLM T hΩ` is at most $1$. -/
theorem norm_iotaPushforwardCLM_le (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) : ‖iotaPushforwardCLM T hΩ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
    exact fun s ↦ (LinftyPtw.norm_iotaRestrictCLM_apply_le hΩ volume (u s)).trans
      (u.norm_coe_le_norm s)

/-- Bounded linear post-composition operator mapping forcing trajectories in
$C^0([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ to $C^0([0, T], L^\infty(\Omega)^d)$. -/
noncomputable def iotaForcingCLM (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) :
    C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)) →L[ℝ] C(Set.Icc (0 : ℝ) T, SpatialLp d Ω) :=
  postcompIotaCLM (Set.Icc (0 : ℝ) T) hΩ

/-- Evaluation of `iotaForcingCLM` at time $t \in [0, T]$. -/
@[simp]
theorem iotaForcingCLM_apply (T : ℝ) {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (t : Set.Icc (0 : ℝ) T) :
    iotaForcingCLM T hΩ b t = LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (b t) := by rfl

/-- Operator intertwining identity $\iota \circ F^{\mathrm{ptw}} = F \circ \iota_*$ on
$C^0([-T, 0], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ for any convergent kernel $\omega$. -/
theorem iotaRestrictCLM_ptwOperator_eq {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) :
    LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume
      (ptwOperator th hω.toIsMonotoneKernel hT hΩ hΩ_bdd u) =
      contOperator th hω.toIsAdmissibleKernel hT Ω (iotaPushforwardCLM T hΩ u) := by
  refine Lp.ext ?_
  have heval : contEvalZero (iotaPushforwardCLM T hΩ u) =
      LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (ptwEvalZero u) := by
    rw [contEvalZero_of_nonneg hT.le, ptwEvalZero_of_nonneg hT.le, iotaPushforwardCLM_apply]
  have hu0_ae : (contEvalZero (iotaPushforwardCLM T hΩ u) :
      EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω]
      LinftyPtw.extZeroCLM hΩ (ptwEvalZero u) :=
    heval ▸ LinftyPtw.iotaRestrictCLM_ae_eq hΩ MeasureTheory.volume (ptwEvalZero u)
  have hhist_ae := jointHistStretch_of_continuous_ptw hT hΩ u (u := iotaPushforwardCLM T hΩ u) rfl
  refine (LinftyPtw.iotaRestrictCLM_ae_eq hΩ MeasureTheory.volume _).trans (EventuallyEq.trans ?_
    (contOperator_ae_eq th hω.toIsAdmissibleKernel hT Ω (iotaPushforwardCLM T hΩ u)).symm)
  filter_upwards [ae_restrict_mem hΩ, hu0_ae, hhist_ae] with x hx_mem hx_u0 hx_hist
  rw [LinftyPtw.extZeroCLM_apply_of_mem hΩ _ hx_mem, ptwOperator_apply]
  refine integral_congr_ae ?_
  filter_upwards [hu0_ae, hx_hist] with x' hx'_u0 hx'_hist
  by_cases hne : x' = x
  · subst hne; simp
  · have hbs : bondStretch (contEvalZero (iotaPushforwardCLM T hΩ u)) x' x =
        bondStretch (LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)) x' x := by
      rw [bondStretch_def, bondStretch_def, hx'_u0, hx_u0]
    have hbd : bondDir (contEvalZero (iotaPushforwardCLM T hΩ u)) x' x =
        bondDir (LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)) x' x := by
      rw [bondDir_def, bondDir_def, hx'_u0, hx_u0]
    rw [ptwForceDensity_def, contForceDensity_def, bondForceDensity_def, bondForceDensity_def,
      hbs, hbd, hx'_hist hne, ← ptwHistStretch_def]

/-- Trajectory correspondence: the pointwise solution $\mathbf{u}_{\mathrm{ptw}} \in
C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ projects under `LinftyPtw.iotaRestrictCLM` to the
$L^\infty(\Omega)^d$ continuous solution $\mathbf{u}$ at every time $t \in [0, T]$ (together with
its first time derivative in `C1Space`). -/
theorem iotaRestrictCLM_ptwSol_eq {d : ℕ} (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ))) (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ))
    {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ
      (ptwOperator th hω.toIsMonotoneKernel hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    {u_cont : C2Space T (SpatialLp d Ω)}
    (hu_cont : IsSecondOrderMemorySol hT.le ρ
      (contOperator th hω.toIsAdmissibleKernel hT Ω) (iotaForcingCLM T hΩ b)
      (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume u₀)
      (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume v₀) u_cont) :
    ContinuousLinearMap.mapC1 (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume) T
        u_ptw.toC1Space = u_cont.toC1Space ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (u_ptw t) = u_cont t := by
  let ι := LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (B := Fin d → ℝ)
  let ιProd := ι.prodMap ι
  let U_push := ContinuousLinearMap.mapC1 ιProd T u_ptw.toReduced
  have hred_ptw := (isReducedMemorySol_toReduced_iff hT.le hρ
    (ptwOperator th hω.toIsMonotoneKernel hT hΩ hΩ_bdd) b u₀ v₀ u_ptw).mpr hu_ptw
  have hred_cont := (isReducedMemorySol_toReduced_iff hT.le hρ
    (contOperator th hω.toIsAdmissibleKernel hT Ω) (iotaForcingCLM T hΩ b)
    (ι u₀) (ι v₀) u_cont).mpr hu_cont
  have hιProd (p : LinftyPtw Ω (Fin d → ℝ) × LinftyPtw Ω (Fin d → ℝ)) :
      ιProd p = (ι p.1, ι p.2) := rfl
  have hred_push : IsReducedMemorySol hT.le ρ
      (contOperator th hω.toIsAdmissibleKernel hT Ω) (iotaForcingCLM T hΩ b)
      (ι u₀) (ι v₀) U_push := by
    refine ⟨fun t ↦ ?_, ?_⟩
    · have ht := (congrArg ιProd (hred_ptw.1 t)).trans (hιProd _)
      rw [← ContinuousLinearMap.mapC1_derivMap ιProd T u_ptw.toReduced t] at ht
      have hfst : ContinuousMap.fst.comp U_push.toContinuousMap =
          (⟨ι, ι.continuous⟩ : C(_, _)).comp (ContinuousMap.fst.comp
            u_ptw.toReduced.toContinuousMap) := ContinuousMap.ext fun s ↦
        (congrArg Prod.fst (ContinuousLinearMap.mapC1_apply ιProd T u_ptw.toReduced s)).trans
          (congrArg Prod.fst (hιProd _))
      have hhist : iotaPushforwardCLM T hΩ (historyShift
          (ContinuousMap.fst.comp u_ptw.toReduced.toContinuousMap) t) =
          historyShift (ContinuousMap.fst.comp U_push.toContinuousMap) t := by
        rw [hfst]; exact ContinuousLinearMap.comp_historyShift ι _ t
      have hfst_eq : ι (u_ptw.toReduced t).2 = (U_push t).2 := ((congrArg Prod.snd
        (ContinuousLinearMap.mapC1_apply ιProd T u_ptw.toReduced t)).trans
        (congrArg Prod.snd (hιProd _))).symm
      have hsnd_eq : ι (ρ⁻¹ • (ptwOperator th hω.toIsMonotoneKernel hT hΩ hΩ_bdd (historyShift
          (ContinuousMap.fst.comp u_ptw.toReduced.toContinuousMap) t) + b t)) =
          ρ⁻¹ • (contOperator th hω.toIsAdmissibleKernel hT Ω (historyShift
            (ContinuousMap.fst.comp U_push.toContinuousMap) t) + iotaForcingCLM T hΩ b t) := by
        rw [map_smul, map_add]; dsimp only [ι]
        rw [iotaRestrictCLM_ptwOperator_eq th hω, hhist, iotaForcingCLM_apply]
      exact ht.trans (Prod.ext hfst_eq hsnd_eq)
    · exact (ContinuousLinearMap.mapC1_apply ιProd T u_ptw.toReduced ⟨0, le_rfl, hT.le⟩).trans
        ((congrArg ιProd hred_ptw.2).trans (hιProd (u₀, v₀)))
  have hU_eq : U_push = u_cont.toReduced :=
    (existsUnique_contReducedSol Ω th hω.toIsAdmissibleKernel hT hρ
      (iotaForcingCLM T hΩ b) (ι u₀) (ι v₀)).unique hred_push hred_cont
  have hptw_eq : ∀ t : Set.Icc (0 : ℝ) T, ι (u_ptw t) = u_cont t := fun t ↦ by
    have hlhs : (U_push t).1 = ι (u_ptw t) := by
      rw [ContinuousLinearMap.mapC1_apply, hιProd, C2Space.toReduced_apply]
    exact hlhs.symm.trans ((congrArg (fun V : C1Space T (SpatialLp d Ω × SpatialLp d Ω) ↦
      (V t).1) hU_eq).trans (congrArg Prod.fst (C2Space.toReduced_apply u_cont t)))
  exact ⟨C1Space.ext_of_pos hT fun t ↦
    (ContinuousLinearMap.mapC1_apply ι T u_ptw.toC1Space t).trans (hptw_eq t), hptw_eq⟩

/-! ### 4. Two-basepoint operator estimate and hyperbolic-cosine Volterra–Grönwall bound -/

/-- First spatial regularity constant
$C_I = 4\sqrt{d}\frac{g^+}{S^-_1 + 1} + 2\sqrt{d}\ell(S^+_1 + 2) + 2\sqrt{d}\ell g^+(S^+_1 + 2)$
governing the $\ell^\infty$ coordinate increment $\|x - \hat{x}\|_\infty$. -/
noncomputable def regConstCI (d : ℕ) (th : StretchThresholds) : ℝ :=
  4 * Real.sqrt d * (forceScalarMax th / (th.sNeg1 + 1)) +
    2 * Real.sqrt d * constitutiveLipConst th * (th.sPos1 + 2) +
    2 * Real.sqrt d * constitutiveLipConst th * forceScalarMax th * (th.sPos1 + 2)

/-- Explicit formula for `regConstCI`. -/
theorem regConstCI_def (d : ℕ) (th : StretchThresholds) :
    regConstCI d th = 4 * Real.sqrt d * (forceScalarMax th / (th.sNeg1 + 1)) +
      2 * Real.sqrt d * constitutiveLipConst th * (th.sPos1 + 2) +
      2 * Real.sqrt d * constitutiveLipConst th * forceScalarMax th * (th.sPos1 + 2) := by rfl

/-- Non-negativity of `regConstCI d th` in every dimension $d$. -/
theorem regConstCI_nonneg (d : ℕ) (th : StretchThresholds) : 0 ≤ regConstCI d th := by
  rw [regConstCI_def]; have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos
  have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos; positivity

/-- Strict positivity $C_I > 0$ in positive spatial dimension $d \ge 1$. -/
theorem regConstCI_pos (d : ℕ) [NeZero d] (th : StretchThresholds) : 0 < regConstCI d th := by
  rw [regConstCI_def]; have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos
  have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos; positivity

/-- Second spatial regularity constant
$C_{II} = 4\sqrt{d}\frac{g^+}{S^-_1 + 1} + 2\sqrt{d}\ell + 2\sqrt{d}\ell g^+$ governing the
historical displacement difference inside the Volterra–Grönwall kernel. -/
noncomputable def regConstCII (d : ℕ) (th : StretchThresholds) : ℝ :=
  4 * Real.sqrt d * (forceScalarMax th / (th.sNeg1 + 1)) +
    2 * Real.sqrt d * constitutiveLipConst th +
    2 * Real.sqrt d * constitutiveLipConst th * forceScalarMax th

/-- Explicit formula for `regConstCII`. -/
theorem regConstCII_def (d : ℕ) (th : StretchThresholds) :
    regConstCII d th = 4 * Real.sqrt d * (forceScalarMax th / (th.sNeg1 + 1)) +
      2 * Real.sqrt d * constitutiveLipConst th +
      2 * Real.sqrt d * constitutiveLipConst th * forceScalarMax th := by rfl

/-- Non-negativity of `regConstCII d th` in every dimension $d$. -/
theorem regConstCII_nonneg (d : ℕ) (th : StretchThresholds) : 0 ≤ regConstCII d th := by
  rw [regConstCII_def]; have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos
  have := constitutiveLipConst_pos th; positivity

/-- Strict positivity $C_{II} > 0$ in positive spatial dimension $d \ge 1$. -/
theorem regConstCII_pos (d : ℕ) [NeZero d] (th : StretchThresholds) : 0 < regConstCII d th := by
  rw [regConstCII_def]; have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have := forceScalarMax_pos th; have := th.sNeg1_add_one_pos
  have := constitutiveLipConst_pos th; positivity

/-- Two-basepoint spatial difference bound for $F^{\mathrm{ptw}}(\mathbf{u})$ comparing evaluations
at $x, \hat{x} \in \Omega$ in dimension $d \ge 2$. -/
theorem norm_ptwOperator_apply_sub_le {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ}
    {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u : C(Set.Icc (-T) (0 : ℝ), LinftyPtw Ω (Fin d → ℝ))) (x xHat : Ω) :
    ‖ptwOperator th hω hT hΩ hΩ_bdd u x - ptwOperator th hω hT hΩ hΩ_bdd u xHat‖ ≤
      forceScalarMax th * (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
        regConstCI d th * kernelConstL d ω * ‖WithLp.ofLp (x.1 - xHat.1)‖ +
        regConstCII d th * kernelConstL d ω *
          sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ ‖u s x - u s xHat‖) := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT.le, le_rfl⟩⟩
  have hu_int := integrableOn_ptwForceDensity hT.le hΩ hΩ_bdd th hω.toIsKernelIntegrable u x.2
  have huHat_int := integrableOn_ptwForceDensity hT.le hΩ hΩ_bdd th hω.toIsKernelIntegrable u xHat.2
  rw [ptwOperator_apply, ptwOperator_apply, ← integral_sub hu_int huHat_int]
  let duHist : ℝ := sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦ ‖u s x - u s xHat‖)
  let dxInf : ℝ := ‖WithLp.ofLp (x.1 - xHat.1)‖
  let Kcoeff : ℝ := regConstCI d th * dxInf + regConstCII d th * duHist
  have hcont_diff : Continuous (fun s : Set.Icc (-T) (0 : ℝ) ↦ ‖u s x - u s xHat‖) :=
    ((evalDiffCLM (B := Fin d → ℝ) x xHat).continuous.comp u.continuous).norm
  have hdu0_le : ‖LinftyPtw.extZeroCLM hΩ (ptwEvalZero u) x.1 -
      LinftyPtw.extZeroCLM hΩ (ptwEvalZero u) xHat.1‖ ≤ duHist := by
    rw [LinftyPtw.extZeroCLM_apply_coe, LinftyPtw.extZeroCLM_apply_coe, ptwEvalZero_of_nonneg hT.le]
    exact le_csSup (isCompact_range hcont_diff).bddAbove ⟨⟨0, neg_nonpos.mpr hT.le, le_rfl⟩, rfl⟩
  have hKcoeff_nn : 0 ≤ Kcoeff := add_nonneg (mul_nonneg (regConstCI_nonneg d th) (norm_nonneg _))
    (mul_nonneg (regConstCII_nonneg d th) ((norm_nonneg _).trans hdu0_le))
  have hint_diff := ((integrable_abs_kernel_sub_translate hd hω x.1 xHat.1).const_mul
    (forceScalarMax th)).integrableOn (s := Ω)
  have hint_semi := (integrableOn_semiTranslated_kernel hd hω Ω xHat.1 x.1).const_mul Kcoeff
  have hptw : ∀ᵐ x' ∂MeasureTheory.volume.restrict Ω,
      ‖ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω u x' xHat.1‖ ≤
        forceScalarMax th * |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖| +
          Kcoeff * (ω ‖x' - xHat.1‖ / ‖x' - x.1‖) := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x' | ¬x' ≠ x.1} = 0)),
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x' | ¬x' ≠ xHat.1} = 0))] with x' hx' hx'Hat
    let u0 := LinftyPtw.extZeroCLM hΩ (ptwEvalZero u)
    let term (z : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
      (forceScalar th (bondStretch u0 x' z) * damageFunc th (ptwHistStretch hΩ u x' z)) •
        bondDir u0 x' z
    have hsplit : ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω u x' xHat.1 =
        (ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖) • term x.1 +
          ω ‖x' - xHat.1‖ • (term x.1 - term xHat.1) := by
      ext i; simp [ptwForceDensity_def, bondForceDensity_def, term, u0]; ring
    have hterm_norm : ‖term x.1‖ ≤ forceScalarMax th := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
      have h1 : |damageFunc th (ptwHistStretch hΩ u x' x.1)| * ‖bondDir u0 x' x.1‖ ≤ 1 := by
        nlinarith [abs_damageFunc_le_one th (ptwHistStretch hΩ u x' x.1),
          norm_bondDir_le_one u0 x' x.1, abs_nonneg (damageFunc th (ptwHistStretch hΩ u x' x.1)),
          norm_nonneg (bondDir u0 x' x.1)]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
        (by simpa using abs_forceScalar_le th (bondStretch u0 x' x.1))
    have hpart1 : ‖(ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖) • term x.1‖ ≤
        forceScalarMax th * |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hterm_norm (abs_nonneg _)
    have hωHat_nn := hω.nonneg ‖x' - xHat.1‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hx'Hat))
    have hbf := norm_bondForceTerm_sub_basepoint_le th u0 hx' hx'Hat
      (ptwHistStretch hΩ u x' x.1) (ptwHistStretch hΩ u x' xHat.1)
    have hhist_min : |min (ptwHistStretch hΩ u x' x.1) th.sPos1 -
        min (ptwHistStretch hΩ u x' xHat.1) th.sPos1| ≤
        Real.sqrt d / ‖x' - x.1‖ * (duHist + (th.sPos1 + 2) * dxInf) := by
      simpa [duHist, dxInf] using abs_min_ptwHistStretch_sub_basepoint_le hT.le hΩ u hx' hx'Hat
        th.neg_one_lt_sPos1.le
    have hterm_diff : ‖term x.1 - term xHat.1‖ ≤ Kcoeff / ‖x' - x.1‖ := by
      have hpos_r : 0 < ‖x' - x.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
      have := constitutiveLipConst_pos th; have := forceScalarMax_pos th
      have hs1 := th.sNeg1_add_one_pos; have := th.sPos1_add_two_pos
      refine (hbf.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hdu0_le le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_left hhist_min (by positivity)))
        (mul_le_mul_of_nonneg_left (add_le_add hdu0_le le_rfl) (by positivity)))).trans ?_
      rw [le_div_iff₀ hpos_r]
      have hrew : (constitutiveLipConst th * (Real.sqrt d / ‖x' - x.1‖) *
            (duHist + (th.sPos1 + 2) * dxInf) + forceScalarMax th * constitutiveLipConst th *
            (Real.sqrt d / ‖x' - x.1‖ * (duHist + (th.sPos1 + 2) * dxInf)) +
          forceScalarMax th * (2 * Real.sqrt d / ((th.sNeg1 + 1) * ‖x' - x.1‖)) *
            (duHist + dxInf)) * ‖x' - x.1‖ = (1 / 2) * Kcoeff := by
        dsimp [Kcoeff]; rw [regConstCI_def, regConstCII_def]; field_simp [hpos_r.ne', hs1.ne']; ring
      rw [hrew]; linarith
    rw [hsplit]; refine (norm_add_le _ _).trans (add_le_add hpart1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hωHat_nn]
    exact (mul_le_mul_of_nonneg_left hterm_diff hωHat_nn).trans_eq (by ring)
  calc ‖∫ x' in Ω, (ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω u x' xHat.1)‖
      ≤ ∫ x' in Ω, ‖ptwForceDensity hΩ th ω u x' x.1 - ptwForceDensity hΩ th ω u x' xHat.1‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x' in Ω, (forceScalarMax th * |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖| +
          Kcoeff * (ω ‖x' - xHat.1‖ / ‖x' - x.1‖)) :=
        integral_mono_ae (hu_int.sub huHat_int).norm (hint_diff.add hint_semi) hptw
    _ ≤ forceScalarMax th * (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
          Kcoeff * kernelConstL d ω := by
        rw [integral_add hint_diff hint_semi, integral_const_mul, integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (setIntegral_semiTranslated_kernel_le hd hω Ω xHat.1 x.1) hKcoeff_nn)
    _ = _ := by dsimp [Kcoeff, duHist, dxInf]; ring

private theorem double_intervalIntegral_eq {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℝ) :
    (∫ s in (0 : ℝ)..a, ∫ τ in (0 : ℝ)..s, φ τ) = ∫ τ in (0 : ℝ)..a, (a - τ) * φ τ := by
  let I₀ (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, φ τ
  let I₁ (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, τ * φ τ
  have hsφ : Continuous (fun τ : ℝ ↦ τ * φ τ) := continuous_id.mul hφ
  have hI₀_d (s : ℝ) : HasDerivAt I₀ (φ s) s := intervalIntegral.integral_hasDerivAt_right
    (hφ.intervalIntegrable 0 s) (hφ.stronglyMeasurableAtFilter volume (𝓝 s)) hφ.continuousAt
  have hI₁_d (s : ℝ) : HasDerivAt I₁ (s * φ s) s := intervalIntegral.integral_hasDerivAt_right
    (hsφ.intervalIntegrable 0 s) (hsφ.stronglyMeasurableAtFilter volume (𝓝 s)) hsφ.continuousAt
  let K (s : ℝ) : ℝ := s * I₀ s - I₁ s
  have hK_d (s : ℝ) : HasDerivAt K (I₀ s) s :=
    (((hasDerivAt_id s).mul (hI₀_d s)).sub (hI₁_d s)).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hK_d s)
    ((Differentiable.continuous fun s ↦ (hI₀_d s).differentiableAt).intervalIntegrable 0 a),
    show K 0 = 0 by simp [K, I₀, I₁], sub_zero]
  exact ((by simp [I₀, I₁, intervalIntegral.integral_const_mul] :
    a * I₀ a - I₁ a = (∫ τ in (0 : ℝ)..a, a * φ τ) - ∫ τ in (0 : ℝ)..a, τ * φ τ).trans
    (intervalIntegral.integral_sub ((hφ.intervalIntegrable 0 a).const_mul a)
      (hsφ.intervalIntegrable 0 a)).symm).trans
    (intervalIntegral.integral_congr fun _ _ ↦ by ring)

private theorem intervalIntegral_sub_linear_eq (a : ℝ) :
    (∫ τ in (0 : ℝ)..a, (a - τ)) = (1 / 2) * a ^ 2 := by
  let P (τ : ℝ) : ℝ := a * τ - (1 / 2) * (τ * τ)
  have hP (τ : ℝ) : HasDerivAt P (a - τ) τ := (((hasDerivAt_id τ).const_mul a).sub
    (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul (1 / 2 : ℝ))).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hP τ)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 a)]
  dsimp [P]; ring

/-- General-density ($\rho > 0$) hyperbolic-cosine Volterra–Grönwall two-basepoint bound for
solutions $\mathbf{u}_{\mathrm{ptw}} \in C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ in
dimension $d \ge 2$. -/
theorem norm_ptwSol_sub_le_cosh_rho {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ}
    {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (t : Set.Icc (0 : ℝ) T) (x xHat : Ω) :
    ‖u_ptw t x - u_ptw t xHat‖ ≤
      (ρ⁻¹ * t.1 * (∫ s in (0 : ℝ)..t.1,
          ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) +
        t.1 * ‖v₀ x - v₀ xHat‖ + ‖u₀ x - u₀ xHat‖ +
        (1 / 2) * t.1 ^ 2 * ρ⁻¹ * forceScalarMax th *
          (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
        (1 / 2) * t.1 ^ 2 * ρ⁻¹ * regConstCI d th * kernelConstL d ω *
          ‖WithLp.ofLp (x.1 - xHat.1)‖) *
        Real.cosh (t.1 * Real.sqrt (ρ⁻¹ * regConstCII d th * kernelConstL d ω)) := by
  let L : LinftyPtw Ω (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := evalDiffCLM x xHat
  let diffTraj : C(Set.Icc (0 : ℝ) T, Fin d → ℝ) := (⟨L, L.continuous⟩ : C(_, _)).comp
    u_ptw.toContinuousMap
  let Δ (r : ℝ) : ℝ := ‖historyShift diffTraj (clampIcc hT.le r)‖
  have hΔ_cont : Continuous Δ :=
    ((continuous_historyShift diffTraj).comp (continuous_clampIcc hT.le)).norm
  let C : ℝ := ρ⁻¹ * regConstCII d th * kernelConstL d ω
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) (regConstCII_nonneg d th))
    (kernelConstL_nonneg hω.toIsKernelIntegrable)
  let bDiff : C(Set.Icc (0 : ℝ) T, Fin d → ℝ) := (⟨L, L.continuous⟩ : C(_, _)).comp b
  let bExt (s : ℝ) : ℝ :=
    ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖
  have hbClamp_cont : Continuous (fun s : ℝ ↦ ‖bDiff (clampIcc hT.le s)‖) :=
    (bDiff.continuous.comp (continuous_clampIcc hT.le)).norm
  have hbInt_eq (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) T) :
      (∫ s in (0 : ℝ)..r, bExt s) = ∫ s in (0 : ℝ)..r, ‖bDiff (clampIcc hT.le s)‖ :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr.1] at hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hr.2⟩
      dsimp [bExt, bDiff, L, evalDiffCLM, evalLinftyPtwCLM]
      rw [extend_Icc_of_mem _ hsT, clampIcc_of_mem hT.le hsT]; rfl
  let Kconst : ℝ := ρ⁻¹ * (forceScalarMax th * (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
    regConstCI d th * kernelConstL d ω * ‖WithLp.ofLp (x.1 - xHat.1)‖)
  have hKconst_nn : 0 ≤ Kconst := mul_nonneg (inv_nonneg.mpr hρ.le) (add_nonneg (mul_nonneg
    (forceScalarMax_pos th).le (integral_nonneg fun _ ↦ abs_nonneg _)) (mul_nonneg (mul_nonneg
    (regConstCI_nonneg d th) (kernelConstL_nonneg hω.toIsKernelIntegrable)) (norm_nonneg _)))
  let A (r : ℝ) : ℝ := ρ⁻¹ * r * (∫ s in (0 : ℝ)..r, bExt s) + r * ‖v₀ x - v₀ xHat‖ +
    ‖u₀ x - u₀ xHat‖ + (1 / 2) * r ^ 2 * ρ⁻¹ * forceScalarMax th *
      (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
    (1 / 2) * r ^ 2 * ρ⁻¹ * regConstCI d th * kernelConstL d ω * ‖WithLp.ofLp (x.1 - xHat.1)‖
  have hA_mono : MonotoneOn A (Set.Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    have hb₁_nn : 0 ≤ ∫ s in (0 : ℝ)..r₁, bExt s := by
      rw [hbInt_eq r₁ hr₁]; exact intervalIntegral.integral_nonneg hr₁.1 fun _ _ ↦ norm_nonneg _
    have hb_le : (∫ s in (0 : ℝ)..r₁, bExt s) ≤ ∫ s in (0 : ℝ)..r₂, bExt s := by
      rw [hbInt_eq r₁ hr₁, hbInt_eq r₂ hr₂, ← intervalIntegral.integral_add_adjacent_intervals
        (hbClamp_cont.intervalIntegrable 0 r₁) (hbClamp_cont.intervalIntegrable r₁ r₂)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hr₁₂
        fun s (_ : s ∈ Set.Icc r₁ r₂) ↦ norm_nonneg (bDiff (clampIcc hT.le s))]
    have hA_rew (r : ℝ) : A r = ρ⁻¹ * r * (∫ s in (0 : ℝ)..r, bExt s) +
        r * ‖v₀ x - v₀ xHat‖ + ‖u₀ x - u₀ xHat‖ + (1 / 2) * r ^ 2 * Kconst := by
      dsimp [A, Kconst]; ring
    rw [hA_rew r₁, hA_rew r₂]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hr₁₂
      (inv_nonneg.mpr hρ.le)) hb_le hb₁_nn (mul_nonneg (inv_nonneg.mpr hρ.le) hr₂.1))
      (mul_le_mul_of_nonneg_right hr₁₂ (norm_nonneg _))) le_rfl) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hr₁₂ 2) (by positivity)) hKconst_nn)
  let w₁ := ContinuousLinearMap.mapC1 L T u_ptw.toC1Space
  let vC1 : C1Space T (LinftyPtw Ω (Fin d → ℝ)) :=
    ⟨u_ptw.derivMap, u_ptw.deriv2Map, u_ptw.hasDeriv2WithinAt_Icc⟩
  let w₂ := ContinuousLinearMap.mapC1 L T vC1
  let qClamp (τ : ℝ) : Fin d → ℝ := w₂.derivMap (clampIcc hT.le τ)
  have hqClamp_cont : Continuous qClamp := w₂.derivMap.continuous.comp (continuous_clampIcc hT.le)
  have hineq (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) T) :
      Δ r ≤ A r + ∫ s in (0 : ℝ)..r, (r - s) * C * Δ s := by
    have hA_nn : 0 ≤ A r := (show 0 ≤ A 0 by dsimp [A]; simp [norm_nonneg]).trans
      (hA_mono ⟨le_rfl, hT.le⟩ hr hr.1)
    have hint_CΔ_nn : 0 ≤ ∫ s in (0 : ℝ)..r, (r - s) * C * Δ s := intervalIntegral.integral_nonneg
      hr.1 fun s hs ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hC_nn) (norm_nonneg _)
    dsimp only [Δ]; rw [clampIcc_of_mem hT.le hr]
    refine norm_historyShift_le_of_prefix diffTraj ⟨r, hr⟩ (add_nonneg hA_nn hint_CΔ_nn)
      fun σ hσr ↦ ?_
    have hw₁0 : w₁ ⟨0, le_rfl, hT.le⟩ = u₀ x - u₀ xHat := by
      simp [w₁, L, evalDiffCLM, evalLinftyPtwCLM, hu_ptw.2.1]
    have hw₂0 : w₂ ⟨0, le_rfl, hT.le⟩ = v₀ x - v₀ xHat := by
      simp [w₂, vC1, L, evalDiffCLM, evalLinftyPtwCLM, hu_ptw.2.2]
    have hvel_eq (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) σ.1) :
        Function.extend Subtype.val w₁.derivMap 0 s =
          (v₀ x - v₀ xHat) + ∫ τ in (0 : ℝ)..s, qClamp τ := by
      rw [Set.uIcc_of_le σ.2.1] at hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans σ.2.2⟩
      have hw₁d : w₁.derivMap ⟨s, hsT⟩ = w₂ ⟨s, hsT⟩ := by simp [w₁, w₂, vC1]
      rw [extend_Icc_of_mem _ hsT, hw₁d, sub_eq_iff_eq_add'.mp (C1Space.ftc hT w₂ ⟨s, hsT⟩), hw₂0]
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hτ
      have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1, (hτ.2.trans hs.2).trans σ.2.2⟩
      rw [extend_Icc_of_mem _ hτT, show qClamp τ = w₂.derivMap ⟨τ, hτT⟩ from
        congrArg w₂.derivMap (clampIcc_of_mem hT.le hτT)]
    have hinner_cont : Continuous (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, qClamp τ) :=
      Differentiable.continuous fun s ↦ (intervalIntegral.integral_hasDerivAt_right
        (hqClamp_cont.intervalIntegrable 0 s) (hqClamp_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hqClamp_cont.continuousAt).differentiableAt
    have hrep : diffTraj σ = (u₀ x - u₀ xHat) + σ.1 • (v₀ x - v₀ xHat) +
        ∫ s in (0 : ℝ)..σ.1, ∫ τ in (0 : ℝ)..s, qClamp τ := by
      rw [show diffTraj σ = w₁ σ by simp [diffTraj, w₁],
        sub_eq_iff_eq_add'.mp (C1Space.ftc hT w₁ σ), hw₁0, intervalIntegral.integral_congr hvel_eq,
        intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 σ.1)
          (hinner_cont.intervalIntegrable 0 σ.1), intervalIntegral.integral_const, sub_zero,
        add_assoc]
    have hnorm_dbl : ‖∫ s in (0 : ℝ)..σ.1, ∫ τ in (0 : ℝ)..s, qClamp τ‖ ≤
        ∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * ‖qClamp τ‖ := by
      have hn_int : IntervalIntegrable (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, ‖qClamp τ‖) volume 0 σ.1 :=
        (Differentiable.continuous fun s ↦ (intervalIntegral.integral_hasDerivAt_right
          (hqClamp_cont.norm.intervalIntegrable 0 s) (hqClamp_cont.norm.stronglyMeasurableAtFilter
            volume (𝓝 s)) hqClamp_cont.norm.continuousAt).differentiableAt).intervalIntegrable 0 σ.1
      exact (intervalIntegral.norm_integral_le_integral_norm σ.2.1).trans
        ((intervalIntegral.integral_mono_on σ.2.1 (hinner_cont.norm.intervalIntegrable 0 σ.1) hn_int
          fun s hs ↦ intervalIntegral.norm_integral_le_integral_norm hs.1).trans_eq
          (double_intervalIntegral_eq hqClamp_cont.norm σ.1))
    have hq_ptw (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) σ.1) : (σ.1 - τ) * ‖qClamp τ‖ ≤
        (σ.1 - τ) * Kconst + (σ.1 - τ) * C * Δ τ + ρ⁻¹ * σ.1 * ‖bDiff (clampIcc hT.le τ)‖ := by
      have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans σ.2.2⟩
      let τSub : Set.Icc (0 : ℝ) T := ⟨τ, hτT⟩
      have hq_eq : qClamp τ = ρ⁻¹ • (L (ptwOperator th hω hT hΩ hΩ_bdd
          (historyShift u_ptw.toContinuousMap τSub) + b τSub)) := by
        dsimp [qClamp]; rw [clampIcc_of_mem hT.le hτT, ContinuousLinearMap.mapC1_derivMap]
        have hode := congrArg (ρ⁻¹ • ·) (hu_ptw.1 τSub)
        rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] at hode
        change L (u_ptw.deriv2Map τSub) = _; rw [hode, map_smul]
      have hsup_le : sSup (Set.range fun s : Set.Icc (-T) (0 : ℝ) ↦
          ‖historyShift u_ptw.toContinuousMap τSub s x -
            historyShift u_ptw.toContinuousMap τSub s xHat‖) ≤ Δ τ := by
        have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT.le, le_rfl⟩⟩
        dsimp [Δ]; rw [clampIcc_of_mem hT.le hτT]; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨s, rfl⟩
        exact (congrArg norm (congrArg (· s)
          (ContinuousLinearMap.comp_historyShift L u_ptw.toContinuousMap τSub))).trans_le
          ((historyShift diffTraj τSub).norm_coe_le_norm s)
      have hop_le' : ‖L (ptwOperator th hω hT hΩ hΩ_bdd
          (historyShift u_ptw.toContinuousMap τSub))‖ ≤
          forceScalarMax th * (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
            regConstCI d th * kernelConstL d ω * ‖WithLp.ofLp (x.1 - xHat.1)‖ +
            regConstCII d th * kernelConstL d ω * Δ τ :=
        (norm_ptwOperator_apply_sub_le hd th hω hT hΩ hΩ_bdd
          (historyShift u_ptw.toContinuousMap τSub) x xHat).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsup_le (mul_nonneg (regConstCII_nonneg d th)
            (kernelConstL_nonneg hω.toIsKernelIntegrable))))
      have hq_norm : ‖qClamp τ‖ ≤ Kconst + C * Δ τ + ρ⁻¹ * ‖bDiff (clampIcc hT.le τ)‖ := by
        rw [hq_eq, map_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
          clampIcc_of_mem hT.le hτT]
        refine ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hρ.le)).trans
          (mul_le_mul_of_nonneg_left (add_le_add hop_le' le_rfl) (inv_nonneg.mpr hρ.le))).trans_eq
          (by dsimp [Kconst, C, bDiff]; ring)
      linarith [mul_le_mul_of_nonneg_left hq_norm (sub_nonneg.mpr hτ.2),
        mul_le_mul_of_nonneg_right (show σ.1 - τ ≤ σ.1 by linarith [hτ.1])
          (mul_nonneg (inv_nonneg.mpr hρ.le) (norm_nonneg (bDiff (clampIcc hT.le τ))))]
    have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (σ.1 - τ) * Kconst) volume 0 σ.1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 σ.1
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (σ.1 - τ) * C * Δ τ) volume 0 σ.1 :=
      (((continuous_const.sub continuous_id).mul continuous_const).mul
        hΔ_cont).intervalIntegrable 0 σ.1
    have hint3 : IntervalIntegrable (fun τ : ℝ ↦ ρ⁻¹ * σ.1 * ‖bDiff (clampIcc hT.le τ)‖)
        volume 0 σ.1 := (continuous_const.mul hbClamp_cont).intervalIntegrable 0 σ.1
    have hdbl_bound : (∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * ‖qClamp τ‖) ≤ (1 / 2) * σ.1 ^ 2 * Kconst +
        (∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * C * Δ τ) + ρ⁻¹ * σ.1 * ∫ τ in (0 : ℝ)..σ.1, bExt τ := by
      have hmono := intervalIntegral.integral_mono_on σ.2.1
        (((continuous_const.sub continuous_id).mul hqClamp_cont.norm).intervalIntegrable 0 σ.1)
        ((hint1.add hint2).add hint3) hq_ptw
      rwa [intervalIntegral.integral_add (hint1.add hint2) hint3, intervalIntegral.integral_add
        hint1 hint2, intervalIntegral.integral_mul_const, intervalIntegral_sub_linear_eq σ.1,
        intervalIntegral.integral_const_mul, ← hbInt_eq σ.1 σ.2] at hmono
    have hvol_mono : (∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * C * Δ τ) ≤
        ∫ τ in (0 : ℝ)..r, (r - τ) * C * Δ τ := by
      have hint_r (p q : ℝ) : IntervalIntegrable (fun τ : ℝ ↦ (r - τ) * C * Δ τ) volume p q :=
        (((continuous_const.sub continuous_id).mul continuous_const).mul
          hΔ_cont).intervalIntegrable p q
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_r 0 σ.1) (hint_r σ.1 r)]
      have h1 := intervalIntegral.integral_mono_on σ.2.1 hint2 (hint_r 0 σ.1) fun τ _ ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hσr τ) hC_nn)
          (norm_nonneg _)
      have h2 := intervalIntegral.integral_nonneg (μ := volume) hσr fun τ hτ ↦ mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hτ.2) hC_nn) (norm_nonneg (historyShift diffTraj
          (clampIcc hT.le τ)))
      dsimp [Δ] at h1 ⊢; linarith
    calc ‖diffTraj σ‖
        ≤ ‖u₀ x - u₀ xHat‖ + σ.1 * ‖v₀ x - v₀ xHat‖ + ((1 / 2) * σ.1 ^ 2 * Kconst +
            (∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * C * Δ τ) + ρ⁻¹ * σ.1 * ∫ τ in (0 : ℝ)..σ.1, bExt τ) :=
          by rw [hrep]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl (by rw [norm_smul, Real.norm_of_nonneg σ.2.1])))
            (hnorm_dbl.trans hdbl_bound))
      _ = A σ.1 + ∫ τ in (0 : ℝ)..σ.1, (σ.1 - τ) * C * Δ τ := by dsimp [A, Kconst]; ring
      _ ≤ A r + ∫ τ in (0 : ℝ)..r, (r - τ) * C * Δ τ := add_le_add (hA_mono σ.2 hr hσr) hvol_mono
  have hle_Δ : ‖u_ptw t x - u_ptw t xHat‖ ≤ Δ t.1 := by
    dsimp [Δ]; rw [clampIcc_of_mem hT.le t.2]; exact norm_le_norm_historyShift_of_le diffTraj le_rfl
  exact hle_Δ.trans (volterra_gronwall_cosh hT.le hC_nn hΔ_cont.continuousOn hA_mono hineq t.1 t.2)

/-- Unit-density ($\rho = 1$) hyperbolic-cosine Volterra–Grönwall two-basepoint bound for
solutions $\mathbf{u}_{\mathrm{ptw}} \in C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ in
dimension $d \ge 2$. -/
theorem norm_ptwSol_sub_le_cosh {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ}
    {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le 1 (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (t : Set.Icc (0 : ℝ) T) (x xHat : Ω) :
    ‖u_ptw t x - u_ptw t xHat‖ ≤
      (t.1 * (∫ s in (0 : ℝ)..t.1,
          ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) +
        t.1 * ‖v₀ x - v₀ xHat‖ + ‖u₀ x - u₀ xHat‖ +
        (1 / 2) * t.1 ^ 2 * forceScalarMax th *
          (∫ x' in Ω, |ω ‖x' - x.1‖ - ω ‖x' - xHat.1‖|) +
        (1 / 2) * t.1 ^ 2 * regConstCI d th * kernelConstL d ω *
          ‖WithLp.ofLp (x.1 - xHat.1)‖) *
        Real.cosh (t.1 * Real.sqrt (regConstCII d th * kernelConstL d ω)) := by
  simpa only [inv_one, one_mul, mul_one] using
    norm_ptwSol_sub_le_cosh_rho hd th hω hT hΩ hΩ_bdd zero_lt_one b u₀ v₀ hu_ptw t x xHat

/-! ### 5. Spatial continuity, Lipschitz preservation, and explicit zero-force slope bound -/

private theorem norm_ptwSol_sub_le_translate {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ}
    {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (t : Set.Icc (0 : ℝ) T) (x xHat : Ω) :
    ‖u_ptw t x - u_ptw t xHat‖ ≤
      (ρ⁻¹ * t.1 * (∫ s in (0 : ℝ)..t.1,
          ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) +
        t.1 * ‖v₀ x - v₀ xHat‖ + ‖u₀ x - u₀ xHat‖ +
        (1 / 2) * t.1 ^ 2 * ρ⁻¹ * (kernelLipDimConst d * forceScalarMax th + regConstCI d th) *
          kernelConstL d ω * ‖x.1 - xHat.1‖) *
        Real.cosh (t.1 * Real.sqrt (ρ⁻¹ * regConstCII d th * kernelConstL d ω)) := by
  refine (norm_ptwSol_sub_le_cosh_rho hd th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw t x xHat).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le)
  have ht2 : 0 ≤ (1 / 2 : ℝ) * t.1 ^ 2 * ρ⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left (setIntegral_abs_kernel_sub_translate_le hd hω Ω x.1 xHat.1)
    (mul_nonneg ht2 (forceScalarMax_pos th).le), mul_le_mul_of_nonneg_left
    (norm_ofLp_le (x.1 - xHat.1)) (mul_nonneg (mul_nonneg ht2 (regConstCI_nonneg d th))
      (kernelConstL_nonneg hω.toIsKernelIntegrable))]

/-- Preservation of spatial continuity at $x_0 \in \Omega$: if $u_0$, $v_0$, and $\mathbf{b}(s)$
(for every $s \in [0, T]$) are continuous at $x_0$, then $\mathbf{u}_{\mathrm{ptw}}(t)$ is
continuous at $x_0$ for every $t \in [0, T]$. -/
theorem continuousAt_ptwSol {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    {x₀ : Ω} (hu₀ : ContinuousAt u₀ x₀) (hv₀ : ContinuousAt v₀ x₀)
    (hb : ∀ s : Set.Icc (0 : ℝ) T, ContinuousAt (b s) x₀) (t : Set.Icc (0 : ℝ) T) :
    ContinuousAt (u_ptw t) x₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let F (xHat : Ω) (s : ℝ) : ℝ :=
    ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x₀ - b τ xHat) 0 s‖
  have hb_dct : Tendsto (fun xHat : Ω ↦ ∫ s in Set.Ioc (0 : ℝ) t.1, F xHat s) (𝓝 x₀)
      (𝓝 (∫ _ in Set.Ioc (0 : ℝ) t.1, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * ‖b‖) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · refine Eventually.of_forall fun xHat ↦ ?_
      let L : LinftyPtw Ω (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := evalDiffCLM x₀ xHat
      exact (((continuousOn_extend_Icc ((⟨L, L.continuous⟩ : C(_, _)).comp b)).norm).mono
        fun s (hs : s ∈ Set.Ioc 0 t.1) ↦ ⟨hs.1.le, hs.2.trans t.2.2⟩).aestronglyMeasurable
        measurableSet_Ioc
    · refine Eventually.of_forall fun xHat ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), extend_Icc_of_mem _ hsT]
      exact (norm_sub_le _ _).trans (by
        linarith [(LinftyPtw.norm_apply_le (b ⟨s, hsT⟩) x₀).trans (b.norm_coe_le_norm _),
          (LinftyPtw.norm_apply_le (b ⟨s, hsT⟩) xHat).trans (b.norm_coe_le_norm _)])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      exact (by simpa using ((tendsto_const_nhds (x := b ⟨s, hsT⟩ x₀)).sub
        (hb ⟨s, hsT⟩)).norm : Tendsto (fun xHat : Ω ↦ ‖b ⟨s, hsT⟩ x₀ - b ⟨s, hsT⟩ xHat‖)
        (𝓝 x₀) (𝓝 0)).congr fun xHat ↦ by dsimp [F]; rw [extend_Icc_of_mem _ hsT]
  have hb_int_t : Tendsto (fun xHat : Ω ↦ ∫ s in (0 : ℝ)..t.1, F xHat s) (𝓝 x₀) (𝓝 0) := by
    simpa [intervalIntegral.integral_of_le t.2.1] using hb_dct
  have hdx_t : Tendsto (fun xHat : Ω ↦ ‖x₀.1 - xHat.1‖) (𝓝 x₀) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds (x := x₀.1)).sub (continuous_subtype_val.continuousAt (x := x₀))).norm
  have hv₀_t : Tendsto (fun xHat : Ω ↦ ‖v₀ x₀ - v₀ xHat‖) (𝓝 x₀) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v₀ x₀)).sub hv₀).norm
  have hu₀_t : Tendsto (fun xHat : Ω ↦ ‖u₀ x₀ - u₀ xHat‖) (𝓝 x₀) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u₀ x₀)).sub hu₀).norm
  let CK := (1 / 2) * t.1 ^ 2 * ρ⁻¹ * (kernelLipDimConst d * forceScalarMax th + regConstCI d th) *
    kernelConstL d ω
  let Ccosh := Real.cosh (t.1 * Real.sqrt (ρ⁻¹ * regConstCII d th * kernelConstL d ω))
  have hup_t : Tendsto (fun xHat : Ω ↦
      (ρ⁻¹ * t.1 * (∫ s in (0 : ℝ)..t.1, F xHat s) + t.1 * ‖v₀ x₀ - v₀ xHat‖ +
        ‖u₀ x₀ - u₀ xHat‖ + CK * ‖x₀.1 - xHat.1‖) * Ccosh) (𝓝 x₀) (𝓝 0) := by
    simpa using ((((hb_int_t.const_mul (ρ⁻¹ * t.1)).add (hv₀_t.const_mul t.1)).add
      hu₀_t).add (hdx_t.const_mul CK)).mul_const Ccosh
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun xHat ↦ ?_) hup_t
  rw [norm_sub_rev]
  exact norm_ptwSol_sub_le_translate hd th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw t x₀ xHat

/-- Uniform-in-time subset Lipschitz preservation: if $u_0$, $v_0$, and $\mathbf{b}(s)$ (for all
$s \in [0, T]$) are $K_0$-Lipschitz on $U \subseteq \Omega$, then there exists $K^* \ge 0$
independent of $t$ such that $\mathbf{u}_{\mathrm{ptw}}(t)$ is $K^*$-Lipschitz on $U$ for all
$t \in [0, T]$. -/
theorem lipschitzOnWith_ptwSol {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (U : Set Ω) (K₀ : ℝ≥0) (hu₀ : LipschitzOnWith K₀ u₀ U) (hv₀ : LipschitzOnWith K₀ v₀ U)
    (hb : ∀ s : Set.Icc (0 : ℝ) T, LipschitzOnWith K₀ (b s) U) :
    ∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) T, LipschitzOnWith KStar (u_ptw t) U := by
  let C := ρ⁻¹ * regConstCII d th * kernelConstL d ω
  let Kpref : ℝ := ρ⁻¹ * T ^ 2 * (K₀ : ℝ) + T * (K₀ : ℝ) + (K₀ : ℝ) + (1 / 2) * T ^ 2 * ρ⁻¹ *
    (kernelLipDimConst d * forceScalarMax th + regConstCI d th) * kernelConstL d ω
  have hKpref_nn : 0 ≤ Kpref := by
    dsimp [Kpref]; have := (forceScalarMax_pos th).le; have := (kernelLipDimConst_pos d).le
    have := regConstCI_nonneg d th; have := kernelConstL_nonneg hω.toIsKernelIntegrable; positivity
  let Lval : ℝ := Kpref * Real.cosh (T * Real.sqrt C)
  have hLval_nn : 0 ≤ Lval := mul_nonneg hKpref_nn (Real.cosh_pos _).le
  refine ⟨Lval.toNNReal, fun t ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun x hx xHat hxHat ↦ ?_⟩
  have hd_eq : dist x xHat = ‖x.1 - xHat.1‖ := Subtype.dist_eq x xHat ▸ dist_eq_norm x.1 xHat.1
  rw [Real.coe_toNNReal Lval hLval_nn, dist_eq_norm, hd_eq]
  have hu₀_le : ‖u₀ x - u₀ xHat‖ ≤ (K₀ : ℝ) * ‖x.1 - xHat.1‖ := by
    simpa [dist_eq_norm, hd_eq] using lipschitzOnWith_iff_dist_le_mul.mp hu₀ x hx xHat hxHat
  have hv₀_le : ‖v₀ x - v₀ xHat‖ ≤ (K₀ : ℝ) * ‖x.1 - xHat.1‖ := by
    simpa [dist_eq_norm, hd_eq] using lipschitzOnWith_iff_dist_le_mul.mp hv₀ x hx xHat hxHat
  have hb_int_le : (∫ s in (0 : ℝ)..t.1,
      ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) ≤
      t.1 * ((K₀ : ℝ) * ‖x.1 - xHat.1‖) := by
    let L : LinftyPtw Ω (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := evalDiffCLM x xHat
    let gMap : C(Set.Icc (0 : ℝ) T, Fin d → ℝ) := (⟨L, L.continuous⟩ : C(_, _)).comp b
    refine (intervalIntegral.integral_mono_on t.2.1
      ((intervalIntegrable_extend_Icc gMap ⟨0, le_rfl, hT.le⟩ t).norm)
      ((continuous_const (y := (K₀ : ℝ) * ‖x.1 - xHat.1‖)).intervalIntegrable 0 t.1)
      fun s hs ↦ ?_).trans_eq (by simp [smul_eq_mul]; ring)
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [extend_Icc_of_mem gMap hsT]
    simpa [gMap, L, evalDiffCLM, evalLinftyPtwCLM, dist_eq_norm, hd_eq] using
      lipschitzOnWith_iff_dist_le_mul.mp (hb ⟨s, hsT⟩) x hx xHat hxHat
  have hcosh_le : Real.cosh (t.1 * Real.sqrt C) ≤ Real.cosh (T * Real.sqrt C) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg t.2.1 (Real.sqrt_nonneg C)),
      abs_of_nonneg (mul_nonneg hT.le (Real.sqrt_nonneg C))]
    exact mul_le_mul_of_nonneg_right t.2.2 (Real.sqrt_nonneg C)
  have ht2_le : t.1 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ t.2.1 t.2.2 2
  refine (norm_ptwSol_sub_le_translate hd th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw t x xHat).trans ?_
  have hdx_nn := norm_nonneg (x.1 - xHat.1); have hK0_nn : 0 ≤ (K₀ : ℝ) := K₀.coe_nonneg
  have hρi_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hck_nn : 0 ≤ (kernelLipDimConst d * forceScalarMax th + regConstCI d th) *
      kernelConstL d ω := mul_nonneg (add_nonneg (mul_nonneg (kernelLipDimConst_pos d).le
    (forceScalarMax_pos th).le) (regConstCI_nonneg d th))
    (kernelConstL_nonneg hω.toIsKernelIntegrable)
  have ht1 : ρ⁻¹ * t.1 * (∫ s in (0 : ℝ)..t.1,
      ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) ≤
      ρ⁻¹ * T ^ 2 * (K₀ : ℝ) * ‖x.1 - xHat.1‖ :=
    ((mul_le_mul_of_nonneg_left hb_int_le (mul_nonneg hρi_nn t.2.1)).trans
      ((by ring : ρ⁻¹ * t.1 * (t.1 * ((K₀ : ℝ) * ‖x.1 - xHat.1‖)) =
          ρ⁻¹ * t.1 ^ 2 * ((K₀ : ℝ) * ‖x.1 - xHat.1‖)).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2_le hρi_nn)
          (mul_nonneg hK0_nn hdx_nn)))).trans_eq (by ring)
  have ht2 : t.1 * ‖v₀ x - v₀ xHat‖ ≤ T * (K₀ : ℝ) * ‖x.1 - xHat.1‖ :=
    ((mul_le_mul_of_nonneg_left hv₀_le t.2.1).trans
      (mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hK0_nn hdx_nn))).trans_eq (by ring)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by positivity
  have ht4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht2_le hhalf) hρi_nn) (mul_nonneg hck_nn hdx_nn)
  exact (mul_le_mul (by dsimp [Kpref]; linarith) hcosh_le (Real.cosh_pos _).le
    (mul_nonneg hKpref_nn hdx_nn)).trans_eq (by dsimp [Lval, C]; ring)

/-- Local Lipschitz preservation at $x_0 \in \Omega$ with a time-uniform Lipschitz constant: if
$u_0$, $v_0$, and $\mathbf{b}(s)$ satisfy a uniform local Lipschitz bound on a neighborhood of
$x_0$, then $\mathbf{u}_{\mathrm{ptw}}(t)$ is locally Lipschitz on that neighborhood with a
constant $K^*$ independent of $t \in [0, T]$. -/
theorem locallyLipschitz_ptwSol {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    {x₀ : Ω} (hloc : ∃ U ∈ 𝓝 x₀, ∃ K₀ : ℝ≥0,
      LipschitzOnWith K₀ u₀ U ∧ LipschitzOnWith K₀ v₀ U ∧
        ∀ s : Set.Icc (0 : ℝ) T, LipschitzOnWith K₀ (b s) U) :
    ∃ U ∈ 𝓝 x₀, ∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) T, LipschitzOnWith KStar (u_ptw t) U := by
  obtain ⟨U, hU, K₀, hu₀, hv₀, hb⟩ := hloc
  exact ⟨U, hU, lipschitzOnWith_ptwSol hd th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw U K₀ hu₀ hv₀ hb⟩

/-- Global Lipschitz preservation with a time-uniform Lipschitz constant: if $u_0$, $v_0$, and
$\mathbf{b}(s)$ (for all $s \in [0, T]$) are globally $K_0$-Lipschitz on $\Omega$, then there
exists $K^* \ge 0$ independent of $t$ such that $\mathbf{u}_{\mathrm{ptw}}(t)$ is globally
$K^*$-Lipschitz on $\Omega$ for all $t \in [0, T]$. -/
theorem lipschitzWith_ptwSol {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le ρ (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (K₀ : ℝ≥0) (hu₀ : LipschitzWith K₀ u₀) (hv₀ : LipschitzWith K₀ v₀)
    (hb : ∀ s : Set.Icc (0 : ℝ) T, LipschitzWith K₀ (b s)) :
    ∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) T, LipschitzWith KStar (u_ptw t) := by
  obtain ⟨KStar, hKStar⟩ := lipschitzOnWith_ptwSol hd th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw
    Set.univ K₀ (lipschitzOnWith_univ.mpr hu₀) (lipschitzOnWith_univ.mpr hv₀)
    fun s ↦ lipschitzOnWith_univ.mpr (hb s)
  exact ⟨KStar, fun t ↦ lipschitzOnWith_univ.mp (hKStar t)⟩

/-- Spatial regularity of the continuous peridynamic solution: for any convergent kernel $\omega$,
bounded measurable domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), initial data
$u_0, v_0 \in L^\infty_{\mathrm{ptw}}(\Omega)^d$, and body force
$\mathbf{b} \in C^0([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$, the continuous solution
$\mathbf{u} \in C^2([0, T], L^\infty(\Omega)^d)$ admits a pointwise representative
$\mathbf{u}_{\mathrm{ptw}} \in C^2([0, T], L^\infty_{\mathrm{ptw}}(\Omega)^d)$ preserving
continuity and local/global Lipschitz continuity with time-independent Lipschitz constants. -/
theorem exists_ptwRep_of_contSol {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_cont : C2Space T (SpatialLp d Ω)}
    (hu_cont : IsSecondOrderMemorySol hT.le ρ
      (contOperator th hω.toIsAdmissibleKernel hT Ω) (iotaForcingCLM T hΩ b)
      (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume u₀)
      (LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume v₀) u_cont) :
    ∃ u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ)),
      IsSecondOrderMemorySol hT.le ρ
        (ptwOperator th hω.toIsMonotoneKernel hT hΩ hΩ_bdd) b u₀ v₀ u_ptw ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        LinftyPtw.iotaRestrictCLM hΩ MeasureTheory.volume (u_ptw t) = u_cont t) ∧
      (∀ x₀ : Ω, ContinuousAt u₀ x₀ → ContinuousAt v₀ x₀ →
        (∀ s : Set.Icc (0 : ℝ) T, ContinuousAt (b s) x₀) →
        ∀ t : Set.Icc (0 : ℝ) T, ContinuousAt (u_ptw t) x₀) ∧
      (∀ (U : Set Ω) (K₀ : ℝ≥0), LipschitzOnWith K₀ u₀ U → LipschitzOnWith K₀ v₀ U →
        (∀ s : Set.Icc (0 : ℝ) T, LipschitzOnWith K₀ (b s) U) →
        ∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) T, LipschitzOnWith KStar (u_ptw t) U) ∧
      (∀ K₀ : ℝ≥0, LipschitzWith K₀ u₀ → LipschitzWith K₀ v₀ →
        (∀ s : Set.Icc (0 : ℝ) T, LipschitzWith K₀ (b s)) →
        ∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) T, LipschitzWith KStar (u_ptw t)) := by
  obtain ⟨u_ptw, hu_ptw, _⟩ :=
    existsUnique_ptwSecondOrderSol th hω.toIsMonotoneKernel hT hΩ hΩ_bdd hρ b u₀ v₀
  exact ⟨u_ptw, hu_ptw,
    (iotaRestrictCLM_ptwSol_eq th hω hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw hu_cont).2,
    fun x₀ hu₀ hv₀ hb t ↦
      continuousAt_ptwSol hd th hω.toIsMonotoneKernel hT hΩ hΩ_bdd hρ b u₀ v₀ hu_ptw hu₀ hv₀ hb t,
    fun U K₀ hu₀ hv₀ hb ↦ lipschitzOnWith_ptwSol hd th hω.toIsMonotoneKernel hT hΩ hΩ_bdd hρ b
      u₀ v₀ hu_ptw U K₀ hu₀ hv₀ hb,
    fun K₀ hu₀ hv₀ hb ↦ lipschitzWith_ptwSol hd th hω.toIsMonotoneKernel hT hΩ hΩ_bdd hρ b
      u₀ v₀ hu_ptw K₀ hu₀ hv₀ hb⟩

/-- Explicit local Lipschitz constant
$L_{x, t} = \frac{1}{2} t^2 (C_d g^+ + C_I)\mathcal{L}\cosh(t\sqrt{C_{II}\mathcal{L}})$ on regions
with matching initial data and vanishing/constant body force. -/
noncomputable def zeroForceLipConst (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * t ^ 2 * (kernelLipDimConst d * forceScalarMax th + regConstCI d th) *
    kernelConstL d ω * Real.cosh (t * Real.sqrt (regConstCII d th * kernelConstL d ω))

/-- Explicit formula for `zeroForceLipConst`. -/
theorem zeroForceLipConst_def (d : ℕ) (th : StretchThresholds) (ω : ℝ → ℝ) (t : ℝ) :
    zeroForceLipConst d th ω t = (1 / 2) * t ^ 2 *
      (kernelLipDimConst d * forceScalarMax th + regConstCI d th) * kernelConstL d ω *
      Real.cosh (t * Real.sqrt (regConstCII d th * kernelConstL d ω)) := by rfl

/-- Non-negativity of `zeroForceLipConst d th ω t` for any integrable non-negative kernel. -/
theorem zeroForceLipConst_nonneg {d : ℕ} (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) (t : ℝ) : 0 ≤ zeroForceLipConst d th ω t := by
  rw [zeroForceLipConst_def]
  have := (kernelLipDimConst_pos d).le; have := (forceScalarMax_pos th).le
  have := regConstCI_nonneg d th; have := kernelConstL_nonneg hω
  have := (Real.cosh_pos (t * Real.sqrt (regConstCII d th * kernelConstL d ω))).le
  positivity

/-- Explicit two-point displacement bound
$\|\mathbf{u}_{\mathrm{ptw}}(t, x) - \mathbf{u}_{\mathrm{ptw}}(t, \hat{x})\|_\infty \le
L_{x, t} \|x - \hat{x}\|_2$ whenever $u_0(x) = u_0(\hat{x})$, $v_0(x) = v_0(\hat{x})$, and
$\mathbf{b}(s, x) = \mathbf{b}(s, \hat{x})$ for all $s \in [0, T]$. -/
theorem norm_ptwSol_sub_le_zeroForceLipConst {d : ℕ} (hd : 2 ≤ d) (th : StretchThresholds)
    {δ : ℝ} {ω : ℝ → ℝ} (hω : IsMonotoneKernel d δ ω) {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (b : C(Set.Icc (0 : ℝ) T, LinftyPtw Ω (Fin d → ℝ)))
    (u₀ v₀ : LinftyPtw Ω (Fin d → ℝ)) {u_ptw : C2Space T (LinftyPtw Ω (Fin d → ℝ))}
    (hu_ptw : IsSecondOrderMemorySol hT.le 1 (ptwOperator th hω hT hΩ hΩ_bdd) b u₀ v₀ u_ptw)
    (t : Set.Icc (0 : ℝ) T) {x xHat : Ω} (hu₀ : u₀ x = u₀ xHat) (hv₀ : v₀ x = v₀ xHat)
    (hb : ∀ s : Set.Icc (0 : ℝ) T, b s x = b s xHat) :
    ‖u_ptw t x - u_ptw t xHat‖ ≤ zeroForceLipConst d th ω t.1 * ‖x.1 - xHat.1‖ := by
  have hbase :=
    norm_ptwSol_sub_le_translate hd th hω hT hΩ hΩ_bdd zero_lt_one b u₀ v₀ hu_ptw t x xHat
  have hfun0 : (fun s : ℝ ↦
      ‖Function.extend Subtype.val (fun τ : Set.Icc (0 : ℝ) T ↦ b τ x - b τ xHat) 0 s‖) =
      fun _ ↦ 0 := by
    ext s; by_cases hs : ∃ τ : Set.Icc (0 : ℝ) T, τ.1 = s
    · obtain ⟨τ, rfl⟩ := hs; simp [hb τ]
    · simp [Function.extend_apply' _ _ _ hs]
  rw [hfun0, intervalIntegral.integral_zero, hu₀, hv₀, sub_self, sub_self, norm_zero] at hbase
  exact hbase.trans_eq (by rw [zeroForceLipConst_def]; ring)

end Papers.arxiv_2610_13355

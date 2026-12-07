module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25691.Defs

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Papers.arxiv_2607_25691.Appendix
import Papers.arxiv_2607_25691.Extension
import Papers.arxiv_2607_25691.Preliminaries
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Short-Time Existence of the Hyperbolic Combinatorial Yamabe Flow

Formalizes Section 3 (*Short-Time Existence of the Hyperbolic Combinatorial Yamabe Flow*,
lines 468–660) and Theorem 1.4 (`\label{thm :ste}`, lines 196–206) of Yuerong Bian and Xu Xu,
*Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*, `arXiv:2607.25691v2`.

Starting from the zero-initial-data normalization on an infinitely triangulated surface without
boundary of vertex degree bounded by `D` and an `ε`-uniformly nondegenerate initial piecewise
hyperbolic metric, we construct finite-dimensional Cauchy–Peano solutions on the metric-ball
exhaustion subcomplexes $V_n$, establish uniform $C^0$, $C^1$, and $C^2$ a priori bounds together
with $(7\varepsilon / 8)$-uniform nondegeneracy persistence on $[0, T_0(\varepsilon, D)]$,
bootstrap solutions of the hyperbolic combinatorial Yamabe flow to $C^\infty$ time regularity,
and pass to a diagonal Arzelà–Ascoli limit across the countable vertex set to obtain short-time
smooth solutions.

## Main declarations

- **Explicit Section 3 constants and truncated finite-$V_n$ flow**:
  `DiscreteConformal.yamabeSecondDerivBound`, `DiscreteConformal.yamabeSecondDerivBound_pos`,
  `DiscreteConformal.yamabeC2Bound`, `DiscreteConformal.yamabeC2Bound_pos`,
  `DiscreteConformal.IsTruncHyperYamabeFlowSol`,
  `DiscreteConformal.exists_isTruncHyperYamabeFlowSol`.
- **$C^\infty$ time-regularity bootstrap**:
  `DiscreteConformal.contDiffOn_infty_of_isHyperYamabeFlowSol`,
  `DiscreteConformal.contDiffOn_infty_of_isTruncHyperYamabeFlowSol`.
- **Uniform $C^0$, $C^1$, and $C^2$ a priori estimates**:
  `DiscreteConformal.abs_deriv_truncHyperYamabeFlowSol_le`,
  `DiscreteConformal.abs_truncHyperYamabeFlowSol_le`,
  `DiscreteConformal.isHyperUniformlyNondegenerate_truncHyperYamabeFlowSol`,
  `DiscreteConformal.c1_bound_truncHyperYamabeFlowSol`,
  `DiscreteConformal.abs_second_deriv_truncHyperYamabeFlowSol_lt`,
  `DiscreteConformal.c2_bound_truncHyperYamabeFlowSol`.
- **Arzelà–Ascoli diagonal limit and short-time existence**:
  `DiscreteConformal.exists_isHyperYamabeFlowSol_shortTime`,
  `DiscreteConformal.shortTime_existence_hyperYamabeFlow`.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`:
- Theorem 1.4 (`\label{thm :ste}`, lines 196–206): `exists_isHyperYamabeFlowSol_shortTime`,
  `shortTime_existence_hyperYamabeFlow`.
- Section 3 truncated flow on $V_n$ (lines 522–534): `IsTruncHyperYamabeFlowSol`,
  `IsTruncHyperYamabeFlowSol.eq_zero_of_mem_subcomplexBoundaryVerts`,
  `exists_isTruncHyperYamabeFlowSol`.
- Section 3 a priori angle, $C^0$, $C^1$, and $C^2$ estimates (`\label{Eq: Ng1}`, lines 538–643):
  `yamabeSecondDerivBound`, `yamabeC2Bound`, `abs_deriv_truncHyperYamabeFlowSol_le`,
  `abs_truncHyperYamabeFlowSol_le`, `isHyperUniformlyNondegenerate_truncHyperYamabeFlowSol`,
  `c1_bound_truncHyperYamabeFlowSol`, `abs_second_deriv_truncHyperYamabeFlowSol_lt`,
  `c2_bound_truncHyperYamabeFlowSol`.
- Section 3 Arzelà–Ascoli diagonal convergence and $C^\infty$ regularity (lines 644–659):
  `contDiffOn_infty_of_isHyperYamabeFlowSol`, `exists_isHyperYamabeFlowSol_shortTime`,
  `shortTime_existence_hyperYamabeFlow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Filter Function MeasureTheory Metric Set PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Topology ContDiff NNReal

/-! ### 1. Explicit Section 3 Constants and Truncated Finite-$V_n$ System -/

section TruncatedSystem

variable {V : Type*}

/-- Explicit uniform upper bound $C_0(\varepsilon, D) = \pi D (4 + 3 D) \cot(7\varepsilon / 8)$
for the second time derivative of interior conformal factors along the hyperbolic combinatorial
Yamabe flow. -/
noncomputable def yamabeSecondDerivBound (ε : ℝ) (D : ℕ) : ℝ :=
  Real.pi * (D : ℝ) * (4 + 3 * (D : ℝ)) * Real.cot (7 * ε / 8)

lemma yamabeSecondDerivBound_def (ε : ℝ) (D : ℕ) :
    yamabeSecondDerivBound ε D =
      Real.pi * (D : ℝ) * (4 + 3 * (D : ℝ)) * Real.cot (7 * ε / 8) := rfl

/-- Positivity of `yamabeSecondDerivBound ε D` whenever `0 < ε`, `ε < π / 3`, and `1 ≤ D`. -/
theorem yamabeSecondDerivBound_pos {ε : ℝ} {D : ℕ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 3)
    (hD : 1 ≤ D) : 0 < yamabeSecondDerivBound ε D := by
  rw [yamabeSecondDerivBound_def, Real.cot_eq_cos_div_sin]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos : 0 < Real.cos (7 * ε / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (7 * ε / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  positivity

/-- Explicit uniform $C^2$ bound $C(\varepsilon, D) = (2 + D)\pi (T_0(\varepsilon, D) + 1)
+ C_0(\varepsilon, D)$ for truncated solutions on $[0, T_0(\varepsilon, D)]$. -/
noncomputable def yamabeC2Bound (ε : ℝ) (D : ℕ) : ℝ :=
  (2 + (D : ℝ)) * Real.pi * (yamabeShortTime ε D + 1) + yamabeSecondDerivBound ε D

lemma yamabeC2Bound_def (ε : ℝ) (D : ℕ) :
    yamabeC2Bound ε D =
      (2 + (D : ℝ)) * Real.pi * (yamabeShortTime ε D + 1) + yamabeSecondDerivBound ε D := rfl

/-- Positivity of `yamabeC2Bound ε D` whenever `0 < ε`, `ε < π / 3`, and `1 ≤ D`. -/
theorem yamabeC2Bound_pos {ε : ℝ} {D : ℕ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 3) (hD : 1 ≤ D) :
    0 < yamabeC2Bound ε D := by
  rw [yamabeC2Bound_def]
  have h1 : 0 < yamabeShortTime ε D := yamabeShortTime_pos ε D
  have h2 : 0 < yamabeSecondDerivBound ε D := yamabeSecondDerivBound_pos hε0 hεπ hD
  positivity

/-- A time-dependent discrete conformal factor `un : ℝ → V → ℝ` solves the radius-`n` truncated
hyperbolic combinatorial Yamabe flow centered at `i₀` on `[0, T₁]` with background metric `d₀` if
`hyperConformalScale (un t) d₀` is a PH metric on `T` for all `t ∈ [0, T₁]`, every interior vertex
`j ∈ subcomplexInnerVerts T i₀ n` satisfies $\frac{du_j}{dt} = -K_j(u)$ within `[0, T₁]`,
`un 0 = 0` pointwise, and `un t j = 0` on `[0, T₁]` outside `subcomplexInnerVerts T i₀ n`. -/
def IsTruncHyperYamabeFlowSol (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (i₀ : V)
    (n : ℕ) (T₁ : ℝ) (un : ℝ → V → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (un t) d₀)) ∧
    (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Set.Icc 0 T₁,
      HasDerivWithinAt (fun s ↦ un s j) (-hyperCurvature T d₀ (un t) j) (Set.Icc 0 T₁) t) ∧
    (∀ i : V, un 0 i = 0) ∧
    ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Set.Icc 0 T₁, un t j = 0

lemma isTruncHyperYamabeFlowSol_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ) (i₀ : V)
    (n : ℕ) (T₁ : ℝ) (un : ℝ → V → ℝ) :
    IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un ↔
      (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (un t) d₀)) ∧
        (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Set.Icc 0 T₁,
          HasDerivWithinAt (fun s ↦ un s j) (-hyperCurvature T d₀ (un t) j) (Set.Icc 0 T₁) t) ∧
        (∀ i : V, un 0 i = 0) ∧
        ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Set.Icc 0 T₁, un t j = 0 := Iff.rfl

@[simp, grind =]
lemma isTruncHyperYamabeFlowSol_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {i₀ : V}
    {n : ℕ} {T₁ : ℝ} {un : ℝ → V → ℝ} :
    IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un ↔
      (∀ t ∈ Set.Icc 0 T₁, IsPHMetric T (hyperConformalScale (un t) d₀)) ∧
        (∀ j ∈ subcomplexInnerVerts T i₀ n, ∀ t ∈ Set.Icc 0 T₁,
          HasDerivWithinAt (fun s ↦ un s j) (-hyperCurvature T d₀ (un t) j) (Set.Icc 0 T₁) t) ∧
        (∀ i : V, un 0 i = 0) ∧
        ∀ j : V, j ∉ subcomplexInnerVerts T i₀ n → ∀ t ∈ Set.Icc 0 T₁, un t j = 0 := Iff.rfl

/-- Boundary vertices in `subcomplexBoundaryVerts T i₀ n` vanish identically on `[0, T₁]` along any
truncated Yamabe flow solution. -/
theorem IsTruncHyperYamabeFlowSol.eq_zero_of_mem_subcomplexBoundaryVerts
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ} {T₁ : ℝ}
    {un : ℝ → V → ℝ} (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un)
    {j : V} (hj : j ∈ subcomplexBoundaryVerts T i₀ n) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    un t j = 0 :=
  hun.2.2.2 j (mem_subcomplexBoundaryVerts_iff.mp hj).2 t ht

/-- Short-time existence of a solution to the truncated hyperbolic combinatorial Yamabe flow on
`subcomplexVerts T i₀ n` over `[0, yamabeShortTime ε D]` with conformal factors uniformly bounded
by `yamabeAngleDelta ε`. -/
theorem exists_isTruncHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε) (i₀ : V) (n : ℕ) :
    ∃ un : ℝ → V → ℝ, IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un ∧
      ∀ t ∈ Set.Icc 0 (yamabeShortTime ε D), ∀ v : V, |un t v| ≤ yamabeAngleDelta ε := by
  classical
  let S : Finset V := (finite_subcomplexInnerVerts hT i₀ n).toFinset
  let Sv : Finset V := (finite_subcomplexVerts hT i₀ n).toFinset
  have hS_sub : S ⊆ Sv := fun x hx ↦
    (finite_subcomplexVerts hT i₀ n).mem_toFinset.mpr
      (subcomplexInnerVerts_subset_subcomplexVerts T i₀ n
        ((finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mp hx))
  let incl : (S → ℝ) → (Sv → ℝ) := fun w v ↦ if hv : v.1 ∈ S then w ⟨v.1, hv⟩ else 0
  have hincl_cont : Continuous incl := continuous_pi fun v ↦ by
    dsimp only [incl]; split_ifs with hv <;> [exact continuous_apply _; exact continuous_const]
  have hext_zero {A : Finset V} (g : A → ℝ) {x : V} (hx : x ∉ A) :
      Function.extend Subtype.val g 0 x = 0 :=
    Function.extend_apply' g (0 : V → ℝ) x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
  have hext_incl (w : S → ℝ) :
      Function.extend Subtype.val (incl w) 0 = Function.extend Subtype.val w 0 := by
    ext x
    by_cases hx : x ∈ S
    · rw [Subtype.val_injective.extend_apply (incl w) 0 ⟨x, hS_sub hx⟩,
        Subtype.val_injective.extend_apply w 0 ⟨x, hx⟩]
      simp [incl, hx]
    · rw [hext_zero w hx]
      by_cases hxv : x ∈ Sv
      · rw [Subtype.val_injective.extend_apply (incl w) 0 ⟨x, hxv⟩]; simp [incl, hx]
      · exact hext_zero (incl w) hxv
  let T₀ : ℝ := yamabeShortTime ε D
  let a : ℝ := yamabeAngleDelta ε
  let L : ℝ := (2 + (D : ℝ)) * Real.pi
  have hT₀ : 0 < T₀ := yamabeShortTime_pos ε D
  have ha : 0 < a := yamabeAngleDelta_pos ε
  have hL_pos : 0 < L := mul_pos (by positivity) Real.pi_pos
  let f : ℝ → (S → ℝ) → (S → ℝ) :=
    fun _ w j ↦ -extHyperCurvature T d₀ (Function.extend Subtype.val w 0) j.1
  have hf_cont_j (j : S) :
      Continuous (fun w : S → ℝ ↦
        extHyperCurvature T d₀ (Function.extend Subtype.val w 0) j.1) := by
    have hj_in : j.1 ∈ subcomplexInnerVerts T i₀ n :=
      (finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mp j.2
    have hadj_sv : ∀ k : V, T.oneSkeleton.Adj j.1 k → k ∈ Sv := fun k hk ↦
      (finite_subcomplexVerts hT i₀ n).mem_toFinset.mpr
        (adj_mem_subcomplexVerts_of_mem_subcomplexInnerVerts hT hj_in hk)
    exact ((continuous_extHyperCurvature hT hd₀.1 (hS_sub j.2) hadj_sv).comp hincl_cont).congr
      fun w ↦ by dsimp only [Function.comp_apply]; rw [hext_incl]
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_pi fun j ↦ ((hf_cont_j j).comp continuous_snd).neg
  have hf_bound : ∀ t ∈ Set.Icc 0 T₀, ∀ w ∈ Metric.closedBall (0 : S → ℝ) a, ‖f t w‖ ≤ L := by
    intro t _ w _
    refine (pi_norm_le_iff_of_nonneg hL_pos.le).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_extHyperCurvature_le hT d₀ _ j.1).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr (hD j.1)) _) Real.pi_pos.le)
  have hmul : L * max (T₀ - 0) (0 - 0) ≤ a := by
    rw [sub_zero, sub_self, max_eq_left hT₀.le]
    dsimp only [L, T₀, a]; rw [yamabeShortTime_def, mul_div_cancel₀ _ hL_pos.ne']
  obtain ⟨α, _, hα0, hα_ball, hα_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      ⟨le_rfl, hT₀.le⟩ ha.le hL_pos.le hmul hf_cont.continuousOn hf_bound
  let un : ℝ → V → ℝ := fun t ↦ Function.extend Subtype.val (α t) 0
  have hub : ∀ t ∈ Set.Icc 0 T₀, ∀ v : V, |un t v| ≤ a := by
    intro t ht v
    by_cases hv : v ∈ S
    · rw [show un t v = α t ⟨v, hv⟩ from Subtype.val_injective.extend_apply (α t) 0 ⟨v, hv⟩,
        ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (α t) ⟨v, hv⟩).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hα_ball t ht)
    · rw [show un t v = 0 from hext_zero (α t) hv, abs_zero]; exact ha.le
  have hph : ∀ t ∈ Set.Icc 0 T₀, IsPHMetric T (hyperConformalScale (un t) d₀) :=
    fun t ht ↦ isPHMetric_hyperConformalScale_of_le_delta hd₀ (hub t ht)
  refine ⟨un, isTruncHyperYamabeFlowSol_iff.mpr ⟨hph, ?_, ?_, ?_⟩, hub⟩
  · intro j hj t ht
    let j' : S := ⟨j, (finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mpr hj⟩
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) j').hasFDerivAt
      |>.comp_hasDerivWithinAt t (hα_deriv t ht))
    have heq_s : ∀ s : ℝ, un s j = α s j' := fun s ↦ Subtype.val_injective.extend_apply (α s) 0 j'
    exact (hproj.congr (fun s _ ↦ heq_s s) (heq_s t)).congr_deriv <| by
      change -extHyperCurvature T d₀ (un t) j = -hyperCurvature T d₀ (un t) j
      rw [extHyperCurvature_eq_hyperCurvature hd₀.1 (hph t ht) j]
  · intro i
    change Function.extend Subtype.val (α 0) 0 i = 0
    rw [hα0]
    by_cases hi : i ∈ S
    · exact Subtype.val_injective.extend_apply (0 : S → ℝ) 0 ⟨i, hi⟩
    · exact hext_zero (0 : S → ℝ) hi
  · intro j hj t _
    exact hext_zero (α t) fun hmem ↦
      hj ((finite_subcomplexInnerVerts hT i₀ n).mem_toFinset.mp hmem)

end TruncatedSystem

/-! ### 2. $C^\infty$ Time-Regularity Bootstrap -/

section SmoothBootstrap

variable {V : Type*}

private lemma hyperCurvature_extend_star {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {i : V} {S : Finset V} (hi : i ∈ S)
    (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S) (y : V → ℝ) :
    hyperCurvature T d₀ (Function.extend Subtype.val (fun x : S ↦ y x.1) 0) i =
      hyperCurvature T d₀ y i := by
  have heq (v : V) (hv : v ∈ S) :
      Function.extend Subtype.val (fun x : S ↦ y x.1) 0 v = y v :=
    Subtype.val_injective.extend_apply (fun x : S ↦ y x.1) 0 ⟨v, hv⟩
  rw [hyperCurvature_def, hyperCurvature_def, hyperCombCurvature_def, hyperCombCurvature_def]
  congr 2
  refine finsum_congr fun p ↦ ?_
  rw [phTriAngle_def, phTriAngle_def, phCosAngle_def, phCosAngle_def]
  simp only [hyperConformalScale_def, heq i hi, heq p.1.1 (hS _ p.2.adj_12),
    heq p.1.2 (hS _ p.2.adj_13)]

private lemma extHyperCurvature_extend_star {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {i : V} {S : Finset V} (hi : i ∈ S)
    (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S) (y : V → ℝ) :
    extHyperCurvature T d₀ (Function.extend Subtype.val (fun x : S ↦ y x.1) 0) i =
      extHyperCurvature T d₀ y i := by
  have heq (v : V) (hv : v ∈ S) :
      Function.extend Subtype.val (fun x : S ↦ y x.1) 0 v = y v :=
    Subtype.val_injective.extend_apply (fun x : S ↦ y x.1) 0 ⟨v, hv⟩
  rw [extHyperCurvature_def, extHyperCurvature_def]
  congr 2
  refine finsum_congr fun p ↦ ?_
  rw [phTriAngleExt_def, phTriAngleExt_def, heq i hi, heq p.1.1 (hS _ p.2.adj_12),
    heq p.1.2 (hS _ p.2.adj_13)]

private lemma contDiffOn_hyperCurvature_of_contDiffOn {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u : ℝ → V → ℝ} {I : Set ℝ} {k : WithTop ℕ∞}
    (hph : ∀ t ∈ I, IsPHMetric T (hyperConformalScale (u t) d₀)) {i : V}
    (hcd : ∀ v : V, (v = i ∨ T.oneSkeleton.Adj i v) → ContDiffOn ℝ k (fun t ↦ u t v) I) :
    ContDiffOn ℝ k (fun t ↦ hyperCurvature T d₀ (u t) i) I := by
  classical
  let S : Finset V := insert i (finite_adj_of_isInfTriangulatedSurface hT i).toFinset
  have hi : i ∈ S := Finset.mem_insert_self _ _
  have hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S := fun j hj ↦
    Finset.mem_insert_of_mem ((finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mpr hj)
  let γ : ℝ → (S → ℝ) := fun t x ↦ u t x.1
  have hγ : ContDiffOn ℝ k γ I := contDiffOn_pi.mpr fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hxi | hxj
    · exact hcd x.1 (Or.inl hxi)
    · exact hcd x.1 (Or.inr ((finite_adj_of_isInfTriangulatedSurface hT i).mem_toFinset.mp hxj))
  intro t ht
  have hadm : ∀ j m : V, IsTriangle T i j m →
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j m)
        ![Function.extend Subtype.val (γ t) 0 i, Function.extend Subtype.val (γ t) 0 j,
          Function.extend Subtype.val (γ t) 0 m] := fun j m htri ↦ by
    rw [Subtype.val_injective.extend_apply (γ t) 0 ⟨i, hi⟩,
      Subtype.val_injective.extend_apply (γ t) 0 ⟨j, hS j htri.adj_12⟩,
      Subtype.val_injective.extend_apply (γ t) 0 ⟨m, hS m htri.adj_13⟩]
    exact isHyperTriAdmissible_of_isPHMetric hd₀ (hph t ht) htri
  have hstar := contDiffAt_hyperCurvature_star hT hd₀ hi hS (w₀ := γ t) hadm (n := k)
  exact (hstar.comp_contDiffWithinAt t (hγ t ht)).congr
    (fun s _ ↦ (hyperCurvature_extend_star hi hS (u s)).symm)
    (hyperCurvature_extend_star hi hS (u t)).symm

/-- Every solution of the hyperbolic combinatorial Yamabe flow on `[0, T₁]` (`0 < T₁`) is $C^\infty$
in time at every vertex `i : V`. -/
theorem contDiffOn_infty_of_isHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {u0 : V → ℝ} {T₁ : ℝ} (hT₁ : 0 < T₁) {u : ℝ → V → ℝ}
    (hu : IsHyperYamabeFlowSol T d₀ u0 T₁ u) :
    ∀ i : V, ContDiffOn ℝ ∞ (fun t ↦ u t i) (Set.Icc 0 T₁) := by
  rw [isHyperYamabeFlowSol_iff] at hu
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 T₁) := uniqueDiffOn_Icc hT₁
  have hind : ∀ k : ℕ, ∀ i : V, ContDiffOn ℝ k (fun t ↦ u t i) (Set.Icc 0 T₁) := fun k ↦ by
    induction k with
    | zero =>
      intro i; rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hu.2.1 i t ht).continuousWithinAt
    | succ k ih =>
      intro i
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun t ht ↦ (hu.2.1 i t ht).differentiableWithinAt,
        fun hω ↦ absurd hω (by simp), ?_⟩
      exact ((contDiffOn_hyperCurvature_of_contDiffOn hT hd₀ hu.1 fun v _ ↦ ih v).neg).congr
        fun t ht ↦ (hu.2.1 i t ht).derivWithin (huniq t ht)
  exact fun i ↦ contDiffOn_infty.mpr fun k ↦ hind k i

/-- Every solution of the truncated hyperbolic combinatorial Yamabe flow on `[0, T₁]` (`0 < T₁`) is
$C^\infty$ in time at every vertex `i : V`. -/
theorem contDiffOn_infty_of_isTruncHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i₀ : V} {n : ℕ} {T₁ : ℝ} (hT₁ : 0 < T₁) {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un) :
    ∀ i : V, ContDiffOn ℝ ∞ (fun t ↦ un t i) (Set.Icc 0 T₁) := by
  rw [isTruncHyperYamabeFlowSol_iff] at hun
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 T₁) := uniqueDiffOn_Icc hT₁
  have hind : ∀ k : ℕ, ∀ i : V, ContDiffOn ℝ k (fun t ↦ un t i) (Set.Icc 0 T₁) := fun k ↦ by
    induction k with
    | zero =>
      intro i; rw [Nat.cast_zero, contDiffOn_zero]
      by_cases hi : i ∈ subcomplexInnerVerts T i₀ n
      · exact fun t ht ↦ (hun.2.1 i hi t ht).continuousWithinAt
      · exact continuousOn_const.congr fun t ht ↦ hun.2.2.2 i hi t ht
    | succ k ih =>
      intro i
      by_cases hi : i ∈ subcomplexInnerVerts T i₀ n
      · rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast,
          contDiffOn_succ_iff_derivWithin huniq]
        refine ⟨fun t ht ↦ (hun.2.1 i hi t ht).differentiableWithinAt,
          fun hω ↦ absurd hω (by simp), ?_⟩
        exact ((contDiffOn_hyperCurvature_of_contDiffOn hT hd₀ hun.1 fun v _ ↦ ih v).neg).congr
          fun t ht ↦ (hun.2.1 i hi t ht).derivWithin (huniq t ht)
      · exact contDiffOn_const.congr fun t ht ↦ hun.2.2.2 i hi t ht
  exact fun i ↦ contDiffOn_infty.mpr fun k ↦ hind k i

end SmoothBootstrap

/-! ### 3. Uniform $C^0$, $C^1$, and $C^2$ A Priori Estimates -/

section APrioriEstimates

variable {V : Type*}

private lemma hasDerivWithinAt_trunc_bound {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ} {T₁ : ℝ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un) (j : V) :
    ∃ f' : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T₁, HasDerivWithinAt (fun s ↦ un s j) (f' t) (Set.Icc 0 T₁) t) ∧
      ∀ t ∈ Set.Icc 0 T₁, |f' t| ≤ (2 + (D : ℝ)) * Real.pi := by
  rw [isTruncHyperYamabeFlowSol_iff] at hun
  by_cases hj : j ∈ subcomplexInnerVerts T i₀ n
  · refine ⟨fun t ↦ -hyperCurvature T d₀ (un t) j, fun t ht ↦ hun.2.1 j hj t ht, fun t ht ↦ ?_⟩
    rw [abs_neg, hyperCurvature_def]
    exact (abs_hyperCombCurvature_le hT (hun.1 t ht) j).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr (hD j)) _) Real.pi_pos.le)
  · refine ⟨fun _ ↦ 0, fun t ht ↦ ?_, fun _ _ ↦ by rw [abs_zero]; positivity⟩
    exact (hasDerivWithinAt_const t (Set.Icc 0 T₁) (0 : ℝ)).congr
      (fun s hs ↦ hun.2.2.2 j hj s hs) (hun.2.2.2 j hj t ht)

/-- Uniform first-derivative and curvature bound along a truncated Yamabe flow solution on
`[0, T₁]` (`0 < T₁`): $|\frac{du_j^{[n]}}{dt}| \le (2 + D)\pi$ and
$|K_j(u^{[n]}(t))| \le (2 + \deg(j))\pi \le (2 + D)\pi$. -/
theorem abs_deriv_truncHyperYamabeFlowSol_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ} {T₁ : ℝ} (hT₁ : 0 < T₁) {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n T₁ un) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) (j : V) :
    |derivWithin (fun s ↦ un s j) (Set.Icc 0 T₁) t| ≤ (2 + (D : ℝ)) * Real.pi ∧
      |hyperCurvature T d₀ (un t) j| ≤ (2 + (vertexDegree T j : ℝ)) * Real.pi ∧
      (2 + (vertexDegree T j : ℝ)) * Real.pi ≤ (2 + (D : ℝ)) * Real.pi := by
  obtain ⟨f', hf'_deriv, hf'_le⟩ := hasDerivWithinAt_trunc_bound hT hD hun j
  have hph := (isTruncHyperYamabeFlowSol_iff.mp hun).1 t ht
  rw [(hf'_deriv t ht).derivWithin (uniqueDiffOn_Icc hT₁ t ht), hyperCurvature_def]
  exact ⟨hf'_le t ht, abs_hyperCombCurvature_le hT hph j,
    mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr (hD j)) _) Real.pi_pos.le⟩

/-- Uniform $C^0$ growth and $\delta_0(\varepsilon)$ bound along a truncated Yamabe flow solution on
`[0, yamabeShortTime ε D]`: $|u_j^{[n]}(t)| \le (2 + D)\pi t \le \delta_0(\varepsilon)$. -/
theorem abs_truncHyperYamabeFlowSol_le {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ} {ε : ℝ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (yamabeShortTime ε D)) (j : V) :
    |un t j| ≤ (2 + (D : ℝ)) * Real.pi * t ∧
      (2 + (D : ℝ)) * Real.pi * t ≤ yamabeAngleDelta ε := by
  obtain ⟨f', hf'_deriv, hf'_le⟩ := hasDerivWithinAt_trunc_bound hT hD hun j
  have h0 : un 0 j = 0 := (isTruncHyperYamabeFlowSol_iff.mp hun).2.2.1 j
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 (yamabeShortTime ε D) := ⟨le_rfl, (yamabeShortTime_pos ε D).le⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hf'_deriv (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hf'_le s hs)
    (convex_Icc 0 (yamabeShortTime ε D)) ht0 ht
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
  have hL_pos : 0 < (2 + (D : ℝ)) * Real.pi := mul_pos (by positivity) Real.pi_pos
  refine ⟨hmvt, ?_⟩
  calc (2 + (D : ℝ)) * Real.pi * t
      ≤ (2 + (D : ℝ)) * Real.pi * yamabeShortTime ε D :=
        mul_le_mul_of_nonneg_left ht.2 hL_pos.le
    _ = yamabeAngleDelta ε := by rw [yamabeShortTime_def, mul_div_cancel₀ _ hL_pos.ne']

/-- Persistence of $(7\varepsilon / 8)$-uniform nondegeneracy along any truncated Yamabe flow
solution on `[0, yamabeShortTime ε D]`. -/
theorem isHyperUniformlyNondegenerate_truncHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε)
    {i₀ : V} {n : ℕ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (yamabeShortTime ε D)) :
    IsHyperUniformlyNondegenerate T (hyperConformalScale (un t) d₀) (7 * ε / 8) :=
  isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta hd₀ fun v ↦
    let ⟨h1, h2⟩ := abs_truncHyperYamabeFlowSol_le hT hD hun ht v
    h1.trans h2

/-- Uniform $C^1[0, T_0]$ a priori bound (both pointwise and guarded `sSup` form) along a truncated
Yamabe flow solution on `[0, yamabeShortTime ε D]`. -/
theorem c1_bound_truncHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {i₀ : V} {n : ℕ} {ε : ℝ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un) (j : V) :
    let I := Set.Icc 0 (yamabeShortTime ε D)
    (∀ t ∈ I, |un t j| + |derivWithin (fun s ↦ un s j) I t| ≤
      (2 + (D : ℝ)) * Real.pi * (yamabeShortTime ε D + 1)) ∧
    BddAbove ((fun t ↦ |un t j|) '' I) ∧
    BddAbove ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) ∧
    sSup ((fun t ↦ |un t j|) '' I) + sSup ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) ≤
      (2 + (D : ℝ)) * Real.pi * (yamabeShortTime ε D + 1) := by
  intro I
  have hT₀ : 0 < yamabeShortTime ε D := yamabeShortTime_pos ε D
  have hI_ne : I.Nonempty := ⟨0, ⟨le_rfl, hT₀.le⟩⟩
  have hL_pos : 0 < (2 + (D : ℝ)) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have hu_le : ∀ t ∈ I, |un t j| ≤ (2 + (D : ℝ)) * Real.pi * yamabeShortTime ε D := fun t ht ↦
    (abs_truncHyperYamabeFlowSol_le hT hD hun ht j).1.trans
      (mul_le_mul_of_nonneg_left ht.2 hL_pos.le)
  have hd_le : ∀ t ∈ I, |derivWithin (fun s ↦ un s j) I t| ≤ (2 + (D : ℝ)) * Real.pi :=
    fun t ht ↦ (abs_deriv_truncHyperYamabeFlowSol_le hT hD hT₀ hun ht j).1
  have hbdd0 : BddAbove ((fun t ↦ |un t j|) '' I) :=
    ⟨(2 + (D : ℝ)) * Real.pi * yamabeShortTime ε D, by rintro _ ⟨t, ht, rfl⟩; exact hu_le t ht⟩
  have hbdd1 : BddAbove ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) :=
    ⟨(2 + (D : ℝ)) * Real.pi, by rintro _ ⟨t, ht, rfl⟩; exact hd_le t ht⟩
  have hsup0 : sSup ((fun t ↦ |un t j|) '' I) ≤
      (2 + (D : ℝ)) * Real.pi * yamabeShortTime ε D :=
    csSup_le (hI_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hu_le t ht)
  have hsup1 : sSup ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) ≤
      (2 + (D : ℝ)) * Real.pi :=
    csSup_le (hI_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hd_le t ht)
  exact ⟨fun t ht ↦ by linarith [hu_le t ht, hd_le t ht], hbdd0, hbdd1, by linarith⟩

private lemma finsum_opp_eq_add {T : AbstractSimplicialComplex V} (f : V → ℝ)
    {j i k₁ k₂ : V} (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T j i k ↔ k = k₁ ∨ k = k₂) :
    (∑ᶠ k : {k : V // IsTriangle T j i k}, f k.1) = f k₁ + f k₂ := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T j i k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  simp [e]

private lemma abs_curvDerivTan_lt_yamabeSecondDerivBound {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d : V → V → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 3)
    (hnd : IsHyperUniformlyNondegenerate T d (7 * ε / 8)) (j : V) :
    let K := hyperCombCurvature T d
    |(∑ᶠ i : {i : V // T.oneSkeleton.Adj j i},
        1 / (2 * Real.cosh (d j i.1 / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * (K i.1 - K j)) -
      (∑ᶠ i : {i : V // T.oneSkeleton.Adj j i},
        Real.tanh (d j i.1 / 2) ^ 2 *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * K j)| <
      yamabeSecondDerivBound ε D := by
  classical
  intro K
  have hdu : IsPHMetric T d := (isHyperUniformlyNondegenerate_iff.mp hnd).1
  let _ : Fintype {i : V // T.oneSkeleton.Adj j i} :=
    (finite_adj_of_isInfTriangulatedSurface hT j).fintype
  have hcard : Fintype.card {i : V // T.oneSkeleton.Adj j i} = vertexDegree T j := by
    rw [vertexDegree_def, Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩,
       fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdeg_pos : 1 ≤ vertexDegree T j := one_le_vertexDegree hT j
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (hdeg_pos.trans (hD j))
  have hcot_pos : 0 < Real.cot (7 * ε / 8) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have huniv_ne : (Finset.univ : Finset {i : V // T.oneSkeleton.Adj j i}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hcard]; omega
  have hKj : |K j| ≤ (2 + (D : ℝ)) * Real.pi :=
    (abs_hyperCombCurvature_le hT hdu j).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr (hD j)) _) Real.pi_pos.le)
  have hterm1 : ∀ i : {i : V // T.oneSkeleton.Adj j i},
      |1 / (2 * Real.cosh (d j i.1 / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * (K i.1 - K j)| <
        Real.cot (7 * ε / 8) * (Real.pi * (D : ℝ)) := fun i ↦ by
    obtain ⟨k₁, k₂, hne, htri₁, htri₂, hopp⟩ := exists_two_opp_vertices_of_adj hT i.2
    rw [finsum_opp_eq_add
      (fun x ↦ Real.tan ((phTriAngle d j i.1 x + phTriAngle d i.1 j x - phTriAngle d x j i.1) / 2))
      hne hopp, abs_mul, abs_mul, abs_of_pos (by positivity)]
    exact mul_lt_mul'' (inv_two_cosh_sq_mul_abs_tan_add_tan_lt_cot_seven_eighths hnd htri₁ htri₂)
      (abs_hyperCombCurvature_sub_lt hT hdu hD j i.1) (by positivity) (abs_nonneg _)
  have hterm2 : ∀ i : {i : V // T.oneSkeleton.Adj j i},
      |Real.tanh (d j i.1 / 2) ^ 2 *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * K j| <
        2 * Real.cot (7 * ε / 8) * ((2 + (D : ℝ)) * Real.pi) := fun i ↦ by
    obtain ⟨k₁, k₂, hne, htri₁, htri₂, hopp⟩ := exists_two_opp_vertices_of_adj hT i.2
    rw [finsum_opp_eq_add
      (fun x ↦ Real.tan ((phTriAngle d j i.1 x + phTriAngle d i.1 j x - phTriAngle d x j i.1) / 2))
      hne hopp, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hw := tanh_sq_mul_abs_tan_add_tan_lt_two_cot_seven_eighths hnd htri₁ htri₂
    by_cases hKj0 : K j = 0
    · rw [hKj0, abs_zero, mul_zero]; positivity
    · exact (mul_lt_mul_of_pos_right hw (abs_pos.mpr hKj0)).trans_le
        (mul_le_mul_of_nonneg_left hKj (by positivity))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, yamabeSecondDerivBound_def]
  have hsum1 : |∑ i : {i : V // T.oneSkeleton.Adj j i},
        1 / (2 * Real.cosh (d j i.1 / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * (K i.1 - K j)| <
      (D : ℝ) * (Real.cot (7 * ε / 8) * (Real.pi * (D : ℝ))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
      (Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hterm1 i).trans_le <| by
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD j)) (by positivity)
  have hsum2 : |∑ i : {i : V // T.oneSkeleton.Adj j i},
        Real.tanh (d j i.1 / 2) ^ 2 *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * K j| <
      (D : ℝ) * (2 * Real.cot (7 * ε / 8) * ((2 + (D : ℝ)) * Real.pi)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
      (Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hterm2 i).trans_le <| by
        simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD j)) (by positivity)
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ < (D : ℝ) * (Real.cot (7 * ε / 8) * (Real.pi * (D : ℝ))) +
          (D : ℝ) * (2 * Real.cot (7 * ε / 8) * ((2 + (D : ℝ)) * Real.pi)) :=
        add_lt_add hsum1 hsum2
    _ = Real.pi * (D : ℝ) * (4 + 3 * (D : ℝ)) * Real.cot (7 * ε / 8) := by ring

/-- Strict uniform second-derivative bound $|\frac{d^2 u_j^{[n]}}{dt^2}| < C_0(\varepsilon, D)$ on
`[0, yamabeShortTime ε D]` whenever `j` and all its $1$-skeleton neighbors belong to
`subcomplexInnerVerts T i₀ n`. -/
theorem abs_second_deriv_truncHyperYamabeFlowSol_lt {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε)
    {i₀ : V} {n : ℕ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un)
    {j : V} (hj : j ∈ subcomplexInnerVerts T i₀ n)
    (hadj : ∀ i : V, T.oneSkeleton.Adj j i → i ∈ subcomplexInnerVerts T i₀ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (yamabeShortTime ε D)) :
    ∃ d2 : ℝ,
      HasDerivWithinAt (fun s ↦ -hyperCurvature T d₀ (un s) j) d2
        (Set.Icc 0 (yamabeShortTime ε D)) t ∧
      HasDerivWithinAt (derivWithin (fun s ↦ un s j) (Set.Icc 0 (yamabeShortTime ε D))) d2
        (Set.Icc 0 (yamabeShortTime ε D)) t ∧
      |d2| < yamabeSecondDerivBound ε D := by
  set I := Set.Icc 0 (yamabeShortTime ε D)
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (yamabeShortTime_pos ε D)
  have hun' := isTruncHyperYamabeFlowSol_iff.mp hun
  have hd₀_ph : IsPHMetric T d₀ := (isHyperUniformlyNondegenerate_iff.mp hd₀).1
  have hnd : IsHyperUniformlyNondegenerate T (hyperConformalScale (un t) d₀) (7 * ε / 8) :=
    isHyperUniformlyNondegenerate_truncHyperYamabeFlowSol hT hD hd₀ hun ht
  have hdu : IsPHMetric T (hyperConformalScale (un t) d₀) :=
    (isHyperUniformlyNondegenerate_iff.mp hnd).1
  have hceq := hasDerivWithinAt_hyperCurvature_of_local_flow hT hd₀_ph
    (vel := fun s v ↦ hyperCurvature T d₀ (un s) v) (S := I) (t₀ := t) (i := j)
    (fun _ _ htri ↦ isHyperTriAdmissible_of_isPHMetric hd₀_ph hdu htri)
    (fun v hv ↦ by
      rcases hv with heq | hjv
      · rw [heq]; exact hun'.2.1 j hj t ht
      · exact hun'.2.1 v (hadj v hjv) t ht)
  let d := hyperConformalScale (un t) d₀
  let K := hyperCombCurvature T d
  let dK : ℝ :=
    (∑ᶠ i : {i : V // T.oneSkeleton.Adj j i},
        1 / (2 * Real.cosh (d j i.1 / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * (K i.1 - K j)) -
      (∑ᶠ i : {i : V // T.oneSkeleton.Adj j i},
        Real.tanh (d j i.1 / 2) ^ 2 *
          (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
            Real.tan ((phTriAngle d j i.1 k.1 + phTriAngle d i.1 j k.1 -
              phTriAngle d k.1 j i.1) / 2)) * K j)
  have hdK_eq : HasDerivWithinAt (fun s ↦ hyperCurvature T d₀ (un s) j) dK I t := by
    refine hceq.congr_deriv ?_
    dsimp only [dK, d, K]
    simp_rw [hyperCurvature_def]
    rw [half_finsum_phAreaPartial_eq_finsum_tanh_sq hT hd₀_ph hdu j, finsum_mul]
    congr 1
    refine finsum_congr fun i ↦ ?_
    rw [phEdgeConductance_def, show (∑ᶠ k : {k : V // IsTriangle T j i.1 k},
        phAnglePartial d₀ (un t) j i.1 k.1) =
      1 / (2 * Real.cosh (hyperConformalScale (un t) d₀ j i.1 / 2) ^ 2) *
        ∑ᶠ k : {k : V // IsTriangle T j i.1 k},
          Real.tan ((phTriAngle (hyperConformalScale (un t) d₀) j i.1 k.1 +
            phTriAngle (hyperConformalScale (un t) d₀) i.1 j k.1 -
            phTriAngle (hyperConformalScale (un t) d₀) k.1 j i.1) / 2) by
      rw [mul_finsum]
      exact finsum_congr fun k ↦
        phAnglePartial_eq_tan_half hd₀_ph k.2 (isHyperTriAdmissible_of_isPHMetric hd₀_ph hdu k.2)]
  have hd_neg : HasDerivWithinAt (fun s ↦ -hyperCurvature T d₀ (un s) j) (-dK) I t := hdK_eq.neg
  have hd_dw : HasDerivWithinAt (derivWithin (fun s ↦ un s j) I) (-dK) I t :=
    hd_neg.congr (fun s hs ↦ (hun'.2.1 j hj s hs).derivWithin (huniq s hs))
      ((hun'.2.1 j hj t ht).derivWithin (huniq t ht))
  refine ⟨-dK, hd_neg, hd_dw, ?_⟩
  rw [abs_neg]
  exact abs_curvDerivTan_lt_yamabeSecondDerivBound hT hD
    (isHyperUniformlyNondegenerate_iff.mp hd₀).2.1
    (lt_pi_div_three_of_isHyperUniformlyNondegenerate hT hd₀) hnd j

/-- Strict uniform $C^2[0, T_0]$ a priori bound (both pointwise and guarded `sSup` form) along a
truncated Yamabe flow solution on `[0, yamabeShortTime ε D]` whenever `j` and all its $1$-skeleton
neighbors belong to `subcomplexInnerVerts T i₀ n`. -/
theorem c2_bound_truncHyperYamabeFlowSol {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ v : V, vertexDegree T v ≤ D)
    {d₀ : V → V → ℝ} {ε : ℝ} (hd₀ : IsHyperUniformlyNondegenerate T d₀ ε)
    {i₀ : V} {n : ℕ} {un : ℝ → V → ℝ}
    (hun : IsTruncHyperYamabeFlowSol T d₀ i₀ n (yamabeShortTime ε D) un)
    {j : V} (hj : j ∈ subcomplexInnerVerts T i₀ n)
    (hadj : ∀ i : V, T.oneSkeleton.Adj j i → i ∈ subcomplexInnerVerts T i₀ n) :
    let I := Set.Icc 0 (yamabeShortTime ε D)
    (∀ t ∈ I, |un t j| + |derivWithin (fun s ↦ un s j) I t| +
      |derivWithin (derivWithin (fun s ↦ un s j) I) I t| < yamabeC2Bound ε D) ∧
    BddAbove ((fun t ↦ |un t j|) '' I) ∧
    BddAbove ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) ∧
    BddAbove ((fun t ↦ |derivWithin (derivWithin (fun s ↦ un s j) I) I t|) '' I) ∧
    sSup ((fun t ↦ |un t j|) '' I) + sSup ((fun t ↦ |derivWithin (fun s ↦ un s j) I t|) '' I) +
      sSup ((fun t ↦ |derivWithin (derivWithin (fun s ↦ un s j) I) I t|) '' I) <
      yamabeC2Bound ε D := by
  intro I
  have hT₀ : 0 < yamabeShortTime ε D := yamabeShortTime_pos ε D
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT₀
  have hI_ne : I.Nonempty := ⟨0, ⟨le_rfl, hT₀.le⟩⟩
  obtain ⟨hc1_pt, hbdd0, hbdd1, hc1_sup⟩ := c1_bound_truncHyperYamabeFlowSol hT hD hun j
  have hd2_pt : ∀ t ∈ I, |derivWithin (derivWithin (fun s ↦ un s j) I) I t| <
      yamabeSecondDerivBound ε D := fun t ht ↦ by
    obtain ⟨d2, _, hd_dw, hd2_lt⟩ :=
      abs_second_deriv_truncHyperYamabeFlowSol_lt hT hD hd₀ hun hj hadj ht
    rwa [hd_dw.derivWithin (huniq t ht)]
  have hcd_infty : ContDiffOn ℝ ∞ (fun s ↦ un s j) I :=
    contDiffOn_infty_of_isTruncHyperYamabeFlowSol hT
      (isHyperUniformlyNondegenerate_iff.mp hd₀).1 hT₀ hun j
  have hcont_d2 : ContinuousOn (fun t ↦ |derivWithin (derivWithin (fun s ↦ un s j) I) I t|) I :=
    continuous_abs.comp_continuousOn
      ((hcd_infty.derivWithin huniq (by decide : (1 : ℕ∞ω) + 1 ≤ ∞)).continuousOn_derivWithin
        huniq le_rfl)
  obtain ⟨tmax, htmax_mem, htmax_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hcont_d2
  have hbdd2 : BddAbove ((fun t ↦ |derivWithin (derivWithin (fun s ↦ un s j) I) I t|) '' I) :=
    ⟨|derivWithin (derivWithin (fun s ↦ un s j) I) I tmax|,
      by rintro _ ⟨t, ht, rfl⟩; exact htmax_max ht⟩
  have hsup2 : sSup ((fun t ↦ |derivWithin (derivWithin (fun s ↦ un s j) I) I t|) '' I) <
      yamabeSecondDerivBound ε D :=
    (csSup_le (hI_ne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact htmax_max ht)).trans_lt
      (hd2_pt tmax htmax_mem)
  rw [yamabeC2Bound_def]
  exact ⟨fun t ht ↦ by linarith [hc1_pt t ht, hd2_pt t ht], hbdd0, hbdd1, hbdd2,
    by linarith [hc1_sup, hsup2]⟩

end APrioriEstimates

/-! ### 4. Arzelà–Ascoli Diagonal Limit and Short-Time Existence -/

section DiagonalLimitAndExistence

variable {V : Type*}

private lemma hasDerivWithinAt_zStar_of_uniform_limit {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {dbar₀ : V → V → ℝ} (hdbar₀_ph : IsPHMetric T dbar₀)
    {i₀ : V} {T₀ δ₀ : ℝ} (hT₀ : 0 < T₀) (hδ₀ : 0 < δ₀)
    {un : ℕ → ℝ → V → ℝ} (fn : ℕ → V → C(Set.Icc 0 T₀, ℝ))
    (hfn_apply : ∀ (n : ℕ) (v : V) (t : Set.Icc 0 T₀), fn n v t = un n t.1 v)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hun : ∀ n : ℕ, IsTruncHyperYamabeFlowSol T dbar₀ i₀ n T₀ (un n))
    (hub : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T₀, ∀ v : V, |un n t v| ≤ δ₀)
    {zStar : ℝ → V → ℝ} (hz_cont : ∀ v : V, Continuous (fun t ↦ zStar t v))
    (hz_bound : ∀ t ∈ Set.Icc 0 T₀, ∀ v : V, |zStar t v| ≤ δ₀)
    (hz_ph : ∀ t ∈ Set.Icc 0 T₀, IsPHMetric T (hyperConformalScale (zStar t) dbar₀))
    (hunif : ∀ v : V, TendstoUniformly (fun l (t : Set.Icc 0 T₀) ↦ un (ψ l) t.1 v)
      (fun t : Set.Icc 0 T₀ ↦ zStar t.1 v) atTop)
    (j : V) {t : ℝ} (ht : t ∈ Set.Icc 0 T₀) :
    HasDerivWithinAt (fun s ↦ zStar s j) (-hyperCurvature T dbar₀ (zStar t) j)
      (Set.Icc 0 T₀) t := by
  classical
  let I : Set ℝ := Set.Icc 0 T₀
  let Sj : Finset V := insert j (finite_adj_of_isInfTriangulatedSurface hT j).toFinset
  have hjS : j ∈ Sj := Finset.mem_insert_self _ _
  have hSj : ∀ k : V, T.oneSkeleton.Adj j k → k ∈ Sj := fun k hk ↦
    Finset.mem_insert_of_mem ((finite_adj_of_isInfTriangulatedSurface hT j).mem_toFinset.mpr hk)
  let Fj : (Sj → ℝ) → ℝ :=
    fun w ↦ -extHyperCurvature T dbar₀ (Function.extend Subtype.val w 0) j
  have hFj_cont : Continuous Fj := (continuous_extHyperCurvature hT hdbar₀_ph hjS hSj).neg
  have hFj_uc : UniformContinuousOn Fj (Metric.closedBall (0 : Sj → ℝ) δ₀) :=
    (isCompact_closedBall (0 : Sj → ℝ) δ₀).uniformContinuousOn_of_continuous hFj_cont.continuousOn
  have hcurv_eq_Fj : ∀ {w : V → ℝ}, IsPHMetric T (hyperConformalScale w dbar₀) →
      -hyperCurvature T dbar₀ w j = Fj (fun v : Sj ↦ w v.1) := fun {w} hw_ph ↦ by
    dsimp only [Fj]
    rw [← extHyperCurvature_eq_hyperCurvature hdbar₀_ph hw_ph j,
      extHyperCurvature_extend_star hjS hSj w]
  have hball_un (l : ℕ) (s : I) :
      (fun v : Sj ↦ un (ψ l) s.1 v.1) ∈ Metric.closedBall (0 : Sj → ℝ) δ₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hδ₀.le).mpr fun v ↦ by
      rw [Real.norm_eq_abs]; exact hub (ψ l) s.1 s.2 v.1
  have hball_z (s : I) : (fun v : Sj ↦ zStar s.1 v.1) ∈ Metric.closedBall (0 : Sj → ℝ) δ₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hδ₀.le).mpr fun v ↦ by
      rw [Real.norm_eq_abs]; exact hz_bound s.1 s.2 v.1
  have hunif_curv : TendstoUniformly
      (fun l (s : I) ↦ -hyperCurvature T dbar₀ (un (ψ l) s.1) j)
      (fun s : I ↦ -hyperCurvature T dbar₀ (zStar s.1) j) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp hFj_uc η hη
    have hev : ∀ᶠ l in atTop, ∀ v : Sj, ∀ s : I,
        dist (un (ψ l) s.1 v.1) (zStar s.1 v.1) < δ / 2 :=
      eventually_all.mpr fun v ↦ by
        filter_upwards [Metric.tendstoUniformly_iff.mp (hunif v.1) (δ / 2) (half_pos hδ)]
          with l hl s
        rw [dist_comm]; exact hl s
    filter_upwards [hev] with l hl s
    have hdist_pi : dist (fun v : Sj ↦ un (ψ l) s.1 v.1) (fun v : Sj ↦ zStar s.1 v.1) < δ :=
      ((dist_pi_lt_iff (half_pos hδ)).mpr fun v ↦ hl v s).trans (by linarith)
    rw [hcurv_eq_Fj ((isTruncHyperYamabeFlowSol_iff.mp (hun (ψ l))).1 s.1 s.2),
      hcurv_eq_Fj (hz_ph s.1 s.2), dist_comm]
    exact huc_δ _ (hball_un l s) _ (hball_z s) hdist_pi
  let h_rhs : ℝ → ℝ := fun s ↦ Fj (fun v : Sj ↦ zStar s v.1)
  have hh_rhs_cont : Continuous h_rhs := hFj_cont.comp (continuous_pi fun v ↦ hz_cont v.1)
  have hint_rhs_all (l : ℕ) {τ : ℝ} (hτ : τ ∈ I) :
      IntervalIntegrable (fun s ↦ -hyperCurvature T dbar₀ (un (ψ l) s) j) volume 0 τ := by
    have hun_l := isTruncHyperYamabeFlowSol_iff.mp (hun (ψ l))
    have hcont_l : Continuous (fun s ↦
        Fj (fun v : Sj ↦ fn (ψ l) v.1 (Set.projIcc 0 T₀ hT₀.le s))) :=
      hFj_cont.comp (continuous_pi fun v ↦ (fn (ψ l) v.1).continuous.comp continuous_projIcc)
    refine (hcont_l.intervalIntegrable 0 τ).congr fun s hs ↦ ?_
    have hsI : s ∈ I :=
      Set.Icc_subset_Icc_right hτ.2 (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hτ.1 ▸ hs))
    have hproj_eq : (fun v : Sj ↦ fn (ψ l) v.1 (Set.projIcc 0 T₀ hT₀.le s)) =
        fun v : Sj ↦ un (ψ l) s v.1 := by
      ext v; rw [Set.projIcc_of_mem hT₀.le hsI, hfn_apply]
    rw [hproj_eq, ← hcurv_eq_Fj (hun_l.1 s hsI)]
  obtain ⟨N, hN⟩ := exists_subset_subcomplexInnerVerts_of_finite hT i₀ (Set.finite_singleton j)
  have hz_int : ∀ τ ∈ I, zStar τ j = ∫ s in (0 : ℝ)..τ, h_rhs s := by
    intro τ hτ
    have hsub_τ : Set.Icc 0 τ ⊆ I := Set.Icc_subset_Icc_right hτ.2
    have hint_l : ∀ l ≥ N, un (ψ l) τ j =
        ∫ s in (0 : ℝ)..τ, (-hyperCurvature T dbar₀ (un (ψ l) s) j) := by
      intro l hl
      have hj_in : j ∈ subcomplexInnerVerts T i₀ (ψ l) :=
        hN (ψ l) (hl.trans (hψ.id_le l)) (Set.mem_singleton j)
      have hun_l := isTruncHyperYamabeFlowSol_iff.mp (hun (ψ l))
      have hcont_un : ContinuousOn (fun s ↦ un (ψ l) s j) (Set.Icc 0 τ) :=
        fun s hs ↦ (hun_l.2.1 j hj_in s (hsub_τ hs)).continuousWithinAt.mono hsub_τ
      have hderiv_un : ∀ s ∈ Set.Ioo 0 τ,
          HasDerivAt (fun r ↦ un (ψ l) r j) (-hyperCurvature T dbar₀ (un (ψ l) s) j) s :=
        fun s hs ↦ (hun_l.2.1 j hj_in s ⟨hs.1.le, hs.2.le.trans hτ.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hτ.2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hcont_un
        hderiv_un (hint_rhs_all l hτ)
      rw [hun_l.2.2.1 j, sub_zero] at hftc
      exact hftc.symm
    have htend_rhs : Tendsto
        (fun l ↦ ∫ s in (0 : ℝ)..τ, (-hyperCurvature T dbar₀ (un (ψ l) s) j))
        atTop (𝓝 (∫ s in (0 : ℝ)..τ, h_rhs s)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      let η' : ℝ := η / (T₀ + 1)
      have hη' : 0 < η' := div_pos hη (by linarith)
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif_curv η' hη'] with l hl
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint_rhs_all l hτ)
        (hh_rhs_cont.intervalIntegrable 0 τ)]
      have hbnd : ‖∫ s in (0 : ℝ)..τ,
          (-hyperCurvature T dbar₀ (un (ψ l) s) j - h_rhs s)‖ ≤ η' * |τ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          have hsI : s ∈ I := hsub_τ (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hτ.1 ▸ hs))
          dsimp only [h_rhs]
          rw [(hcurv_eq_Fj (hz_ph s hsI)).symm, ← dist_eq_norm, dist_comm]
          exact (hl ⟨s, hsI⟩).le
      rw [sub_zero, abs_of_nonneg hτ.1] at hbnd
      calc ‖∫ s in (0 : ℝ)..τ, (-hyperCurvature T dbar₀ (un (ψ l) s) j - h_rhs s)‖
          ≤ η' * τ := hbnd
        _ ≤ η' * T₀ := mul_le_mul_of_nonneg_left hτ.2 hη'.le
        _ < η' * (T₀ + 1) := by gcongr; linarith
        _ = η := div_mul_cancel₀ η (by linarith)
    have hev_eq : (fun l ↦ un (ψ l) τ j) =ᶠ[atTop]
        fun l ↦ ∫ s in (0 : ℝ)..τ, (-hyperCurvature T dbar₀ (un (ψ l) s) j) := by
      filter_upwards [eventually_ge_atTop N] with l hl using hint_l l hl
    exact tendsto_nhds_unique (((hunif j).tendsto_at ⟨τ, hτ⟩).congr' hev_eq) htend_rhs
  have hftc1 : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, h_rhs r) (h_rhs t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh_rhs_cont.intervalIntegrable 0 t)
      hh_rhs_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hh_rhs_cont.continuousAt
  exact (hftc1.hasDerivWithinAt.congr hz_int (hz_int t ht)).congr_deriv
    (hcurv_eq_Fj (hz_ph t ht)).symm

/-- Short-time existence of a $C^\infty$ solution to the hyperbolic combinatorial Yamabe flow on
`[0, yamabeShortTime ε D]`, together with $(7\varepsilon / 8)$-uniform nondegeneracy persistence
and uniform $L^\infty$ variation bound `|u t i - u0 i| ≤ yamabeAngleDelta ε`. -/
theorem exists_isHyperYamabeFlowSol_shortTime {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ i : V, vertexDegree T i ≤ D)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u0 : V → ℝ} {ε : ℝ}
    (hu0 : IsHyperUniformlyNondegenerate T (hyperConformalScale u0 d₀) ε) :
    ∃ u : ℝ → V → ℝ,
      IsHyperYamabeFlowSol T d₀ u0 (yamabeShortTime ε D) u ∧
      (∀ i : V, ContDiffOn ℝ ∞ (fun t ↦ u t i) (Set.Icc 0 (yamabeShortTime ε D))) ∧
      (∀ t ∈ Set.Icc 0 (yamabeShortTime ε D),
        IsHyperUniformlyNondegenerate T (hyperConformalScale (u t) d₀) (7 * ε / 8)) ∧
      ∀ t ∈ Set.Icc 0 (yamabeShortTime ε D), ∀ i : V, |u t i - u0 i| ≤ yamabeAngleDelta ε := by
  classical
  let dbar₀ : V → V → ℝ := hyperConformalScale u0 d₀
  have hdbar₀_ph : IsPHMetric T dbar₀ := (isHyperUniformlyNondegenerate_iff.mp hu0).1
  obtain ⟨i₀⟩ := hT.nonempty
  let T₀ : ℝ := yamabeShortTime ε D
  let δ₀ : ℝ := yamabeAngleDelta ε
  let L : ℝ := (2 + (D : ℝ)) * Real.pi
  let I : Set ℝ := Set.Icc 0 T₀
  have hT₀ : 0 < T₀ := yamabeShortTime_pos ε D
  have hL_pos : 0 < L := mul_pos (by positivity) Real.pi_pos
  let Lnn : ℝ≥0 := ⟨L, hL_pos.le⟩
  choose un hun hub using fun n : ℕ ↦ exists_isTruncHyperYamabeFlowSol hT hD hu0 i₀ n
  have hlip_n (n : ℕ) (j : V) : LipschitzOnWith Lnn (fun t ↦ un n t j) I := by
    obtain ⟨f', hf'_deriv, hf'_le⟩ := hasDerivWithinAt_trunc_bound hT hD (hun n) j
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T₀) hf'_deriv
      fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hf'_le t ht
  let fn : ℕ → V → C(I, ℝ) := fun n j ↦
    ⟨I.domRestrict (fun t ↦ un n t j), (hlip_n n j).continuousOn.domRestrict⟩
  have hfn_lip (n : ℕ) (j : V) : LipschitzWith Lnn (fn n j) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ (hlip_n n j).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2
  let Kset : V → Set C(I, ℝ) := fun j ↦ closure (Set.range fun n : ℕ ↦ fn n j)
  have hKset_comp (j : V) : IsCompact (Kset j) := by
    have hequi : Equicontinuous (fun n : ℕ ↦ ⇑(fn n j)) := fun t ↦
      Metric.equicontinuousAt_iff.mpr fun η hη ↦
        ⟨η / L, div_pos hη hL_pos, fun s hs n ↦ by
          rw [dist_comm]
          exact ((hfn_lip n j).dist_le_mul s t).trans_lt
            ((mul_lt_mul_of_pos_left hs hL_pos).trans_eq (mul_div_cancel₀ η hL_pos.ne'))⟩
    exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Set.Icc (-δ₀) δ₀, isCompact_Icc, fun n ↦ abs_le.mp (hub n t.1 t.2 j)⟩
  have : Countable V := hT.countable
  obtain ⟨g, _, ψ, hψ, hψ_lim⟩ :=
    (isCompact_univ_pi hKset_comp).tendsto_subseq fun n j _ ↦ subset_closure (Set.mem_range_self n)
  let zStar : ℝ → V → ℝ := fun t j ↦ g j (Set.projIcc 0 T₀ hT₀.le t)
  have hz_cont (j : V) : Continuous (fun t ↦ zStar t j) :=
    (g j).continuous.comp continuous_projIcc
  have hz_eq (t : ℝ) (ht : t ∈ I) (j : V) : zStar t j = g j ⟨t, ht⟩ := by
    change g j (Set.projIcc 0 T₀ hT₀.le t) = g j ⟨t, ht⟩; rw [Set.projIcc_of_mem hT₀.le ht]
  have hunif (j : V) : TendstoUniformly (fun l (t : I) ↦ un (ψ l) t.1 j)
      (fun t : I ↦ zStar t.1 j) atTop := by
    have hg := ContinuousMap.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hψ_lim j)
    have hfun : (fun t : I ↦ zStar t.1 j) = ⇑(g j) := funext fun t ↦ hz_eq t.1 t.2 j
    rwa [hfun]
  have ht0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, hT₀.le⟩
  have hz0 (j : V) : zStar 0 j = 0 := by
    have htend := (hunif j).tendsto_at ⟨0, ht0_mem⟩
    have hconst : ∀ l : ℕ, un (ψ l) 0 j = 0 :=
      fun l ↦ (isTruncHyperYamabeFlowSol_iff.mp (hun (ψ l))).2.2.1 j
    simp only [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hz_bound : ∀ t ∈ I, ∀ j : V, |zStar t j| ≤ δ₀ := fun t ht j ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ((hunif j).tendsto_at ⟨t, ht⟩))
      (Eventually.of_forall fun l ↦ hub (ψ l) t ht j)
  have hz_nd : ∀ t ∈ I,
      IsHyperUniformlyNondegenerate T (hyperConformalScale (zStar t) dbar₀) (7 * ε / 8) :=
    fun t ht ↦ isHyperUniformlyNondegenerate_hyperConformalScale_of_le_delta hu0 (hz_bound t ht)
  have hz_ph : ∀ t ∈ I, IsPHMetric T (hyperConformalScale (zStar t) dbar₀) :=
    fun t ht ↦ (isHyperUniformlyNondegenerate_iff.mp (hz_nd t ht)).1
  have hz_sol : IsHyperYamabeFlowSol T dbar₀ 0 T₀ zStar :=
    isHyperYamabeFlowSol_iff.mpr ⟨hz_ph, fun j t ht ↦
      hasDerivWithinAt_zStar_of_uniform_limit hT hdbar₀_ph hT₀ (yamabeAngleDelta_pos ε) fn
        (fun _ _ _ ↦ rfl) hψ hun hub hz_cont hz_bound hz_ph hunif j ht, hz0⟩
  let u : ℝ → V → ℝ := fun t i ↦ zStar t i + u0 i
  have hu_sol : IsHyperYamabeFlowSol T d₀ u0 T₀ u := by
    rw [isHyperYamabeFlowSol_sub_iff, show (fun t i ↦ u t i - u0 i) = zStar from
      funext₂ fun t i ↦ add_sub_cancel_right (zStar t i) (u0 i)]
    exact hz_sol
  have hu_scale (t : ℝ) : hyperConformalScale (u t) d₀ = hyperConformalScale (zStar t) dbar₀ := by
    dsimp only [dbar₀, u]; rw [hyperConformalScale_hyperConformalScale]; rfl
  refine ⟨u, hu_sol, contDiffOn_infty_of_isHyperYamabeFlowSol hT hd₀ hT₀ hu_sol,
    fun t ht ↦ hu_scale t ▸ hz_nd t ht, fun t ht i ↦ ?_⟩
  dsimp only [u]; rw [add_sub_cancel_right]; exact hz_bound t ht i

/-- Short-time existence of smooth ($C^\infty$ in time) solutions to the hyperbolic combinatorial
Yamabe flow on an infinitely triangulated surface with bounded vertex degree and an
`ε`-uniformly nondegenerate initial metric. -/
theorem shortTime_existence_hyperYamabeFlow {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {D : ℕ} (hD : ∀ i : V, vertexDegree T i ≤ D)
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {u0 : V → ℝ} {ε : ℝ}
    (hu0 : IsHyperUniformlyNondegenerate T (hyperConformalScale u0 d₀) ε) :
    ∃ u : ℝ → V → ℝ, IsHyperYamabeFlowSol T d₀ u0 (yamabeShortTime ε D) u ∧
      ∀ i : V, ContDiffOn ℝ ∞ (fun t ↦ u t i) (Set.Icc 0 (yamabeShortTime ε D)) := by
  obtain ⟨u, hu_sol, hu_cd, _, _⟩ := exists_isHyperYamabeFlowSol_shortTime hT hD hd₀ hu0
  exact ⟨u, hu_sol, hu_cd⟩

end DiagonalLimitAndExistence

end DiscreteConformal

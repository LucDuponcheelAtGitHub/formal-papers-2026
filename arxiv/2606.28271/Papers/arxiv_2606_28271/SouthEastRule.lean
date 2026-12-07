module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Multidimensional South-East Rule, Stokes Jumps, and Regulated Unbounded Exponentials

This module formalizes the South-East Rule for multidimensional Picard--Lefschetz oscillatory
integrals from `arXiv:2606.28271v2` under standard Lean axioms, linking Borel-plane geometry and
Dingle Stokes lines to discrete intersection-weight evolution, green-region invariants, the
eight-saddle Borel-plane configuration, and analytic regulation of unbounded phases.

## Main declarations

- **South-East geometry and Stokes angles**: `isStrictSouthEast_iff_arg`,
  `IsStrictSouthEast.isClosedSouthEast`, `isClosedSouthEast_iff_strict_or_boundary`,
  `not_isStrictSouthEast_self`, `IsStrictSouthEast.not_symm`, `IsStrictSouthEast.trans`,
  `borelEdgeSlope_lt_iff_of_re_pos`, `exp_mem_stokesLine_open_quarter_iff`.
- **Stokes jumps, collinearity, and `southEastRule`**: `stokesEdgeJump`, `stokesEdgeJump_comm`,
  `collinear_higherOrderStokesLine_of_same_borelEdgeSlope`, `activeStokesAngles`,
  `stokesAngleJump`, `southEastRule`, `foldl_stokesEdgeJump_eq_southEastRule`,
  `southEastRule_of_depth_one`.
- **Homotopy evolution, invariants, eight-saddle theorem, and analytic regulation**:
  `homotopy_evolution_eq_southEastRule`, `southEastRule_eq_n₀_of_re_nonpos`,
  `southEastRule_eq_zero_of_im_ge`, `southEastRule_of_schwarzSymmetric_ascent_support`,
  `stokesEdgeJump_closedSouthEast_corrupts_real_saddle`,
  `southEastRule_eight_saddle_configuration`, `exists_eight_saddle_configuration`,
  `tendsto_rotatedOscillatoryIntegral_regulated`,
  `tendsto_rotatedOscillatoryIntegral_regulated_witness`,
  `eventually_isStrictSouthEast_and_tendsto_slope_of_im_atTop`, `southEastRule_sum_aux_eq`.

## Source correspondence

- Section V (`main.tex` lines 608--752), Figure 6 (lines 633--669),
  Algorithm 1 (lines 731--749), Section V.B (lines
  755--767, 868--872), and higher-order collinearity (line 1294).
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### 1. South-East Geometry, Stokes Angle Equivalence, and Strict DAG Structure -/

/-- Argument characterization of `IsStrictSouthEast` via `Complex.arg`. -/
theorem isStrictSouthEast_iff_arg {t_j t_k : ℂ} :
    IsStrictSouthEast t_j t_k ↔
      t_k ≠ t_j ∧ -(Real.pi / 2) < (t_k - t_j).arg ∧ (t_k - t_j).arg < 0 := by
  rw [isStrictSouthEast_iff]
  refine ⟨fun ⟨hre, him⟩ ↦ ⟨sub_ne_zero.mp fun h ↦ by simp [h] at hre,
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre), Complex.arg_neg_iff.mpr him⟩,
    fun ⟨_, hgt, hlt⟩ ↦ ?_⟩
  have him : (t_k - t_j).im < 0 := Complex.arg_neg_iff.mp hlt
  exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mp hgt).resolve_right (not_le.mpr him), him⟩

/-- Slope characterization of `IsStrictSouthEast` via `borelEdgeSlope`. -/
theorem isStrictSouthEast_iff_borelEdgeSlope {t_j t_k : ℂ} :
    IsStrictSouthEast t_j t_k ↔
      t_k ≠ t_j ∧ borelEdgeSlope t_j t_k ∈ Set.Ioo (-(Real.pi / 2)) 0 := by
  rw [isStrictSouthEast_iff_arg, borelEdgeSlope_def, Set.mem_Ioo]

/-- Every strict South-East pair satisfies `IsClosedSouthEast`. -/
theorem IsStrictSouthEast.isClosedSouthEast {t_j t_k : ℂ}
    (h : IsStrictSouthEast t_j t_k) : IsClosedSouthEast t_j t_k := by
  rcases isStrictSouthEast_iff_arg.mp h with ⟨hne, hgt, hlt⟩
  exact ⟨hne, hgt.le, hlt.le⟩

/-- Decomposition of `IsClosedSouthEast` into `IsStrictSouthEast` and its two boundary rays. -/
theorem isClosedSouthEast_iff_strict_or_boundary {t_j t_k : ℂ} :
    IsClosedSouthEast t_j t_k ↔
      IsStrictSouthEast t_j t_k ∨ ((t_k - t_j).re = 0 ∧ (t_k - t_j).im < 0) ∨
        (0 < (t_k - t_j).re ∧ (t_k - t_j).im = 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isClosedSouthEast_iff.mp h with ⟨hne, hge, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq0
    · rcases lt_or_eq_of_le hge with hgt | heq_pi
      · exact Or.inl (isStrictSouthEast_iff_arg.mpr ⟨hne, hgt, hlt⟩)
      · exact Or.inr (Or.inl (Complex.arg_eq_neg_pi_div_two_iff.mp heq_pi.symm))
    · rcases Complex.arg_eq_zero_iff.mp heq0 with ⟨hre_nn, him0⟩
      exact (lt_or_eq_of_le hre_nn).elim (fun hp ↦ Or.inr (Or.inr ⟨hp, him0⟩)) fun hr0 ↦
        False.elim (sub_ne_zero.mpr hne (Complex.ext hr0.symm him0))
  · rintro (hstrict | ⟨hre0, him_neg⟩ | ⟨hre_pos, him0⟩)
    · exact hstrict.isClosedSouthEast
    · rw [isClosedSouthEast_iff, Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0, him_neg⟩]
      exact ⟨sub_ne_zero.mp fun h ↦ by simp [h] at him_neg, le_rfl, by linarith [Real.pi_pos]⟩
    · rw [isClosedSouthEast_iff, Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him0⟩]
      exact ⟨sub_ne_zero.mp fun h ↦ by simp [h] at hre_pos, by linarith [Real.pi_pos], le_rfl⟩

/-- `IsStrictSouthEast` is irreflexive on $\mathbb{C}$. -/
theorem not_isStrictSouthEast_self (t : ℂ) : ¬ IsStrictSouthEast t t := by
  simp [isStrictSouthEast_iff]

/-- Distinctness of endpoints under `IsStrictSouthEast`. -/
theorem IsStrictSouthEast.ne {a b : ℂ} (h : IsStrictSouthEast a b) : a ≠ b :=
  fun hab ↦ not_isStrictSouthEast_self a (hab ▸ h)

/-- Asymmetry of `IsStrictSouthEast`. -/
theorem IsStrictSouthEast.not_symm {a b : ℂ} (h : IsStrictSouthEast a b) :
    ¬ IsStrictSouthEast b a := fun hba ↦ by
  have h1 := h.1; have h2 := hba.1; simp only [Complex.sub_re] at h1 h2; linarith

/-- Transitivity of `IsStrictSouthEast`: directed strict South-East edges are acyclic. -/
theorem IsStrictSouthEast.trans {a b c : ℂ}
    (hab : IsStrictSouthEast a b) (hbc : IsStrictSouthEast b c) : IsStrictSouthEast a c := by
  rcases isStrictSouthEast_iff.mp hab with ⟨hre₁, him₁⟩
  rcases isStrictSouthEast_iff.mp hbc with ⟨hre₂, him₂⟩
  rw [isStrictSouthEast_iff]; simp only [Complex.sub_re, Complex.sub_im] at *
  exact ⟨by linarith, by linarith⟩

/-- `IsStrictSouthEast` forms a strict partial order on $\mathbb{C}$. -/
theorem isStrictOrder_isStrictSouthEast : IsStrictOrder ℂ IsStrictSouthEast where
  irrefl := not_isStrictSouthEast_self
  trans _ _ _ := IsStrictSouthEast.trans

/-- Algebraic slope-comparison criterion for Borel edges in the open right half-plane. -/
theorem borelEdgeSlope_lt_iff_of_re_pos {t_a t_b t_c t_d : ℂ}
    (h₁ : 0 < (t_b - t_a).re) (h₂ : 0 < (t_d - t_c).re) :
    borelEdgeSlope t_a t_b < borelEdgeSlope t_c t_d ↔
      (t_b - t_a).im * (t_d - t_c).re < (t_d - t_c).im * (t_b - t_a).re := by
  rw [borelEdgeSlope_def, borelEdgeSlope_def]
  have hmem₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁))
  have hmem₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂))
  rw [← Real.strictMonoOn_tan.lt_iff_lt hmem₁ hmem₂, Complex.tan_arg, Complex.tan_arg,
    div_lt_div_iff₀ h₁ h₂]

/-- Algebraic slope-equality criterion for Borel edges in the open right half-plane. -/
theorem borelEdgeSlope_eq_iff_of_re_pos {t_a t_b t_c t_d : ℂ}
    (h₁ : 0 < (t_b - t_a).re) (h₂ : 0 < (t_d - t_c).re) :
    borelEdgeSlope t_a t_b = borelEdgeSlope t_c t_d ↔
      (t_b - t_a).im * (t_d - t_c).re = (t_d - t_c).im * (t_b - t_a).re := by
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt,
    borelEdgeSlope_lt_iff_of_re_pos h₁ h₂, borelEdgeSlope_lt_iff_of_re_pos h₂ h₁]

private lemma exp_I_mul_mem_stokes_ray_open_quarter_iff {t_j t_k : ℂ} (hne : t_k ≠ t_j)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((Complex.exp (Complex.I * (θ : ℂ)) * (t_k - t_j)).im = 0 ∧
      0 ≤ (Complex.exp (Complex.I * (θ : ℂ)) * (t_k - t_j)).re) ↔
      IsStrictSouthEast t_j t_k ∧ θ = -borelEdgeSlope t_j t_k := by
  set w : ℂ := t_k - t_j
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨fun ⟨him, hre⟩ ↦ ?_, fun ⟨_, hθ_eq⟩ ↦ ?_⟩
  · set u : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * w
    have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
    have hr_pos : 0 < u.re := (lt_or_eq_of_le hre).resolve_right fun hr0 ↦
      mul_ne_zero (Complex.exp_ne_zero _) hw (hu_eq.trans (by simp [← hr0]))
    have hw_polar :
        w = (u.re : ℂ) * (Complex.cos ((-θ : ℝ) : ℂ) + Complex.sin ((-θ : ℝ) : ℂ) * Complex.I) := by
      have hexp : w = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * u := by
        simp only [u]; rw [← mul_assoc, ← Complex.exp_add]
        rw [show ((-θ : ℝ) : ℂ) * Complex.I + Complex.I * (θ : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, one_mul]
      rw [hexp]
      conv_lhs => rw [hu_eq, Complex.exp_mul_I]
      ring
    have harg : w.arg = -θ := hw_polar ▸ Complex.arg_mul_cos_add_sin_mul_I hr_pos
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
    exact ⟨isStrictSouthEast_iff_arg.mpr ⟨hne, by linarith [hθ.2], by linarith [hθ.1]⟩,
      by rw [borelEdgeSlope_def]; dsimp [w] at harg; linarith⟩
  · have harg : w.arg = -θ := by rw [borelEdgeSlope_def] at hθ_eq; dsimp [w]; linarith
    have hprod : Complex.exp (Complex.I * (θ : ℂ)) * w = (‖w‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, harg]
      rw [mul_left_comm, ← Complex.exp_add,
        show Complex.I * (θ : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero, mul_one]
    rw [hprod]; exact ⟨Complex.ofReal_im _, by simp⟩

/-- **Interior Stokes Angle Theorem**: for $z_j, z_k \in \mathbb{C}^d$ with distinct Borel values
and $\theta \in (0, \pi / 2)$, $e^{i\theta}$ lies on `Asymptotics.stokesLine` for `singulant f z_j
z_k` iff $t(z_k)$ lies strictly South-East of $t(z_j)$ and
$\theta = -\mathrm{borelEdgeSlope}(t(z_j), t(z_k))$. -/
theorem exp_mem_stokesLine_open_quarter_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j z_k : EuclideanSpace ℂ (Fin d)} (hne : borelValue f z_k ≠ borelValue f z_j)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈
        Asymptotics.stokesLine (fun w ↦ w * singulant f z_j z_k) ↔
      IsStrictSouthEast (borelValue f z_j) (borelValue f z_k) ∧
        θ = -borelEdgeSlope (borelValue f z_j) (borelValue f z_k) :=
  exp_mem_stokesLine_singulant_iff.trans (exp_I_mul_mem_stokes_ray_open_quarter_iff hne hθ)

/-! ### 2. Stokes Jump Operators, Higher-Order Collinearity, and Canonical `southEastRule` -/

/-- Single-edge Picard--Lefschetz Stokes update $n_k \mapsto n_k + n_j K_{jk}$ on $e \in I^2$. -/
def stokesEdgeJump {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ) : I → ℤ :=
  fun i ↦ @ite ℤ (i = e.2) (Classical.propDecidable _) (n e.2 + n e.1 * K e.1 e.2) (n i)

/-- Definitional unfolding of `stokesEdgeJump`. -/
theorem stokesEdgeJump_def {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ) :
    stokesEdgeJump K e n =
      fun i ↦ @ite ℤ (i = e.2) (Classical.propDecidable _) (n e.2 + n e.1 * K e.1 e.2) (n i) := by
  rfl

/-- Pointwise evaluation of `stokesEdgeJump`. -/
theorem stokesEdgeJump_apply {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ) (i : I) :
    stokesEdgeJump K e n i =
      @ite ℤ (i = e.2) (Classical.propDecidable _) (n e.2 + n e.1 * K e.1 e.2) (n i) := by
  rfl

/-- Evaluation of `stokesEdgeJump` at the target vertex `e.2`. -/
@[simp, grind =]
theorem stokesEdgeJump_apply_target {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ) :
    stokesEdgeJump K e n e.2 = n e.2 + n e.1 * K e.1 e.2 := by
  classical
  simp [stokesEdgeJump]

/-- Evaluation of `stokesEdgeJump` away from the target vertex `e.2`. -/
theorem stokesEdgeJump_apply_ne {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ)
    {i : I} (hi : i ≠ e.2) : stokesEdgeJump K e n i = n i := by
  classical
  simp [stokesEdgeJump, hi]

/-- When the source critical point `e.1` is irrelevant, `stokesEdgeJump K e n` acts trivially. -/
theorem stokesEdgeJump_eq_self_of_not_relevant {I : Type*} (K : I → I → ℤ) (e : I × I)
    (n : I → ℤ) (h : ¬ IsRelevantWeight (n e.1)) : stokesEdgeJump K e n = n := by
  classical
  rw [isRelevantWeight_iff, not_not] at h; ext i
  by_cases hi : i = e.2 <;> simp [stokesEdgeJump, hi, h]

private lemma stokesEdgeJump_eq_add_ite {I : Type*} (K : I → I → ℤ) (e : I × I) (n : I → ℤ)
    (i : I) :
    stokesEdgeJump K e n i =
      n i + @ite ℤ (i = e.2) (Classical.propDecidable _) (n e.1 * K e.1 e.2) 0 := by
  classical
  by_cases hi : i = e.2 <;> simp [stokesEdgeJump, hi]

/-- Two single-edge Stokes jumps commute whenever neither edge's target equals the other's source.
-/
theorem stokesEdgeJump_comm {I : Type*} (K : I → I → ℤ) {e₁ e₂ : I × I}
    (h₁₂ : e₁.2 ≠ e₂.1) (h₂₁ : e₂.2 ≠ e₁.1) (n : I → ℤ) :
    stokesEdgeJump K e₁ (stokesEdgeJump K e₂ n) =
      stokesEdgeJump K e₂ (stokesEdgeJump K e₁ n) := by
  classical
  ext i; simp [stokesEdgeJump_eq_add_ite, h₁₂.symm, h₂₁.symm, add_right_comm]

/-- **Higher-Order Stokes Line Collinearity Bridge**: if $t_i, t_j, t_k$ form a strict South-East
chain with `borelEdgeSlope t_i t_j = borelEdgeSlope t_j t_k`, then at
$\theta = -\mathrm{borelEdgeSlope}(t_i, t_j)$, the phase $e^{i\theta}$ lies on
`Asymptotics.higherOrderStokesLine (fun w ↦ w * (t_j - t_i)) (fun w ↦ w * (t_k - t_i))`. -/
theorem collinear_higherOrderStokesLine_of_same_borelEdgeSlope {t_i t_j t_k : ℂ}
    (hij : IsStrictSouthEast t_i t_j) (hjk : IsStrictSouthEast t_j t_k)
    (hslope : borelEdgeSlope t_i t_j = borelEdgeSlope t_j t_k) :
    let θ := -borelEdgeSlope t_i t_j
    Complex.exp (Complex.I * (θ : ℂ)) ∈
      Asymptotics.higherOrderStokesLine (fun w ↦ w * (t_j - t_i)) (fun w ↦ w * (t_k - t_i)) := by
  intro θ
  rcases (isStrictSouthEast_iff_borelEdgeSlope.mp hij).2 with ⟨h₁, h₂⟩
  have hθ : θ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hst₁ : Complex.exp (Complex.I * (θ : ℂ)) ∈
      Asymptotics.stokesLine (fun w ↦ w * (t_j - t_i)) :=
    Asymptotics.mem_stokesLine_iff.mpr
      ((exp_I_mul_mem_stokes_ray_open_quarter_iff hij.ne.symm hθ).mpr ⟨hij, rfl⟩)
  have hrel : Complex.exp (Complex.I * (θ : ℂ)) ∈
      Asymptotics.relativeStokesLine (fun w ↦ w * (t_j - t_i)) (fun w ↦ w * (t_k - t_i)) := by
    rw [Asymptotics.relativeStokesLine_def, Asymptotics.mem_stokesLine_iff,
      show Complex.exp (Complex.I * (θ : ℂ)) * (t_k - t_i) -
        Complex.exp (Complex.I * (θ : ℂ)) * (t_j - t_i) =
        Complex.exp (Complex.I * (θ : ℂ)) * (t_k - t_j) by ring]
    exact (exp_I_mul_mem_stokes_ray_open_quarter_iff hjk.ne.symm hθ).mpr
      ⟨hjk, by simp [θ, hslope]⟩
  exact (Asymptotics.mem_stokesLine_and_higherOrderStokesLine_of_intersection hst₁ hrel).2
    (mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr hij.ne.symm))

/-- Finite set of active Stokes rotation angles $\theta_{jk} = -\mathrm{borelEdgeSlope}(t_j, t_k)$
realized by Stokes-adjacent strict South-East pairs. -/
def activeStokesAngles {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) : Finset ℝ :=
  (@Finset.filter (I × I) (fun e ↦ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2))
    (Classical.decPred _) Finset.univ).image fun e ↦ -borelEdgeSlope (t e.1) (t e.2)

/-- Definitional unfolding of `activeStokesAngles`. -/
theorem activeStokesAngles_def {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) :
    activeStokesAngles t K =
      (@Finset.filter (I × I)
        (fun e ↦ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2))
        (Classical.decPred _) Finset.univ).image fun e ↦ -borelEdgeSlope (t e.1) (t e.2) := by
  rfl

/-- Membership characterization for `activeStokesAngles`. -/
@[grind =]
theorem mem_activeStokesAngles_iff {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ} {θ : ℝ} :
    θ ∈ activeStokesAngles t K ↔
      ∃ j k : I, IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
        -borelEdgeSlope (t j) (t k) = θ := by
  classical
  simp [activeStokesAngles, Prod.exists, and_assoc]

/-- Every active Stokes angle in `activeStokesAngles t K` lies strictly inside $(0, \pi / 2)$. -/
theorem mem_Ioo_of_mem_activeStokesAngles {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {θ : ℝ} (hθ : θ ∈ activeStokesAngles t K) : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
  classical
  rcases mem_activeStokesAngles_iff.mp hθ with ⟨j, k, _, hse, rfl⟩
  rcases (isStrictSouthEast_iff_borelEdgeSlope.mp hse).2 with ⟨h₁, h₂⟩
  exact ⟨by linarith, by linarith⟩

/-- Simultaneous Stokes jump across rotation angle $\theta \in \mathbb{R}$. -/
def stokesAngleJump {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) (θ : ℝ)
    (n : I → ℤ) : I → ℤ :=
  fun k ↦ n k + ∑ j ∈ @Finset.filter I
    (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
      borelEdgeSlope (t j) (t k) = -θ)
    (Classical.decPred _) Finset.univ, n j * K j k

/-- Definitional unfolding of `stokesAngleJump`. -/
theorem stokesAngleJump_def {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) (θ : ℝ)
    (n : I → ℤ) :
    stokesAngleJump t K θ n = fun k ↦ n k + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
        borelEdgeSlope (t j) (t k) = -θ)
      (Classical.decPred _) Finset.univ, n j * K j k := by
  rfl

/-- Pointwise evaluation of `stokesAngleJump`. -/
@[simp, grind =]
theorem stokesAngleJump_apply {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) (θ : ℝ)
    (n : I → ℤ) (k : I) :
    stokesAngleJump t K θ n k = n k + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
        borelEdgeSlope (t j) (t k) = -θ)
      (Classical.decPred _) Finset.univ, n j * K j k := by
  rfl

/-- Outside `activeStokesAngles t K`, `stokesAngleJump t K θ` acts as the identity. -/
theorem stokesAngleJump_eq_self_of_notMem_activeStokesAngles {I : Type*} [Fintype I]
    {t : I → ℂ} {K : I → I → ℤ} {θ : ℝ} (hθ : θ ∉ activeStokesAngles t K) (n : I → ℤ) :
    stokesAngleJump t K θ n = n := by
  classical
  ext k
  rw [stokesAngleJump_apply, (@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)).mpr
    fun j _ ⟨hadj, hse, hsl⟩ ↦ hθ (mem_activeStokesAngles_iff.mpr ⟨j, k, hadj, hse, by linarith⟩),
    Finset.sum_empty, add_zero]

/-- **The South-East Rule**: canonical intersection-number operator evolving initial Euclidean
weights $n_0 : I \to \mathbb{Z}$ clockwise across all active Stokes angles in $(0, \pi / 2)$ in
descending order (equivalently, ordering South-East Borel edges from steep to shallow slope). -/
def southEastRule {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) (n₀ : I → ℤ) : I → ℤ :=
  (@Finset.sort ℝ (activeStokesAngles t K) (· ≥ ·) (Classical.decRel _) _ _ _).foldl
    (fun n θ ↦ stokesAngleJump t K θ n) n₀

/-- Definitional unfolding of `southEastRule`. -/
theorem southEastRule_def {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ) (n₀ : I → ℤ) :
    southEastRule t K n₀ =
      (@Finset.sort ℝ (activeStokesAngles t K) (· ≥ ·) (Classical.decRel _) _ _ _).foldl
        (fun n θ ↦ stokesAngleJump t K θ n) n₀ := by
  rfl

/-- When there are no active Stokes angles, `southEastRule` returns `n₀`. -/
theorem southEastRule_eq_n₀_of_empty {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    (hemp : activeStokesAngles t K = ∅) (n₀ : I → ℤ) : southEastRule t K n₀ = n₀ := by
  classical
  rw [southEastRule_def, hemp, Finset.sort_empty, List.foldl_nil]

/-- Single-angle evaluation of `southEastRule` when `activeStokesAngles t K = {θ}`. -/
theorem southEastRule_singleton_angle {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {θ : ℝ} (h : activeStokesAngles t K = {θ}) (n₀ : I → ℤ) :
    southEastRule t K n₀ = stokesAngleJump t K θ n₀ := by
  classical
  rw [southEastRule_def, h, Finset.sort_singleton, List.foldl_cons, List.foldl_nil]

/-- Two-angle evaluation of `southEastRule` for `activeStokesAngles t K = {θ₁, θ₂}` (`θ₂ < θ₁`). -/
theorem southEastRule_pair_angles {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {θ₁ θ₂ : ℝ} (hlt : θ₂ < θ₁) (h : activeStokesAngles t K = {θ₁, θ₂}) (n₀ : I → ℤ) :
    southEastRule t K n₀ = stokesAngleJump t K θ₂ (stokesAngleJump t K θ₁ n₀) := by
  classical
  have hsort : ({θ₁, θ₂} : Finset ℝ).sort (· ≥ ·) = [θ₁, θ₂] := by
    change (insert θ₁ ({θ₂} : Finset ℝ)).sort (· ≥ ·) = [θ₁, θ₂]
    rw [Finset.sort_insert (r := (· ≥ ·))
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hlt.le)
      (by simp [hlt.ne']), Finset.sort_singleton]
  rw [southEastRule_def, h, hsort, List.foldl_cons, List.foldl_cons, List.foldl_nil]

private lemma list_sum_map_eq_finset_sum {α β : Type*} [AddCommMonoid β] (f : α → β) :
    ∀ {L : List α} {s : Finset α}, L.Nodup → (∀ x, x ∈ L ↔ x ∈ s) → (L.map f).sum = ∑ x ∈ s, f x
  | [], s, _, hmem => by
      have hs : s = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using (hmem x).mpr hx
      simp [hs]
  | x :: xs, s, hnodup, hmem => by
      classical
      rw [List.nodup_cons] at hnodup
      rw [← Finset.insert_erase ((hmem x).mp List.mem_cons_self),
        Finset.sum_insert (Finset.notMem_erase x s), List.map_cons, List.sum_cons]
      refine congrArg (f x + ·) (list_sum_map_eq_finset_sum f hnodup.2 fun y ↦ ?_)
      rw [Finset.mem_erase, ← hmem y, List.mem_cons]
      exact ⟨fun hy ↦ ⟨fun hyx ↦ hnodup.1 (hyx ▸ hy), Or.inr hy⟩,
        fun ⟨hne, hy⟩ ↦ hy.resolve_left hne⟩

private lemma list_eq_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ {L : List α}, L.Pairwise (fun x y ↦ p y = true → p x = true) →
      L = L.filter p ++ L.filter (fun x ↦ !p x)
  | [], _ => rfl
  | x :: xs, hp => by
      rw [List.pairwise_cons] at hp
      cases hpx : p x
      · have hall : ∀ y ∈ xs, p y = false := fun y hy ↦ by
          cases hpy : p y
          · rfl
          · exact False.elim (Bool.false_ne_true (hpx.symm.trans (hp.1 y hy hpy)))
        have h1 : xs.filter p = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by rw [hall y hy]; decide
        have h2 : xs.filter (fun x ↦ !p x) = xs :=
          List.filter_eq_self.mpr fun y hy ↦ by rw [hall y hy]; rfl
        simp [List.filter, hpx, h1, h2]
      · simp only [List.filter, hpx, Bool.not_true, List.cons_append]
        exact congrArg (x :: ·) (list_eq_filter_append_filter_not p hp.2)

private lemma foldl_stokesEdgeJump_disjoint_sources_targets {I : Type*} (K : I → I → ℤ)
    (M : List (I × I)) (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 ≠ e₂.2) (n₀ : I → ℤ) :
    ∀ k : I, M.foldl (fun n e ↦ stokesEdgeJump K e n) n₀ k =
      n₀ k + ((M.filter (fun e ↦ @decide (e.2 = k) (Classical.propDecidable _))).map
        (fun e ↦ n₀ e.1 * K e.1 e.2)).sum := by
  classical
  induction M using List.reverseRecOn with
  | nil => intro k; simp
  | append_singleton M' e ih =>
      intro k
      have hdisj' : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁.1 ≠ e₂.2 :=
        fun e₁ h₁ e₂ h₂ ↦ hdisj e₁ (List.mem_append_left _ h₁) e₂ (List.mem_append_left _ h₂)
      have hflt : M'.filter (fun d ↦ @decide (d.2 = e.1) (Classical.propDecidable _)) = [] :=
        List.filter_eq_nil_iff.mpr fun d hd ↦ by
          simp [(hdisj e (List.mem_append_right _ (by simp)) d (List.mem_append_left _ hd)).symm]
      have hsrc : M'.foldl (fun n d ↦ stokesEdgeJump K d n) n₀ e.1 = n₀ e.1 := by
        rw [ih hdisj' e.1, hflt]; simp
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hk : k = e.2
      · subst hk; rw [stokesEdgeJump_apply_target, ih hdisj' e.2, hsrc, List.filter_append]
        simp [add_assoc]
      · rw [stokesEdgeJump_apply_ne _ _ _ hk, ih hdisj' k, List.filter_append]
        simp [Ne.symm hk]

private lemma foldl_stokesEdgeJump_single_angle {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) {θ : ℝ} {M : List (I × I)} (hM_nodup : M.Nodup)
    (hM_mem : ∀ e, e ∈ M ↔ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2) ∧
      borelEdgeSlope (t e.1) (t e.2) = -θ)
    (hchain : ∀ i j k : I, IsAdjacentStokes K i j → IsAdjacentStokes K j k →
      IsStrictSouthEast (t i) (t j) → IsStrictSouthEast (t j) (t k) →
      borelEdgeSlope (t i) (t j) ≠ borelEdgeSlope (t j) (t k)) (n₀ : I → ℤ) :
    M.foldl (fun n e ↦ stokesEdgeJump K e n) n₀ = stokesAngleJump t K θ n₀ := by
  classical
  have hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 ≠ e₂.2 := fun e₁ h₁ e₂ h₂ heq ↦ by
    rcases (hM_mem e₁).mp h₁ with ⟨hadj₁, hse₁, hsl₁⟩
    rcases (hM_mem e₂).mp h₂ with ⟨hadj₂, hse₂, hsl₂⟩
    rw [heq] at hadj₁ hse₁ hsl₁
    exact hchain e₂.1 e₂.2 e₁.2 hadj₂ hadj₁ hse₂ hse₁ (hsl₂.trans hsl₁.symm)
  ext k; rw [foldl_stokesEdgeJump_disjoint_sources_targets K M hdisj n₀ k, stokesAngleJump_apply]
  congr 1
  set M_k := M.filter (fun e ↦ @decide (e.2 = k) (Classical.propDecidable _))
  have hmap_eq : M_k.map (fun e ↦ n₀ e.1 * K e.1 e.2) =
      (M_k.map Prod.fst).map (fun j ↦ n₀ j * K j k) := by
    rw [List.map_map]; refine List.map_congr_left fun e he ↦ ?_
    simp [of_decide_eq_true (List.mem_filter.mp he).2]
  have hfst_nodup : (M_k.map Prod.fst).Nodup :=
    (hM_nodup.filter _).map_on fun e₁ he₁ e₂ he₂ hfst ↦ Prod.ext hfst
      ((of_decide_eq_true (List.mem_filter.mp he₁).2).trans
        (of_decide_eq_true (List.mem_filter.mp he₂).2).symm)
  rw [hmap_eq]; refine list_sum_map_eq_finset_sum _ hfst_nodup fun j ↦ ?_
  rw [List.mem_map, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨?_, fun ⟨_, hadj, hse, hsl⟩ ↦ ⟨(j, k),
    List.mem_filter.mpr ⟨(hM_mem (j, k)).mpr ⟨hadj, hse, hsl⟩, by simp⟩, rfl⟩⟩
  rintro ⟨e, he, rfl⟩
  rcases List.mem_filter.mp he with ⟨heM, hek⟩
  rcases (hM_mem e).mp heM with ⟨hadj, hse, hsl⟩
  rw [of_decide_eq_true hek] at hadj hse hsl
  exact ⟨Finset.mem_univ _, hadj, hse, hsl⟩

private lemma foldl_stokesEdgeJump_aux_angles {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ)
    (hchain : ∀ i j k : I, IsAdjacentStokes K i j → IsAdjacentStokes K j k →
      IsStrictSouthEast (t i) (t j) → IsStrictSouthEast (t j) (t k) →
      borelEdgeSlope (t i) (t j) ≠ borelEdgeSlope (t j) (t k)) :
    ∀ {A : List ℝ}, A.Pairwise (· > ·) → ∀ {L : List (I × I)}, L.Nodup →
      L.Pairwise (fun e₁ e₂ ↦
        borelEdgeSlope (t e₁.1) (t e₁.2) ≤ borelEdgeSlope (t e₂.1) (t e₂.2)) →
      (∀ e, e ∈ L ↔ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2) ∧
        -borelEdgeSlope (t e.1) (t e.2) ∈ A) → ∀ n₀ : I → ℤ,
        L.foldl (fun n e ↦ stokesEdgeJump K e n) n₀ =
          A.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀
  | [], _, L, _, _, hL_mem, n₀ => by
      have hL_nil : L = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ by simpa using ((hL_mem e).mp he).2.2
      rw [hL_nil]
      rfl
  | θ :: A', hA_pair, L, hL_nodup, hL_pair, hL_mem, n₀ => by
      classical
      rw [List.pairwise_cons] at hA_pair
      let p : I × I → Bool := fun e ↦ decide (borelEdgeSlope (t e.1) (t e.2) = -θ)
      have hp_ord : L.Pairwise (fun e₁ e₂ ↦ p e₂ = true → p e₁ = true) := by
        refine hL_pair.imp_of_mem fun {e₁ e₂} he₁ _ hle hp₂ ↦ ?_
        have hsl₂ := of_decide_eq_true hp₂
        rcases List.mem_cons.mp ((hL_mem e₁).mp he₁).2.2 with heq | hmemA'
        · exact decide_eq_true (by linarith)
        · linarith [hA_pair.1 _ hmemA']
      have hM_mem : ∀ e, e ∈ L.filter p ↔ IsAdjacentStokes K e.1 e.2 ∧
          IsStrictSouthEast (t e.1) (t e.2) ∧ borelEdgeSlope (t e.1) (t e.2) = -θ := fun e ↦ by
        rw [List.mem_filter, hL_mem]
        exact ⟨fun ⟨⟨hadj, hse, _⟩, hp_e⟩ ↦ ⟨hadj, hse, of_decide_eq_true hp_e⟩,
          fun ⟨hadj, hse, hsl⟩ ↦ ⟨⟨hadj, hse, List.mem_cons.mpr (Or.inl (by linarith))⟩,
            decide_eq_true hsl⟩⟩
      have hrem_mem : ∀ e, e ∈ L.filter (fun e ↦ !p e) ↔ IsAdjacentStokes K e.1 e.2 ∧
          IsStrictSouthEast (t e.1) (t e.2) ∧ -borelEdgeSlope (t e.1) (t e.2) ∈ A' := fun e ↦ by
        rw [List.mem_filter, hL_mem]
        refine ⟨fun ⟨⟨hadj, hse, hmem⟩, hnp⟩ ↦ ⟨hadj, hse, ?_⟩, fun ⟨hadj, hse, hmemA'⟩ ↦ ?_⟩
        · exact (List.mem_cons.mp hmem).resolve_left fun heq ↦ by
            simp [show p e = true from decide_eq_true (by linarith)] at hnp
        · exact ⟨⟨hadj, hse, List.mem_cons.mpr (Or.inr hmemA')⟩,
            by simp [show p e = false from decide_eq_false (by linarith [hA_pair.1 _ hmemA'])]⟩
      conv_lhs => rw [list_eq_filter_append_filter_not p hp_ord]
      rw [List.foldl_append, List.foldl_cons,
        foldl_stokesEdgeJump_single_angle t K (hL_nodup.filter _) hM_mem hchain n₀]
      exact foldl_stokesEdgeJump_aux_angles t K hchain hA_pair.2 (hL_nodup.filter _)
        (hL_pair.filter _) hrem_mem (stokesAngleJump t K θ n₀)

/-- **Edge-List Equivalence Theorem**: folding `stokesEdgeJump K e` over any duplicate-free list `L`
of all active strict South-East edges ordered from steep to shallow slope coincides with
`southEastRule t K n₀` whenever no length-two active South-East chain is collinear. -/
theorem foldl_stokesEdgeJump_eq_southEastRule {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) {L : List (I × I)} (hL_nodup : L.Nodup)
    (hL_mem : ∀ e, e ∈ L ↔ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2))
    (hL_ord : L.Pairwise (fun e₁ e₂ ↦
      borelEdgeSlope (t e₁.1) (t e₁.2) ≤ borelEdgeSlope (t e₂.1) (t e₂.2)))
    (hchain : ∀ i j k : I, IsAdjacentStokes K i j → IsAdjacentStokes K j k →
      IsStrictSouthEast (t i) (t j) → IsStrictSouthEast (t j) (t k) →
      borelEdgeSlope (t i) (t j) ≠ borelEdgeSlope (t j) (t k))
    (n₀ : I → ℤ) :
    L.foldl (fun n e ↦ stokesEdgeJump K e n) n₀ = southEastRule t K n₀ := by
  classical
  rw [southEastRule_def]
  refine foldl_stokesEdgeJump_aux_angles t K hchain
    (Finset.sortedGT_sort (activeStokesAngles t K)).pairwise hL_nodup hL_ord (fun e ↦ ?_) n₀
  rw [hL_mem, Finset.mem_sort (r := (· ≥ ·)), mem_activeStokesAngles_iff]
  exact ⟨fun ⟨hadj, hse⟩ ↦ ⟨hadj, hse, e.1, e.2, hadj, hse, rfl⟩,
    fun ⟨hadj, hse, _⟩ ↦ ⟨hadj, hse⟩⟩

private lemma pairwise_ne_of_lt {α : Type*} (f : α → ℝ) :
    ∀ {L : List α}, L.Pairwise (fun x y ↦ f x < f y) →
      ∀ {x y : α}, x ∈ L → y ∈ L → x ≠ y → f x ≠ f y
  | [], _, _, _, hx, _, _ => nomatch hx
  | _ :: _, hp, _, _, hx, hy, hne => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hne rfl)
      · exact (hp.1 _ hy').ne
      · exact (hp.1 _ hx').ne'
      · exact pairwise_ne_of_lt f hp.2 hx' hy' hne

/-- When all active strict South-East edges in `L` have strictly increasing slopes, folding
`stokesEdgeJump` over `L` equals `southEastRule t K n₀`. -/
theorem foldl_stokesEdgeJump_eq_southEastRule_of_strict_slope {I : Type*} [Fintype I]
    (t : I → ℂ) (K : I → I → ℤ) {L : List (I × I)} (hL_nodup : L.Nodup)
    (hL_mem : ∀ e, e ∈ L ↔ IsAdjacentStokes K e.1 e.2 ∧ IsStrictSouthEast (t e.1) (t e.2))
    (hL_strict : L.Pairwise (fun e₁ e₂ ↦
      borelEdgeSlope (t e₁.1) (t e₁.2) < borelEdgeSlope (t e₂.1) (t e₂.2)))
    (n₀ : I → ℤ) :
    L.foldl (fun n e ↦ stokesEdgeJump K e n) n₀ = southEastRule t K n₀ :=
  foldl_stokesEdgeJump_eq_southEastRule t K hL_nodup hL_mem (hL_strict.imp fun h ↦ h.le)
    (fun i j k hij hjk hse₁ hse₂ ↦ pairwise_ne_of_lt
      (fun e : I × I ↦ borelEdgeSlope (t e.1) (t e.2)) hL_strict ((hL_mem (i, j)).mpr ⟨hij, hse₁⟩)
      ((hL_mem (j, k)).mpr ⟨hjk, hse₂⟩) fun heq ↦ by
        injection heq with hij_eq _; exact not_isStrictSouthEast_self (t i) (hij_eq ▸ hse₁)) n₀

private lemma foldl_stokesAngleJump_eq_add_sum {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) (k : I) {S : Finset ℝ} {L : List ℝ}
    (hL_nodup : L.Nodup) (hLS : ∀ θ, θ ∈ L ↔ θ ∈ S)
    (hsrc : ∀ (L' : List ℝ) (j : I), IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) →
      -borelEdgeSlope (t j) (t k) ∈ S →
      L'.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ j = n₀ j) :
    L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ k = n₀ k + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
        -borelEdgeSlope (t j) (t k) ∈ S)
      (Classical.decPred _) Finset.univ, n₀ j * K j k := by
  classical
  have hfold : ∀ M : List ℝ, (∀ θ ∈ M, θ ∈ S) →
      M.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ k =
        n₀ k + (M.map (fun θ ↦ ∑ j ∈ @Finset.filter I (fun j ↦
          IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k) ∧
            borelEdgeSlope (t j) (t k) = -θ) (Classical.decPred _) Finset.univ,
          n₀ j * K j k)).sum := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton M' θ ih =>
        intro hM
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stokesAngleJump_apply,
          ih (fun φ hφ ↦ hM φ (List.mem_append_left _ hφ)),
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]
        congr 2; rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rw [hsrc M' j h.1 h.2.1 (by
            rw [show -borelEdgeSlope (t j) (t k) = θ by linarith [h.2.2]]
            exact hM θ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))]
        · rfl
  rw [hfold L fun θ hθ ↦ (hLS θ).mp hθ]; congr 1
  rw [list_sum_map_eq_finset_sum _ hL_nodup hLS]
  have hmaps : ∀ j ∈ @Finset.filter I (fun j : I ↦ IsAdjacentStokes K j k ∧
      IsStrictSouthEast (t j) (t k) ∧ -borelEdgeSlope (t j) (t k) ∈ S)
      (Classical.decPred _) Finset.univ,
      -borelEdgeSlope (t j) (t k) ∈ S := fun j hj ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj).2.2.2
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun j ↦ -borelEdgeSlope (t j) (t k)) hmaps]
  refine Finset.sum_congr rfl fun θ hθ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_eq_iff_eq_neg]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, by rw [h3, neg_neg]; exact hθ⟩, h3⟩,
    fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma southEastRule_eq_add_sum_of_fixed_sources {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) (k : I)
    (hsrc : ∀ (L : List ℝ) (j : I), IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) →
      L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ j = n₀ j) :
    southEastRule t K n₀ k = n₀ k + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k))
      (Classical.decPred _) Finset.univ, n₀ j * K j k := by
  classical
  rw [southEastRule_def, foldl_stokesAngleJump_eq_add_sum t K n₀ k
    ((activeStokesAngles t K).sort_nodup (· ≥ ·)) (fun θ ↦ Finset.mem_sort (r := (· ≥ ·)))
    fun L' j hadj hse _ ↦ hsrc L' j hadj hse]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2, mem_activeStokesAngles_iff.mpr ⟨j, k, h1, h2, rfl⟩⟩⟩

private lemma foldl_stokesAngleJump_closed_zero {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) {Z : Set I}
    (hcl : ∀ j k : I, k ∈ Z → IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) :
    ∀ (A : List ℝ) {n : I → ℤ}, (∀ i ∈ Z, n i = 0) →
      (∀ i ∈ Z, A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n i = 0) ∧
        (∀ k : I, (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) →
          A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n k = n k)
  | [], _, hn => ⟨hn, fun _ _ ↦ rfl⟩
  | θ :: A', n, hn => by
      classical
      have hfix : ∀ k : I,
          (∀ j : I, IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → j ∈ Z) →
          stokesAngleJump t K θ n k = n k := fun k hk ↦ by
        rw [stokesAngleJump_apply, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · simp [hn j (hk j h.1 h.2.1)]
          · rfl, add_zero]
      rcases foldl_stokesAngleJump_closed_zero t K hcl A'
        (fun i hi ↦ (hfix i (hcl · i hi)).trans (hn i hi)) with ⟨hz', hfix'⟩
      exact ⟨hz', fun k hk ↦ (hfix' k hk).trans (hfix k hk)⟩

/-- **Depth-One South-East Rule Formula**: when no target of an active South-East edge is the
source of another active South-East edge, `southEastRule` evaluates as a single sum over incoming
active South-East neighbors. -/
theorem southEastRule_of_depth_one {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ)
    (hdepth : ∀ i j k : I, IsAdjacentStokes K i j → IsStrictSouthEast (t i) (t j) →
      IsAdjacentStokes K j k → IsStrictSouthEast (t j) (t k) → False)
    (n₀ : I → ℤ) (k : I) :
    southEastRule t K n₀ k = n₀ k + ∑ j ∈ @Finset.filter I
      (fun j ↦ IsAdjacentStokes K j k ∧ IsStrictSouthEast (t j) (t k))
      (Classical.decPred _) Finset.univ, n₀ j * K j k :=
  southEastRule_eq_add_sum_of_fixed_sources t K n₀ k fun L j hadj hse ↦
    (foldl_stokesAngleJump_closed_zero t K (Z := ∅) (fun _ _ hm _ _ ↦ nomatch hm) L
      (fun _ hi ↦ nomatch hi)).2 j fun i hij hse₁ ↦ hdepth i j k hij hse₁ hadj hse

/-! ### 3. Homotopy Evolution, Real-Saddle Preservation, Green Region, and Boundary Discrepancy -/

private lemma eq_of_locally_const_on_preconnected {I : Type*} {s : Set ℝ} (hs : IsPreconnected s)
    {N : ℝ → I → ℤ} (hloc : ∀ θ ∈ s, ∀ᶠ φ in 𝓝[s] θ, N φ = N θ)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : N x = N y := by
  ext i
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  exact hs.constant (f := fun θ ↦ N θ i)
    (fun θ hθ U hU ↦ (hloc θ hθ).mono fun φ hφ ↦ by
      change N φ i ∈ U; rw [congrFun hφ i]; exact mem_of_mem_nhds hU) hx hy

private lemma homotopy_evolution_aux {I : Type*} [Fintype I] (t : I → ℂ) (K : I → I → ℤ)
    {N : ℝ → I → ℤ} :
    ∀ {A : List ℝ}, A.Pairwise (· > ·) → (∀ φ ∈ A, 0 < φ) →
      ∀ {b : ℝ}, 0 < b → (∀ φ ∈ A, φ < b) →
        (∀ θ ∈ Set.Ico 0 b, θ ∉ A → ∀ᶠ φ in 𝓝[Set.Ico 0 b] θ, N φ = N θ) →
        (∀ θ ∈ A, ∀ m : I → ℤ, (∀ᶠ φ in 𝓝[>] θ, N φ = m) →
          ∀ᶠ φ in 𝓝[<] θ, N φ = stokesAngleJump t K θ m) →
        ∀ {n_cur : I → ℤ} {b' : ℝ}, b' < b → (∀ θ ∈ Set.Ioo b' b, N θ = n_cur) →
          N 0 = A.foldl (fun n φ ↦ stokesAngleJump t K φ n) n_cur
  | [], _, _, b, hb0, _, hloc, _, n_cur, b', hb', hconst => by
      let x : ℝ := (max 0 b' + b) / 2
      have hmax : max 0 b' < b := max_lt hb0 hb'
      rw [List.foldl_nil, ← hconst x ⟨by dsimp [x]; linarith [le_max_right 0 b'],
        by dsimp [x]; linarith⟩]
      exact eq_of_locally_const_on_preconnected isPreconnected_Ico
        (fun θ hθ ↦ hloc θ hθ (by simp)) ⟨le_rfl, hb0⟩
        ⟨by dsimp [x]; linarith [le_max_left 0 b'], by dsimp [x]; linarith⟩
  | θ₁ :: A', hA_pair, hA_pos, b, _, hA_lt_b, hloc, hjump, n_cur, b', hb', hconst => by
      rw [List.pairwise_cons] at hA_pair
      have hθ₁_pos : 0 < θ₁ := hA_pos θ₁ List.mem_cons_self
      have hθ₁_lt_b : θ₁ < b := hA_lt_b θ₁ List.mem_cons_self
      let x : ℝ := (max θ₁ b' + b) / 2
      have hmax : max θ₁ b' < b := max_lt hθ₁_lt_b hb'
      have hsub₁ : Set.Ioo θ₁ b ⊆ Set.Ico 0 b := fun z hz ↦ ⟨(hθ₁_pos.trans hz.1).le, hz.2⟩
      have hloc_Ioo : ∀ θ ∈ Set.Ioo θ₁ b, ∀ᶠ φ in 𝓝[Set.Ioo θ₁ b] θ, N φ = N θ := fun θ hθ ↦
        nhdsWithin_mono θ hsub₁ (hloc θ (hsub₁ hθ) fun hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact lt_irrefl θ hθ.1
          · linarith [hA_pair.1 θ hmem', hθ.1])
      have h_nhdsGT : ∀ᶠ φ in 𝓝[>] θ₁, N φ = n_cur :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hθ₁_lt_b) fun φ hφ ↦ by
          rw [← hconst x ⟨by dsimp [x]; linarith [le_max_right θ₁ b'], by dsimp [x]; linarith⟩]
          exact eq_of_locally_const_on_preconnected isPreconnected_Ioo hloc_Ioo hφ
            ⟨by dsimp [x]; linarith [le_max_left θ₁ b'], by dsimp [x]; linarith⟩
      rcases mem_nhdsLT_iff_exists_Ioo_subset.mp
          (hjump θ₁ List.mem_cons_self n_cur h_nhdsGT) with ⟨l, hl_lt, hl_sub⟩
      have hsub₂ : Set.Ico 0 θ₁ ⊆ Set.Ico 0 b := fun z hz ↦ ⟨hz.1, hz.2.trans hθ₁_lt_b⟩
      rw [List.foldl_cons]
      exact homotopy_evolution_aux t K hA_pair.2
        (fun φ hφ ↦ hA_pos φ (List.mem_cons_of_mem _ hφ)) hθ₁_pos hA_pair.1
        (fun θ hθ hnotA' ↦ nhdsWithin_mono θ hsub₂ (hloc θ (hsub₂ hθ) fun hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact lt_irrefl θ hθ.2
          · exact hnotA' hmem'))
        (fun θ hθ ↦ hjump θ (List.mem_cons_of_mem _ hθ)) hl_lt hl_sub

/-- **Homotopy Sector Evolution Theorem**: if $N : \mathbb{R} \to I \to \mathbb{Z}$ starts at
$N(\pi / 2) = n_0$, is locally constant on $[0, \pi / 2] \setminus \mathrm{activeStokesAngles}(t,
K)$, and jumps across each active Stokes angle via `stokesAngleJump`, then
$N(0) = \mathrm{southEastRule}(t, K, n_0)$. -/
theorem homotopy_evolution_eq_southEastRule {I : Type*} [Fintype I] (t : I → ℂ)
    (K : I → I → ℤ) (n₀ : I → ℤ) {N : ℝ → I → ℤ} (h_init : N (Real.pi / 2) = n₀)
    (h_loc : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), θ ∉ activeStokesAngles t K →
      ∀ᶠ φ in 𝓝[Set.Icc 0 (Real.pi / 2)] θ, N φ = N θ)
    (h_jump : ∀ θ ∈ activeStokesAngles t K, ∀ m : I → ℤ,
      (∀ᶠ φ in 𝓝[>] θ, N φ = m) → ∀ᶠ φ in 𝓝[<] θ, N φ = stokesAngleJump t K θ m) :
    N 0 = southEastRule t K n₀ := by
  classical
  have hpi2_pos : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have h_icc := h_loc (Real.pi / 2) ⟨hpi2_pos.le, le_rfl⟩
    (fun h ↦ lt_irrefl _ (mem_Ioo_of_mem_activeStokesAngles h).2)
  rw [h_init] at h_icc
  have h_sub : 𝓝[<] (Real.pi / 2) ≤ 𝓝[Set.Icc 0 (Real.pi / 2)] (Real.pi / 2) :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hpi2_pos)
      fun φ hφ ↦ ⟨hφ.1.le, hφ.2.le⟩)
  rcases mem_nhdsLT_iff_exists_Ioo_subset.mp (h_sub h_icc) with ⟨b', hb'_lt, hb'_sub⟩
  have hsub_Icc : Set.Ico 0 (Real.pi / 2) ⊆ Set.Icc 0 (Real.pi / 2) := fun z hz ↦ ⟨hz.1, hz.2.le⟩
  rw [southEastRule_def]
  exact homotopy_evolution_aux t K (Finset.sortedGT_sort (activeStokesAngles t K)).pairwise
    (fun φ hφ ↦ (mem_Ioo_of_mem_activeStokesAngles ((Finset.mem_sort (r := (· ≥ ·))).mp hφ)).1)
    hpi2_pos
    (fun φ hφ ↦ (mem_Ioo_of_mem_activeStokesAngles ((Finset.mem_sort (r := (· ≥ ·))).mp hφ)).2)
    (fun θ hθ hnot ↦ nhdsWithin_mono θ hsub_Icc
      (h_loc θ (hsub_Icc hθ) (by simpa [Finset.mem_sort (r := (· ≥ ·))] using hnot)))
    (fun θ hθ ↦ h_jump θ ((Finset.mem_sort (r := (· ≥ ·))).mp hθ)) hb'_lt hb'_sub

private lemma foldl_stokesAngleJump_eq_of_re_nonpos {I : Type*} [Fintype I] {t : I → ℂ}
    {K : I → I → ℤ} {n₀ : I → ℤ} (hseed : ∀ j : I, n₀ j ≠ 0 → 0 ≤ (t j).re)
    (A : List ℝ) {k : I} (hk : (t k).re ≤ 0) :
    A.foldl (fun m θ ↦ stokesAngleJump t K θ m) n₀ k = n₀ k :=
  (foldl_stokesAngleJump_closed_zero t K (Z := {i | (t i).re < 0})
    (fun j m (hm : (t m).re < 0) _ hse ↦ by
      change (t j).re < 0; have hr := hse.1; simp only [Complex.sub_re] at hr; linarith) A
    (fun i hi ↦ by_contra fun h ↦ not_le.mpr hi (hseed i h))).2 k fun j _ hse ↦ by
      change (t j).re < 0; have hr := hse.1; simp only [Complex.sub_re] at hr; linarith

/-- **Left-Half-Plane and Imaginary-Axis Preservation**: if all initially relevant saddles satisfy
$\mathrm{Re}(t_j) \ge 0$, then every saddle $k$ with $\mathrm{Re}(t_k) \le 0$ retains its exact
initial weight `southEastRule t K n₀ k = n₀ k`. -/
theorem southEastRule_eq_n₀_of_re_nonpos {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {n₀ : I → ℤ} (hseed : ∀ j : I, n₀ j ≠ 0 → 0 ≤ (t j).re) {k : I} (hk : (t k).re ≤ 0) :
    southEastRule t K n₀ k = n₀ k :=
  foldl_stokesAngleJump_eq_of_re_nonpos hseed ((activeStokesAngles t K).sort (· ≥ ·)) hk

/-- Every real critical point ($\mathrm{Re}(t_k) = 0$) preserves its exact initial intersection
weight under `southEastRule` when all initial seeds lie on the imaginary axis. -/
theorem southEastRule_real_saddle_eq {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {n₀ : I → ℤ} (hseed : ∀ j : I, n₀ j ≠ 0 → (t j).re = 0) {k : I} (hk : (t k).re = 0) :
    southEastRule t K n₀ k = n₀ k :=
  southEastRule_eq_n₀_of_re_nonpos (fun j hj ↦ (hseed j hj).symm.le) hk.le

/-- Every critical point strictly to the left of the imaginary axis ($\mathrm{Re}(t_k) < 0$) has
final weight `0` under `southEastRule` when all initial seeds lie on the imaginary axis. -/
theorem southEastRule_left_half_plane_eq_zero {I : Type*} [Fintype I] {t : I → ℂ}
    {K : I → I → ℤ} {n₀ : I → ℤ} (hseed : ∀ j : I, n₀ j ≠ 0 → (t j).re = 0)
    {k : I} (hk : (t k).re < 0) : southEastRule t K n₀ k = 0 :=
  (southEastRule_eq_n₀_of_re_nonpos (fun j hj ↦ (hseed j hj).symm.le) hk.le).trans
    (by_contra fun h ↦ hk.ne (hseed k h))

/-- **Geometric Picard--Lefschetz Seed Bridge (`main.tex` Eq. (43) & Algorithm 1)**: for a
Schwarz-symmetric phase $f : \mathbb{C}^d \to \mathbb{C}$ with $C^2$ rotated real part
$h_{\pi/2}$, if the initial weight assignment $n_0 : I \to \mathbb{Z}$ is supported on saddles
whose Euclidean ($\theta = \pi / 2$) dual thimble intersects $\mathbb{R}^d$, then every non-real
saddle has $n_0(j) = 0$, every initially relevant saddle lies on the imaginary Borel axis, every
real saddle preserves its initial weight under `southEastRule`, and every saddle in the open left
Borel half-plane receives final weight `0`. -/
theorem southEastRule_of_schwarzSymmetric_ascent_support {d : ℕ} {I : Type*} [Fintype I]
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)))
    (hS : IsSchwarzSymmetric f) (z : I → EuclideanSpace ℂ (Fin d)) (K : I → I → ℤ)
    {n₀ : I → ℤ}
    (hsupp : ∀ j : I, n₀ j ≠ 0 →
      (steepestAscentManifold f (Real.pi / 2) (z j) ∩ realLocus d).Nonempty) :
    (∀ j : I, z j ∉ realLocus d → n₀ j = 0) ∧
      (∀ j : I, n₀ j ≠ 0 → (borelValue f (z j)).re = 0) ∧
      (∀ k : I, z k ∈ realLocus d →
        southEastRule (fun i ↦ borelValue f (z i)) K n₀ k = n₀ k) ∧
      (∀ k : I, (borelValue f (z k)).re < 0 →
        southEastRule (fun i ↦ borelValue f (z i)) K n₀ k = 0) := by
  have hnonreal : ∀ j : I, z j ∉ realLocus d → n₀ j = 0 := by
    intro j hj
    by_contra hnj
    have hinter := hsupp j hnj
    rw [steepestAscent_pi_div_two_inter_realLocus_eq_empty hC2 hS hj] at hinter
    exact Set.not_nonempty_empty hinter
  have hseed : ∀ j : I, n₀ j ≠ 0 → (borelValue f (z j)).re = 0 := by
    intro j hnj
    have hz_real : z j ∈ realLocus d := by_contra fun hnot ↦ hnj (hnonreal j hnot)
    rcases mem_realLocus_iff.mp hz_real with ⟨x, hx⟩
    rw [borelValue_re, ← hx]
    exact hS.isRealOnRealLocus x
  refine ⟨hnonreal, hseed, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rcases mem_realLocus_iff.mp hk with ⟨x, hx⟩
    have hre : (borelValue f (z k)).re = 0 := by
      rw [borelValue_re, ← hx]
      exact hS.isRealOnRealLocus x
    exact southEastRule_real_saddle_eq hseed hre
  · exact southEastRule_left_half_plane_eq_zero hseed hk

/-- **Upper Borel Ceiling Soundness**: any saddle $k$ with $n_0(k) = 0$ whose Borel imaginary part
lies at or above all initially relevant saddles satisfies `southEastRule t K n₀ k = 0`. -/
theorem southEastRule_eq_zero_of_im_ge {I : Type*} [Fintype I] {t : I → ℂ} {K : I → I → ℤ}
    {n₀ : I → ℤ} {k : I} (hnk : n₀ k = 0) (him : ∀ j : I, n₀ j ≠ 0 → (t j).im ≤ (t k).im) :
    southEastRule t K n₀ k = 0 :=
  (foldl_stokesAngleJump_closed_zero t K (Z := {i | (t k).im < (t i).im ∨ i = k})
    (fun j m hm _ hse ↦ by
      have hi := hse.2; simp only [Complex.sub_im] at hi
      rcases hm with hlt | rfl <;> exact Or.inl (by linarith))
    ((activeStokesAngles t K).sort (· ≥ ·))
    (by rintro i (hlt | rfl); exacts [by_contra fun h ↦ not_le.mpr hlt (him i h), hnk])).1
    k (Or.inr rfl)

/-- **Closed-SE Boundary Discrepancy Lemma**: two real critical points with $\mathrm{Im}(t_k) <
\mathrm{Im}(t_j)$ satisfy `IsClosedSouthEast` at slope $-\pi / 2$ while failing
`IsStrictSouthEast`; a single-edge jump along $(j, k)$ alters $n_0(k)$ when $n_0(j) \neq 0$ and
$K_{jk} \neq 0$, whereas `southEastRule` preserves $n_0(k)$ unchanged. -/
theorem stokesEdgeJump_closedSouthEast_corrupts_real_saddle {I : Type*} [Fintype I]
    {t : I → ℂ} {K : I → I → ℤ} {n₀ : I → ℤ} {j k : I}
    (hj_re : (t j).re = 0) (hk_re : (t k).re = 0) (him : (t k).im < (t j).im)
    (hseed : ∀ i : I, n₀ i ≠ 0 → (t i).re = 0) (hnj : n₀ j ≠ 0) (hK : K j k ≠ 0) :
    IsClosedSouthEast (t j) (t k) ∧ borelEdgeSlope (t j) (t k) = -(Real.pi / 2) ∧
      ¬ IsStrictSouthEast (t j) (t k) ∧ stokesEdgeJump K (j, k) n₀ k ≠ n₀ k ∧
      southEastRule t K n₀ k = n₀ k := by
  have hre_sub : (t k - t j).re = 0 := by simp [hj_re, hk_re]
  have him_sub : (t k - t j).im < 0 := by simp [him]
  refine ⟨isClosedSouthEast_iff_strict_or_boundary.mpr (Or.inr (Or.inl ⟨hre_sub, him_sub⟩)),
    Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre_sub, him_sub⟩,
    by rw [isStrictSouthEast_iff, hre_sub]; simp, ?_, southEastRule_real_saddle_eq hseed hk_re⟩
  rw [stokesEdgeJump_apply_target K (j, k) n₀]
  exact fun heq ↦ mul_ne_zero hnj hK (by linarith)

/-! ### 4. Eight-Saddle Borel-Plane Illustrative Theorem and Non-Vacuity Witness -/

/-- **Eight-Saddle Borel-Plane Relevance Theorem (`fig:BorelPlane`)**: in the 8-saddle Borel-plane
configuration with real critical points `0, 1` (`1, 2` in 1-based notation), left-of-$D$ saddles
`2, 4, 6` (`3, 5, 7`), above-$D$ saddle `3` (`4`), and green-region saddles `5, 7` (`6, 8`) where
`(7, 5)` (`8 → 6`) is strict South-East and transitions before `(0, 7)` (`1 → 8`) while `5` (`6`)
has no South-East parent among `0, 1`, the relevant saddles under `southEastRule` are precisely
`{0, 1, 7}` (saddles $1, 2, 8$). -/
theorem southEastRule_eight_saddle_configuration {t : Fin 8 → ℂ} {K : Fin 8 → Fin 8 → ℤ}
    {n₀ : Fin 8 → ℤ} (ht0 : (t 0).re = 0) (ht1 : (t 1).re = 0)
    (ht2 : (t 2).re < 0) (ht4 : (t 4).re < 0) (ht6 : (t 6).re < 0)
    (ht3_0 : (t 0).im < (t 3).im) (ht3_1 : (t 1).im < (t 3).im)
    (hse75 : IsStrictSouthEast (t 7) (t 5)) (hK75 : K 7 5 ≠ 0)
    (hse07 : IsStrictSouthEast (t 0) (t 7)) (hK07 : K 0 7 ≠ 0)
    (hslope : borelEdgeSlope (t 7) (t 5) < borelEdgeSlope (t 0) (t 7))
    (hK05 : K 0 5 = 0) (h15 : K 1 5 = 0 ∨ ¬ IsStrictSouthEast (t 1) (t 5)) (hK17 : K 1 7 = 0)
    (hn0 : n₀ 0 ≠ 0) (hn1 : n₀ 1 ≠ 0) (hn_other : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → n₀ i = 0) :
    -borelEdgeSlope (t 0) (t 7) < -borelEdgeSlope (t 7) (t 5) ∧
      -borelEdgeSlope (t 7) (t 5) ∈ activeStokesAngles t K ∧
      -borelEdgeSlope (t 0) (t 7) ∈ activeStokesAngles t K ∧
      southEastRule t K n₀ 0 = n₀ 0 ∧ southEastRule t K n₀ 1 = n₀ 1 ∧
      southEastRule t K n₀ 5 = 0 ∧ southEastRule t K n₀ 7 = n₀ 0 * K 0 7 ∧
      {i : Fin 8 | IsRelevantWeight (southEastRule t K n₀ i)} = {0, 1, 7} := by
  classical
  let θ₀₇ : ℝ := -borelEdgeSlope (t 0) (t 7)
  let θ₇₅ : ℝ := -borelEdgeSlope (t 7) (t 5)
  have hθlt : θ₀₇ < θ₇₅ := by dsimp [θ₀₇, θ₇₅]; linarith
  have hseed : ∀ j : Fin 8, n₀ j ≠ 0 → (t j).re = 0 := fun j hj ↦
    if h0 : j = 0 then h0 ▸ ht0
    else if h1 : j = 1 then h1 ▸ ht1 else False.elim (hj (hn_other j h0 h1))
  have ht7_re : 0 < (t 7).re := by
    have h := hse07.1; simp only [Complex.sub_re, ht0, sub_zero] at h; exact h
  have ht7_im : (t 7).im < (t 0).im := by
    have h := hse07.2; simp only [Complex.sub_im] at h; linarith
  have ht5_re : 0 < (t 5).re := by
    have h := hse75.1; simp only [Complex.sub_re] at h; linarith
  have hno_in_real : ∀ {k : Fin 8}, (t k).re = 0 →
      ∀ j ∈ ({0, 1, 7} : Set (Fin 8)), ¬ IsStrictSouthEast (t j) (t k) := by
    intro k hk j hj hse
    have hr := hse.1; simp only [Complex.sub_re, hk] at hr
    rcases hj with rfl | rfl | rfl <;> linarith [ht0, ht1, ht7_re]
  have hfold : ∀ (L : List ℝ), L.Pairwise (· > ·) →
      let m := L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀
      m 0 = n₀ 0 ∧ m 1 = n₀ 1 ∧
      m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 ∧ m 6 = 0 ∧
      m 7 = if θ₀₇ ∈ L then n₀ 0 * K 0 7 else 0 := by
    intro L hL
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨rfl, rfl, hn_other 2 (by decide) (by decide), hn_other 3 (by decide) (by decide),
        hn_other 4 (by decide) (by decide), hn_other 5 (by decide) (by decide),
        hn_other 6 (by decide) (by decide), ?_⟩
      simp [hn_other 7 (by decide) (by decide)]
    | append_singleton L' θ ih =>
      have hL_pair : L'.Pairwise (· > ·) := (List.pairwise_append.mp hL).1
      have hgt : ∀ φ ∈ L', φ > θ :=
        fun φ hφ ↦ (List.pairwise_append.mp hL).2.2 φ hφ θ (List.mem_singleton.mpr rfl)
      have hθ_not_mem : θ ∉ L' := fun hmem ↦ lt_irrefl θ (hgt θ hmem)
      rcases ih hL_pair with ⟨ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩
      let m' := L'.foldl (fun n φ ↦ stokesAngleJump t K φ n) n₀
      have hm0 : m' 0 = n₀ 0 := ih0
      have hm1 : m' 1 = n₀ 1 := ih1
      have hm2 : m' 2 = 0 := ih2
      have hm3 : m' 3 = 0 := ih3
      have hm4 : m' 4 = 0 := ih4
      have hm5 : m' 5 = 0 := ih5
      have hm6 : m' 6 = 0 := ih6
      have hm7 : m' 7 = if θ₀₇ ∈ L' then n₀ 0 * K 0 7 else 0 := ih7
      have hm'_supp : ∀ j : Fin 8, m' j ≠ 0 → j = 0 ∨ j = 1 ∨ j = 7 := fun j hj ↦ by
        fin_cases j <;> simp [hm2, hm3, hm4, hm5, hm6] at hj ⊢
      have hstep0 : stokesAngleJump t K θ m' 0 = n₀ 0 := by
        rw [stokesAngleJump_apply, hm0, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ ?_,
          add_zero]
        split_ifs with h
        · by_cases hmj : m' j = 0
          · simp [hmj]
          · exact absurd h.2.1 (hno_in_real ht0 j (hm'_supp j hmj))
        · rfl
      have hstep1 : stokesAngleJump t K θ m' 1 = n₀ 1 := by
        rw [stokesAngleJump_apply, hm1, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ ?_,
          add_zero]
        split_ifs with h
        · by_cases hmj : m' j = 0
          · simp [hmj]
          · exact absurd h.2.1 (hno_in_real ht1 j (hm'_supp j hmj))
        · rfl
      have hstep_neg : ∀ {k : Fin 8}, (t k).re < 0 → stokesAngleJump t K θ m' k = 0 := by
        intro k htk
        have hk0 : m' k = 0 := by
          have hk_cases : ∀ j : Fin 8,
              j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide
          rcases hk_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd htk (by linarith [ht0])
          · exact absurd htk (by linarith [ht1])
          · exact hm2
          · exact hm3
          · exact hm4
          · exact hm5
          · exact hm6
          · exact absurd htk (by linarith [ht7_re])
        rw [stokesAngleJump_apply, hk0, zero_add, Finset.sum_filter,
          Finset.sum_eq_zero fun j _ ↦ ?_]
        split_ifs with h
        · by_cases hmj : m' j = 0
          · simp [hmj]
          · have hr := h.2.1.1; simp only [Complex.sub_re] at hr
            rcases hm'_supp j hmj with rfl | rfl | rfl <;> linarith [ht0, ht1, ht7_re]
        · rfl
      have hstep3 : stokesAngleJump t K θ m' 3 = 0 := by
        rw [stokesAngleJump_apply, hm3, zero_add, Finset.sum_filter,
          Finset.sum_eq_zero fun j _ ↦ ?_]
        split_ifs with h
        · by_cases hmj : m' j = 0
          · simp [hmj]
          · have hi := h.2.1.2; simp only [Complex.sub_im] at hi
            rcases hm'_supp j hmj with rfl | rfl | rfl <;> linarith [ht3_0, ht3_1, ht7_im]
        · rfl
      have hstep5 : stokesAngleJump t K θ m' 5 = 0 := by
        rw [stokesAngleJump_apply, hm5, zero_add, Finset.sum_filter,
          Finset.sum_eq_zero fun j _ ↦ ?_]
        split_ifs with h
        · by_cases hmj : m' j = 0
          · simp [hmj]
          · rcases hm'_supp j hmj with rfl | rfl | rfl
            · exact absurd hK05 h.1
            · rcases h15 with hK | hnse
              · exact absurd hK h.1
              · exact absurd h.2.1 hnse
            · have hθ_eq : θ = θ₇₅ := by dsimp [θ₇₅]; linarith [h.2.2]
              have hnot : θ₀₇ ∉ L' := fun hmem ↦ by linarith [hgt θ₀₇ hmem, hθ_eq, hθlt]
              rw [hm7]; simp only [hnot, ↓reduceIte, zero_mul]
        · rfl
      have hstep7 : stokesAngleJump t K θ m' 7 =
          if θ₀₇ ∈ L' ++ [θ] then n₀ 0 * K 0 7 else 0 := by
        have hsum7 : ∑ j ∈ @Finset.filter (Fin 8)
            (fun j ↦ IsAdjacentStokes K j 7 ∧ IsStrictSouthEast (t j) (t 7) ∧
              borelEdgeSlope (t j) (t 7) = -θ) (Classical.decPred _) Finset.univ,
            m' j * K j 7 = if θ = θ₀₇ then n₀ 0 * K 0 7 else 0 := by
          rw [Finset.sum_filter, Finset.sum_eq_single_of_mem (0 : Fin 8) (Finset.mem_univ _)]
          · split_ifs with h hθ hθ
            · rw [hm0]
            · exact absurd (show θ = θ₀₇ by dsimp [θ₀₇]; linarith [h.2.2]) hθ
            · exact absurd ⟨hK07, hse07, by dsimp [θ₀₇] at hθ; linarith⟩ h
            · rfl
          · intro j _ hj0
            split_ifs with h
            · by_cases hmj : m' j = 0
              · simp [hmj]
              · rcases hm'_supp j hmj with rfl | rfl | rfl
                · exact absurd rfl hj0
                · exact absurd hK17 h.1
                · exact absurd h.2.1 (not_isStrictSouthEast_self _)
            · rfl
        rw [stokesAngleJump_apply, hsum7]
        simp only [List.mem_append, List.mem_singleton]
        by_cases hθ : θ = θ₀₇
        · subst hθ
          rw [hm7]
          simp [hθ_not_mem]
        · rw [hm7]
          simp [hθ, Ne.symm hθ]
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
        ⟨hstep0, hstep1, hstep_neg ht2, hstep3, hstep_neg ht4, hstep5, hstep_neg ht6, hstep7⟩
  have hres := hfold ((activeStokesAngles t K).sort (· ≥ ·))
    (Finset.sortedGT_sort (activeStokesAngles t K)).pairwise
  have hmem07 : θ₀₇ ∈ (activeStokesAngles t K).sort (· ≥ ·) :=
    (Finset.mem_sort (r := (· ≥ ·))).mpr (mem_activeStokesAngles_iff.mpr ⟨0, 7, hK07, hse07, rfl⟩)
  simp only [← southEastRule_def] at hres
  simp only [hmem07, ↓reduceIte] at hres
  rcases hres with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
  refine ⟨hθlt, mem_activeStokesAngles_iff.mpr ⟨7, 5, hK75, hse75, rfl⟩,
    mem_activeStokesAngles_iff.mpr ⟨0, 7, hK07, hse07, rfl⟩, hr0, hr1, hr5, hr7, ?_⟩
  ext i
  change IsRelevantWeight (southEastRule t K n₀ i) ↔ i ∈ ({0, 1, 7} : Set (Fin 8))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, isRelevantWeight_iff]
  fin_cases i <;> simp [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hn0, hn1, mul_ne_zero hn0 hK07]

/-- Joint non-vacuity and relevance witness for `southEastRule_eight_saddle_configuration`
matching the exact 8-saddle topology of `fig:BorelPlane` (including edge `(1, 5)` as a North-East
non-South-East edge and `(7, 5)` transitioning before `(0, 7)`). -/
theorem exists_eight_saddle_configuration :
    ∃ (t : Fin 8 → ℂ) (K : Fin 8 → Fin 8 → ℤ) (n₀ : Fin 8 → ℤ),
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ (t 4).re < 0 ∧ (t 6).re < 0 ∧
      (t 0).im < (t 3).im ∧ (t 1).im < (t 3).im ∧
      IsStrictSouthEast (t 7) (t 5) ∧ K 7 5 ≠ 0 ∧
      IsStrictSouthEast (t 0) (t 7) ∧ K 0 7 ≠ 0 ∧
      borelEdgeSlope (t 7) (t 5) < borelEdgeSlope (t 0) (t 7) ∧
      K 0 5 = 0 ∧ (K 1 5 = 0 ∨ ¬ IsStrictSouthEast (t 1) (t 5)) ∧ K 1 7 = 0 ∧
      n₀ 0 ≠ 0 ∧ n₀ 1 ≠ 0 ∧ (∀ i : Fin 8, i ≠ 0 → i ≠ 1 → n₀ i = 0) ∧
      {i : Fin 8 | IsRelevantWeight (southEastRule t K n₀ i)} = {0, 1, 7} := by
  let t : Fin 8 → ℂ := ![2 * Complex.I, -2 * Complex.I, -1 + 3 * Complex.I, 1 + 3 * Complex.I,
    -2 - Complex.I, 2 - Complex.I, -1 + Complex.I, 1 + Complex.I]
  let K : Fin 8 → Fin 8 → ℤ := fun j k ↦
    if (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) ∨ (j = 0 ∧ k = 3) ∨ (j = 0 ∧ k = 6) ∨
       (j = 0 ∧ k = 7) ∨ (j = 6 ∧ k = 4) ∨ (j = 4 ∧ k = 1) ∨ (j = 7 ∧ k = 5) ∨
       (j = 1 ∧ k = 5) then 1 else 0
  let n₀ : Fin 8 → ℤ := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
  have hse75 : IsStrictSouthEast (t 7) (t 5) := by rw [isStrictSouthEast_iff]; norm_num [t]
  have hse07 : IsStrictSouthEast (t 0) (t 7) := by rw [isStrictSouthEast_iff]; norm_num [t]
  have hsl : borelEdgeSlope (t 7) (t 5) < borelEdgeSlope (t 0) (t 7) := by
    rw [borelEdgeSlope_lt_iff_of_re_pos hse75.1 hse07.1]; norm_num [t]
  have hn15 : ¬ IsStrictSouthEast (t 1) (t 5) := fun h ↦ by
    have hi := h.2; norm_num [t] at hi
  have hn_oth : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → n₀ i = 0 := fun i h0 h1 ↦ by
    fin_cases i <;> simp_all [n₀]
  refine ⟨t, K, n₀, by norm_num [t], by norm_num [t], by norm_num [t], by norm_num [t],
    by norm_num [t], by norm_num [t], by norm_num [t], hse75, by decide, hse07, by decide, hsl,
    by decide, Or.inr hn15, by decide, by decide, by decide, hn_oth,
    (southEastRule_eight_saddle_configuration (by norm_num [t]) (by norm_num [t])
      (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
      hse75 (by decide) hse07 (by decide) hsl (by decide) (Or.inr hn15) (by decide) (by decide)
      (by decide) hn_oth).2.2.2.2.2.2.2⟩

/-! ### 5. Unbounded Exponentials, Dominated Convergence Regulation, and Auxiliary Reduction -/

/-- **Dominated Convergence Regulator Theorem**: for $k > 0$, $\theta \in (0, \pi)$, and a
regulator family $r_L \to 0$ pointwise as $L \to +\infty$ with integrable dominating envelope $B$
for $L \ge L_0$ (applicable to coercive bounded-below phases $f$ with nonnegative regulators
$r_L \ge 0$; for unbounded phases such as Airy, the real-axis integrand diverges for
$\theta \in (0, \pi/2]$ and $\lim_{L \to \infty}$ instead defines the analytically continued
Picard--Lefschetz integral as in `main.tex:761--766`), the regulated oscillatory integral converges
to `rotatedOscillatoryIntegral d f k θ`. -/
theorem tendsto_rotatedOscillatoryIntegral_regulated {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : EuclideanSpace ℝ (Fin d) → ℝ} {k θ L₀ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hmeas : ∀ L ≥ L₀, AEStronglyMeasurable
      (fun x ↦ Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((f x + r L x : ℝ) : ℂ))) volume)
    (hB : Integrable B volume)
    (hbound : ∀ L ≥ L₀, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((f x + r L x : ℝ) : ℂ))‖ ≤ B x)
    (hlim : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun L ↦ r L x) atTop (nhds 0)) :
    Tendsto (fun L ↦ rotatedOscillatoryIntegral d (fun x ↦ f x + r L x) k θ)
      atTop (nhds (rotatedOscillatoryIntegral d f k θ)) := by
  have _ := hk
  have _ := hθ
  simp only [rotatedOscillatoryIntegral_def]
  refine Tendsto.const_mul (oscillatoryPrefactor d k)
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
      ((eventually_ge_atTop L₀).mono hmeas)
      ((eventually_ge_atTop L₀).mono fun L hL ↦ Filter.Eventually.of_forall (hbound L hL))
      hB (Filter.Eventually.of_forall fun x ↦ ?_))
  have hadd : Tendsto (fun L ↦ f x + r L x) atTop (nhds (f x)) := by
    simpa using tendsto_const_nhds.add (hlim x)
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hadd))

/-- Unconditional joint-hypothesis non-vacuity witness for
`tendsto_rotatedOscillatoryIntegral_regulated` on the coercive quadratic phase $f(x) = x_0^2$ in
dimension $d = 1$ with regulator $r_L(x) = x_0^4 / L$, $k = 1$, $\theta = \pi / 2$, and
$L_0 = 1$. -/
theorem tendsto_rotatedOscillatoryIntegral_regulated_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
    let r : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun L x ↦ (x 0) ^ 4 / L
    let B : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0) ^ 2)
    (0 : ℝ) < 1 ∧ (Real.pi / 2) ∈ Set.Ioo 0 Real.pi ∧
      (∀ L ≥ (1 : ℝ), AEStronglyMeasurable
        (fun x ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            ((f x + r L x : ℝ) : ℂ))) volume) ∧
      Integrable B volume ∧
      (∀ L ≥ (1 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
            ((f x + r L x : ℝ) : ℂ))‖ ≤ B x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), Tendsto (fun L ↦ r L x) atTop (nhds 0)) ∧
      Tendsto (fun L ↦ rotatedOscillatoryIntegral 1 (fun x ↦ f x + r L x) 1 (Real.pi / 2))
        atTop (nhds (rotatedOscillatoryIntegral 1 f 1 (Real.pi / 2))) := by
  intro f r B
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  have hk : (0 : ℝ) < 1 := one_pos
  have hθ : (Real.pi / 2) ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hmeas : ∀ L ≥ (1 : ℝ), AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          ((f x + r L x : ℝ) : ℂ))) volume := fun L _ ↦ by
    have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ f x + r L x) := by
      dsimp [f, r]; fun_prop
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hf_cont))).aestronglyMeasurable
  have hB : Integrable B volume := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-(1 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq one_pos
    have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-(1 : ℝ) * (x 0) ^ 2)) volume :=
      (he.integrable_comp_emb e.measurableEmbedding).mpr h1
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [B]; simp
  have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]; simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  have hbound : ∀ L ≥ (1 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖Complex.exp (Complex.I * ((1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          ((f x + r L x : ℝ) : ℂ))‖ ≤ B x := fun L hL x ↦ by
    rw [hexpI, Complex.norm_exp]
    dsimp [f, r, B]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * 1 * Complex.I *
        (((x 0) ^ 2 + (x 0) ^ 4 / L : ℝ) : ℂ)).re = -((x 0) ^ 2 + (x 0) ^ 4 / L) := by
      rw [mul_one, show Complex.I * Complex.I = (-1 : ℂ) by simp,
        neg_one_mul, Complex.neg_re, Complex.ofReal_re]
    rw [hre]
    have hnn : 0 ≤ (x 0) ^ 4 / L := div_nonneg (by positivity) (by linarith)
    linarith
  have hlim : ∀ x : EuclideanSpace ℝ (Fin 1), Tendsto (fun L ↦ r L x) atTop (nhds 0) :=
    fun x ↦ tendsto_const_nhds.div_atTop tendsto_id
  exact ⟨hk, hθ, hmeas, hB, hbound, hlim,
    tendsto_rotatedOscillatoryIntegral_regulated hk hθ hmeas hB hbound hlim⟩

/-- **Asymptotic Auxiliary Branch Point Lemma (Eventual Real Locus Form)**: if
$\mathrm{Re}(t_{\mathrm{aux}}(L)) \to 0$ and $\mathrm{Im}(t_{\mathrm{aux}}(L)) \to +\infty$, every
fixed $t_i$ with $\mathrm{Re}(t_i) > 0$ eventually satisfies `IsStrictSouthEast (t_aux L) t_i` with
slope tending to $-\pi / 2$. -/
theorem eventually_isStrictSouthEast_and_tendsto_slope_of_re_tendsto_zero
    {t_aux : ℝ → ℂ} (hre : Tendsto (fun L ↦ (t_aux L).re) atTop (nhds 0))
    (him : Tendsto (fun L ↦ (t_aux L).im) atTop atTop) {t_i : ℂ} (hti : 0 < t_i.re) :
    (∀ᶠ L in atTop, IsStrictSouthEast (t_aux L) t_i) ∧
      Tendsto (fun L ↦ borelEdgeSlope (t_aux L) t_i) atTop (nhds (-(Real.pi / 2))) := by
  let dx : ℝ → ℝ := fun L ↦ t_i.re - (t_aux L).re
  let dy : ℝ → ℝ := fun L ↦ (t_aux L).im - t_i.im
  have hdx_lim : Tendsto dx atTop (nhds t_i.re) := by simpa [dx] using tendsto_const_nhds.sub hre
  have hdy_top : Tendsto dy atTop atTop := tendsto_atTop_add_const_right atTop (-t_i.im) him
  have hdy_pos : ∀ᶠ L in atTop, 0 < dy L := hdy_top.eventually_gt_atTop 0
  have hse : ∀ᶠ L in atTop, IsStrictSouthEast (t_aux L) t_i :=
    ((hdx_lim.eventually (lt_mem_nhds hti)).and hdy_pos).mono fun L ⟨hx, hy⟩ ↦
      isStrictSouthEast_iff.mpr ⟨by simpa [dx] using hx, by simp [dy] at hy; simp; linarith⟩
  have hratio : Tendsto (fun L ↦ dx L / dy L) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hdx_lim.mul (tendsto_inv_atTop_zero.comp hdy_top)
  have hz_lim : Tendsto (fun L ↦ ((dx L / dy L : ℝ) : ℂ) - Complex.I)
      atTop (nhds (-Complex.I)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hratio).sub
      (tendsto_const_nhds (x := Complex.I))
  have harg_lim : Tendsto (fun L ↦ (((dx L / dy L : ℝ) : ℂ) - Complex.I).arg)
      atTop (nhds (-(Real.pi / 2))) := by
    rw [← Complex.arg_neg_I]
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inr (by norm_num)))).tendsto.comp hz_lim
  refine ⟨hse, harg_lim.congr' (hdy_pos.mono fun L hy ↦ ?_)⟩
  dsimp only; rw [borelEdgeSlope_def]
  rw [show t_i - t_aux L = (dy L : ℂ) * (((dx L / dy L : ℝ) : ℂ) - Complex.I) from
    Complex.ext (by simp [dx, mul_div_cancel₀ _ hy.ne'])
      (by simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im]; dsimp [dy]; ring), Complex.arg_real_mul _ hy]

/-- **Asymptotic Auxiliary Branch Point Lemma**: for a real auxiliary critical point family with
`(t_aux L).re = 0` and `(t_aux L).im → +∞` ($t_{\mathrm{aux}}(L) \to +i\infty$), every fixed
saddle with `0 < t_i.re` eventually satisfies `IsStrictSouthEast (t_aux L) t_i` and its slope
tends to $-\pi / 2$. -/
theorem eventually_isStrictSouthEast_and_tendsto_slope_of_im_atTop
    {t_aux : ℝ → ℂ} (hre : ∀ L, (t_aux L).re = 0)
    (him : Tendsto (fun L ↦ (t_aux L).im) atTop atTop) {t_i : ℂ} (hti : 0 < t_i.re) :
    (∀ᶠ L in atTop, IsStrictSouthEast (t_aux L) t_i) ∧
      Tendsto (fun L ↦ borelEdgeSlope (t_aux L) t_i) atTop (nhds (-(Real.pi / 2))) :=
  eventually_isStrictSouthEast_and_tendsto_slope_of_re_tendsto_zero (by simp [hre]) him hti

private lemma finset_sort_ge_eq_of_pairwise :
    ∀ {L : List ℝ} {S : Finset ℝ}, L.Nodup → L.Pairwise (· ≥ ·) →
      (∀ x, x ∈ S ↔ x ∈ L) → S.sort (· ≥ ·) = L
  | [], S, _, _, hmem => by
      have hS : S = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using (hmem x).mp hx
      simp [hS]
  | a :: L', S, hnodup, hpair, hmem => by
      rw [List.nodup_cons] at hnodup; rw [List.pairwise_cons] at hpair
      have hmem' : ∀ x, x ∈ S.erase a ↔ x ∈ L' := fun x ↦ by
        rw [Finset.mem_erase, hmem, List.mem_cons]
        exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
          fun hx ↦ ⟨fun hxa ↦ hnodup.1 (hxa ▸ hx), Or.inr hx⟩⟩
      rw [← Finset.insert_erase ((hmem a).mpr List.mem_cons_self),
        Finset.sort_insert (r := (· ≥ ·))
          (fun b hb ↦ hpair.1 b ((hmem' b).mp hb)) (Finset.notMem_erase a S),
        finset_sort_ge_eq_of_pairwise hnodup.2 hpair.2 hmem']

/-- **Two-Stage Auxiliary Regulator Reduction**: on `I ⊕ Aux`, if auxiliary saddles have no
incoming active South-East edges and every active `(Aux → I)` edge is strictly steeper than every
active `(I → I)` edge, then `southEastRule` on `I ⊕ Aux` reduces on `I` to `southEastRule` on `I`
with effective initial seed augmented by the single-step Stokes contributions from `Aux`. -/
theorem southEastRule_sum_aux_eq {I Aux : Type*} [Fintype I] [Fintype Aux]
    (t : I ⊕ Aux → ℂ) (K : (I ⊕ Aux) → (I ⊕ Aux) → ℤ) (n₀ : I ⊕ Aux → ℤ)
    (hno_in_aux : ∀ x a,
      ¬ (IsAdjacentStokes K x (Sum.inr a) ∧ IsStrictSouthEast (t x) (t (Sum.inr a))))
    (hsteep : ∀ a i j k,
      IsAdjacentStokes K (Sum.inr a) (Sum.inl i) →
      IsStrictSouthEast (t (Sum.inr a)) (t (Sum.inl i)) →
      IsAdjacentStokes K (Sum.inl j) (Sum.inl k) →
      IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) →
      borelEdgeSlope (t (Sum.inr a)) (t (Sum.inl i)) <
        borelEdgeSlope (t (Sum.inl j)) (t (Sum.inl k)))
    (i : I) :
    southEastRule t K n₀ (Sum.inl i) =
      southEastRule (t ∘ Sum.inl) (fun j k ↦ K (Sum.inl j) (Sum.inl k))
        (fun j ↦ n₀ (Sum.inl j) + ∑ a ∈ @Finset.filter Aux (fun a ↦
          IsAdjacentStokes K (Sum.inr a) (Sum.inl j) ∧
            IsStrictSouthEast (t (Sum.inr a)) (t (Sum.inl j)))
          (Classical.decPred _) Finset.univ,
          n₀ (Sum.inr a) * K (Sum.inr a) (Sum.inl j)) i := by
  classical
  let tI : I → ℂ := t ∘ Sum.inl
  let KI : I → I → ℤ := fun j k ↦ K (Sum.inl j) (Sum.inl k)
  let E_aux : Finset (Aux × I) := Finset.univ.filter fun p ↦
    IsAdjacentStokes K (Sum.inr p.1) (Sum.inl p.2) ∧
      IsStrictSouthEast (t (Sum.inr p.1)) (t (Sum.inl p.2))
  let Θ_aux : Finset ℝ := E_aux.image fun p ↦ -borelEdgeSlope (t (Sum.inr p.1)) (t (Sum.inl p.2))
  let Θ_I : Finset ℝ := activeStokesAngles tI KI
  have hgt_angles : ∀ θ₁ ∈ Θ_aux, ∀ θ₂ ∈ Θ_I, θ₂ < θ₁ := fun θ₁ h₁ θ₂ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨⟨a, m⟩, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hadj₁, hse₁⟩
    rcases mem_activeStokesAngles_iff.mp h₂ with ⟨j, k, hadj₂, hse₂, rfl⟩
    have hlt := hsteep a m j k hadj₁ hse₁ hadj₂ hse₂; dsimp [tI] at *; linarith
  have hunion : activeStokesAngles t K = Θ_aux ∪ Θ_I := by
    ext θ; rw [mem_activeStokesAngles_iff, Finset.mem_union]; refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hadj, hse, rfl⟩
      cases y with
      | inr b => exact False.elim (hno_in_aux x b ⟨hadj, hse⟩)
      | inl m => cases x with
        | inr a => exact Or.inl (Finset.mem_image.mpr
            ⟨(a, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hse⟩, rfl⟩)
        | inl j => exact Or.inr (mem_activeStokesAngles_iff.mpr ⟨j, m, hadj, hse, rfl⟩)
    · rintro (h₁ | h₂)
      · rcases Finset.mem_image.mp h₁ with ⟨⟨a, m⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨_, hadj, hse⟩
        exact ⟨Sum.inr a, Sum.inl m, hadj, hse, rfl⟩
      · rcases mem_activeStokesAngles_iff.mp h₂ with ⟨j, m, hadj, hse, rfl⟩
        exact ⟨Sum.inl j, Sum.inl m, hadj, hse, rfl⟩
  have hsort_split : (activeStokesAngles t K).sort (· ≥ ·) =
      Θ_aux.sort (· ≥ ·) ++ Θ_I.sort (· ≥ ·) := by
    rw [hunion]; refine finset_sort_ge_eq_of_pairwise
      (List.nodup_append.mpr ⟨Θ_aux.sort_nodup (· ≥ ·), Θ_I.sort_nodup (· ≥ ·),
        fun x hx₁ y hx₂ hxy ↦ by
          subst hxy; exact lt_irrefl x (hgt_angles x ((Finset.mem_sort (r := (· ≥ ·))).mp hx₁) x
            ((Finset.mem_sort (r := (· ≥ ·))).mp hx₂))⟩)
      (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
        fun x hx y hy ↦ (hgt_angles x ((Finset.mem_sort (r := (· ≥ ·))).mp hx) y
          ((Finset.mem_sort (r := (· ≥ ·))).mp hy)).le⟩)
      fun x ↦ by simp [Finset.mem_sort (r := (· ≥ ·))]
  let n₁ : I ⊕ Aux → ℤ := (Θ_aux.sort (· ≥ ·)).foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀
  let n₀_eff : I → ℤ := fun j ↦ n₀ (Sum.inl j) + ∑ a ∈ @Finset.filter Aux (fun a ↦
    IsAdjacentStokes K (Sum.inr a) (Sum.inl j) ∧
      IsStrictSouthEast (t (Sum.inr a)) (t (Sum.inl j))) (Classical.decPred _) Finset.univ,
    n₀ (Sum.inr a) * K (Sum.inr a) (Sum.inl j)
  have hn₁_eq : ∀ j : I, n₁ (Sum.inl j) = n₀_eff j := fun j ↦ by
    dsimp [n₁, n₀_eff]
    have hconst_aux : ∀ (L' : List ℝ) (x : I ⊕ Aux), IsAdjacentStokes K x (Sum.inl j) →
        IsStrictSouthEast (t x) (t (Sum.inl j)) → -borelEdgeSlope (t x) (t (Sum.inl j)) ∈ Θ_aux →
        L'.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ x = n₀ x := by
      intro L' x hadj hse hmem
      cases x with
      | inl m => exact False.elim (lt_irrefl _ (hgt_angles _ hmem _
          (mem_activeStokesAngles_iff.mpr ⟨m, j, hadj, hse, rfl⟩)))
      | inr a =>
          exact (foldl_stokesAngleJump_closed_zero t K (Z := ∅)
            (fun _ _ hm _ _ ↦ nomatch hm) L' (fun _ hi ↦ nomatch hi)).2 (Sum.inr a)
            fun y hy hsey ↦ hno_in_aux y a ⟨hy, hsey⟩
    have hsum := foldl_stokesAngleJump_eq_add_sum t K n₀ (Sum.inl j) (Θ_aux.sort_nodup (· ≥ ·))
      (fun θ ↦ Finset.mem_sort (r := (· ≥ ·))) hconst_aux
    rw [hsum]; congr 1
    rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    rw [show (∑ m : I, _) = (0 : ℤ) from Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with h
      · exact False.elim (lt_irrefl _ (hgt_angles _ h.2.2 _
          (mem_activeStokesAngles_iff.mpr ⟨m, j, h.1, h.2.1, rfl⟩)))
      · rfl, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rfl
    · rename_i h1 h2; exact False.elim (h2 ⟨h1.1, h1.2.1⟩)
    · rename_i h1 h2; exact False.elim (h1 ⟨h2.1, h2.2, Finset.mem_image.mpr
        ⟨(a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, h2.2⟩, rfl⟩⟩)
    · rfl
  have hstage2 : ∀ {L : List ℝ}, (∀ θ ∈ L, θ ∉ Θ_aux) → ∀ (m : I ⊕ Aux → ℤ),
      (L.foldl (fun n θ ↦ stokesAngleJump t K θ n) m) ∘ Sum.inl =
        L.foldl (fun nI θ ↦ stokesAngleJump tI KI θ nI) (m ∘ Sum.inl) := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons θ L' ih =>
        intro hnotAux m
        have hstep : (stokesAngleJump t K θ m) ∘ Sum.inl =
            stokesAngleJump tI KI θ (m ∘ Sum.inl) := by
          ext k; simp only [Function.comp_apply, stokesAngleJump_apply, Finset.sum_filter,
            Fintype.sum_sum_type]
          rw [show (∑ a : Aux, _) = (0 : ℤ) from Finset.sum_eq_zero fun a _ ↦ by
            split_ifs with h
            · exact False.elim (hnotAux θ List.mem_cons_self (Finset.mem_image.mpr
                ⟨(a, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩,
                  by linarith [h.2.2]⟩))
            · rfl, add_zero]
          congr 1
        rw [List.foldl_cons, List.foldl_cons, ← hstep]
        exact ih (fun φ hφ ↦ hnotAux φ (List.mem_cons_of_mem _ hφ)) (stokesAngleJump t K θ m)
  rw [southEastRule_def, hsort_split, List.foldl_append]
  have hcomp := congrFun (hstage2 (fun θ hθ hAux ↦ lt_irrefl θ
    (hgt_angles θ hAux θ ((Finset.mem_sort (r := (· ≥ ·))).mp hθ))) n₁) i
  dsimp only [Function.comp_apply] at hcomp
  refine hcomp.trans ?_
  rw [show n₁ ∘ Sum.inl = n₀_eff from funext hn₁_eq]
  rfl

end

end Papers.arxiv_2606_28271

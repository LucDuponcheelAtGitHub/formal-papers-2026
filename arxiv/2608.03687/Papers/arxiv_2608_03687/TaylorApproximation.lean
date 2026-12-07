module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.RealRAM.TimeComplexity
public import Papers.arxiv_2608_03687.Defs
public import Papers.arxiv_2608_03687.RealRAMAlgorithms
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Taylor Approximation of Logarithmic Branches (Section 2)

Formalization of Section 2 (`Lemma (2.1)` and `(2.1.1)–(2.1.4)`) of
`fields.tex`.

## Main declarations

* `Papers.arxiv_2608_03687.taylorPolyZero`: degree-`k` Taylor polynomial of `h` at `0` without
  constant term (`∑ l ∈ Finset.Icc 1 k, (iteratedDeriv l h 0 / l!) * z ^ l`).
* `Papers.arxiv_2608_03687.exists_holomorphic_logBranch_ball` and
  `Papers.arxiv_2608_03687.exists_continuous_logBranch_closedBall`: existence of a continuous /
  holomorphic branch `h` of `log ∘ g` with `h 0 = 0` on `ball 0 R` or `closedBall 0 R`.
* `Papers.arxiv_2608_03687.eqOn_of_continuousOn_exp_comp` and
  `Papers.arxiv_2608_03687.differentiableOn_of_continuousOn_exp_comp`: uniqueness and
  holomorphicity of continuous logarithm branches.
* `Papers.arxiv_2608_03687.logBranch_re_le`,
  `Papers.arxiv_2608_03687.logBranch_norm_le`,
  `Papers.arxiv_2608_03687.logBranch_iteratedDeriv_norm_div_factorial_le`,
  `Papers.arxiv_2608_03687.logBranch_hasSum_taylor`,
  `Papers.arxiv_2608_03687.norm_logBranch_sub_taylorPolyZero_le`, and
  `Papers.arxiv_2608_03687.approxWithinRelError_exp_taylorPolyZero`: `(2.1.1)–(2.1.3)` and
  Lemma (2.1) error bounds on both `ball 0 (1 + 2 * δ)` and `closedBall 0 (1 + 2 * δ)`.
* `Papers.arxiv_2608_03687.iteratedDeriv_eq_sum_choose_logDeriv`,
  `Papers.arxiv_2608_03687.logDerivSeq`,
  `Papers.arxiv_2608_03687.logDerivTaylorPoly`,
  `Papers.arxiv_2608_03687.logDerivStepOps`: triangular recurrence `(2.1.4)`, explicit
  recurrence correctness, and quadratic operation count.
* `Papers.arxiv_2608_03687.logDerivSolver_computableInTime` and
  `Papers.arxiv_2608_03687.lemma_2_1_realRAM_run`: formal `PaperLib.Computability.RealRAM`
  `O(k^2)` time complexity (`ComputableInTime`) for computing `(h^{(1)}(0), ..., h^{(k)}(0))` and
  `T_k(h; 1)` from `(g^{(1)}(0), ..., g^{(k)}(0))` (`Lemma (2.1)`, `fields.tex:236, 254-255`).

## Source correspondence

* `fields.tex`, Section 2 (`Lemma (2.1)`, `(2.1.1)–(2.1.4)`),
  `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open scoped BigOperators Topology

section TaylorPolynomial

/-- Taylor polynomial of `h` of degree `k` at `0` without constant term:
`T_k(h; z) = ∑ l ∈ Finset.Icc 1 k, (h^{(l)}(0) / l!) * z ^ l` (`fields.tex:233`). -/
noncomputable def taylorPolyZero (h : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 k, (iteratedDeriv l h 0 / (l.factorial : ℂ)) * z ^ l

theorem taylorPolyZero_def (h : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    taylorPolyZero h k z =
      ∑ l ∈ Finset.Icc 1 k, (iteratedDeriv l h 0 / (l.factorial : ℂ)) * z ^ l := by
  rfl

@[simp, grind =]
theorem taylorPolyZero_zero (h : ℂ → ℂ) (z : ℂ) : taylorPolyZero h 0 z = 0 := by
  simp [taylorPolyZero_def]

@[simp, grind =]
theorem taylorPolyZero_at_zero (h : ℂ → ℂ) (k : ℕ) : taylorPolyZero h k 0 = 0 := by
  rw [taylorPolyZero_def]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl0 : l ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hl).1
    omega
  simp [zero_pow hl0]

theorem taylorPolyZero_succ (h : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    taylorPolyZero h (k + 1) z =
      taylorPolyZero h k z +
        (iteratedDeriv (k + 1) h 0 / ((k + 1).factorial : ℂ)) * z ^ (k + 1) := by
  rw [taylorPolyZero_def, taylorPolyZero_def]
  have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsub, Finset.sum_insert hnot, add_comm]

theorem sum_range_succ_eq_add_taylorPolyZero (h : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    (∑ l ∈ Finset.range (k + 1), (iteratedDeriv l h 0 / (l.factorial : ℂ)) * z ^ l) =
      h 0 + taylorPolyZero h k z := by
  rw [taylorPolyZero_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  simp [hIco]

theorem taylorPolyZero_eq_sum_range_succ {h : ℂ → ℂ} (hh0 : h 0 = 0) (k : ℕ) (z : ℂ) :
    taylorPolyZero h k z =
      ∑ l ∈ Finset.range (k + 1), (iteratedDeriv l h 0 / (l.factorial : ℂ)) * z ^ l := by
  rw [sum_range_succ_eq_add_taylorPolyZero, hh0, zero_add]

end TaylorPolynomial

section LogBranches

/-- Existence of a holomorphic branch `h` of `log ∘ g` on `Metric.ball 0 R` with `h 0 = 0` when
`g` is holomorphic and nonvanishing on `Metric.ball 0 R` with `g 0 = 1`. -/
theorem exists_holomorphic_logBranch_ball {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1)
    (hgnz : ∀ z ∈ Metric.ball 0 R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 R) ∧ h 0 = 0 ∧
      ∀ z ∈ Metric.ball 0 R, Complex.exp (h z) = g z := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) R) :=
    (convex_ball (0 : ℂ) R).isSimplyConnected (Metric.nonempty_ball.mpr hR)
  have h0U : (0 : ℂ) ∉ g '' Metric.ball 0 R := by
    rintro ⟨z, hz, hgz⟩
    exact hgnz z hz hgz
  obtain ⟨f, hf_diff, hf_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hg h0U
  refine ⟨fun z ↦ f z - f 0, hf_diff.sub_const (f 0), sub_self (f 0), fun z hz ↦ ?_⟩
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hexp0 : Complex.exp (f 0) = 1 := by
    have h : Complex.exp (f 0) = g 0 := hf_exp h0mem
    simpa [hg0] using h
  have hfz : Complex.exp (f z) = g z := hf_exp hz
  rw [Complex.exp_sub, hfz, hexp0, div_one]

/-- Radial retraction onto `Metric.closedBall (0 : ℂ) R`. -/
private noncomputable def radialRetractBall (R : ℝ) (z : ℂ) : ℂ :=
  (R / max R ‖z‖) • z

private theorem continuous_radialRetractBall {R : ℝ} (hR : 0 < R) :
    Continuous (radialRetractBall R) := by
  have hmax : Continuous (fun z : ℂ ↦ max R ‖z‖) := continuous_const.max continuous_norm
  have hscalar : Continuous (fun z : ℂ ↦ R / max R ‖z‖) :=
    continuous_const.div hmax fun z ↦ ne_of_gt (lt_of_lt_of_le hR (le_max_left R ‖z‖))
  exact hscalar.smul continuous_id

private theorem radialRetractBall_mem_closedBall {R : ℝ} (hR : 0 < R) (z : ℂ) :
    radialRetractBall R z ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall, dist_zero_right, radialRetractBall, Complex.real_smul,
    Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg]
  · have hmax : 0 < max R ‖z‖ := lt_of_lt_of_le hR (le_max_left R ‖z‖)
    calc (R / max R ‖z‖) * ‖z‖
        ≤ (R / max R ‖z‖) * max R ‖z‖ :=
          mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) (div_nonneg hR.le hmax.le)
      _ = R := div_mul_cancel₀ R hmax.ne'
  · exact div_nonneg hR.le (lt_of_lt_of_le hR (le_max_left R ‖z‖)).le

private theorem radialRetractBall_eq_self {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 R) :
    radialRetractBall R z = z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  simp [radialRetractBall, max_eq_left hz, div_self hR.ne']

/-- Existence of a globally continuous branch `h` of `log ∘ g` on `Metric.closedBall 0 R` with
`h 0 = 0` when `g` is continuous and nonvanishing on `Metric.closedBall 0 R` with `g 0 = 1`. -/
theorem exists_continuous_logBranch_closedBall {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.closedBall 0 R)) (hg0 : g 0 = 1)
    (hgnz : ∀ z ∈ Metric.closedBall 0 R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, Continuous h ∧ h 0 = 0 ∧
      ∀ z ∈ Metric.closedBall 0 R, Complex.exp (h z) = g z := by
  let gtilde : ℂ → ℂ := g ∘ radialRetractBall R
  have hgtilde_cont : Continuous gtilde :=
    hg.comp_continuous (continuous_radialRetractBall hR) (radialRetractBall_mem_closedBall hR)
  have h0U : (0 : ℂ) ∉ gtilde '' Set.univ := by
    rintro ⟨z, -, hz⟩
    exact hgnz (radialRetractBall R z) (radialRetractBall_mem_closedBall hR z) hz
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    convex_univ.isSimplyConnected Set.univ_nonempty
  obtain ⟨f, hf_cont, hf_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hgtilde_cont.continuousOn h0U
  have hf_cont_all : Continuous f := continuousOn_univ.mp hf_cont
  refine ⟨fun z ↦ f z - f 0, hf_cont_all.sub continuous_const, sub_self (f 0), fun z hz ↦ ?_⟩
  have h0ret : radialRetractBall R 0 = 0 :=
    radialRetractBall_eq_self hR (Metric.mem_closedBall_self hR.le)
  have hexp0 : Complex.exp (f 0) = 1 := by
    have h : Complex.exp (f 0) = gtilde 0 := hf_exp (Set.mem_univ (0 : ℂ))
    simpa [gtilde, h0ret, hg0] using h
  have hfz : Complex.exp (f z) = gtilde z := hf_exp (Set.mem_univ z)
  rw [Complex.exp_sub, hfz, hexp0, div_one]
  exact congrArg g (radialRetractBall_eq_self hR hz)

/-- Uniqueness of continuous logarithm branches on an open preconnected set `U`: if `h₁, h₂`
are continuous on `U`, satisfy `exp ∘ h₁ = exp ∘ h₂` on `U`, and agree at `z₀ ∈ U`, then
`h₁ = h₂` on `U`. -/
theorem eqOn_of_continuousOn_exp_comp {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {h₁ h₂ : ℂ → ℂ} (hh₁ : ContinuousOn h₁ U) (hh₂ : ContinuousOn h₂ U)
    (hexp : ∀ z ∈ U, Complex.exp (h₁ z) = Complex.exp (h₂ z)) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hz₀_eq : h₁ z₀ = h₂ z₀) :
    Set.EqOn h₁ h₂ U := by
  let S : Set ℂ := {z ∈ U | h₁ z = h₂ z}
  let T : Set ℂ := {z ∈ U | h₁ z ≠ h₂ z}
  have hST_sub : U ⊆ S ∪ T := fun z hz ↦ by
    by_cases h : h₁ z = h₂ z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hzeq⟩
    have hcont : ContinuousAt (fun w ↦ h₁ w - h₂ w) z :=
      (hh₁.continuousAt (hUo.mem_nhds hzU)).sub (hh₂.continuousAt (hUo.mem_nhds hzU))
    have hsub0 : h₁ z - h₂ z = 0 := sub_eq_zero.mpr hzeq
    have hmem_ball : (fun w ↦ h₁ w - h₂ w) ⁻¹' Metric.ball (0 : ℂ) (2 * Real.pi) ∈ 𝓝 z := by
      refine hcont.preimage_mem_nhds ?_
      rw [hsub0]
      exact Metric.ball_mem_nhds (0 : ℂ) (mul_pos two_pos Real.pi_pos)
    obtain ⟨r, hr, hrsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hzU) hmem_ball)
    refine ⟨r, hr, fun w hw ↦ ?_⟩
    have hwU : w ∈ U := (hrsub hw).1
    have hwball : ‖h₁ w - h₂ w‖ < 2 * Real.pi := by
      have h1 : h₁ w - h₂ w ∈ Metric.ball (0 : ℂ) (2 * Real.pi) := (hrsub hw).2
      simpa [Metric.mem_ball, dist_zero_right] using h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp w hwU)
    have hdiff : h₁ w - h₂ w = n * (2 * Real.pi * Complex.I) := sub_eq_iff_eq_add'.mpr hn
    have hnorm : ‖h₁ w - h₂ w‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hdiff, Complex.norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    have habs : |(n : ℝ)| < 1 := by
      rw [hnorm] at hwball
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have hn_lt : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := abs_lt.mp habs
      have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt.1
      have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt.2
      omega
    refine ⟨hwU, sub_eq_zero.mp ?_⟩
    rw [hdiff, hn0, Int.cast_zero, zero_mul]
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hzne⟩
    have hcont : ContinuousAt (fun w ↦ h₁ w - h₂ w) z :=
      (hh₁.continuousAt (hUo.mem_nhds hzU)).sub (hh₂.continuousAt (hUo.mem_nhds hzU))
    have hne0 : h₁ z - h₂ z ≠ 0 := sub_ne_zero.mpr hzne
    have hmem_ne : (fun w ↦ h₁ w - h₂ w) ⁻¹' ({(0 : ℂ)}ᶜ) ∈ 𝓝 z :=
      hcont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne0)
    obtain ⟨r, hr, hrsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds hzU) hmem_ne)
    refine ⟨r, hr, fun w hw ↦ ⟨(hrsub hw).1, sub_ne_zero.mp (hrsub hw).2⟩⟩
  have hz₀S : z₀ ∈ S := ⟨hz₀, hz₀_eq⟩
  have hUT_empty : ¬ (U ∩ T).Nonempty := by
    intro hUT
    obtain ⟨w, -, hwS, hwT⟩ := hUc S T hS_open hT_open hST_sub ⟨z₀, hz₀, hz₀S⟩ hUT
    exact hwT.2 hwS.2
  intro z hzU
  by_contra hne
  exact hUT_empty ⟨z, hzU, hzU, hne⟩

/-- Local upgrade of a continuous branch `h` of `log ∘ g` on an open set `U` to complex
differentiability on `U` (`fields.tex:231-232`). -/
theorem differentiableOn_of_continuousOn_exp_comp {U : Set ℂ} (hUo : IsOpen U) {h g : ℂ → ℂ}
    (hh : ContinuousOn h U) (hg : DifferentiableOn ℂ g U)
    (hexp : Set.EqOn (Complex.exp ∘ h) g U) :
    DifferentiableOn ℂ h U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hball_diff : DifferentiableOn ℂ g (Metric.ball z₀ r) := hg.mono hrsub
  have hgnz : ∀ z ∈ Metric.ball z₀ r, g z ≠ 0 := by
    intro z hz
    rw [← hexp (hrsub hz), Function.comp_apply]
    exact Complex.exp_ne_zero _
  have hsc : IsSimplyConnected (Metric.ball z₀ r) :=
    (convex_ball z₀ r).isSimplyConnected (Metric.nonempty_ball.mpr hr)
  have h0im : (0 : ℂ) ∉ g '' Metric.ball z₀ r := by
    rintro ⟨z, hz, hgz⟩
    exact hgnz z hz hgz
  obtain ⟨f₀, hf₀_diff, hf₀_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hball_diff h0im
  let f : ℂ → ℂ := fun z ↦ f₀ z - f₀ z₀ + h z₀
  have hf_diff : DifferentiableOn ℂ f (Metric.ball z₀ r) :=
    (hf₀_diff.sub_const _).add_const _
  have hf_exp : ∀ z ∈ Metric.ball z₀ r, Complex.exp (f z) = g z := by
    intro z hz
    have hz₀_ball : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
    have h1 : Complex.exp (f₀ z) = g z := hf₀_exp hz
    have h2 : Complex.exp (f₀ z₀) = g z₀ := hf₀_exp hz₀_ball
    have h3 : Complex.exp (h z₀) = g z₀ := hexp (hrsub hz₀_ball)
    have hgz₀ : g z₀ ≠ 0 := hgnz z₀ hz₀_ball
    simp only [f, Complex.exp_add, Complex.exp_sub, h1, h2, h3]
    field_simp
  have heq : Set.EqOn h f (Metric.ball z₀ r) := by
    refine eqOn_of_continuousOn_exp_comp Metric.isOpen_ball
      ((convex_ball z₀ r).isPreconnected) (hh.mono hrsub) hf_diff.continuousOn ?_
      (Metric.mem_ball_self hr) (by simp [f])
    intro z hz
    have h1 : Complex.exp (h z) = g z := hexp (hrsub hz)
    rw [h1, hf_exp z hz]
  have hf_at : DifferentiableAt ℂ f z₀ :=
    (hf_diff z₀ (Metric.mem_ball_self hr)).differentiableAt (Metric.ball_mem_nhds z₀ hr)
  have hh_at : DifferentiableAt ℂ h z₀ :=
    hf_at.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ hr) heq)
  exact hh_at.differentiableWithinAt

end LogBranches

section Lemma2_1

/-- `(2.1.1)`: If `exp (h z) = g z` and `0 < ‖g z‖ ≤ M` with `0 < M`, then `(h z).re ≤ log M`. -/
theorem logBranch_re_le {M : ℝ} (hM : 0 < M) {w z : ℂ} (hgz : Complex.exp w = z)
    (hnorm : ‖z‖ ≤ M) :
    w.re ≤ Real.log M := by
  refine (Real.le_log_iff_exp_le hM).mpr ?_
  rw [← Complex.norm_exp, hgz]
  exact hnorm

/-- `(2.1.3)`: Borel–Carathéodory bound on `closedBall 0 (1 + δ)` for any holomorphic (or
continuous) branch `h` of `log ∘ g` on `ball 0 (1 + 2 * δ)` with `h 0 = 0`, including the
boundary case `M = 1` (`Real.log M = 0`). -/
theorem logBranch_norm_le {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)))
    (hgnorm : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), ‖g z‖ ≤ M)
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ))) (hh0 : h 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 + δ)) :
    ‖h z‖ ≤ ((2 + 2 * δ) / δ) * Real.log M := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) :=
    differentiableOn_of_continuousOn_exp_comp Metric.isOpen_ball hh_cont hg fun w hw ↦ hexp w hw
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) (1 + 2 * δ), (h w).re ≤ Real.log M := fun w hw ↦
    logBranch_re_le hMpos (hexp w hw) (hgnorm w hw)
  have hz_norm : ‖z‖ ≤ 1 + δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 + 2 * δ) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hR : 0 < 1 + 2 * δ := by positivity
  have hCpos : 0 < (2 + 2 * δ) / δ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η / ((2 + 2 * δ) / δ)
  have hε : 0 < ε := div_pos hη hCpos
  have hM' : 0 < Real.log M + ε := add_pos_of_nonneg_of_pos (Real.log_nonneg hM) hε
  have hbc := Complex.borelCaratheodory_zero hM' hh_diff
    (fun w hw ↦ (hre w hw).trans (le_add_of_nonneg_right hε.le)) hR hz_ball hh0
  have hdenom_ge : δ ≤ 1 + 2 * δ - ‖z‖ := by linarith
  have hnum_le : 2 * (Real.log M + ε) * ‖z‖ ≤ (Real.log M + ε) * (2 + 2 * δ) := by
    have : 2 * ‖z‖ ≤ 2 + 2 * δ := by linarith
    nlinarith
  have hfrac : 2 * (Real.log M + ε) * ‖z‖ / (1 + 2 * δ - ‖z‖) ≤
      ((2 + 2 * δ) / δ) * (Real.log M + ε) := by
    rw [div_mul_eq_mul_div, mul_comm (2 + 2 * δ) _]
    exact div_le_div₀ (by positivity) hnum_le hδ hdenom_ge
  have hcalc : ((2 + 2 * δ) / δ) * (Real.log M + ε) =
      ((2 + 2 * δ) / δ) * Real.log M + η := by
    simp only [ε]
    field_simp [hCpos.ne']
  exact hbc.trans (hfrac.trans_eq hcalc)

/-- Cauchy estimate for the Taylor coefficients of the logarithmic branch `h`
(`fields.tex:244-245`): `‖h^{(l)}(0) / l!‖ ≤ ((2 + 2 * δ) / δ) * Real.log M / (1 + δ) ^ l`. -/
theorem logBranch_iteratedDeriv_norm_div_factorial_le {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)))
    (hgnorm : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), ‖g z‖ ≤ M)
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ))) (hh0 : h 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z) (l : ℕ) :
    ‖iteratedDeriv l h 0 / (l.factorial : ℂ)‖ ≤
      ((2 + 2 * δ) / δ) * Real.log M / (1 + δ) ^ l := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) :=
    differentiableOn_of_continuousOn_exp_comp Metric.isOpen_ball hh_cont hg fun w hw ↦ hexp w hw
  have hsub : Metric.closedBall (0 : ℂ) (1 + δ) ⊆ Metric.ball (0 : ℂ) (1 + 2 * δ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hdcl : DiffContOnCl ℂ h (Metric.ball 0 (1 + δ)) :=
    hh_diff.diffContOnCl_ball hsub
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (1 + δ),
      ‖h z‖ ≤ ((2 + 2 * δ) / δ) * Real.log M := fun z hz ↦
    logBranch_norm_le hδ hM hg hgnorm hh_cont hh0 hexp (Metric.sphere_subset_closedBall hz)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l
    (by positivity : 0 < 1 + δ) hdcl hsphere
  have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac_pos]
  calc ‖iteratedDeriv l h 0‖
      ≤ (l.factorial : ℝ) * (((2 + 2 * δ) / δ) * Real.log M) / (1 + δ) ^ l := hcauchy
    _ = ((2 + 2 * δ) / δ) * Real.log M / (1 + δ) ^ l * (l.factorial : ℝ) := by ring

/-- Power series expansion of the logarithmic branch `h` on `Metric.ball 0 (1 + δ)`. -/
theorem logBranch_hasSum_taylor {δ : ℝ} (hδ : 0 < δ) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)))
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ)))
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z)
    {z : ℂ} (hz : z ∈ Metric.ball 0 (1 + δ)) :
    HasSum (fun l : ℕ ↦ (iteratedDeriv l h 0 / (l.factorial : ℂ)) * z ^ l) (h z) := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) :=
    differentiableOn_of_continuousOn_exp_comp Metric.isOpen_ball hh_cont hg fun w hw ↦ hexp w hw
  have hsub : Metric.closedBall (0 : ℂ) (1 + δ) ⊆ Metric.ball (0 : ℂ) (1 + 2 * δ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let rNN : NNReal := ⟨1 + δ, by positivity⟩
  have hrNN : (0 : NNReal) < rNN := by
    change 0 < 1 + δ
    positivity
  have hps : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 rNN) 0 rNN :=
    (hh_diff.mono hsub).hasFPowerSeriesOnBall hrNN
  have hzeball : z ∈ Metric.eball (0 : ℂ) (rNN : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hnorm_lt : ‖z‖ < (rNN : ℝ) := by
      have hz' : ‖z‖ < 1 + δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact hz'
    exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hnorm_lt)
  have hsum := hps.hasSum_iteratedFDeriv hzeball
  rw [zero_add] at hsum
  refine hsum.congr_fun fun l ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]
  ring

/-- **Lemma (2.1), Taylor error bound (`fields.tex:235`):**
For `δ > 0`, `M ≥ 1`, `g` holomorphic on `ball 0 (1 + 2 * δ)` with `‖g z‖ ≤ M`, any continuous
branch `h` of `log ∘ g` on `ball 0 (1 + 2 * δ)` with `h 0 = 0`, and any `k ≥ 1`,
`|h(1) - T_k(h; 1)| ≤ 2 * ln M / (δ^2 * (1 + δ)^(k - 1))`. -/
theorem norm_logBranch_sub_taylorPolyZero_le {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)))
    (hgnorm : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), ‖g z‖ ≤ M)
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ))) (hh0 : h 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖h 1 - taylorPolyZero h k 1‖ ≤ 2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)) := by
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (1 + δ) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    linarith
  have hsum := logBranch_hasSum_taylor hδ hg hh_cont hexp h1mem
  let a : ℕ → ℂ := fun l ↦ iteratedDeriv l h 0 / (l.factorial : ℂ)
  have hsum_a : HasSum a (h 1) := by
    refine hsum.congr_fun fun l ↦ ?_
    simp [a]
  have hpartial : ∑ l ∈ Finset.range (k + 1), a l = taylorPolyZero h k 1 := by
    have h := taylorPolyZero_eq_sum_range_succ hh0 k 1
    simpa [a] using h.symm
  have htail : HasSum (fun n : ℕ ↦ a (n + (k + 1))) (h 1 - taylorPolyZero h k 1) := by
    rw [← hpartial]
    exact (hasSum_nat_add_iff' (k + 1)).mpr hsum_a
  let q : ℝ := (1 + δ)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr (by positivity)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : HasSum (fun n : ℕ ↦ q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  let C : ℝ := ((2 + 2 * δ) / δ) * Real.log M * q ^ (k + 1)
  have hgeomC : HasSum (fun n : ℕ ↦ C * q ^ n) (C * (1 - q)⁻¹) := hgeom.mul_left C
  have hbd : ∀ n : ℕ, ‖a (n + (k + 1))‖ ≤ C * q ^ n := by
    intro n
    have hcoeff := logBranch_iteratedDeriv_norm_div_factorial_le hδ hM hg hgnorm hh_cont hh0
      hexp (n + (k + 1))
    refine hcoeff.trans_eq ?_
    have h1d : (1 + δ : ℝ) ≠ 0 := by positivity
    simp only [C, q, div_eq_mul_inv, inv_pow, pow_add, mul_inv]
    ring
  have hnorm_le : ‖h 1 - taylorPolyZero h k 1‖ ≤ C * (1 - q)⁻¹ :=
    htail.norm_le_of_bounded hgeomC hbd
  refine hnorm_le.trans_eq ?_
  have h1d : (1 + δ : ℝ) ≠ 0 := by positivity
  have hq_inv : (1 - q)⁻¹ = (1 + δ) / δ := by
    have hsub : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
      field_simp
      ring
    simp only [q, hsub, inv_div]
  have hpow : (1 + δ) ^ (k + 1) = (1 + δ) ^ (k - 1) * (1 + δ) ^ 2 := by
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [hk_eq, pow_add]
  rw [hq_inv]
  simp only [C, q, inv_pow]
  rw [hpow, mul_inv]
  field_simp

/-- Relative-error consequence of Lemma (2.1) in terms of `ApproxWithinRelError`:
`g(1)` and `exp(T_k(h; 1))` agree within relative error `2 * ln M / (δ^2 * (1 + δ)^(k - 1))`. -/
theorem approxWithinRelError_exp_taylorPolyZero {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)))
    (hgnorm : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), ‖g z‖ ≤ M)
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ))) (hh0 : h 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z)
    {k : ℕ} (hk : 1 ≤ k) :
    ApproxWithinRelError (2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)))
      (g 1) (Complex.exp (taylorPolyZero h k 1)) := by
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (1 + 2 * δ) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    linarith
  rw [approxWithinRelError_iff]
  refine ⟨h 1, taylorPolyZero h k 1, hexp 1 h1mem, rfl, ?_⟩
  exact norm_logBranch_sub_taylorPolyZero_le hδ hM hg hgnorm hh_cont hh0 hexp hk

/-- Closed-disc version of Lemma (2.1) matching `fields.tex:228-235` literally: if `g` is
holomorphic on `closedBall 0 (1 + 2 * δ)` with `g 0 = 1` and `0 < ‖g z‖ ≤ M` (`M ≥ 1`), then
there exists a continuous (and interior-holomorphic) branch `h` of `log ∘ g` with `h 0 = 0`, and
every such continuous branch satisfies `(2.1.1)`, `(2.1.3)`, and the Taylor error bound. -/
theorem exists_logBranch_closedBall_taylor_bound {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall 0 (1 + 2 * δ)))
    (hg0 : g 0 = 1) (hgnz : ∀ z ∈ Metric.closedBall 0 (1 + 2 * δ), g z ≠ 0)
    (hgnorm : ∀ z ∈ Metric.closedBall 0 (1 + 2 * δ), ‖g z‖ ≤ M) :
    ∃ h : ℂ → ℂ, ContinuousOn h (Metric.closedBall 0 (1 + 2 * δ)) ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) ∧
      h 0 = 0 ∧
      (∀ z ∈ Metric.closedBall 0 (1 + 2 * δ), Complex.exp (h z) = g z) ∧
      (∀ z ∈ Metric.closedBall 0 (1 + 2 * δ), (h z).re ≤ Real.log M) ∧
      (∀ z ∈ Metric.closedBall 0 (1 + δ), ‖h z‖ ≤ ((2 + 2 * δ) / δ) * Real.log M) ∧
      (∀ {k : ℕ}, 1 ≤ k →
        ‖h 1 - taylorPolyZero h k 1‖ ≤ 2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)) ∧
        ApproxWithinRelError (2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)))
          (g 1) (Complex.exp (taylorPolyZero h k 1))) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨h, hh_cont, hh0, hexp⟩ :=
    exists_continuous_logBranch_closedBall (by positivity : 0 < 1 + 2 * δ) hg.continuousOn hg0 hgnz
  have hsub : Metric.ball (0 : ℂ) (1 + 2 * δ) ⊆ Metric.closedBall (0 : ℂ) (1 + 2 * δ) :=
    Metric.ball_subset_closedBall
  have hg_ball : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ)) := hg.mono hsub
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) :=
    differentiableOn_of_continuousOn_exp_comp Metric.isOpen_ball hh_cont.continuousOn hg_ball
      fun z hz ↦ hexp z (hsub hz)
  refine ⟨h, hh_cont.continuousOn, hh_diff, hh0, hexp, ?_, ?_, ?_⟩
  · intro z hz
    exact logBranch_re_le hMpos (hexp z hz) (hgnorm z hz)
  · intro z hz
    exact logBranch_norm_le hδ hM hg_ball (fun w hw ↦ hgnorm w (hsub hw))
      hh_cont.continuousOn hh0 (fun w hw ↦ hexp w (hsub hw)) hz
  · intro k hk
    refine ⟨norm_logBranch_sub_taylorPolyZero_le hδ hM hg_ball (fun w hw ↦ hgnorm w (hsub hw))
      hh_cont.continuousOn hh0 (fun w hw ↦ hexp w (hsub hw)) hk, ?_⟩
    exact approxWithinRelError_exp_taylorPolyZero hδ hM hg_ball (fun w hw ↦ hgnorm w (hsub hw))
      hh_cont.continuousOn hh0 (fun w hw ↦ hexp w (hsub hw)) hk

/-- Degree bound for `fields.tex:259`: for any `δ > 0`, `M ≥ 1`, and `ε > 0`, there exists
`k ≥ 1` such that `2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)) ≤ ε`, with `k` bounded
logarithmically in `Real.log M / ε`. -/
theorem exists_taylorDegree_le {δ M ε : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)) ≤ ε ∧
      ((k : ℝ) - 1) ≤ (Real.log (max 1 (2 * Real.log M / (δ ^ 2 * ε))) / Real.log (1 + δ)) + 1 := by
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  set A : ℝ := max 1 (2 * Real.log M / (δ ^ 2 * ε))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA2 : 2 * Real.log M / (δ ^ 2 * ε) ≤ A := le_max_right _ _
  let m : ℕ := Nat.ceil (Real.log A / Real.log (1 + δ))
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_, ?_⟩
  · have hm : Real.log A / Real.log (1 + δ) ≤ (m : ℝ) := Nat.le_ceil _
    have hlogA : Real.log A ≤ (m : ℝ) * Real.log (1 + δ) := (div_le_iff₀ hlog_pos).mp hm
    have hA_pow : A ≤ (1 + δ) ^ m := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hA1), ← Real.rpow_natCast (1 + δ) m,
        Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hlogA)
    have hpow_ge : 2 * Real.log M / (δ ^ 2 * ε) ≤ (1 + δ) ^ m := hA2.trans hA_pow
    have hm1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    rw [hm1]
    have hpow_pos : 0 < (1 + δ) ^ m := pow_pos (by linarith) m
    have hmul : 2 * Real.log M ≤ (δ ^ 2 * ε) * (1 + δ) ^ m := by
      have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
      calc 2 * Real.log M
          = (2 * Real.log M / (δ ^ 2 * ε)) * (δ ^ 2 * ε) := by
            field_simp
        _ ≤ (1 + δ) ^ m * (δ ^ 2 * ε) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        _ = (δ ^ 2 * ε) * (1 + δ) ^ m := mul_comm _ _
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hm_lt : (m : ℝ) < Real.log A / Real.log (1 + δ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hA1) hlog_pos.le)
    push_cast
    linarith

end Lemma2_1

section RecurrenceAndSolver

/-- **`(2.1.4)` Triangular Leibniz recurrence (`fields.tex:252-253`):**
If `exp ∘ h = g` on an open set `U` and `z₀ ∈ U`, then for every `l ≥ 1`,
`g^{(l)}(z₀) = ∑ i ∈ Finset.range l, Nat.choose (l - 1) i * h^{(l - i)}(z₀) * g^{(i)}(z₀)`. -/
theorem iteratedDeriv_eq_sum_choose_logDeriv {U : Set ℂ} (hUo : IsOpen U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hh : DifferentiableOn ℂ h U) (hexp : Set.EqOn (Complex.exp ∘ h) g U)
    {l : ℕ} (hl : 1 ≤ l) :
    iteratedDeriv l g z₀ = ∑ i ∈ Finset.range l,
      (Nat.choose (l - 1) i : ℂ) * iteratedDeriv (l - i) h z₀ * iteratedDeriv i g z₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hl)
  have hderiv_eq : deriv g =ᶠ[𝓝 z₀] fun z ↦ deriv h z * g z := by
    refine Filter.eventuallyEq_of_mem (hUo.mem_nhds hz₀) fun z hz ↦ ?_
    have hnhds : U ∈ 𝓝 z := hUo.mem_nhds hz
    have hhz : DifferentiableAt ℂ h z := (hh z hz).differentiableAt hnhds
    have hfeq : g =ᶠ[𝓝 z] fun w ↦ Complex.exp (h w) :=
      Filter.eventuallyEq_of_mem hnhds fun w hw ↦ (hexp hw).symm
    have hgz : Complex.exp (h z) = g z := hexp hz
    rw [hfeq.deriv_eq, deriv_cexp hhz, hgz, mul_comm]
  have hh_deriv_cd : ContDiffAt ℂ m (deriv h) z₀ :=
    ((hh.deriv hUo).contDiffOn hUo (n := (m : WithTop ℕ∞))).contDiffAt (hUo.mem_nhds hz₀)
  have hg_cd : ContDiffAt ℂ m g z₀ :=
    (hg.contDiffOn hUo (n := (m : WithTop ℕ∞))).contDiffAt (hUo.mem_nhds hz₀)
  have hstep : iteratedDeriv (m + 1) g z₀ =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv (i + 1) h z₀ * iteratedDeriv (m - i) g z₀ := by
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq m]
    change iteratedDeriv m (deriv h * g) z₀ = _
    rw [iteratedDeriv_mul hh_deriv_cd hg_cd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← iteratedDeriv_succ']
  rw [hstep]
  have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm1]
  rw [← Finset.sum_range_reflect (fun i ↦
    (m.choose i : ℂ) * iteratedDeriv (i + 1) h z₀ * iteratedDeriv (m - i) g z₀) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h1 : m + 1 - 1 - j = m - j := by omega
  have h2 : m.choose (m - j) = m.choose j := Nat.choose_symm hjm
  have h3 : m - j + 1 = m + 1 - j := by omega
  have h4 : m - (m - j) = j := Nat.sub_sub_self hjm
  rw [h1, h2, h3, h4]

/-- Explicit triangular solver `logDerivSeq` computing `[h^{(1)}(0), ..., h^{(k)}(0)]` from
`gDeriv l = g^{(l)}(0)` (`l = 1, ..., k`) when `g(0) = 1`, solving `(2.1.4)` by forward
substitution (`fields.tex:236, 253-255`). -/
noncomputable def logDerivSeq (gDeriv : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | l + 1 =>
    gDeriv (l + 1) - ∑ i ∈ Finset.Ico 1 (l + 1),
      (Nat.choose l i : ℂ) *
        (if _ : 1 ≤ i then logDerivSeq gDeriv (l + 1 - i) else 0) * gDeriv i

@[simp, grind =]
theorem logDerivSeq_zero (gDeriv : ℕ → ℂ) : logDerivSeq gDeriv 0 = 0 := by
  simp [logDerivSeq]

theorem logDerivSeq_succ (gDeriv : ℕ → ℂ) (l : ℕ) :
    logDerivSeq gDeriv (l + 1) =
      gDeriv (l + 1) - ∑ i ∈ Finset.Ico 1 (l + 1),
        (Nat.choose l i : ℂ) * logDerivSeq gDeriv (l + 1 - i) * gDeriv i := by
  conv_lhs => rw [logDerivSeq]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  split_ifs
  rfl

theorem logDerivSeq_of_pos (gDeriv : ℕ → ℂ) {l : ℕ} (hl : 1 ≤ l) :
    logDerivSeq gDeriv l =
      gDeriv l - ∑ i ∈ Finset.Ico 1 l,
        (Nat.choose (l - 1) i : ℂ) * logDerivSeq gDeriv (l - i) * gDeriv i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hl)
  simpa using logDerivSeq_succ gDeriv m

/-- Correctness of `logDerivSeq`: if `g(0) = 1`, `h(0) = 0`, `exp ∘ h = g` on `U` (`0 ∈ U`), and
`gDeriv i = g^{(i)}(0)` for `1 ≤ i ≤ k`, then `logDerivSeq gDeriv l = h^{(l)}(0)` for all
`l ≤ k`. -/
theorem logDerivSeq_eq_iteratedDeriv {U : Set ℂ} (hUo : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hh : DifferentiableOn ℂ h U) (hh0 : h 0 = 0)
    (hexp : Set.EqOn (Complex.exp ∘ h) g U)
    {gDeriv : ℕ → ℂ} {k : ℕ}
    (hgDeriv : ∀ i, 1 ≤ i → i ≤ k → gDeriv i = iteratedDeriv i g 0) :
    ∀ l ≤ k, logDerivSeq gDeriv l = iteratedDeriv l h 0 := by
  intro l hlk
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · simp [hh0]
    · have hm_le : m + 1 ≤ k := hlk
      have hrec := iteratedDeriv_eq_sum_choose_logDeriv hUo h0U hg hh hexp (Nat.succ_pos m)
      have hsum_split :
          (∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℂ) * iteratedDeriv (m + 1 - i) h 0 * iteratedDeriv i g 0) =
          iteratedDeriv (m + 1) h 0 +
            ∑ i ∈ Finset.Ico 1 (m + 1),
              (Nat.choose m i : ℂ) * iteratedDeriv (m + 1 - i) h 0 * iteratedDeriv i g 0 := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        simp [hg0]
      have hh_eq : iteratedDeriv (m + 1) h 0 =
          iteratedDeriv (m + 1) g 0 -
            ∑ i ∈ Finset.Ico 1 (m + 1),
              (Nat.choose m i : ℂ) * iteratedDeriv (m + 1 - i) h 0 * iteratedDeriv i g 0 := by
        have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        change iteratedDeriv (m + 1) g 0 = _ at hrec
        rw [hm1, hsum_split] at hrec
        exact eq_sub_of_add_eq hrec.symm
      rw [logDerivSeq_succ, hh_eq, hgDeriv (m + 1) (Nat.succ_pos m) hm_le]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
      have hlt : m + 1 - i < m + 1 := by omega
      have hle_k : m + 1 - i ≤ k := (Nat.le_of_lt hlt).trans hm_le
      have hik : i ≤ k := (Nat.le_of_lt him).trans hm_le
      rw [ih (m + 1 - i) hlt hle_k, hgDeriv i hi1 hik]

/-- Taylor polynomial `T_k(h; z)` reconstructed from `gDeriv l = g^{(l)}(0)` via
`logDerivSeq`. -/
noncomputable def logDerivTaylorPoly (gDeriv : ℕ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 k, (logDerivSeq gDeriv l / (l.factorial : ℂ)) * z ^ l

theorem logDerivTaylorPoly_def (gDeriv : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    logDerivTaylorPoly gDeriv k z =
      ∑ l ∈ Finset.Icc 1 k, (logDerivSeq gDeriv l / (l.factorial : ℂ)) * z ^ l := by
  rfl

@[simp, grind =]
theorem logDerivTaylorPoly_zero (gDeriv : ℕ → ℂ) (z : ℂ) :
    logDerivTaylorPoly gDeriv 0 z = 0 := by
  simp [logDerivTaylorPoly_def]

theorem logDerivTaylorPoly_eq_taylorPolyZero {U : Set ℂ} (hUo : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hh : DifferentiableOn ℂ h U) (hh0 : h 0 = 0)
    (hexp : Set.EqOn (Complex.exp ∘ h) g U)
    {gDeriv : ℕ → ℂ} {k : ℕ}
    (hgDeriv : ∀ i, 1 ≤ i → i ≤ k → gDeriv i = iteratedDeriv i g 0) (z : ℂ) :
    logDerivTaylorPoly gDeriv k z = taylorPolyZero h k z := by
  rw [logDerivTaylorPoly_def, taylorPolyZero_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := (Finset.mem_Icc.mp hl).2
  rw [logDerivSeq_eq_iteratedDeriv hUo h0U hg hg0 hh hh0 hexp hgDeriv l hlk]

/-- Relative-error approximation of `g(1)` directly from `logDerivTaylorPoly` computed out of
`g^{(1)}(0), ..., g^{(k)}(0)`. -/
theorem approxWithinRelError_exp_logDerivTaylorPoly {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 (1 + 2 * δ))) (hg0 : g 0 = 1)
    (hgnorm : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), ‖g z‖ ≤ M)
    (hh_cont : ContinuousOn h (Metric.ball 0 (1 + 2 * δ))) (hh0 : h 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 (1 + 2 * δ), Complex.exp (h z) = g z)
    {gDeriv : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hgDeriv : ∀ i, 1 ≤ i → i ≤ k → gDeriv i = iteratedDeriv i g 0) :
    ApproxWithinRelError (2 * Real.log M / (δ ^ 2 * (1 + δ) ^ (k - 1)))
      (g 1) (Complex.exp (logDerivTaylorPoly gDeriv k 1)) := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 (1 + 2 * δ)) :=
    differentiableOn_of_continuousOn_exp_comp Metric.isOpen_ball hh_cont hg fun w hw ↦ hexp w hw
  have h0U : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 + 2 * δ) := Metric.mem_ball_self (by positivity)
  rw [logDerivTaylorPoly_eq_taylorPolyZero Metric.isOpen_ball h0U hg hg0 hh_diff hh0
    (fun w hw ↦ hexp w hw) hgDeriv]
  exact approxWithinRelError_exp_taylorPolyZero hδ hM hg hgnorm hh_cont hh0 hexp hk

/-- Exact inner-loop step count `(Finset.Ico 1 l).card = l - 1` for computing `logDerivSeq gDeriv l`
from `logDerivSeq gDeriv 1, ..., logDerivSeq gDeriv (l - 1)` (`fields.tex:236, 254-255`). -/
def logDerivStepOps (l : ℕ) : ℕ := l - 1

theorem logDerivStepOps_def (l : ℕ) : logDerivStepOps l = l - 1 := by
  rfl

@[simp, grind =]
theorem logDerivStepOps_zero : logDerivStepOps 0 = 0 := by
  rfl

@[simp, grind =]
theorem logDerivStepOps_succ (l : ℕ) : logDerivStepOps (l + 1) = l := by
  rfl

theorem card_Ico_one_eq_logDerivStepOps (l : ℕ) :
    (Finset.Ico 1 l).card = logDerivStepOps l := by
  rw [Nat.card_Ico, logDerivStepOps_def]

theorem sum_logDerivStepOps_eq (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, logDerivStepOps l = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub, Finset.sum_insert hnot, ih, logDerivStepOps_succ]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have h2 : (m + 1) * m / 2 + (m + 1) = ((m + 1) * m + 2 * (m + 1)) / 2 := by
        omega
      rw [add_comm (m + 1), h2]
      congr 1
      ring

theorem sum_logDerivStepOps_le (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, logDerivStepOps l ≤ k ^ 2 := by
  rw [sum_logDerivStepOps_eq]
  calc k * (k - 1) / 2
      ≤ k * (k - 1) := Nat.div_le_self _ 2
    _ ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    _ = k ^ 2 := (sq k).symm

end RecurrenceAndSolver

section RealRAMComplexity

open PaperLib.Computability.RealRAM

/-- The normalized Taylor recurrence `logDerivSeq` in `TaylorApproximation` coincides with the
unnormalized solver recurrence `triLogSeq` in `RealRAMAlgorithms`. -/
theorem logDerivSeq_eq_triLogSeq (gDeriv : ℕ → ℂ) (l : ℕ) :
    logDerivSeq gDeriv l = triLogSeq gDeriv l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · simp
    · simp only [logDerivSeq_succ, triLogSeq_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [ih (m + 1 - i) (by omega)]

/-- Sum of `normLogDerivSeq gDeriv l` over `1 ≤ l ≤ k` equals `logDerivTaylorPoly gDeriv k 1`. -/
theorem sum_normLogDerivSeq_eq_logDerivTaylorPoly (gDeriv : ℕ → ℂ) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, normLogDerivSeq gDeriv l = logDerivTaylorPoly gDeriv k 1 := by
  rw [logDerivTaylorPoly_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfac_ne : (((l.factorial : ℝ) : ℂ) ≠ 0) := by
    exact_mod_cast (Nat.factorial_pos l).ne'
  rw [one_pow, mul_one, logDerivSeq_eq_triLogSeq, ← factorial_mul_normLogDerivSeq_eq_triLogSeq]
  exact (mul_div_cancel_left₀ (normLogDerivSeq gDeriv l) hfac_ne).symm

/-- **Formal Real-RAM `O(k^2)` time complexity (`Lemma (2.1)`, `fields.tex:236, 254-255`)**:
given `xs = [g^{(1)}(0), ..., g^{(k)}(0)]`, `triLogDerivProg` computes both the triangular
recurrence outputs `[logDerivSeq gDeriv 1, ..., logDerivSeq gDeriv k]` and
`logDerivTaylorPoly gDeriv k 1` in `O(k^2)` Real-RAM steps (`ComputableInTime`). -/
theorem logDerivSolver_computableInTime :
    ComputableInTime encodeComplexDerivList triLogOutputSpec (fun xs ↦ xs.length ^ 2)
      (fun xs out ↦
        let gDeriv : ℕ → ℂ := fun l ↦
          if hl : 1 ≤ l ∧ l ≤ xs.length then xs[l - 1]'(by omega) else 0
        out.1 = List.ofFn (fun j : Fin xs.length ↦ logDerivSeq gDeriv (j.1 + 1)) ∧
        out.2 = logDerivTaylorPoly gDeriv xs.length 1) := by
  refine triLogDeriv_computableInTime.mono_rel fun xs out ⟨h1, h2⟩ ↦ ?_
  dsimp only at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
    funext j
    exact (logDerivSeq_eq_triLogSeq _ _).symm
  · rw [h2, sum_normLogDerivSeq_eq_logDerivTaylorPoly]

/-- Concrete holomorphic-branch `Lemma (2.1)` Real-RAM execution (`fields.tex:236, 254-255`):
given `[g^{(1)}(0), ..., g^{(k)}(0)]` for holomorphic `g = exp ∘ h` with `g 0 = 1`, `h 0 = 0` on
an open set `U ∋ 0`, `triLogDerivProg` halts in `≤ 60 * k^2 + 20` Real-RAM steps with
`[h^{(1)}(0), ..., h^{(k)}(0)]` and `T_k(h; 1) = taylorPolyZero h k 1` in the output state. -/
theorem lemma_2_1_realRAM_run {U : Set ℂ} (hUo : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 1)
    (hh : DifferentiableOn ℂ h U) (hh0 : h 0 = 0)
    (hexp : Set.EqOn (Complex.exp ∘ h) g U) (k : ℕ) :
    let xs : List ℂ := List.ofFn (fun j : Fin k ↦ iteratedDeriv (j.1 + 1) g 0)
    let enc := encodeComplexDerivList xs
    let sf := run triLogDerivProg (60 * k ^ 2 + 20) (State.init enc.1 enc.2)
    sf.halted = true ∧
    sf.steps ≤ 60 * k ^ 2 + 20 ∧
    triLogOutputSpec sf
      (List.ofFn (fun j : Fin k ↦ iteratedDeriv (j.1 + 1) h 0), taylorPolyZero h k 1) := by
  intro xs enc
  let gDeriv : ℕ → ℂ := fun l ↦
    if hl : 1 ≤ l ∧ l ≤ xs.length then xs[l - 1]'(by omega) else 0
  have hgDeriv : ∀ i, 1 ≤ i → i ≤ k → gDeriv i = iteratedDeriv i g 0 := by
    intro i hi1 hik
    have hlen : xs.length = k := by simp [xs]
    have hhl : 1 ≤ i ∧ i ≤ xs.length := ⟨hi1, hlen ▸ hik⟩
    simp only [gDeriv, dite_eq_left hhl, xs, List.getElem_ofFn, show i - 1 + 1 = i by omega]
  have henc_g : ∀ l, 1 ≤ l → l ≤ k →
      enc.1 (20 + 8 * l) = (gDeriv l).re ∧ enc.1 (20 + 8 * l + 1) = (gDeriv l).im := by
    intro l hl1 hlk
    have hlen : xs.length = k := by simp [xs]
    have hhl : 1 ≤ l ∧ l ≤ xs.length := ⟨hl1, hlen ▸ hlk⟩
    have hr := encodeComplexDerivList_rmem_pair xs hl1 (hlen ▸ hlk)
    simpa only [enc, gDeriv, dite_eq_left hhl] using hr
  have hlen0 : enc.2 0 = k := by simp [enc, encodeComplexDerivList_imem_zero, xs]
  obtain ⟨hhalted, hsteps, houts, hr4, hr5⟩ :=
    triLogDerivProg_correct enc.1 enc.2 k hlen0 gDeriv henc_g
  refine ⟨hhalted, hsteps, (triLogOutputSpec_iff _ _).mpr ⟨fun l hl1 hl_len ↦ ?_, ?_, ?_⟩⟩
  · have hlk : l ≤ k := by simpa using hl_len
    have htri := houts l hl1 hlk
    have hh_eq : triLogSeq gDeriv l = iteratedDeriv l h 0 := by
      rw [← logDerivSeq_eq_triLogSeq]
      exact logDerivSeq_eq_iteratedDeriv hUo h0U hg hg0 hh hh0 hexp hgDeriv l hlk
    have hidx : (List.ofFn (fun j : Fin k ↦ iteratedDeriv (j.1 + 1) h 0))[l - 1] =
        iteratedDeriv l h 0 := by
      simp [show l - 1 + 1 = l by omega]
    simpa [hidx, hh_eq] using htri
  · rw [hr4, sum_normLogDerivSeq_eq_logDerivTaylorPoly,
      logDerivTaylorPoly_eq_taylorPolyZero hUo h0U hg hg0 hh hh0 hexp hgDeriv]
  · rw [hr5, sum_normLogDerivSeq_eq_logDerivTaylorPoly,
      logDerivTaylorPoly_eq_taylorPolyZero hUo h0U hg hg0 hh hh0 hexp hgDeriv]

end RealRAMComplexity

end Papers.arxiv_2608_03687

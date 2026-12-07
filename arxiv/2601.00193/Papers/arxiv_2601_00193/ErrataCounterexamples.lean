module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2601_00193.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2601_00193.BBMBExistence
import Papers.arxiv_2601_00193.GridLemmas

/-!
# Counterexamples for Source Discrepancies in the TTCD Scheme Analysis

This module constructs self-contained, genuine-carrier counterexamples under the standing
assumptions of the paper for the mathematical discrepancies documented in `README.md`:

1. **Unpinned periodic grid Poincaré-Sobolev inequalities**:
   - `counterexample_grid_poincare_sobolev`: the constant periodic grid function $w \equiv 1$ on
     `ZMod M` has $|w|_1 = 0$, $\|w\|_\infty = 1$, and $\|w\| = \sqrt{L}$.
   - `counterexample_bbmb_error_poincare_sobolev`: a smooth ($C^7$), spatially non-constant,
     periodic classical solution of the homogeneous BBMB problem with $\mu = \lambda = 1$,
     $L = 2$, $\phi(x) = \cos(2\pi x)$ on $M = 2$, $N_c = 1$, $\beta_\tau = 1$, and arbitrarily
     small $0 < T < \tau_{\max}$ for which $(u_{\mathrm{num}}, w_{\mathrm{num}}) = (1, 0)$ solves
     Steps I, II, and III, yet the exact-minus-numerical error at step $1$ is nonzero and
     spatially constant on `ZMod 2`, so $|e^1|_1 = 0 < \|e^1\|$ and
     $|e^1|_1 = 0 < \|e^1\|_\infty$.
2. **Compact Padé second-derivative regularity ($C^5$ vs $C^6$)**:
   - `c5PadeCounterexample`, `contDiff_c5PadeCounterexample`,
     `iteratedDeriv_two_c5PadeCounterexample`, `abs_padeError_c5PadeCounterexample`,
     `counterexample_secondDerivPade_not_isBigO`, `counterexample_secondDerivPade_grid`:
     $f(x) = |x|^{11/2} = x^4 |x| \sqrt{|x|} \in C^5(\mathbb{R})$ (and a $2$-periodic $C^5$
     extension on `ZMod M`) yields exact Padé truncation error $\frac{17}{8} h^{7/2} \notin
     \mathcal{O}(h^4)$ at $x_p = 0$.
3. **Fine-grid discrete energy summation index**:
   - `counterexample_fineEnergyLiteral_not_conserved`: an explicit smooth periodic TTCD solution
     on $M = 4$, $L = 4$, $T = 1$, $\mu = \lambda = 1$, $N_c = 1$, $\beta_\tau = 2$ for which the
     corrected invariant `fineEnergy` satisfies $E^2 = E^0$, whereas the literal printed
     expression `fineEnergyLiteral` satisfies $E_{\mathrm{lit}}^2 \ne E_{\mathrm{lit}}^0$.
4. **Step I unconditional uniqueness and perturbation stability**:
   - `counterexample_step1_nonunique_and_instability`: a pure-rational pitchfork counterexample on
     $M = 4$, $L = 4$, $T = 1$, $\mu = 1/3$, $\lambda = 1/2$, $N_c = 1$ with smooth $4$-periodic
     initial profile $\phi(x) = -\frac{3095}{66}\cos(\pi x)$ admitting two distinct Step I
     solutions, refuting unconditional Step I uniqueness and unconditioned perturbation stability
     at zero initial and source perturbations $(\zeta, r) = (0, 0)$.

All declarations are proved under standard Lean axioms.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193v1`):
  Lemma 2.1 (`V2.tex:220-225`), Lemma 2.3(3) (`V2.tex:242-252`), Corollary 4.1 Eq. (4.4)
  (`V2.tex:511-520`), Theorem 4.2 (`V2.tex:540-542`), and Theorem 5.4 Eq. (5.39)
  (`V2.tex:1165-1175`).
- `README.md#formalization-notes`, Items 1–4.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2601_00193

/-! ### 1. Periodic grid Poincaré-Sobolev counterexamples -/

/-- On any periodic spatial grid `ZMod M` (`[NeZero M]`) over an interval of length $L > 0$, the
constant grid function $w \equiv 1$ satisfies $|w|_1 = 0$, $\|w\|_\infty = 1$, and
$\|w\| = \sqrt{L}$, refuting the unpinned inequalities $\|w\|_\infty \le \frac{\sqrt{L}}{2}|w|_1$
and $\|w\| \le \frac{L}{\sqrt{6}}|w|_1$. -/
theorem counterexample_grid_poincare_sobolev {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] :
    let w : ZMod M → ℝ := fun _ ↦ 1
    gridH1Seminorm (spatialStep L M) w = 0 ∧
      gridMaxNorm w = 1 ∧
      gridL2Norm (spatialStep L M) w = Real.sqrt L ∧
      ¬ (gridMaxNorm w ≤ (Real.sqrt L / 2) * gridH1Seminorm (spatialStep L M) w) ∧
      ¬ (gridL2Norm (spatialStep L M) w ≤
          (L / Real.sqrt 6) * gridH1Seminorm (spatialStep L M) w) := by
  intro w
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hh1 : gridH1Seminorm (spatialStep L M) w = 0 := by
    simp [w, gridH1Seminorm_apply, gridH1Inner_apply, backwardDiffX_apply]
  have hmax : gridMaxNorm w = 1 := by
    refine le_antisymm ((gridMaxNorm_le_iff w).mpr fun _ ↦ by simp [w]) ?_
    simp [w]
  have hl2 : gridL2Norm (spatialStep L M) w = Real.sqrt L := by
    rw [gridL2Norm_apply, gridInner_apply, spatialStep_apply]
    simp only [w, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [div_mul_cancel₀ L hM]
  refine ⟨hh1, hmax, hl2, ?_, ?_⟩
  · rw [hh1, hmax, mul_zero]; norm_num
  · rw [hh1, hl2, mul_zero, not_le]; exact Real.sqrt_pos.mpr hL

private lemma const_grid_h1_eq_zero {L : ℝ} {M : ℕ} [NeZero M] (c : ℝ) :
    gridH1Seminorm (spatialStep L M) (fun _ : ZMod M ↦ c) = 0 := by
  simp [gridH1Seminorm_apply, gridH1Inner_apply, backwardDiffX_apply]

private lemma eq_cases_zmod2 (p : ZMod 2) : p = 0 ∨ p = 1 := by
  have hlt := ZMod.val_lt p
  rw [← ZMod.natCast_zmod_val p]
  rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h <;> simp [h]

/-- For every prescribed positive step-size threshold $\tau_{\max} > 0$, there exist a final time
$0 < T < \tau_{\max}$ and a smooth ($C^7$), spatially non-constant, $2$-periodic classical
solution $(u, w)$ of the homogeneous BBMB problem with $\mu = 1$, $\lambda = 1$, $L = 2$, and
$\phi(x) = \cos(2\pi x)$ such that on the grid $M = 2$, $N_c = 1$, $\beta_\tau = 1$, $a = 0$, the
constant pair $(u_{\mathrm{num}}, w_{\mathrm{num}}) = (1, 0)$ solves Steps I, II, and III, while
both the coarse-grid error $(e_c)^1$ and the fine-grid error $e^1$ have vanishing discrete $H^1$
seminorm and strictly positive discrete $L^2$ and maximum norms. -/
theorem counterexample_bbmb_error_poincare_sobolev {τ_max : ℝ} (hτ_max : 0 < τ_max) :
    let φ : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    ∃ T : ℝ, ∃ u w : ℝ × ℝ → ℝ,
      let u_num : ℕ → ZMod 2 → ℝ := fun _ _ ↦ 1
      let w_num : ℕ → ZMod 2 → ℝ := fun _ _ ↦ 0
      let ec₁ : ZMod 2 → ℝ :=
        fun p ↦ sampleSpaceTime 0 2 (coarseTimeStep T 1) 2 u 1 p - u_num 1 p
      let e₁ : ZMod 2 → ℝ :=
        fun p ↦ sampleSpaceTime 0 2 (fineTimeStep T 1 1) 2 u 1 p - u_num 1 p
      0 < T ∧ T < τ_max ∧
        ContDiff ℝ 7 u ∧ ContDiff ℝ ⊤ φ ∧ Function.Periodic φ 2 ∧
        (∃ x₁ x₂ : ℝ, u (x₁, 0) ≠ u (x₂, 0)) ∧
        IsBBMBSolution 1 1 2 T φ u ∧ IsBBMBSystemSolution 1 1 2 T φ u w ∧
        IsStep1Solution 1 1 0 2 T 2 1 φ u_num w_num ∧
        IsStep2Solution 2 2 1 1 u_num u_num w_num ∧
        IsStep3Solution 1 1 0 2 T 2 1 1 φ u_num w_num u_num w_num ∧
        e₁ = ec₁ ∧
        gridH1Seminorm (spatialStep 2 2) ec₁ = 0 ∧
        0 < gridL2Norm (spatialStep 2 2) ec₁ ∧
        0 < gridMaxNorm ec₁ ∧
        ¬ (gridL2Norm (spatialStep 2 2) ec₁ ≤
            (2 / Real.sqrt 6) * gridH1Seminorm (spatialStep 2 2) ec₁) ∧
        ¬ (gridMaxNorm ec₁ ≤ (Real.sqrt 2 / 2) * gridH1Seminorm (spatialStep 2 2) ec₁) ∧
        ¬ (gridL2Norm (spatialStep 2 2) e₁ ≤
            (2 / Real.sqrt 6) * gridH1Seminorm (spatialStep 2 2) e₁) ∧
        ¬ (gridMaxNorm e₁ ≤ (Real.sqrt 2 / 2) * gridH1Seminorm (spatialStep 2 2) e₁) := by
  intro φ
  obtain ⟨T₀, hT₀, u, hu7, hbbmb0, hsys0, hper1, hdt, hnc0⟩ :=
    exists_nonconstant_periodic_bbmbSolution (μ := 1) (lam := 1) (L := 2) zero_lt_one
      zero_lt_one zero_lt_two (m := 2) (by decide : 1 ≤ 2) 1
  have hφ_eq : (fun x : ℝ ↦ 1 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * x / 2)) = φ := by
    ext x; dsimp [φ]; ring_nf
  rw [hφ_eq] at hbbmb0 hsys0
  have hper_one : ∀ x t : ℝ, u (x + 1, t) = u (x, t) := fun x t ↦ by simpa using hper1 x t
  have hu20 : u (2, 0) = 1 := by
    rw [(isBBMBSolution_iff 1 1 2 T₀ φ u).mp hbbmb0 |>.2.2 2]
    dsimp [φ]
    rw [show 2 * Real.pi * 2 = ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  have hdt_ne : partialT u 2 0 ≠ 0 := by
    rw [hdt]; push_cast
    have hpos1 : 0 < (2 * Real.pi * 2 / 2) ^ 2 := by positivity
    have hpos2 : 0 < 1 + 1 * (2 * Real.pi * 2 / 2) ^ 2 := by positivity
    exact div_ne_zero (by linarith) hpos2.ne'
  have hexT : ∃ T : ℝ, 0 < T ∧ T ≤ T₀ ∧ T < τ_max ∧ u (2, T) ≠ 1 := by
    by_contra! hall
    let δ : ℝ := min T₀ (τ_max / 2)
    have hδ : 0 < δ := lt_min hT₀ (half_pos hτ_max)
    let g : ℝ → ℝ := fun t ↦ u (2, t)
    have hg_diff : DifferentiableAt ℝ g 0 :=
      (((hu7.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero) 0
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (g t - g 0)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hg_diff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt hx)
      simpa [zero_add] using hd
    have hev : (fun t : ℝ ↦ t⁻¹ • (g t - g 0)) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have ht_le : t ≤ T₀ := ht.2.le.trans (min_le_left _ _)
      have ht_lt : t < τ_max :=
        lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))
      simp [g, hall t ht.1 ht_le ht_lt, hu20]
    exact hdt_ne (by simpa [partialT_apply, g] using
      tendsto_nhds_unique hsl (tendsto_const_nhds.congr' hev.symm))
  obtain ⟨T, hT_pos, hT_le, hT_lt, hu2T⟩ := hexT
  refine ⟨T, u, fun xt ↦ partialXX u xt.1 xt.2, ?_⟩
  intro u_num w_num ec₁ e₁
  have hsub : Set.Icc 0 T ⊆ Set.Icc 0 T₀ := fun _ ht ↦ ⟨ht.1, ht.2.trans hT_le⟩
  have hbbmb : IsBBMBSolution 1 1 2 T φ u := by
    obtain ⟨h1, h2, h3⟩ := (isBBMBSolution_iff 1 1 2 T₀ φ u).mp hbbmb0
    exact (isBBMBSolution_iff 1 1 2 T φ u).mpr
      ⟨fun x t ht ↦ h1 x t (hsub ht), fun x t ht ↦ h2 x t (hsub ht), h3⟩
  have hsys : IsBBMBSystemSolution 1 1 2 T φ u (fun xt ↦ partialXX u xt.1 xt.2) := by
    obtain ⟨h1, h2, h3, h4⟩ :=
      (isBBMBSystemSolution_iff 1 1 2 T₀ φ u (fun xt ↦ partialXX u xt.1 xt.2)).mp hsys0
    exact (isBBMBSystemSolution_iff 1 1 2 T φ u _).mpr
      ⟨fun x t ht ↦ h1 x t (hsub ht), fun x t ht ↦ h2 x t (hsub ht),
        fun x t ht ↦ h3 x t (hsub ht), h4⟩
  have hφ_smooth : ContDiff ℝ ⊤ φ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hφ_per : Function.Periodic φ 2 := fun x ↦ by
    dsimp [φ]
    rw [show 2 * Real.pi * (x + 2) = 2 * Real.pi * x + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_nat_mul_two_pi]
  have h1v : (1 : ZMod 2).val = 1 := by decide
  have hφ_grid : ∀ p : ZMod 2, φ (spatialNode 0 2 2 p) = 1 := fun p ↦ by
    rcases eq_cases_zmod2 p with rfl | rfl
    · rw [spatialNode_apply, ZMod.val_zero]; norm_num [φ]
      rw [show 2 * Real.pi * 2 = ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_nat_mul_two_pi]
    · rw [spatialNode_apply, h1v]; norm_num [φ]
  have hstep1 : IsStep1Solution 1 1 0 2 T 2 1 φ u_num w_num := by
    rw [isStep1Solution_iff, isNCDSolution_iff]
    refine ⟨fun l _ p ↦ ?_, fun l _ p ↦ ?_, fun p ↦ (hφ_grid p).symm⟩
    · simp [u_num, w_num, ncdStepResidual_apply, timeDiff_apply, timeAvg_apply,
        advectionPsi_apply, centerDiffX_apply]
    · simp [u_num, w_num, secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
  have hstep2 : IsStep2Solution 2 2 1 1 u_num u_num w_num := by
    rw [isStep2Solution_iff]
    refine ⟨fun k _ p ↦ ?_, fun k _ p ↦ ?_⟩
    · simp [u_num, step2Interp_apply]
    · simp [u_num, w_num, secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
  have hstep3 : IsStep3Solution 1 1 0 2 T 2 1 1 φ u_num w_num u_num w_num := by
    rw [isStep3Solution_iff]
    refine ⟨fun k _ p ↦ ?_, fun k _ p ↦ ?_, fun p ↦ (hφ_grid p).symm⟩
    · simp [u_num, w_num, linearStepResidual_apply, timeDiff_apply, timeAvg_apply,
        advectionPsi_apply, centerDiffX_apply]
    · simp [u_num, w_num, secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
  have he_eq : e₁ = ec₁ := by
    ext p; simp [e₁, ec₁, fineTimeStep_apply, coarseTimeStep_apply]
  have hec_const : ec₁ = fun _ : ZMod 2 ↦ u (2, T) - 1 := by
    ext p; rcases eq_cases_zmod2 p with rfl | rfl
    · simp only [ec₁, sampleSpaceTime_apply, spatialNode_apply, ZMod.val_zero, timeNode_apply,
        coarseTimeStep_apply, u_num]
      norm_num
    · have h12 : u (1, T) = u (2, T) := by simpa [one_add_one_eq_two] using (hper_one 1 T).symm
      simp only [ec₁, sampleSpaceTime_apply, spatialNode_apply, h1v, timeNode_apply,
        coarseTimeStep_apply, u_num]
      norm_num; rw [h12]
  have hec_ne : ec₁ ≠ 0 := fun h0 ↦
    hu2T (sub_eq_zero.mp (congrFun (hec_const.symm.trans h0) 0))
  have hh1 : gridH1Seminorm (spatialStep 2 2) ec₁ = 0 := by
    rw [hec_const]; exact const_grid_h1_eq_zero (u (2, T) - 1)
  have hl2_pos : 0 < gridL2Norm (spatialStep 2 2) ec₁ :=
    lt_of_le_of_ne (gridL2Norm_nonneg _ ec₁) fun h0 ↦
      hec_ne ((gridL2Norm_eq_zero_iff (spatialStep_pos zero_lt_two 2) ec₁).mp h0.symm)
  have hmax_pos : 0 < gridMaxNorm ec₁ :=
    lt_of_le_of_ne (gridMaxNorm_nonneg ec₁) fun h0 ↦
      hec_ne ((gridMaxNorm_eq_zero_iff ec₁).mp h0.symm)
  have hnot_l2 : ¬ (gridL2Norm (spatialStep 2 2) ec₁ ≤
      (2 / Real.sqrt 6) * gridH1Seminorm (spatialStep 2 2) ec₁) := by
    rw [hh1, mul_zero, not_le]; exact hl2_pos
  have hnot_max : ¬ (gridMaxNorm ec₁ ≤
      (Real.sqrt 2 / 2) * gridH1Seminorm (spatialStep 2 2) ec₁) := by
    rw [hh1, mul_zero, not_le]; exact hmax_pos
  exact ⟨hT_pos, hT_lt, hu7, hφ_smooth, hφ_per, hnc0 one_ne_zero, hbbmb, hsys, hstep1,
    hstep2, hstep3, he_eq, hh1, hl2_pos, hmax_pos, hnot_l2, hnot_max,
    he_eq ▸ hnot_l2, he_eq ▸ hnot_max⟩

/-! ### 2. Compact Padé second-derivative regularity ($C^5$ vs $C^6$) -/

/-- Exact $C^5(\mathbb{R}) \setminus C^6(\mathbb{R})$ test function
$f(x) = x^4 |x| \sqrt{|x|} = |x|^{11/2}$ demonstrating that the fourth-order compact Padé
second-derivative approximation fails under $C^5$ regularity alone. -/
noncomputable def c5PadeCounterexample (x : ℝ) : ℝ :=
  x ^ 4 * |x| * Real.sqrt |x|

/-- Definitional unapplied formula for `c5PadeCounterexample`. -/
theorem c5PadeCounterexample_def :
    c5PadeCounterexample = fun x : ℝ ↦ x ^ 4 * |x| * Real.sqrt |x| := by rfl

/-- Pointwise evaluation formula for `c5PadeCounterexample`. -/
@[simp]
theorem c5PadeCounterexample_apply (x : ℝ) :
    c5PadeCounterexample x = x ^ 4 * |x| * Real.sqrt |x| := by rfl

private noncomputable def sgnSqrt (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

private noncomputable def absThreeHalves (x : ℝ) : ℝ :=
  |x| * Real.sqrt |x|

private lemma continuous_sgnSqrt : Continuous sgnSqrt := by
  refine continuous_if_le continuous_const continuous_id Real.continuous_sqrt.continuousOn
    ((Real.continuous_sqrt.comp continuous_neg).neg.continuousOn) ?_
  intro x hx; subst hx; simp

private lemma mul_sgnSqrt_eq (x : ℝ) : x * sgnSqrt x = absThreeHalves x := by
  dsimp [sgnSqrt, absThreeHalves]; split_ifs with hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx)]; ring

private lemma hasDerivAt_absThreeHalves_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt absThreeHalves ((3 / 2 : ℝ) * sgnSqrt x) x := by
  have hev : absThreeHalves =ᶠ[𝓝 x] fun y : ℝ ↦ y * Real.sqrt y := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    simp [absThreeHalves, abs_of_pos hy]
  have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hval : 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) = (3 / 2 : ℝ) * sgnSqrt x := by
    have hsr : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    dsimp [sgnSqrt]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.le))]
    field_simp [hsr]; linear_combination -hsq
  exact (hd.congr_deriv hval).congr_of_eventuallyEq hev

private lemma hasDerivAt_absThreeHalves (x : ℝ) :
    HasDerivAt absThreeHalves ((3 / 2 : ℝ) * sgnSqrt x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := hasDerivAt_absThreeHalves_pos (neg_pos.mpr hx)
    have hcomp := hpos.comp x (hasDerivAt_id x).neg
    have heq : absThreeHalves ∘ (fun y : ℝ ↦ -y) = absThreeHalves := by
      ext y; simp [absThreeHalves]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    dsimp [sgnSqrt]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (neg_nonneg.mpr hx.le))),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hx h))]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : sgnSqrt 0 = 0 := by simp [sgnSqrt]
    rw [h0, mul_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (absThreeHalves (0 + t) - absThreeHalves 0)) =ᶠ[𝓝[≠] 0]
        sgnSqrt := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      dsimp only [absThreeHalves, sgnSqrt]
      rw [zero_add, abs_zero, zero_mul, sub_zero, smul_eq_mul]
      split_ifs with hnonneg
      · have hpos : 0 < t := lt_of_le_of_ne hnonneg ht.symm
        rw [abs_of_pos hpos]; field_simp [ht]
      · have hneg : t < 0 := not_le.mp hnonneg
        rw [abs_of_neg hneg]; field_simp [ht]
    have hten : ContinuousAt sgnSqrt 0 := continuous_sgnSqrt.continuousAt
    rw [ContinuousAt, h0] at hten
    exact (hten.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · exact hasDerivAt_absThreeHalves_pos hx

private lemma hasDerivAt_pow_mul_absThreeHalves (m : ℕ) (hm : 1 ≤ m) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y ^ m * absThreeHalves y)
      ((c * ((m : ℝ) + 3 / 2)) * x ^ (m - 1) * absThreeHalves x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ c * y ^ m) (c * ((m : ℝ) * x ^ (m - 1))) x :=
    (hasDerivAt_pow m x).const_mul c
  refine (hpow.mul (hasDerivAt_absThreeHalves x)).congr_deriv ?_
  have hxm : x ^ m = x ^ (m - 1) * x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ]
  calc
    c * ((m : ℝ) * x ^ (m - 1)) * absThreeHalves x +
        c * x ^ m * ((3 / 2 : ℝ) * sgnSqrt x)
      = c * (m : ℝ) * x ^ (m - 1) * absThreeHalves x +
          c * (3 / 2 : ℝ) * x ^ (m - 1) * (x * sgnSqrt x) := by rw [hxm]; ring
    _ = (c * ((m : ℝ) + 3 / 2)) * x ^ (m - 1) * absThreeHalves x := by
          rw [mul_sgnSqrt_eq]; ring

private lemma contDiff_succ_of_hasDerivAt {n : ℕ} {g g' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg' : ContDiff ℝ n g') :
    ContDiff ℝ (n + 1 : ℕ) g := by
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
  rwa [show deriv g = g' from funext fun x ↦ (hd x).deriv]

/-- The function `c5PadeCounterexample` ($f(x) = |x|^{11/2}$) belongs to $C^5(\mathbb{R})$. -/
theorem contDiff_c5PadeCounterexample : ContDiff ℝ 5 c5PadeCounterexample := by
  let g₅ : ℝ → ℝ := fun x ↦ (10395 / 32 : ℝ) * sgnSqrt x
  let g₄ : ℝ → ℝ := fun x ↦ (3465 / 16 : ℝ) * absThreeHalves x
  let g₃ : ℝ → ℝ := fun x ↦ (693 / 8 : ℝ) * x ^ 1 * absThreeHalves x
  let g₂ : ℝ → ℝ := fun x ↦ (99 / 4 : ℝ) * x ^ 2 * absThreeHalves x
  let g₁ : ℝ → ℝ := fun x ↦ (11 / 2 : ℝ) * x ^ 3 * absThreeHalves x
  have hg₅ : ContDiff ℝ (0 : ℕ) g₅ :=
    contDiff_zero.mpr (continuous_const.mul continuous_sgnSqrt)
  have hg₄ : ContDiff ℝ (1 : ℕ) g₄ := contDiff_succ_of_hasDerivAt
    (fun x ↦ ((hasDerivAt_absThreeHalves x).const_mul (3465 / 16 : ℝ)).congr_deriv
      (by dsimp [g₅]; ring)) hg₅
  have hg₃ : ContDiff ℝ (2 : ℕ) g₃ := contDiff_succ_of_hasDerivAt
    (fun x ↦ (hasDerivAt_pow_mul_absThreeHalves 1 le_rfl (693 / 8) x).congr_deriv
      (by dsimp [g₄]; norm_num)) hg₄
  have hg₂ : ContDiff ℝ (3 : ℕ) g₂ := contDiff_succ_of_hasDerivAt
    (fun x ↦ (hasDerivAt_pow_mul_absThreeHalves 2 (by decide) (99 / 4) x).congr_deriv
      (by dsimp [g₃]; norm_num)) hg₃
  have hg₁ : ContDiff ℝ (4 : ℕ) g₁ := contDiff_succ_of_hasDerivAt
    (fun x ↦ (hasDerivAt_pow_mul_absThreeHalves 3 (by decide) (11 / 2) x).congr_deriv
      (by dsimp [g₂]; norm_num)) hg₂
  have hg₀ : ContDiff ℝ (5 : ℕ) (fun x : ℝ ↦ (1 : ℝ) * x ^ 4 * absThreeHalves x) :=
    contDiff_succ_of_hasDerivAt
      (fun x ↦ (hasDerivAt_pow_mul_absThreeHalves 4 (by decide) 1 x).congr_deriv
        (by dsimp [g₁]; norm_num)) hg₁
  have heq : (fun x : ℝ ↦ (1 : ℝ) * x ^ 4 * absThreeHalves x) = c5PadeCounterexample := by
    ext x; simp [c5PadeCounterexample_apply, absThreeHalves, mul_assoc]
  exact_mod_cast heq ▸ hg₀

/-- Explicit second derivative $f''(x) = \frac{99}{4} x^2 |x| \sqrt{|x|}$ of
`c5PadeCounterexample`. -/
theorem iteratedDeriv_two_c5PadeCounterexample (x : ℝ) :
    iteratedDeriv 2 c5PadeCounterexample x = (99 / 4 : ℝ) * x ^ 2 * |x| * Real.sqrt |x| := by
  have hd₁ : deriv c5PadeCounterexample =
      fun y : ℝ ↦ (11 / 2 : ℝ) * y ^ 3 * absThreeHalves y := by
    ext y
    have heq : c5PadeCounterexample = fun z : ℝ ↦ (1 : ℝ) * z ^ 4 * absThreeHalves z := by
      ext z; simp [c5PadeCounterexample_apply, absThreeHalves, mul_assoc]
    rw [heq]
    exact ((hasDerivAt_pow_mul_absThreeHalves 4 (by decide) 1 y).congr_deriv
      (by norm_num)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd₁]
  exact ((hasDerivAt_pow_mul_absThreeHalves 3 (by decide) (11 / 2) x).congr_deriv
    (by simp [absThreeHalves]; ring)).deriv

/-- At $x_0 = 0$, the compact Padé second-derivative stencil applied to `c5PadeCounterexample`
has exact truncation error $\frac{17}{8} h^{7/2} = \frac{17}{8} h^3 \sqrt{h}$ for every $h > 0$.
-/
theorem abs_padeError_c5PadeCounterexample {h : ℝ} (hh : 0 < h) :
    |iteratedDeriv 2 c5PadeCounterexample 0 -
        ((c5PadeCounterexample h - 2 * c5PadeCounterexample 0 + c5PadeCounterexample (-h)) /
            h ^ 2 -
          (h ^ 2 / 12) *
            ((iteratedDeriv 2 c5PadeCounterexample h -
                2 * iteratedDeriv 2 c5PadeCounterexample 0 +
                iteratedDeriv 2 c5PadeCounterexample (-h)) / h ^ 2))| =
      (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h := by
  have hh_ne : h ≠ 0 := hh.ne'
  rw [iteratedDeriv_two_c5PadeCounterexample 0, iteratedDeriv_two_c5PadeCounterexample h,
    iteratedDeriv_two_c5PadeCounterexample (-h)]
  simp only [c5PadeCounterexample_apply, abs_zero, Real.sqrt_zero, mul_zero, abs_neg,
    abs_of_pos hh, neg_sq]
  have h4 : (-h) ^ 4 = h ^ 4 := by ring
  rw [h4]
  have hval : 0 - ((h ^ 4 * h * Real.sqrt h - 0 + h ^ 4 * h * Real.sqrt h) / h ^ 2 -
      (h ^ 2 / 12) * ((99 / 4 * h ^ 2 * h * Real.sqrt h - 0 +
        99 / 4 * h ^ 2 * h * Real.sqrt h) / h ^ 2)) =
      (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h := by
    field_simp [hh_ne]; ring
  rw [hval, abs_of_pos (by positivity)]

private lemma not_seven_halves_le_four {C : ℝ} :
    ¬ ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h ≤ C * h ^ 4 := by
  rintro ⟨δ, hδ, hbd⟩
  let h : ℝ := min (δ / 2) (1 / (|C| + 1) ^ 2)
  have hden : 0 < |C| + 1 := by positivity
  have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
  have hh_lt : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hh_le : h ≤ 1 / (|C| + 1) ^ 2 := min_le_right _ _
  have hsr : Real.sqrt h ≤ 1 / (|C| + 1) := by
    have h1 := Real.sqrt_le_sqrt hh_le
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hden.le] at h1
  have h1 := hbd h hh_pos hh_lt
  have h2 : C * h ^ 4 ≤ |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h := by
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
    calc
      C * h ^ 4 ≤ |C| * h ^ 4 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * (h ^ 3 * (Real.sqrt h * Real.sqrt h)) := by rw [hsq]; ring
      _ = |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h := by ring
  have h3 : |C| * Real.sqrt h ≤ |C| / (|C| + 1) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsr (abs_nonneg C)
  have h4 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  have hprod_pos : 0 < h ^ 3 * Real.sqrt h := by positivity
  have h5 : |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h ≤ 1 * (h ^ 3 * Real.sqrt h) := by
    have := mul_le_mul_of_nonneg_right (h3.trans h4) hprod_pos.le
    linarith [show |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h =
      (|C| * Real.sqrt h) * (h ^ 3 * Real.sqrt h) by ring]
  linarith

/-- Although `c5PadeCounterexample` is $C^5$ on $\mathbb{R}$, its compact Padé second-derivative
truncation error at $x_0 = 0$ is $\frac{17}{8} h^3 \sqrt{h}$ for $h > 0$, which fails to be
$\mathcal{O}(h^4)$ as $h \to 0^+$. -/
theorem counterexample_secondDerivPade_not_isBigO :
    ContDiff ℝ 5 c5PadeCounterexample ∧
      ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun h : ℝ ↦ (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h) (fun h : ℝ ↦ h ^ 4) ∧
      ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun h : ℝ ↦
          iteratedDeriv 2 c5PadeCounterexample 0 -
            ((c5PadeCounterexample (0 + h) - 2 * c5PadeCounterexample 0 +
                c5PadeCounterexample (0 - h)) / h ^ 2 -
              (h ^ 2 / 12) *
                ((iteratedDeriv 2 c5PadeCounterexample (0 + h) -
                    2 * iteratedDeriv 2 c5PadeCounterexample 0 +
                    iteratedDeriv 2 c5PadeCounterexample (0 - h)) / h ^ 2)))
        (fun h : ℝ ↦ h ^ 4) := by
  have hnot_aux : ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun h : ℝ ↦ (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h) (fun h : ℝ ↦ h ^ 4) := by
    intro hbig
    obtain ⟨C, hC⟩ := hbig.bound
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
    obtain ⟨δ, hδ, hball⟩ := hC
    refine not_seven_halves_le_four (C := C) ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
    have hmem : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hhδ
    have hb := hball hmem hh0
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)] at hb
  refine ⟨contDiff_c5PadeCounterexample, hnot_aux, fun hbig ↦ hnot_aux ?_⟩
  obtain ⟨C, hC⟩ := hbig.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with h hh (hh0 : 0 < h)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [Real.norm_eq_abs, zero_add, zero_sub, abs_padeError_c5PadeCounterexample hh0] at hh
  exact hh

private noncomputable def c5PeriodicBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 2 / 3, by norm_num, by norm_num⟩

private noncomputable def c5LocalCut (x : ℝ) : ℝ :=
  c5PeriodicBump x * c5PadeCounterexample x

private noncomputable def c5PeriodicCounterexample (x : ℝ) : ℝ :=
  c5LocalCut (x - 2 * (Int.floor ((x + 1) / 2) : ℝ))

private lemma c5LocalCut_contDiff : ContDiff ℝ 5 c5LocalCut :=
  ((c5PeriodicBump.contDiff (n := 5)).mul contDiff_c5PadeCounterexample)

private lemma c5LocalCut_eq_zero_of_ge {y : ℝ} (hy : 2 / 3 ≤ |y|) : c5LocalCut y = 0 := by
  have hsupp : y ∉ Function.support c5PeriodicBump := by
    rw [c5PeriodicBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact not_lt.mpr hy
  simp [c5LocalCut, Function.notMem_support.mp hsupp]

private lemma periodic_c5PeriodicCounterexample :
    Function.Periodic c5PeriodicCounterexample 2 := by
  intro x; dsimp [c5PeriodicCounterexample]
  have hfl : Int.floor ((x + 2 + 1) / 2) = Int.floor ((x + 1) / 2) + 1 := by
    rw [show (x + 2 + 1) / 2 = (x + 1) / 2 + 1 by ring, Int.floor_add_one]
  rw [hfl]; push_cast; congr 1; ring

private lemma contDiff_c5PeriodicCounterexample : ContDiff ℝ 5 c5PeriodicCounterexample := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  let k₀ : ℤ := Int.floor ((x₀ + 1) / 2)
  let r₀ : ℝ := x₀ - 2 * (k₀ : ℝ)
  have hk_le : (k₀ : ℝ) ≤ (x₀ + 1) / 2 := Int.floor_le ((x₀ + 1) / 2)
  have hk_lt : (x₀ + 1) / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one ((x₀ + 1) / 2)
  by_cases hr : |r₀| < 5 / 6
  · obtain ⟨hr1, hr2⟩ := abs_lt.mp hr
    have hx₀_mem : x₀ ∈ Set.Ioo (2 * (k₀ : ℝ) - 5 / 6) (2 * (k₀ : ℝ) + 5 / 6) :=
      ⟨by dsimp [r₀] at hr1; linarith, by dsimp [r₀] at hr2; linarith⟩
    have hev : c5PeriodicCounterexample =ᶠ[𝓝 x₀] fun x ↦ c5LocalCut (x - 2 * (k₀ : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with x hx
      have hfl : Int.floor ((x + 1) / 2) = k₀ :=
        Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [c5PeriodicCounterexample, hfl]
    have hshift : ContDiff ℝ 5 (fun x : ℝ ↦ c5LocalCut (x - 2 * (k₀ : ℝ))) :=
      c5LocalCut_contDiff.comp (contDiff_id.sub contDiff_const)
    exact hshift.contDiffAt.congr_of_eventuallyEq hev
  · have hr_ge : 5 / 6 ≤ |r₀| := not_lt.mp hr
    have hev : c5PeriodicCounterexample =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 12)] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      let k : ℤ := Int.floor ((x + 1) / 2)
      let m : ℤ := k₀ - k
      have hm_ge : 5 / 6 ≤ |r₀ + 2 * (m : ℝ)| := by
        by_cases hm0 : m = 0
        · simpa [hm0] using hr_ge
        · have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
            exact_mod_cast Int.one_le_abs hm0
          have hr_le : |r₀| ≤ 1 := abs_le.mpr ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
          have htri := abs_sub_abs_le_abs_sub (2 * (m : ℝ)) (-r₀)
          rw [abs_neg, abs_mul, abs_of_pos zero_lt_two, sub_neg_eq_add, add_comm] at htri
          linarith
      have hrem : 2 / 3 ≤ |x - 2 * (k : ℝ)| := by
        have hdecomp : x - 2 * (k : ℝ) = (r₀ + 2 * (m : ℝ)) + (x - x₀) := by
          dsimp [r₀, m]; push_cast; ring
        have htri := abs_sub_abs_le_abs_sub (r₀ + 2 * (m : ℝ)) (-(x - x₀))
        rw [abs_neg, sub_neg_eq_add, ← hdecomp] at htri
        linarith
      exact c5LocalCut_eq_zero_of_ge hrem
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma c5PeriodicCounterexample_eq_on_ball {x : ℝ} (hx : |x| ≤ 1 / 2) :
    c5PeriodicCounterexample x = c5PadeCounterexample x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hfl : Int.floor ((x + 1) / 2) = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hb : c5PeriodicBump x = 1 :=
    c5PeriodicBump.one_of_mem_closedBall (by simpa [Real.dist_eq, c5PeriodicBump] using hx)
  simp [c5PeriodicCounterexample, c5LocalCut, hfl, hb]

private lemma c5_grid_pade_eq (M : ℕ) [NeZero M] (hM5 : 5 ≤ M) :
    let h := spatialStep 2 M
    let F := sampleSpatial (-2) 2 M c5PeriodicCounterexample
    let F_hat := sampleSpatial (-2) 2 M (iteratedDeriv 2 c5PeriodicCounterexample)
    |iteratedDeriv 2 c5PeriodicCounterexample (spatialNode (-2) 2 M 0) -
        (secondDiffX h F 0 - (h ^ 2 / 12) * secondDiffX h F_hat 0)| =
      (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h := by
  intro h F F_hat
  have hf2_eq : ∀ y ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      iteratedDeriv 2 c5PeriodicCounterexample y = iteratedDeriv 2 c5PadeCounterexample y := by
    intro y hy
    have hev : c5PeriodicCounterexample =ᶠ[𝓝 y] c5PadeCounterexample := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact c5PeriodicCounterexample_eq_on_ball (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
    exact hev.iteratedDeriv_eq 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hh_pos : 0 < h := spatialStep_pos zero_lt_two M
  have hh_le : h ≤ 2 / 5 := by
    rw [show h = 2 / (M : ℝ) from spatialStep_apply 2 M]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM5)
  have hx0 : spatialNode (-2) 2 M 0 = 0 := by
    rw [spatialNode_apply]; simp only [ZMod.val_zero, ↓reduceIte]
    field_simp [hM_ne]; ring
  have hper2 : Function.Periodic (iteratedDeriv 2 c5PeriodicCounterexample) 2 := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      ← deriv_comp_add_const (deriv c5PeriodicCounterexample) 2 x]
    have hd_per : (fun y ↦ deriv c5PeriodicCounterexample (y + 2)) =
        deriv c5PeriodicCounterexample := by
      ext y; rw [← deriv_comp_add_const c5PeriodicCounterexample 2 y,
        funext periodic_c5PeriodicCounterexample]
    rw [hd_per]
  have hFp : F (0 + 1) = c5PadeCounterexample h := by
    dsimp [F]
    rw [sampleSpatial_apply, periodic_eval_spatialNode_add_one periodic_c5PeriodicCounterexample,
      hx0, zero_add]
    exact c5PeriodicCounterexample_eq_on_ball (by rw [abs_of_pos hh_pos]; linarith)
  have hFm : F (0 - 1) = c5PadeCounterexample (-h) := by
    dsimp [F]
    rw [sampleSpatial_apply, periodic_eval_spatialNode_sub_one periodic_c5PeriodicCounterexample,
      hx0, zero_sub]
    exact c5PeriodicCounterexample_eq_on_ball (by rw [abs_neg, abs_of_pos hh_pos]; linarith)
  have hF0 : F 0 = c5PadeCounterexample 0 := by
    dsimp [F]
    rw [sampleSpatial_apply, hx0]
    exact c5PeriodicCounterexample_eq_on_ball (by norm_num)
  have hFhp : F_hat (0 + 1) = iteratedDeriv 2 c5PadeCounterexample h := by
    dsimp [F_hat]
    rw [sampleSpatial_apply, periodic_eval_spatialNode_add_one hper2, hx0, zero_add]
    exact hf2_eq h ⟨by linarith, by linarith⟩
  have hFhm : F_hat (0 - 1) = iteratedDeriv 2 c5PadeCounterexample (-h) := by
    dsimp [F_hat]
    rw [sampleSpatial_apply, periodic_eval_spatialNode_sub_one hper2, hx0, zero_sub]
    exact hf2_eq (-h) ⟨by linarith, by linarith⟩
  have hFh0 : F_hat 0 = iteratedDeriv 2 c5PadeCounterexample 0 := by
    dsimp [F_hat]
    rw [sampleSpatial_apply, hx0]; exact hf2_eq 0 ⟨by norm_num, by norm_num⟩
  rw [hx0, hf2_eq 0 ⟨by norm_num, by norm_num⟩, secondDiffX_eq_threePoint h F 0,
    secondDiffX_eq_threePoint h F_hat 0, hFp, hFm, hF0, hFhp, hFhm, hFh0]
  exact abs_padeError_c5PadeCounterexample hh_pos

/-- Periodic-grid counterexample on `ZMod M`: there exists a $2$-periodic function
$f \in C^5(\mathbb{R})$ such that at the grid node $x_0 = 0$ (`0 : ZMod M` on $(-2, 0]$), the
compact Padé second-derivative stencil has exact error $\frac{17}{8} h^3 \sqrt{h}$ for every
$M \ge 5$, so no uniform $C h^4$ bound holds across $M \ge 5$. -/
theorem counterexample_secondDerivPade_grid :
    ∃ f : ℝ → ℝ, ContDiff ℝ 5 f ∧ Function.Periodic f 2 ∧
      (∀ M : ℕ, [NeZero M] → 5 ≤ M →
        let h := spatialStep 2 M
        let F := sampleSpatial (-2) 2 M f
        let F_hat := sampleSpatial (-2) 2 M (iteratedDeriv 2 f)
        |iteratedDeriv 2 f (spatialNode (-2) 2 M 0) -
            (secondDiffX h F 0 - (h ^ 2 / 12) * secondDiffX h F_hat 0)| =
          (17 / 8 : ℝ) * h ^ 3 * Real.sqrt h) ∧
      ¬ ∃ C : ℝ, ∀ M : ℕ, [NeZero M] → 5 ≤ M →
        let h := spatialStep 2 M
        let F := sampleSpatial (-2) 2 M f
        let F_hat := sampleSpatial (-2) 2 M (iteratedDeriv 2 f)
        |iteratedDeriv 2 f (spatialNode (-2) 2 M 0) -
            (secondDiffX h F 0 - (h ^ 2 / 12) * secondDiffX h F_hat 0)| ≤ C * h ^ 4 := by
  refine ⟨c5PeriodicCounterexample, contDiff_c5PeriodicCounterexample,
    periodic_c5PeriodicCounterexample, c5_grid_pade_eq, ?_⟩
  rintro ⟨C, hC⟩
  let M : ℕ := max 5 (Nat.ceil (2 * (|C| + 1) ^ 2) + 1)
  have hM5 : 5 ≤ M := le_max_left _ _
  let instM : NeZero M := ⟨by omega⟩
  have hbd := @hC M instM hM5
  dsimp only at hbd
  rw [c5_grid_pade_eq M hM5] at hbd
  set h := spatialStep 2 M
  have hden : 0 < |C| + 1 := by positivity
  have hM_gt : 2 * (|C| + 1) ^ 2 < (M : ℝ) := by
    have hle_ceil : 2 * (|C| + 1) ^ 2 ≤ (Nat.ceil (2 * (|C| + 1) ^ 2) : ℝ) := Nat.le_ceil _
    have hlt_M : (Nat.ceil (2 * (|C| + 1) ^ 2) + 1 : ℕ) ≤ M := le_max_right _ _
    have hcast : ((Nat.ceil (2 * (|C| + 1) ^ 2) : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hlt_M
    linarith
  have hh_pos : 0 < h := spatialStep_pos zero_lt_two M
  have hh_lt : h < 1 / (|C| + 1) ^ 2 := by
    rw [show h = 2 / (M : ℝ) from spatialStep_apply 2 M, div_lt_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  have hsr : Real.sqrt h ≤ 1 / (|C| + 1) := by
    have h1 := Real.sqrt_le_sqrt hh_lt.le
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hden.le] at h1
  have h2 : C * h ^ 4 ≤ |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h := by
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
    calc
      C * h ^ 4 ≤ |C| * h ^ 4 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * (h ^ 3 * (Real.sqrt h * Real.sqrt h)) := by rw [hsq]; ring
      _ = |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h := by ring
  have h3 : |C| * Real.sqrt h ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsr (abs_nonneg C)
    have hdiv : |C| * (1 / (|C| + 1)) ≤ 1 := by
      rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) hden.le
    exact hmul.trans hdiv
  have hprod_pos : 0 < h ^ 3 * Real.sqrt h := by positivity
  have h4 : |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h ≤ 1 * (h ^ 3 * Real.sqrt h) := by
    have := mul_le_mul_of_nonneg_right h3 hprod_pos.le
    linarith [show |C| * (h ^ 3 * Real.sqrt h) * Real.sqrt h =
      (|C| * Real.sqrt h) * (h ^ 3 * Real.sqrt h) by ring]
  linarith

/-! ### 3. Fine-grid discrete energy summation index counterexample -/

private lemma eq_cases_zmod4 (p : ZMod 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  have hlt := ZMod.val_lt p
  rw [← ZMod.natCast_zmod_val p]
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3) with
    h | h | h | h <;> simp [h]

private lemma sum_zmod4 (f : ZMod 4 → ℝ) :
    ∑ p : ZMod 4, f p = f 0 + f 1 + f 2 + f 3 := by
  have heq : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private noncomputable def modeZ (p : ZMod 4) : ℝ :=
  if p.val = 0 ∨ p.val = 2 then 1 else -1

private lemma zmod4_vals :
    (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧ (2 : ZMod 4).val = 2 ∧
      (3 : ZMod 4).val = 3 ∧ ((0 : ZMod 4) + 1) = 1 ∧ ((0 : ZMod 4) - 1) = 3 ∧
      ((1 : ZMod 4) + 1) = 2 ∧ ((1 : ZMod 4) - 1) = 0 ∧ ((2 : ZMod 4) + 1) = 3 ∧
      ((2 : ZMod 4) - 1) = 1 ∧ ((3 : ZMod 4) + 1) = 0 ∧ ((3 : ZMod 4) - 1) = 2 := by
  decide

private lemma modeZ_eval :
    modeZ 0 = 1 ∧ modeZ 1 = -1 ∧ modeZ 2 = 1 ∧ modeZ 3 = -1 := by
  simp [modeZ, zmod4_vals]

private lemma cos_spatialNode_four (p : ZMod 4) :
    Real.cos (Real.pi * spatialNode 0 4 4 p) = modeZ p := by
  rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl
  · rw [spatialNode_apply, zmod4_vals.1]; norm_num [modeZ_eval.1]
    rw [show Real.pi * 4 = ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  · rw [spatialNode_apply, zmod4_vals.2.1]; norm_num [modeZ_eval.2.1]
  · rw [spatialNode_apply, zmod4_vals.2.2.1]; norm_num [modeZ_eval.2.2.1]
    rw [mul_comm, Real.cos_two_pi]
  · rw [spatialNode_apply, zmod4_vals.2.2.2.1]; norm_num [modeZ_eval.2.2.2]
    rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]

private lemma modeZ_centerDiff (c : ℝ) (p : ZMod 4) :
    centerDiffX 1 (fun q ↦ c * modeZ q) p = 0 := by
  rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
    simp only [centerDiffX_apply, zmod4_vals, modeZ_eval] <;> ring

private lemma modeZ_advectionPsi (c₁ c₂ : ℝ) (p : ZMod 4) :
    advectionPsi 1 (fun q ↦ c₁ * modeZ q) (fun q ↦ c₂ * modeZ q) p = 0 := by
  rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
    simp only [advectionPsi_apply, centerDiffX_apply, zmod4_vals, modeZ_eval] <;> ring

private lemma modeZ_secondDiff (c : ℝ) (p : ZMod 4) :
    secondDiffX 1 (fun q ↦ c * modeZ q) p = -4 * c * modeZ p := by
  rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
    simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply, zmod4_vals,
      modeZ_eval] <;> ring

private lemma modeZ_norms_sq (c : ℝ) :
    gridL2Norm 1 (fun q : ZMod 4 ↦ c * modeZ q) ^ 2 = 4 * c ^ 2 ∧
      gridH1Seminorm 1 (fun q : ZMod 4 ↦ c * modeZ q) ^ 2 = 16 * c ^ 2 := by
  rw [gridL2Norm_sq zero_le_one, gridH1Seminorm_sq zero_le_one, gridInner_apply,
    gridH1Inner_apply, sum_zmod4, sum_zmod4]
  simp only [backwardDiffX_apply, zmod4_vals, modeZ_eval]
  constructor <;> ring

/-- On $M = 4$, $L = 4$, $T = 1$, $a = 0$, $\mu = 1$, $\lambda = 1$, $N_c = 1$, $\beta_\tau = 2$
with smooth $4$-periodic initial datum $\phi(x) = \cos(\pi x)$, there exists an explicit solution
$(u_c, w_c, u_f, w_f, u, w)$ of Steps I, II, and III for which the discrete energy `fineEnergy`
satisfies $E^2 = E^0$, whereas the literal printed expression `fineEnergyLiteral` (with summand
$|u^{k-1/2}|_1^2$ inside $\sum_{n=1}^k$) satisfies $E_{\mathrm{lit}}^2 \ne E_{\mathrm{lit}}^0$. -/
theorem counterexample_fineEnergyLiteral_not_conserved :
    let φ : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x)
    ∃ u_c w_c u_f w_f u w : ℕ → ZMod 4 → ℝ,
      ContDiff ℝ ⊤ φ ∧ Function.Periodic φ 4 ∧
        IsStep1Solution 1 1 0 4 1 4 1 φ u_c w_c ∧
        IsStep2Solution 4 4 1 2 u_c u_f w_f ∧
        IsStep3Solution 1 1 0 4 1 4 1 2 φ u_f w_f u w ∧
        fineEnergy 1 1 4 1 1 2 u w 2 = fineEnergy 1 1 4 1 1 2 u w 0 ∧
        fineEnergyLiteral 1 1 4 1 1 2 u w 2 ≠ fineEnergyLiteral 1 1 4 1 1 2 u w 0 := by
  intro φ
  let rc : ℕ → ℝ := fun q ↦ if q = 0 then 1 else 2 / 5
  let rf : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 11 / 17 else 121 / 289
  let u_c : ℕ → ZMod 4 → ℝ := fun q p ↦ rc q * modeZ p
  let w_c : ℕ → ZMod 4 → ℝ := fun q p ↦ (-6 * rc q) * modeZ p
  let u_f : ℕ → ZMod 4 → ℝ := step2Interp 2 u_c
  let rf_interp : ℕ → ℝ := fun k ↦
    (1 - ((k % 2 : ℕ) : ℝ) / 2) * rc (k / 2) + (((k % 2 : ℕ) : ℝ) / 2) * rc (k / 2 + 1)
  let w_f : ℕ → ZMod 4 → ℝ := fun k p ↦ (-6 * rf_interp k) * modeZ p
  let u : ℕ → ZMod 4 → ℝ := fun k p ↦ rf k * modeZ p
  let w : ℕ → ZMod 4 → ℝ := fun k p ↦ (-6 * rf k) * modeZ p
  have huf_eq : ∀ k : ℕ, u_f k = fun p ↦ rf_interp k * modeZ p := fun k ↦ by
    ext p; simp [u_f, rf_interp, u_c, step2Interp_apply]; ring
  have hφ_smooth : ContDiff ℝ ⊤ φ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hφ_per : Function.Periodic φ 4 := fun x ↦ by
    dsimp [φ]
    rw [show Real.pi * (x + 4) = Real.pi * x + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hh1 : spatialStep 4 4 = 1 := by simp [spatialStep_apply]
  have hτc : coarseTimeStep 1 1 = 1 := by simp [coarseTimeStep_apply]
  have hτf : fineTimeStep 1 1 2 = 1 / 2 := by norm_num [fineTimeStep_apply]
  have hpade_z : ∀ c : ℝ, ∀ p : ZMod 4, (-6 * c) * modeZ p =
      secondDiffX 1 (fun q ↦ c * modeZ q) p -
        (1 ^ 2 / 12 : ℝ) * secondDiffX 1 (fun q ↦ (-6 * c) * modeZ q) p := fun c p ↦ by
    rw [modeZ_secondDiff, modeZ_secondDiff]; ring
  have hstep1 : IsStep1Solution 1 1 0 4 1 4 1 φ u_c w_c := by
    rw [isStep1Solution_iff, isNCDSolution_iff, hh1, hτc]
    refine ⟨fun l hl p ↦ ?_, fun l _ p ↦ hpade_z (rc l) p, fun p ↦ ?_⟩
    · have hl1 : l = 1 := by rw [Finset.mem_Icc] at hl; omega
      subst hl1
      have havg_u : timeAvg u_c 1 = fun q ↦ (7 / 10 : ℝ) * modeZ q := by
        ext q; simp [timeAvg_apply, u_c, rc]; ring
      have havg_w : timeAvg w_c 1 = fun q ↦ (-21 / 5 : ℝ) * modeZ q := by
        ext q; simp [timeAvg_apply, w_c, rc]; ring
      rw [ncdStepResidual_apply, havg_u, havg_w, modeZ_advectionPsi, modeZ_advectionPsi,
        modeZ_centerDiff, modeZ_centerDiff]
      simp [timeDiff_apply, u_c, w_c, rc]; ring
    · simp only [u_c, rc, ↓reduceIte, one_mul, φ, cos_spatialNode_four]
  have hstep2 : IsStep2Solution 4 4 1 2 u_c u_f w_f := by
    rw [isStep2Solution_iff, hh1]
    exact ⟨fun _ _ _ ↦ rfl, fun k _ p ↦ by rw [huf_eq k]; exact hpade_z (rf_interp k) p⟩
  have hstep3 : IsStep3Solution 1 1 0 4 1 4 1 2 φ u_f w_f u w := by
    rw [isStep3Solution_iff, hh1, hτf]
    refine ⟨fun k hk p ↦ ?_, fun k _ p ↦ hpade_z (rf k) p, fun p ↦ ?_⟩
    · rw [fineGridCount_apply, Finset.mem_Icc] at hk
      have hk_cases : k = 1 ∨ k = 2 := by omega
      have havg_uf : timeAvg u_f k =
          fun q ↦ ((1 / 2 : ℝ) * (rf_interp k + rf_interp (k - 1))) * modeZ q := by
        ext q; rw [timeAvg_apply, huf_eq k, huf_eq (k - 1)]; ring
      have havg_wf : timeAvg w_f k =
          fun q ↦ (-3 * (rf_interp k + rf_interp (k - 1))) * modeZ q := by
        ext q; simp [timeAvg_apply, w_f]; ring
      have havg_u : timeAvg u k = fun q ↦ ((1 / 2 : ℝ) * (rf k + rf (k - 1))) * modeZ q := by
        ext q; simp [timeAvg_apply, u]; ring
      have havg_w : timeAvg w k = fun q ↦ (-3 * (rf k + rf (k - 1))) * modeZ q := by
        ext q; simp [timeAvg_apply, w]; ring
      rw [linearStepResidual_apply, havg_uf, havg_wf, havg_u, havg_w, modeZ_advectionPsi,
        modeZ_advectionPsi, modeZ_centerDiff, modeZ_centerDiff]
      rcases hk_cases with rfl | rfl <;> simp [timeDiff_apply, u, w, rf] <;> ring
    · simp only [u, rf, ↓reduceIte, one_mul, φ, cos_spatialNode_four]
  have hslice : ∀ c : ℝ,
      compactSliceEnergy 1 (fun q ↦ c * modeZ q) (fun q ↦ (-6 * c) * modeZ q) = 24 * c ^ 2 := by
    intro c
    rw [compactSliceEnergy_apply, (modeZ_norms_sq c).2, (modeZ_norms_sq (-6 * c)).1,
      (modeZ_norms_sq (-6 * c)).2]
    ring
  have havg1_u : timeAvg u 1 = fun q ↦ (14 / 17 : ℝ) * modeZ q := by
    ext q; simp [timeAvg_apply, u, rf]; ring
  have havg1_w : timeAvg w 1 = fun q ↦ (-6 * (14 / 17 : ℝ)) * modeZ q := by
    ext q; simp [timeAvg_apply, w, rf]; ring
  have havg2_u : timeAvg u 2 = fun q ↦ (154 / 289 : ℝ) * modeZ q := by
    ext q; simp [timeAvg_apply, u, rf]; ring
  have havg2_w : timeAvg w 2 = fun q ↦ (-6 * (154 / 289 : ℝ)) * modeZ q := by
    ext q; simp [timeAvg_apply, w, rf]; ring
  have hu0 : u 0 = fun q ↦ (1 : ℝ) * modeZ q := by ext q; simp [u, rf]
  have hw0 : w 0 = fun q ↦ (-6 * (1 : ℝ)) * modeZ q := by ext q; simp [w, rf]
  have hu2 : u 2 = fun q ↦ (121 / 289 : ℝ) * modeZ q := by ext q; simp [u, rf]
  have hw2 : w 2 = fun q ↦ (-6 * (121 / 289 : ℝ)) * modeZ q := by ext q; simp [w, rf]
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have he_eq : fineEnergy 1 1 4 1 1 2 u w 2 = fineEnergy 1 1 4 1 1 2 u w 0 := by
    rw [fineEnergy_apply, fineEnergy_apply, hh1, hτf, hIcc2, Finset.sum_pair (by decide),
      show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.sum_empty,
      hu0, hw0, hu2, hw2, havg1_u, havg1_w, havg2_u, havg2_w,
      (modeZ_norms_sq 1).1, (modeZ_norms_sq (121 / 289)).1,
      hslice 1, hslice (121 / 289), hslice (14 / 17), hslice (154 / 289)]
    norm_num
  have hlit_ne : fineEnergyLiteral 1 1 4 1 1 2 u w 2 ≠ fineEnergyLiteral 1 1 4 1 1 2 u w 0 := by
    rw [fineEnergyLiteral_apply, fineEnergyLiteral_apply, hh1, hτf, hIcc2,
      Finset.sum_pair (by decide), show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide,
      Finset.sum_empty, hu0, hw0, hu2, hw2, havg1_w, havg2_u, havg2_w,
      (modeZ_norms_sq 1).1, (modeZ_norms_sq (121 / 289)).1, hslice 1, hslice (121 / 289),
      (modeZ_norms_sq (154 / 289)).2, (modeZ_norms_sq (-6 * (14 / 17 : ℝ))).1,
      (modeZ_norms_sq (-6 * (14 / 17 : ℝ))).2, (modeZ_norms_sq (-6 * (154 / 289 : ℝ))).1,
      (modeZ_norms_sq (-6 * (154 / 289 : ℝ))).2]
    norm_num
  exact ⟨u_c, w_c, u_f, w_f, u, w, hφ_smooth, hφ_per, hstep1, hstep2, hstep3, he_eq, hlit_ne⟩

/-! ### 4. Step I unconditional uniqueness and perturbation stability counterexample -/

private noncomputable def modeC (p : ZMod 4) : ℝ :=
  if p.val = 0 then 1 else if p.val = 2 then -1 else 0

private noncomputable def modeS (p : ZMod 4) : ℝ :=
  if p.val = 1 then 1 else if p.val = 3 then -1 else 0

private lemma modeC_eval :
    modeC 0 = 1 ∧ modeC 1 = 0 ∧ modeC 2 = -1 ∧ modeC 3 = 0 := by
  simp [modeC, zmod4_vals]

private lemma modeS_eval :
    modeS 0 = 0 ∧ modeS 1 = 1 ∧ modeS 2 = 0 ∧ modeS 3 = -1 := by
  simp [modeS, zmod4_vals]

private noncomputable def pitchV1 (p : ZMod 4) : ℝ :=
  -(3095 / 99 : ℝ) * modeZ p

private noncomputable def pitchW1 (p : ZMod 4) : ℝ :=
  (6190 / 33 : ℝ) * modeZ p

private noncomputable def pitchV2 (p : ZMod 4) : ℝ :=
  20 * modeC p - 15 * modeS p - (75 / 11 : ℝ) * modeZ p

private noncomputable def pitchW2 (p : ZMod 4) : ℝ :=
  -48 * modeC p + 36 * modeS p + (450 / 11 : ℝ) * modeZ p

/-- Under the standing parameters $\mu = 1/3 > 0$, $\lambda = 1/2 > 0$, $a = 0$, $L = 4 > 0$,
$T = 1 > 0$, $M = 4$, $N_c = 1$, and smooth $4$-periodic initial profile
$\phi(x) = -\frac{3095}{66}\cos(\pi x)$, Step I admits two distinct exact solutions
$(u_{c,1}, w_{c,1})$ and $(u_{c,2}, w_{c,2})$ with $u_{c,1}^1 \ne u_{c,2}^1$. Their difference
$(\varepsilon_c, \sigma_c)$ solves the homogeneous Step I perturbation difference system with
$\zeta = 0$ and $r = 0$ while satisfying $\|\varepsilon_c^1\|^2 > 0$, refuting unconditional
Step I uniqueness and unconditioned Step I perturbation stability. -/
theorem counterexample_step1_nonunique_and_instability :
    let φ : ℝ → ℝ := fun x ↦ -(3095 / 66 : ℝ) * Real.cos (Real.pi * x)
    ∃ u_c₁ w_c₁ u_c₂ w_c₂ : ℕ → ZMod 4 → ℝ,
      let ε_c : ℕ → ZMod 4 → ℝ := fun q p ↦ u_c₂ q p - u_c₁ q p
      let σ_c : ℕ → ZMod 4 → ℝ := fun q p ↦ w_c₂ q p - w_c₁ q p
      ContDiff ℝ ⊤ φ ∧ Function.Periodic φ 4 ∧
        IsStep1Solution (1 / 3) (1 / 2) 0 4 1 4 1 φ u_c₁ w_c₁ ∧
        IsStep1Solution (1 / 3) (1 / 2) 0 4 1 4 1 φ u_c₂ w_c₂ ∧
        u_c₁ 1 ≠ u_c₂ 1 ∧
        IsStep1PerturbationDiff (1 / 3) (1 / 2) 4 1 4 1 u_c₁ w_c₁ 0 (fun _ _ ↦ 0) ε_c σ_c ∧
        0 < gridL2Norm (spatialStep 4 4) (ε_c 1) ^ 2 ∧
        (∀ C : ℝ, ¬ (gridL2Norm (spatialStep 4 4) (ε_c 1) ^ 2 ≤
          C * (∑ n ∈ Finset.Icc 1 1,
            gridL2Norm (spatialStep 4 4) ((fun (_ : ℕ) (_ : ZMod 4) ↦ (0 : ℝ)) n) ^ 2 +
            gridL2Norm (spatialStep 4 4) (0 : ZMod 4 → ℝ) ^ 2))) := by
  intro φ
  let u₀ : ZMod 4 → ℝ := fun p ↦ -(3095 / 66 : ℝ) * modeZ p
  let w₀ : ZMod 4 → ℝ := fun p ↦ (3095 / 11 : ℝ) * modeZ p
  let u_c₁ : ℕ → ZMod 4 → ℝ := fun q p ↦ if q = 0 then u₀ p else 2 * pitchV1 p - u₀ p
  let w_c₁ : ℕ → ZMod 4 → ℝ := fun q p ↦ if q = 0 then w₀ p else 2 * pitchW1 p - w₀ p
  let u_c₂ : ℕ → ZMod 4 → ℝ := fun q p ↦ if q = 0 then u₀ p else 2 * pitchV2 p - u₀ p
  let w_c₂ : ℕ → ZMod 4 → ℝ := fun q p ↦ if q = 0 then w₀ p else 2 * pitchW2 p - w₀ p
  refine ⟨u_c₁, w_c₁, u_c₂, w_c₂, ?_⟩
  intro ε_c σ_c
  have hφ_smooth : ContDiff ℝ ⊤ φ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hφ_per : Function.Periodic φ 4 := fun x ↦ by
    dsimp [φ]
    rw [show Real.pi * (x + 4) = Real.pi * x + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hh1 : spatialStep 4 4 = 1 := by simp [spatialStep_apply]
  have hτ1 : coarseTimeStep 1 1 = 1 := by simp [coarseTimeStep_apply]
  have hsol1 : IsStep1Solution (1 / 3) (1 / 2) 0 4 1 4 1 φ u_c₁ w_c₁ := by
    rw [isStep1Solution_iff, isNCDSolution_iff, hh1, hτ1]
    refine ⟨fun q hq p ↦ ?_, fun q hq p ↦ ?_, fun p ↦ ?_⟩
    · have hq1 : q = 1 := by rw [Finset.mem_Icc] at hq; omega
      subst hq1
      simp only [ncdStepResidual_apply, timeDiff_apply, timeAvg_apply, advectionPsi_apply,
        centerDiffX_apply]
      rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
        simp only [u_c₁, w_c₁, u₀, w₀, pitchV1, pitchW1, zmod4_vals, modeZ_eval] <;> norm_num
    · rw [Finset.mem_Icc] at hq
      have hq01 : q = 0 ∨ q = 1 := by omega
      simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
      rcases hq01 with rfl | rfl <;> rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
        simp only [u_c₁, w_c₁, u₀, w₀, pitchV1, pitchW1, zmod4_vals, modeZ_eval] <;> norm_num
    · simp only [u_c₁, u₀, ↓reduceIte, φ, cos_spatialNode_four]
  have hsol2 : IsStep1Solution (1 / 3) (1 / 2) 0 4 1 4 1 φ u_c₂ w_c₂ := by
    rw [isStep1Solution_iff, isNCDSolution_iff, hh1, hτ1]
    refine ⟨fun q hq p ↦ ?_, fun q hq p ↦ ?_, fun p ↦ ?_⟩
    · have hq1 : q = 1 := by rw [Finset.mem_Icc] at hq; omega
      subst hq1
      simp only [ncdStepResidual_apply, timeDiff_apply, timeAvg_apply, advectionPsi_apply,
        centerDiffX_apply]
      rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
        simp only [u_c₂, w_c₂, u₀, w₀, pitchV2, pitchW2, zmod4_vals, modeZ_eval, modeC_eval,
          modeS_eval] <;> norm_num
    · rw [Finset.mem_Icc] at hq
      have hq01 : q = 0 ∨ q = 1 := by omega
      simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
      rcases hq01 with rfl | rfl <;> rcases eq_cases_zmod4 p with rfl | rfl | rfl | rfl <;>
        simp only [u_c₂, w_c₂, u₀, w₀, pitchV2, pitchW2, zmod4_vals, modeZ_eval, modeC_eval,
          modeS_eval] <;> norm_num
    · simp only [u_c₂, u₀, ↓reduceIte, φ, cos_spatialNode_four]
  have hne12 : u_c₁ 1 ≠ u_c₂ 1 := by
    intro heq
    have h0 := congrFun heq 0
    simp only [u_c₁, u_c₂, u₀, pitchV1, pitchV2, modeZ_eval, modeC_eval, modeS_eval] at h0
    norm_num at h0
  have hpert :
      IsStep1PerturbationDiff (1 / 3) (1 / 2) 4 1 4 1 u_c₁ w_c₁ 0 (fun _ _ ↦ 0) ε_c σ_c := by
    obtain ⟨hr1, hw1, _⟩ := (isNCDSolution_iff _ _ _ _ _ _ _ _ _ _).mp
      ((isStep1Solution_iff _ _ _ _ _ _ _ _ _ _).mp hsol1)
    obtain ⟨hr2, hw2, _⟩ := (isNCDSolution_iff _ _ _ _ _ _ _ _ _ _).mp
      ((isStep1Solution_iff _ _ _ _ _ _ _ _ _ _).mp hsol2)
    have hsum_u : (fun n j ↦ u_c₁ n j + ε_c n j) = u_c₂ := by ext n j; simp [ε_c]
    have hsum_w : (fun n j ↦ w_c₁ n j + σ_c n j) = w_c₂ := by ext n j; simp [σ_c]
    rw [isStep1PerturbationDiff_iff, hsum_u, hsum_w]
    refine ⟨fun q hq p ↦ ?_, fun q hq p ↦ ?_, fun p ↦ ?_⟩
    · have h1 := hr1 q hq p
      have h2 := hr2 q hq p
      have htd_u : timeDiff (coarseTimeStep 1 1) ε_c q p =
          timeDiff (coarseTimeStep 1 1) u_c₂ q p - timeDiff (coarseTimeStep 1 1) u_c₁ q p := by
        simp [timeDiff_apply, ε_c]; ring
      have htd_w : timeDiff (coarseTimeStep 1 1) σ_c q p =
          timeDiff (coarseTimeStep 1 1) w_c₂ q p - timeDiff (coarseTimeStep 1 1) w_c₁ q p := by
        simp [timeDiff_apply, σ_c]; ring
      have hcd_u : centerDiffX (spatialStep 4 4) (timeAvg ε_c q) p =
          centerDiffX (spatialStep 4 4) (timeAvg u_c₂ q) p -
            centerDiffX (spatialStep 4 4) (timeAvg u_c₁ q) p := by
        simp [centerDiffX_apply, timeAvg_apply, ε_c]; ring
      have hcd_w : centerDiffX (spatialStep 4 4) (timeAvg σ_c q) p =
          centerDiffX (spatialStep 4 4) (timeAvg w_c₂ q) p -
            centerDiffX (spatialStep 4 4) (timeAvg w_c₁ q) p := by
        simp [centerDiffX_apply, timeAvg_apply, σ_c]; ring
      have hta_w : timeAvg σ_c q p = timeAvg w_c₂ q p - timeAvg w_c₁ q p := by
        simp [timeAvg_apply, σ_c]; ring
      rw [ncdStepResidual_apply] at h1 h2
      rw [htd_u, htd_w, hcd_u, hcd_w, hta_w]
      linarith
    · have h1 := hw1 q hq p
      have h2 := hw2 q hq p
      have hsd_u : secondDiffX (spatialStep 4 4) (ε_c q) p =
          secondDiffX (spatialStep 4 4) (u_c₂ q) p -
            secondDiffX (spatialStep 4 4) (u_c₁ q) p := by
        simp [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply, ε_c]; ring
      have hsd_w : secondDiffX (spatialStep 4 4) (σ_c q) p =
          secondDiffX (spatialStep 4 4) (w_c₂ q) p -
            secondDiffX (spatialStep 4 4) (w_c₁ q) p := by
        simp [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply, σ_c]; ring
      dsimp only [σ_c]; rw [hsd_u, hsd_w]; linarith
    · simp [ε_c, u_c₁, u_c₂]
  have hε_ne : ε_c 1 ≠ 0 := by
    intro h0; apply hne12; ext p
    have hp := congrFun h0 p
    dsimp [ε_c] at hp; linarith
  have hl2_pos : 0 < gridL2Norm (spatialStep 4 4) (ε_c 1) :=
    lt_of_le_of_ne (gridL2Norm_nonneg _ (ε_c 1)) fun h0 ↦
      hε_ne ((gridL2Norm_eq_zero_iff (spatialStep_pos (by norm_num) 4) (ε_c 1)).mp h0.symm)
  have hl2_sq_pos : 0 < gridL2Norm (spatialStep 4 4) (ε_c 1) ^ 2 := sq_pos_of_pos hl2_pos
  have hnot_stab : ∀ C : ℝ, ¬ (gridL2Norm (spatialStep 4 4) (ε_c 1) ^ 2 ≤
      C * (∑ n ∈ Finset.Icc 1 1,
        gridL2Norm (spatialStep 4 4) ((fun (_ : ℕ) (_ : ZMod 4) ↦ (0 : ℝ)) n) ^ 2 +
        gridL2Norm (spatialStep 4 4) (0 : ZMod 4 → ℝ) ^ 2)) := by
    intro C
    have hz0 : gridL2Norm (spatialStep 4 4) (0 : ZMod 4 → ℝ) = 0 :=
      (gridL2Norm_eq_zero_iff (spatialStep_pos (by norm_num) 4) 0).mpr rfl
    have hsum1 : ∑ n ∈ Finset.Icc 1 1,
        gridL2Norm (spatialStep 4 4) ((fun (_ : ℕ) (_ : ZMod 4) ↦ (0 : ℝ)) n) ^ 2 =
        gridL2Norm (spatialStep 4 4) (0 : ZMod 4 → ℝ) ^ 2 := by
      rw [Finset.Icc_self, Finset.sum_singleton]; rfl
    rw [hsum1, hz0, zero_pow two_ne_zero, add_zero, mul_zero, not_le]
    exact hl2_sq_pos
  exact ⟨hφ_smooth, hφ_per, hsol1, hsol2, hne12, hpert, hl2_sq_pos, hnot_stab⟩

end Papers.arxiv_2601_00193

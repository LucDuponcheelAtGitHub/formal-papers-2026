module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19334.UnicycleKinematics
public import PaperLib.Geometry.SubRiemannian.EuclideanChowRashevskii

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.LocallyFinite

/-!
# Global Chow–Rashevskii Controllability, Gradient Flow Cauchy Problem, and Closed-Loop Witness

This module formalizes:
1. Complete global controllability of the driftless control-affine unicycle kinematic model in
   $\mathbb{R}^3$ via the Euclidean Chow–Rashevskii theorem — both with unit-interval
   constant-speed Carathéodory $L^2$ controls and with classical piecewise-constant controls.
2. Local existence and uniqueness of solutions to the Cauchy problem for the negative gradient flow
   $\dot{\bar{x}}(t) = -\nabla V(\bar{x}(t))^\top$ on any open domain $D \subseteq \mathbb{R}^3$
   under $V \in C^2(D; \mathbb{R})$, together with a concrete non-degenerate exponential solution
   witness for $V(x) = \|x\|^2$.
3. Explicit non-zero state and control trajectory witnesses for both the continuous-time and
   sampling-based ($\pi_\varepsilon$-solution) oscillatory feedback systems under parameter set
   `(P1)` and isotropic quadratic potential $V(x) = \|x\|^2$.

## Main declarations

- `Papers.arxiv_2602_19334.unicycleControlFields`,
  `Papers.arxiv_2602_19334.contDiff_unicycleControlFields`,
  `Papers.arxiv_2602_19334.norm_fderiv_unicycleControlFields_le`,
  `Papers.arxiv_2602_19334.isLieBracketGenerating_unicycleControlFields`: regularity, uniform
  derivative bound, and Hörmander Lie-bracket-generating property of $(f_1, f_2)$.
- `Papers.arxiv_2602_19334.unicycle_completely_controllable_caratheodory`,
  `Papers.arxiv_2602_19334.unicycle_completely_controllable`: global controllability of the
  unicycle system in $\mathbb{R}^3$ via Carathéodory $L^2$ constant-speed steering and
  piecewise-constant classical trajectories.
- `Papers.arxiv_2602_19334.existsUnique_local_gradientFlow_cauchy`,
  `Papers.arxiv_2602_19334.existsUnique_ball_gradientFlow_cauchy`,
  `Papers.arxiv_2602_19334.existsUnique_local_gradientFlow_cauchy_interior`,
  `Papers.arxiv_2602_19334.gradientFlow_cauchy_witness`: local existence and uniqueness of
  maximal and ball-interval solutions to the gradient flow Cauchy problem under $V \in C^2$.
- `Papers.arxiv_2602_19334.continuousTimeClosedLoop_exp_trajectory_and_control`,
  `Papers.arxiv_2602_19334.continuousTimeClosedLoop_nonneg_witness`,
  `Papers.arxiv_2602_19334.samplingClosedLoop_piecewise_witness`: non-zero state and control
  trajectory witnesses for the continuous-time and sampling-based ($\pi_\varepsilon$-solution)
  closed-loop systems.

## Source correspondence

- `PCC_arxiv.tex` (`arXiv:2602.19334`):
  - Section 2 (around Eq. `\eqref{uni}` and LARC): `unicycleControlFields`,
    `contDiff_unicycleControlFields`, `norm_fderiv_unicycleControlFields_le`,
    `isLieBracketGenerating_unicycleControlFields`,
    `unicycle_completely_controllable_caratheodory`, `unicycle_completely_controllable`.
  - Section 3 (around Eq. `\eqref{Gflow}`): `existsUnique_local_gradientFlow_cauchy`,
    `existsUnique_ball_gradientFlow_cauchy`,
    `existsUnique_local_gradientFlow_cauchy_interior`,
    `gradientFlow_cauchy_witness`.
  - Section 2 Eqs. `\eqref{u_sampling}`, `\eqref{u_cont}` & Section 4.2 `(P1)`:
    `continuousTimeClosedLoop_exp_trajectory_and_control`,
    `continuousTimeClosedLoop_nonneg_witness`, `samplingClosedLoop_piecewise_witness`.
-/

public section

namespace Papers.arxiv_2602_19334

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

section Controllability

/-- Two-input control vector field family $(f_1, f_2)$ of the unicycle kinematic model on
$\mathbb{R}^3$. -/
noncomputable def unicycleControlFields :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ![f₁, f₂]

@[simp]
lemma unicycleControlFields_zero : unicycleControlFields 0 = f₁ := by
  simp [unicycleControlFields]

@[simp]
lemma unicycleControlFields_one : unicycleControlFields 1 = f₂ := by
  simp [unicycleControlFields]

private lemma f₁_eq_fn :
    f₁ = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (![Real.cos (x 2), Real.sin (x 2), 0] : Fin 3 → ℝ) := by
  ext x i
  simp [f₁_apply]

private lemma f₂_eq_fn :
    f₂ = fun _ : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  ext x i
  simp [f₂_apply]

/-- Both control vector fields $f_1, f_2$ of the unicycle system are $C^\infty$ on
$\mathbb{R}^3$. -/
theorem contDiff_unicycleControlFields (i : Fin 2) : ContDiff ℝ ∞ (unicycleControlFields i) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unicycleControlFields_zero]
    rw [f₁_eq_fn]
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hpi : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (![Real.cos (x 2), Real.sin (x 2), 0] : Fin 3 → ℝ)) := by
      refine contDiff_pi.mpr fun j ↦ ?_
      fin_cases j
      · exact Real.contDiff_cos.comp hproj
      · exact Real.contDiff_sin.comp hproj
      · exact contDiff_const
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi
  · simp only [Fin.mk_one, Fin.isValue, unicycleControlFields_one]
    rw [f₂_eq_fn]
    exact contDiff_const

private noncomputable def f₁FDerivCLM (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | 0 => (-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
      | 1 => (Real.cos (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
      | 2 => 0)

private lemma f₁FDerivCLM_apply (x w : EuclideanSpace ℝ (Fin 3)) :
    f₁FDerivCLM x w =
      WithLp.toLp 2 (![-Real.sin (x 2) * w 2, Real.cos (x 2) * w 2, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> simp [f₁FDerivCLM]

private lemma hasFDerivAt_f₁_aux (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt f₁ (f₁FDerivCLM x) x := by
  rw [f₁_eq_fn]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (![Real.cos (y 2), Real.sin (y 2), 0] : Fin 3 → ℝ) i)
        (match i with
        | 0 => (-Real.sin (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
        | 1 => (Real.cos (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
        | 2 => 0) x := by
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hproj
    · exact (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hproj
    · exact hasFDerivAt_const (0 : ℝ) x
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)

/-- Uniform operator-norm bound $\|Df_i(x)\| \le 1$ for $i \in \{0, 1\}$ and all
$x \in \mathbb{R}^3$. -/
theorem norm_fderiv_unicycleControlFields_le (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (unicycleControlFields i) x‖ ≤ 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unicycleControlFields_zero]
    rw [(hasFDerivAt_f₁_aux x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul, f₁FDerivCLM_apply]
    have hsq :
        ‖WithLp.toLp 2 (![-Real.sin (x 2) * w 2, Real.cos (x 2) * w 2, 0] : Fin 3 → ℝ)‖ ^ 2 =
          (w 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
      linear_combination (w 2) ^ 2 * Real.sin_sq_add_cos_sq (x 2)
    have hnorm :
        ‖WithLp.toLp 2 (![-Real.sin (x 2) * w 2, Real.cos (x 2) * w 2, 0] : Fin 3 → ℝ)‖ =
          |w 2| := by
      have h1 :
          ‖WithLp.toLp 2 (![-Real.sin (x 2) * w 2, Real.cos (x 2) * w 2, 0] : Fin 3 → ℝ)‖ ^ 2 =
            |w 2| ^ 2 := by
        rw [hsq, sq_abs]
      nlinarith [norm_nonneg
        (WithLp.toLp 2 (![-Real.sin (x 2) * w 2, Real.cos (x 2) * w 2, 0] : Fin 3 → ℝ)),
        abs_nonneg (w 2)]
    rw [hnorm]
    simpa using (PiLp.norm_apply_le w (2 : Fin 3))
  · simp only [Fin.mk_one, Fin.isValue, unicycleControlFields_one]
    rw [f₂_eq_fn]
    simp

/-- The unicycle control vector field family $(f_1, f_2)$ satisfies the Hörmander
Lie-bracket-generating condition on $\mathbb{R}^3$. -/
theorem isLieBracketGenerating_unicycleControlFields :
    VectorField.IsLieBracketGenerating unicycleControlFields := by
  rw [VectorField.isLieBracketGenerating_iff]
  intro x
  rw [VectorField.lieAlgebraSpanAt_def, eq_top_iff]
  intro v _
  have hv : v ∈ Submodule.span ℝ {f₁ x, f₂ x, VectorField.lieBracket ℝ f₁ f₂ x} := by
    rw [larc_span x]
    exact Submodule.mem_top
  refine Submodule.span_mono ?_ hv
  rintro w (rfl | rfl | rfl)
  · exact ⟨unicycleControlFields 0, .base ⟨0, rfl⟩, rfl⟩
  · exact ⟨unicycleControlFields 1, .base ⟨1, rfl⟩, rfl⟩
  · exact ⟨VectorField.lieBracket ℝ (unicycleControlFields 0) (unicycleControlFields 1),
      .bracket (.base ⟨0, rfl⟩) (.base ⟨1, rfl⟩), rfl⟩

/-- Complete controllability of the unicycle kinematic system in $\mathbb{R}^3$ via unit-interval
constant-speed Carathéodory $L^2$ controls (Chow–Rashevsky steering theorem). -/
theorem unicycle_completely_controllable_caratheodory
    (x₀ x_f : EuclideanSpace ℝ (Fin 3)) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → EuclideanSpace ℝ (Fin 3)) (C : ℝ),
      0 < C ∧ StronglyMeasurable u ∧ MemLp u 2 (volume.restrict (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = C) ∧
      VectorField.IsControlLinearTrajectory unicycleControlFields u 1 x₀ m ∧
      m 0 = x₀ ∧ m 1 = x_f :=
  VectorField.exists_const_norm_control_steering_euclidean (by decide : 0 < 2)
    contDiff_unicycleControlFields zero_le_one norm_fderiv_unicycleControlFields_le
    isLieBracketGenerating_unicycleControlFields x₀ x_f

private lemma lipschitzWith_unicycleControlFields (i : Fin 2) :
    LipschitzWith 1 (unicycleControlFields i) := by
  have h := VectorField.lipschitzWith_of_fderiv_norm_le
    ((contDiff_unicycleControlFields i).differentiable (by simp)) zero_le_one
    (norm_fderiv_unicycleControlFields_le i)
  simpa using h

private lemma unicycleRHS_single_eq (i : Fin 2) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    unicycleRHS y (EuclideanSpace.single i τ) = τ • unicycleControlFields i y := by
  fin_cases i
  · ext j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp

private lemma exists_piecewiseConst_of_flowWord :
    ∀ (N : ℕ) (idx : Fin N → Fin 2) (τ : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)),
      ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
        ContinuousOn x (Set.Icc 0 (N : ℝ)) ∧
        x 0 = x₀ ∧
        x (N : ℝ) = VectorField.flowWord unicycleControlFields N idx τ x₀ ∧
        ∀ k : ℕ, k < N →
          (∃ c : EuclideanSpace ℝ (Fin 2),
            ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), u t = c) ∧
          IsUnicycleTrajectory x u (Set.Ico (k : ℝ) ((k : ℝ) + 1))
  | 0, _, _, x₀ =>
      ⟨fun _ ↦ 0, fun _ ↦ x₀, continuousOn_const, rfl,
        (VectorField.flowWord_zero _ _ _ _).symm, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | m + 1, idx, τ, x₀ => by
      obtain ⟨u_prev, x_prev, hx_cont, hx0, hxm, hprev⟩ :=
        exists_piecewiseConst_of_flowWord m (idx ∘ Fin.succ) (τ ∘ Fin.succ) x₀
      let i₀ : Fin 2 := idx 0
      let T₀ : ℝ := τ 0
      let xm : EuclideanSpace ℝ (Fin 3) :=
        VectorField.flowWord unicycleControlFields m (idx ∘ Fin.succ) (τ ∘ Fin.succ) x₀
      let c_last : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i₀ T₀
      let x_last : ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun t ↦ VectorField.vectorFieldFlow (unicycleControlFields i₀) (T₀ * (t - (m : ℝ))) xm
      let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ if t ≤ (m : ℝ) then x_prev t else x_last t
      let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t < (m : ℝ) then u_prev t else c_last
      have hxm_eq : x_last (m : ℝ) = x_prev (m : ℝ) := by
        simp [x_last, xm, hxm]
      have hx_last_cont : Continuous x_last := by
        have hflow_cont : Continuous (VectorField.vectorFieldFlow (unicycleControlFields i₀) · xm)
          :=
          continuous_iff_continuousAt.mpr fun s ↦
            (VectorField.hasDerivAt_vectorFieldFlow
              (lipschitzWith_unicycleControlFields i₀) xm s).continuousAt
        exact hflow_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hx_cont' : ContinuousOn x (Set.Icc 0 ((m + 1 : ℕ) : ℝ)) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
        rw [hcast, continuousOn_iff_continuous_domRestrict]
        have hf₁ : ContinuousOn (fun p : Set.Icc (0 : ℝ) ((m : ℝ) + 1) ↦ x_prev p.1)
            {p : Set.Icc (0 : ℝ) ((m : ℝ) + 1) | p.1 ≤ (m : ℝ)} :=
          hx_cont.comp continuous_subtype_val.continuousOn fun p hp ↦ ⟨p.2.1, hp⟩
        have hf₂ : ContinuousOn (fun p : Set.Icc (0 : ℝ) ((m : ℝ) + 1) ↦ x_last p.1)
            {p : Set.Icc (0 : ℝ) ((m : ℝ) + 1) | (m : ℝ) ≤ p.1} :=
          hx_last_cont.continuousOn.comp continuous_subtype_val.continuousOn
            fun _ _ ↦ Set.mem_univ _
        exact continuous_if_le continuous_subtype_val continuous_const hf₁ hf₂
          fun p hp ↦ by rw [hp, hxm_eq]
      have hx_zero : x 0 = x₀ := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        simp [x, hm0, hx0]
      have hx_end : x ((m + 1 : ℕ) : ℝ) =
          VectorField.flowWord unicycleControlFields (m + 1) idx τ x₀ := by
        have hnotle : ¬ (((m + 1 : ℕ) : ℝ) ≤ (m : ℝ)) := by push_cast; linarith
        dsimp only [x]
        rw [ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim]
        simp [x_last, i₀, T₀, xm, VectorField.flowWord_succ]
      refine ⟨u, x, hx_cont', hx_zero, hx_end, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | hkm_eq
      · obtain ⟨⟨c, hc⟩, htraj⟩ := hprev k hkm
        have hkm_real : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
        refine ⟨⟨c, fun t ht ↦ ?_⟩, ?_⟩
        · have hlt : t < (m : ℝ) := lt_of_lt_of_le ht.2 hkm_real
          simp [u, hlt, hc t ht]
        · rw [isUnicycleTrajectory_iff]
          intro t ht
          have h_eq_on : Set.EqOn x x_prev (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := fun s hs ↦ by
            have hle : s ≤ (m : ℝ) := le_of_lt (lt_of_lt_of_le hs.2 hkm_real)
            simp [x, hle]
          have hlt : t < (m : ℝ) := lt_of_lt_of_le ht.2 hkm_real
          have hut : u t = u_prev t := by simp [u, hlt]
          rw [hut, h_eq_on ht]
          exact ((isUnicycleTrajectory_iff.mp htraj) t ht).congr h_eq_on (h_eq_on ht)
      · cases hkm_eq
        refine ⟨⟨c_last, fun t ht ↦ ?_⟩, ?_⟩
        · have hnotlt : ¬ (t < (m : ℝ)) := not_lt.mpr ht.1
          dsimp only [u]
          exact ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim
        · rw [isUnicycleTrajectory_iff]
          intro t ht
          have h_eq_on : Set.EqOn x x_last (Set.Ico (m : ℝ) ((m : ℝ) + 1)) := fun s hs ↦ by
            rcases eq_or_lt_of_le hs.1 with rfl | hgt
            · simp [x, hxm_eq]
            · have hnotle : ¬ (s ≤ (m : ℝ)) := not_le.mpr hgt
              simp [x, hnotle]
          have hnotlt : ¬ (t < (m : ℝ)) := not_lt.mpr ht.1
          have hut : u t = c_last := by
            dsimp only [u]
            exact ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim
          have hderiv_last : HasDerivAt x_last (unicycleRHS (x_last t) c_last) t := by
            have hd_inner : HasDerivAt (fun s : ℝ ↦ T₀ * (s - (m : ℝ))) T₀ t := by
              simpa using ((hasDerivAt_id t).sub_const (m : ℝ)).const_mul T₀
            have hd_comp : HasDerivAt x_last (T₀ • unicycleControlFields i₀ (x_last t)) t := by
              simpa [x_last, Function.comp_def, smul_eq_mul, mul_comm] using
                (VectorField.hasDerivAt_vectorFieldFlow
                  (lipschitzWith_unicycleControlFields i₀) xm (T₀ * (t - (m : ℝ)))).scomp t hd_inner
            rwa [← unicycleRHS_single_eq i₀ T₀ (x_last t)] at hd_comp
          rw [hut, h_eq_on ht]
          exact hderiv_last.hasDerivWithinAt.congr h_eq_on (h_eq_on ht)

/-- Complete classical controllability of the unicycle kinematic system in $\mathbb{R}^3$ via
piecewise-constant controls on unit subintervals $[k, k + 1)$ (Chow–Rashevsky theorem). -/
theorem unicycle_completely_controllable (x₀ x_f : EuclideanSpace ℝ (Fin 3)) :
    ∃ (N : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      ContinuousOn x (Set.Icc 0 (N : ℝ)) ∧
      x 0 = x₀ ∧
      x (N : ℝ) = x_f ∧
      ∀ k : ℕ, k < N →
        (∃ c : EuclideanSpace ℝ (Fin 2),
          ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1), u t = c) ∧
        IsUnicycleTrajectory x u (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  obtain ⟨N, idx, τ, hword⟩ := VectorField.exists_flowWord_eq
    contDiff_unicycleControlFields
    (fun i ↦ ⟨1, lipschitzWith_unicycleControlFields i⟩)
    isLieBracketGenerating_unicycleControlFields x₀ x_f
  obtain ⟨u, x, hx_cont, hx0, hxN, hstep⟩ := exists_piecewiseConst_of_flowWord N idx τ x₀
  exact ⟨N, u, x, hx_cont, hx0, hxN.trans hword, hstep⟩

end Controllability

section GradientFlowCauchy

private lemma contDiffOn_neg_gradient_of_two
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : ContDiffOn ℝ 2 V D) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ -gradient V x) D := by
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ V) D :=
    hV.fderiv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdual :
      ContDiff ℝ 1
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  exact (hdual.comp_contDiffOn hfderiv).neg

open scoped Topology in
private theorem ode_solution_eqOn_of_ordConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {δ₁ δ₂ : ℝ → E} (h0 : δ₁ t₀ = δ₂ t₀)
    (hδ₁ : ∀ t ∈ I, δ₁ t ∈ U ∧ HasDerivAt δ₁ (v (δ₁ t)) t)
    (hδ₂ : ∀ t ∈ I, δ₂ t ∈ U ∧ HasDerivAt δ₂ (v (δ₂ t)) t) :
    Set.EqOn δ₁ δ₂ I := by
  let S : Set ℝ := {t ∈ I | δ₁ t = δ₂ t}
  let T : Set ℝ := {t ∈ I | δ₁ t ≠ δ₂ t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨htI, hteq⟩ := ht
    have hcont₁ : ContinuousAt δ₁ t := (hδ₁ t htI).2.continuousAt
    have hcont₂ : ContinuousAt δ₂ t := (hδ₂ t htI).2.continuousAt
    obtain ⟨K, W, hW, hlip⟩ := (hv.contDiffAt (hU.mem_nhds (hδ₁ t htI).1)).exists_lipschitzOnWith
    have hW₁ : ∀ᶠ s in 𝓝 t, δ₁ s ∈ W := hcont₁.eventually hW
    have hW₂ : ∀ᶠ s in 𝓝 t, δ₂ s ∈ W := hcont₂.eventually (hteq ▸ hW)
    have hI_ev : ∀ᶠ s in 𝓝 t, s ∈ I := hI_open.mem_nhds htI
    have heq_ev : δ₁ =ᶠ[𝓝 t] δ₂ :=
      ODE_solution_unique_of_eventually (v := fun _ ↦ v) (s := fun _ ↦ W) (K := K)
        (Filter.Eventually.of_forall fun _ ↦ hlip)
        (hI_ev.and hW₁ |>.mono fun s ⟨hsI, hsW⟩ ↦ ⟨(hδ₁ s hsI).2, hsW⟩)
        (hI_ev.and hW₂ |>.mono fun s ⟨hsI, hsW⟩ ↦ ⟨(hδ₂ s hsI).2, hsW⟩)
        hteq
    exact (hI_ev.and heq_ev).mono fun s ⟨hsI, hseq⟩ ↦ ⟨hsI, hseq⟩
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨htI, htne⟩ := ht
    have hcont₁ : ContinuousAt δ₁ t := (hδ₁ t htI).2.continuousAt
    have hcont₂ : ContinuousAt δ₂ t := (hδ₂ t htI).2.continuousAt
    have hI_ev : ∀ᶠ s in 𝓝 t, s ∈ I := hI_open.mem_nhds htI
    have hne_ev : ∀ᶠ s in 𝓝 t, δ₁ s ≠ δ₂ s :=
      ((hcont₁.sub hcont₂).eventually_ne (sub_ne_zero.mpr htne)).mono fun _ h ↦ sub_ne_zero.mp h
    exact (hI_ev.and hne_ev).mono fun s ⟨hsI, hsne⟩ ↦ ⟨hsI, hsne⟩
  have hsub : I ⊆ S ∪ T := fun t ht ↦ by
    by_cases h : δ₁ t = δ₂ t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hI_sub_S : I ⊆ S :=
    hI_ord.isPreconnected.subset_left_of_subset_union hS_open hT_open
      (Set.disjoint_iff.mpr fun t ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1) hsub ⟨t₀, ht₀, ht₀, h0⟩
  exact fun t ht ↦ (hI_sub_S ht).2

open scoped Topology in
private theorem exists_maximalSolutionOn_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (J : Set ℝ) (γ : ℝ → E),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t) ∧
      ∀ (I : Set ℝ) (δ : ℝ → E),
        IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (v (δ t)) t) →
        I ⊆ J ∧ Set.EqOn δ γ I := by
  classical
  let P : Set ℝ → (ℝ → E) → Prop := fun I δ ↦
    IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ δ 0 = x₀ ∧
    ∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (v (δ t)) t
  have huniq : ∀ I₁ δ₁ I₂ δ₂, P I₁ δ₁ → P I₂ δ₂ → Set.EqOn δ₁ δ₂ (I₁ ∩ I₂) := by
    intro I₁ δ₁ I₂ δ₂ h₁ h₂
    exact ode_solution_eqOn_of_ordConnected hU hv (h₁.1.inter h₂.1) (h₁.2.1.inter h₂.2.1)
      ⟨h₁.2.2.1, h₂.2.2.1⟩ (h₁.2.2.2.1.trans h₂.2.2.2.1.symm)
      (fun t ht ↦ h₁.2.2.2.2 t ht.1) (fun t ht ↦ h₂.2.2.2.2 t ht.2)
  have hloc : ∃ I δ, P I δ := by
    have hv₀ : ContDiffAt ℝ 1 v x₀ := hv.contDiffAt (hU.mem_nhds hx₀)
    obtain ⟨α, hα0, ε, hε, hα_deriv⟩ :=
      hv₀.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
    have hcont0 : ContinuousAt α 0 := (hα_deriv 0 h0_mem).continuousAt
    have hnhds : Set.Ioo (0 - ε) (0 + ε) ∩ α ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhds h0_mem.1 h0_mem.2)
        (hcont0.preimage_mem_nhds (hα0 ▸ hU.mem_nhds hx₀))
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨Metric.ball 0 r, α, Metric.isOpen_ball, (convex_ball (0 : ℝ) r).ordConnected,
      Metric.mem_ball_self hr, hα0, fun t ht ↦ ?_⟩
    exact ⟨(hr_sub ht).2, hα_deriv t (hr_sub ht).1⟩
  let J : Set ℝ := {t : ℝ | ∃ I δ, P I δ ∧ t ∈ I}
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨I, δ, hP, htI⟩
    exact Filter.mem_of_superset (hP.1.mem_nhds htI) fun s hs ↦ ⟨I, δ, hP, hs⟩
  have hJ_ord : J.OrdConnected := ⟨by
    rintro t₁ ⟨I₁, δ₁, hP₁, ht₁⟩ t₂ ⟨I₂, δ₂, hP₂, ht₂⟩ t ⟨ht₁t, htt₂⟩
    rcases le_total t 0 with ht0 | h0t
    · exact ⟨I₁, δ₁, hP₁, hP₁.2.1.out ht₁ hP₁.2.2.1 ⟨ht₁t, ht0⟩⟩
    · exact ⟨I₂, δ₂, hP₂, hP₂.2.1.out hP₂.2.2.1 ht₂ ⟨h0t, htt₂⟩⟩⟩
  have h0J : (0 : ℝ) ∈ J := by
    obtain ⟨I, δ, hP⟩ := hloc
    exact ⟨I, δ, hP, hP.2.2.1⟩
  let γ : ℝ → E := fun t ↦ if h : t ∈ J then h.choose_spec.choose t else x₀
  have hγ_eq : ∀ I δ, P I δ → Set.EqOn γ δ I := by
    intro I δ hP t ht
    have htJ : t ∈ J := ⟨I, δ, hP, ht⟩
    change (if h : t ∈ J then h.choose_spec.choose t else x₀) = δ t
    rw [dite_eq_left htJ]
    exact huniq htJ.choose htJ.choose_spec.choose I δ
      htJ.choose_spec.choose_spec.1 hP ⟨htJ.choose_spec.choose_spec.2, ht⟩
  have hγ0 : γ 0 = x₀ := by
    obtain ⟨I, δ, hP⟩ := hloc
    rw [hγ_eq I δ hP hP.2.2.1, hP.2.2.2.1]
  have hγ_sol : ∀ t ∈ J, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t := by
    rintro t ⟨I, δ, hP, htI⟩
    have heq_on : Set.EqOn γ δ I := hγ_eq I δ hP
    have hγt : γ t = δ t := heq_on htI
    have hev : γ =ᶠ[𝓝 t] δ := Filter.eventuallyEq_of_mem (hP.1.mem_nhds htI) heq_on
    rw [hγt]
    exact ⟨(hP.2.2.2.2 t htI).1, (hP.2.2.2.2 t htI).2.congr_of_eventuallyEq hev⟩
  refine ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, ?_⟩
  intro I δ hI_open hI_ord h0I hδ0 hδ_sol
  have hP : P I δ := ⟨hI_open, hI_ord, h0I, hδ0, hδ_sol⟩
  exact ⟨fun t ht ↦ ⟨I, δ, hP, ht⟩, fun t ht ↦ (hγ_eq I δ hP ht).symm⟩

/-- **Local existence, uniqueness, and maximal interval for the gradient flow Cauchy problem**:
given an open set $D \subseteq \mathbb{R}^3$, $V \in C^2(D; \mathbb{R})$, $t_0 \in \mathbb{R}$, and
$x_0 \in D$, there exist a maximal open interval $J \ni t_0$ and a unique curve
$\bar{x} : \mathbb{R} \to \mathbb{R}^3$ satisfying $\bar{x}(t_0) = x_0$, $\bar{x}(t) \in D$, and
$\dot{\bar{x}}(t) = -\nabla V(\bar{x}(t))$ for all $t \in J$. -/
theorem existsUnique_local_gradientFlow_cauchy
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    (t₀ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ D) :
    ∃ (J : Set ℝ) (xbar : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen J ∧ J.OrdConnected ∧ t₀ ∈ J ∧ xbar t₀ = x₀ ∧
      (∀ t ∈ J, xbar t ∈ D ∧ HasDerivAt xbar (-gradient V (xbar t)) t) ∧
      ∀ (I : Set ℝ) (ybar : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsOpen I → I.OrdConnected → t₀ ∈ I → ybar t₀ = x₀ →
        (∀ t ∈ I, ybar t ∈ D ∧ HasDerivAt ybar (-gradient V (ybar t)) t) →
        I ⊆ J ∧ Set.EqOn ybar xbar I := by
  obtain ⟨J₀, γ, hJ₀_open, hJ₀_ord, h0J₀, hγ0, hγ_sol, huniq₀⟩ :=
    exists_maximalSolutionOn_open hD (contDiffOn_neg_gradient_of_two hD hV) hx₀
  let J : Set ℝ := (fun t : ℝ ↦ t - t₀) ⁻¹' J₀
  let xbar : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ γ (t - t₀)
  have hJ_open : IsOpen J := hJ₀_open.preimage (continuous_id.sub continuous_const)
  have hJ_ord : J.OrdConnected := ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
    refine hJ₀_ord.out ht₁ ht₂ ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]⟩
  have ht₀J : t₀ ∈ J := by simpa [J] using h0J₀
  have hxbar0 : xbar t₀ = x₀ := by simp [xbar, hγ0]
  have hxbar_sol : ∀ t ∈ J, xbar t ∈ D ∧ HasDerivAt xbar (-gradient V (xbar t)) t := by
    intro t ht
    obtain ⟨hmem, hderiv⟩ := hγ_sol (t - t₀) ht
    refine ⟨hmem, ?_⟩
    simpa [xbar, Function.comp_def] using hderiv.scomp t ((hasDerivAt_id t).sub_const t₀)
  refine ⟨J, xbar, hJ_open, hJ_ord, ht₀J, hxbar0, hxbar_sol, ?_⟩
  intro I ybar hI_open hI_ord ht₀I hybar0 hybar_sol
  let I₀ : Set ℝ := (fun s : ℝ ↦ s + t₀) ⁻¹' I
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ ybar (s + t₀)
  have hI₀_open : IsOpen I₀ := hI_open.preimage (continuous_id.add continuous_const)
  have hI₀_ord : I₀.OrdConnected := ⟨fun s₁ hs₁ s₂ hs₂ s hs ↦ by
    refine hI_ord.out hs₁ hs₂ ⟨?_, ?_⟩ <;> linarith [hs.1, hs.2]⟩
  have h0I₀ : (0 : ℝ) ∈ I₀ := by simpa [I₀] using ht₀I
  have hδ0 : δ 0 = x₀ := by simp [δ, hybar0]
  have hδ_sol : ∀ s ∈ I₀, δ s ∈ D ∧ HasDerivAt δ (-gradient V (δ s)) s := by
    intro s hs
    obtain ⟨hmem, hderiv⟩ := hybar_sol (s + t₀) hs
    refine ⟨hmem, ?_⟩
    simpa [δ, Function.comp_def] using hderiv.scomp s ((hasDerivAt_id s).add_const t₀)
  obtain ⟨hsub₀, heq₀⟩ := huniq₀ I₀ δ hI₀_open hI₀_ord h0I₀ hδ0 hδ_sol
  refine ⟨fun t ht ↦ hsub₀ (by simpa [I₀] using ht), fun t ht ↦ ?_⟩
  have hmem₀ : t - t₀ ∈ I₀ := by simpa [I₀] using ht
  have heq := heq₀ hmem₀
  simpa [δ, xbar] using heq

/-- **Open-ball local existence and uniqueness for the gradient flow Cauchy problem**:
under the assumptions of `existsUnique_local_gradientFlow_cauchy`, there exists $\delta > 0$ such
that the gradient flow Cauchy problem has a unique solution on `Metric.ball t₀ δ`. -/
theorem existsUnique_ball_gradientFlow_cauchy
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    (t₀ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ D) :
    ∃ (δ : ℝ) (xbar : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ xbar t₀ = x₀ ∧
      (∀ t ∈ Metric.ball t₀ δ, xbar t ∈ D ∧ HasDerivAt xbar (-gradient V (xbar t)) t) ∧
      ∀ ybar : ℝ → EuclideanSpace ℝ (Fin 3),
        ybar t₀ = x₀ →
        (∀ t ∈ Metric.ball t₀ δ, ybar t ∈ D ∧ HasDerivAt ybar (-gradient V (ybar t)) t) →
        Set.EqOn ybar xbar (Metric.ball t₀ δ) := by
  obtain ⟨J, xbar, hJ_open, _, ht₀J, hxbar0, hxbar_sol, huniq⟩ :=
    existsUnique_local_gradientFlow_cauchy hD hV t₀ hx₀
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀J
  refine ⟨δ, xbar, hδ, hxbar0, fun t ht ↦ hxbar_sol t (hball_sub ht),
    fun ybar hybar0 hybar_sol ↦ ?_⟩
  exact (huniq (Metric.ball t₀ δ) ybar Metric.isOpen_ball (convex_ball t₀ δ).ordConnected
    (Metric.mem_ball_self hδ) hybar0 hybar_sol).2

/-- **Interior local Cauchy existence and uniqueness on a domain $X$**:
if $V \in C^2(X; \mathbb{R})$ and $x_0 \in \mathrm{int}(X)$, then the negative gradient flow
Cauchy problem has a unique maximal solution $\bar{x}(t) \in X$ on an open interval $J \ni t_0$
(maximal among solutions remaining in $\mathrm{int}(X)$). -/
theorem existsUnique_local_gradientFlow_cauchy_interior
    {X : Set (EuclideanSpace ℝ (Fin 3))}
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : ContDiffOn ℝ 2 V X)
    (t₀ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ interior X) :
    ∃ (J : Set ℝ) (xbar : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen J ∧ J.OrdConnected ∧ t₀ ∈ J ∧ xbar t₀ = x₀ ∧
      (∀ t ∈ J, xbar t ∈ X ∧ HasDerivAt xbar (-gradient V (xbar t)) t) ∧
      ∀ (I : Set ℝ) (ybar : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsOpen I → I.OrdConnected → t₀ ∈ I → ybar t₀ = x₀ →
        (∀ t ∈ I, ybar t ∈ interior X ∧ HasDerivAt ybar (-gradient V (ybar t)) t) →
        I ⊆ J ∧ Set.EqOn ybar xbar I := by
  obtain ⟨J, xbar, hJ_open, hJ_ord, ht₀J, hxbar0, hxbar_sol, huniq⟩ :=
    existsUnique_local_gradientFlow_cauchy isOpen_interior (hV.mono interior_subset) t₀ hx₀
  exact ⟨J, xbar, hJ_open, hJ_ord, ht₀J, hxbar0,
    fun t ht ↦ ⟨interior_subset (hxbar_sol t ht).1, (hxbar_sol t ht).2⟩, huniq⟩

private lemma gradient_norm_sq_eq (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hfn :
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) =
        fun y ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ 2)
        ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have hp : HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hmul : HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * y i)
        (x i • EuclideanSpace.proj (𝕜 := ℝ) i + x i • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      hp.mul hp
    have hsum : x i • EuclideanSpace.proj (𝕜 := ℝ) i + x i • EuclideanSpace.proj (𝕜 := ℝ) i =
        (2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i := by
      ext w
      simp
      ring
    rw [hsum] at hmul
    simpa only [← pow_two] using hmul
  have hfderiv : HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
      (((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
    rw [hfn]
    exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfderiv.congr_fderiv ?_
    ext w
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  exact hgrad.gradient

/-- Non-degenerate Cauchy witness for the gradient flow of $V(x) = \|x\|^2$ starting at
$(t_0, x_0) = (1, (1, -2, 3)^\top)$: $\bar{x}(t) = e^{-2(t - 1)} x_0$. -/
theorem gradientFlow_cauchy_witness :
    (WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ)) ≠ 0 ∧
      (fun t : ℝ ↦ Real.exp (-2 * (t - 1)) • WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ)) 1 =
        WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ) ∧
      ∀ t : ℝ,
        HasDerivAt
          (fun s : ℝ ↦ Real.exp (-2 * (s - 1)) • WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ))
          (-gradient (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
            (Real.exp (-2 * (t - 1)) • WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ))) t := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp at h0
  · simp
  · intro t
    have hd_scalar : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * (s - 1)))
        (Real.exp (-2 * (t - 1)) * (-2)) t := by
      simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (-2 : ℝ)).exp
    have hd_vec :
        HasDerivAt
          (fun s : ℝ ↦ Real.exp (-2 * (s - 1)) • WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ))
          ((Real.exp (-2 * (t - 1)) * (-2)) • WithLp.toLp 2 (![1, -2, 3] : Fin 3 → ℝ)) t :=
      hd_scalar.smul_const _
    rw [gradient_norm_sq_eq]
    refine hd_vec.congr_deriv ?_
    ext i
    simp
    ring

end GradientFlowCauchy

section ClosedLoopWitness

private lemma controlAmplitude_norm_sq_axis (t : ℝ) :
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let xt : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (![Real.exp (-(0.1 * t)), 0, 0] : Fin 3 → ℝ)
    controlAmplitude₁ V 0.05 xt = -(0.1 * Real.exp (-(0.1 * t))) ∧
      controlAmplitude₂ V 0.05 xt = 0 ∧
      controlAmplitude₁₂ V 0.05 xt = 0 := by
  intro V xt
  have hdr := controlAmplitude_drift_eq V 0.05 xt
  have hgrad : gradient V xt = (2 : ℝ) • xt := gradient_norm_sq_eq xt
  rw [hgrad] at hdr
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hdr
    simp [xt] at h0
    dsimp only [xt]
    linarith
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hdr
    simpa [xt] using h2
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hdr
    simp [xt] at h1
    dsimp only [xt]
    linarith

/-- Non-zero state continuous-time closed-loop trajectory and oscillatory feedback witness for
$V(x) = \|x\|^2$ and parameter set `(P1)` $(\gamma, \omega, k_1, k_2) = (0.05, 2\pi, 0.5, 8)$:
$x(t) = (e^{-0.1 t}, 0, 0)^\top$ with $x(0) \ne 0$ and $u(t) = (-0.1 e^{-0.1 t}, 0)^\top$. -/
theorem continuousTimeClosedLoop_exp_trajectory_and_control :
    (fun t : ℝ ↦ WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ)) 0 ≠ 0 ∧
      IsUnicycleTrajectory
        (fun t : ℝ ↦ WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ))
        (fun t : ℝ ↦ WithLp.toLp 2 (![-0.1 * Real.exp (-0.1 * t), 0] : Fin 2 → ℝ))
        (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        (fun s : ℝ ↦ WithLp.toLp 2 (![-0.1 * Real.exp (-0.1 * s), 0] : Fin 2 → ℝ)) t =
          oscillatoryControl (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
            0.05 (2 * Real.pi) 0.5 8
            (WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ)) t := by
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
  let x : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 (![-0.1 * Real.exp (-0.1 * t), 0] : Fin 2 → ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
  have hx_eq : x = fun s : ℝ ↦ Real.exp (-0.1 * s) • e₀ := by
    ext s i
    fin_cases i <;> simp [x, e₀]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp at h0
  · rw [isUnicycleTrajectory_iff]
    intro t _
    have hd_scalar : HasDerivAt (fun s : ℝ ↦ Real.exp (-0.1 * s))
        (Real.exp (-0.1 * t) * (-0.1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-0.1 : ℝ)).exp
    have hx_deriv : HasDerivAt x ((Real.exp (-0.1 * t) * (-0.1)) • e₀) t := by
      rw [hx_eq]
      exact hd_scalar.smul_const e₀
    have hrhs_eq : (Real.exp (-0.1 * t) * (-0.1)) • e₀ = unicycleRHS (x t) (u t) := by
      ext i
      fin_cases i <;> simp [x, u, e₀]
      ring
    rw [hrhs_eq] at hx_deriv
    exact hx_deriv.hasDerivWithinAt
  · intro t _
    have hneg : (-0.1 : ℝ) * t = -(0.1 * t) := neg_mul 0.1 t
    obtain ⟨ha1, ha2, ha12⟩ := controlAmplitude_norm_sq_axis t
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, oscillatoryControl_apply_zero, hneg, ha1, ha12,
        abs_zero, mul_zero, Real.sqrt_zero, Real.sign_zero, zero_mul, add_zero,
        Matrix.cons_val_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, oscillatoryControl_apply_one, hneg, ha2, ha12,
        abs_zero, mul_zero, Real.sqrt_zero, zero_mul, add_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]

/-- Non-zero state and control witness for `IsContinuousTimeClosedLoop` with
$V(x) = \|x\|^2$ and parameter set `(P1)` $(\gamma, \omega, k_1, k_2) = (0.05, 2\pi, 0.5, 8)$. -/
theorem continuousTimeClosedLoop_nonneg_witness :
    (fun t : ℝ ↦ WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ)) 0 ≠ 0 ∧
      (fun t : ℝ ↦ WithLp.toLp 2 (![-0.1 * Real.exp (-0.1 * t), 0] : Fin 2 → ℝ)) 0 ≠ 0 ∧
      IsContinuousTimeClosedLoop (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2)
        0.05 (2 * Real.pi) 0.5 8
        (fun t : ℝ ↦ WithLp.toLp 2 (![Real.exp (-0.1 * t), 0, 0] : Fin 3 → ℝ))
        (fun t : ℝ ↦ WithLp.toLp 2 (![-0.1 * Real.exp (-0.1 * t), 0] : Fin 2 → ℝ)) := by
  obtain ⟨hx0, htraj, hctrl⟩ := continuousTimeClosedLoop_exp_trajectory_and_control
  refine ⟨hx0, ?_, isContinuousTimeClosedLoop_iff.mpr ⟨htraj, fun t ht ↦ hctrl t ht⟩⟩
  intro hu0
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu0
  simp only [mul_zero, Real.exp_zero, mul_one, Matrix.cons_val_zero, PiLp.zero_apply] at h0
  norm_num at h0

private lemma controlAmplitude_norm_sq_e0 (r : ℝ) :
    controlAmplitude₁ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0.05
        (WithLp.toLp 2 (![r, 0, 0] : Fin 3 → ℝ)) = -(0.1 * r) ∧
      controlAmplitude₂ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0.05
        (WithLp.toLp 2 (![r, 0, 0] : Fin 3 → ℝ)) = 0 ∧
      controlAmplitude₁₂ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0.05
        (WithLp.toLp 2 (![r, 0, 0] : Fin 3 → ℝ)) = 0 := by
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
  let xr : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![r, 0, 0] : Fin 3 → ℝ)
  have hdr := controlAmplitude_drift_eq V 0.05 xr
  have hgrad : gradient V xr = (2 : ℝ) • xr := gradient_norm_sq_eq xr
  rw [hgrad] at hdr
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hdr
    simp [xr] at h0
    dsimp only [V, xr]
    linarith
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hdr
    simpa [V, xr] using h2
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hdr
    simp [xr] at h1
    dsimp only [V, xr]
    linarith

private noncomputable def samplingPiece (j : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![(9 / 10 : ℝ) ^ j * (1 - (t - (j : ℝ)) / 10), 0, 0] : Fin 3 → ℝ)

private noncomputable def samplingState (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  samplingPiece (Nat.floor t) t

private noncomputable def samplingControl (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![-(1 / 10 : ℝ) * (9 / 10 : ℝ) ^ Nat.floor t, 0] : Fin 2 → ℝ)

private lemma continuous_samplingPiece (j : ℕ) : Continuous (samplingPiece j) := by
  have h0 : Continuous fun t : ℝ ↦ (9 / 10 : ℝ) ^ j * (1 - (t - (j : ℝ)) / 10) := by
    fun_prop
  have hpi : Continuous fun t : ℝ ↦
      (![(9 / 10 : ℝ) ^ j * (1 - (t - (j : ℝ)) / 10), 0, 0] : Fin 3 → ℝ) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact continuous_const
    · exact continuous_const
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hpi

private lemma samplingState_eqOn_Icc (j : ℕ) :
    Set.EqOn samplingState (samplingPiece j) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfloor : Nat.floor t = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) ht.1)).mpr ⟨ht.1, hlt⟩
    simp [samplingState, hfloor]
  · have hcast : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hfloor : Nat.floor ((j : ℝ) + 1) = j + 1 := by
      rw [hcast, Nat.floor_natCast]
    ext i
    fin_cases i
    · simp [samplingState, samplingPiece, hfloor, pow_succ]
      ring
    · simp [samplingState, samplingPiece]
    · simp [samplingState, samplingPiece]

private lemma continuousOn_samplingState : ContinuousOn samplingState (Set.Ici 0) := by
  have hcover : Set.Ici (0 : ℝ) = ⋃ j : ℕ, Set.Icc (j : ℝ) ((j : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · intro ht
      exact ⟨Nat.floor t, Nat.floor_le ht, le_of_lt (Nat.lt_floor_add_one t)⟩
    · rintro ⟨j, hj1, _⟩
      exact le_trans (Nat.cast_nonneg j) hj1
  have hlf : LocallyFinite fun j : ℕ ↦ Set.Icc (j : ℝ) ((j : ℝ) + 1) := by
    intro t
    refine ⟨Metric.ball t 1, Metric.ball_mem_nhds t zero_lt_one, ?_⟩
    refine (Finset.finite_toSet (Finset.range (Nat.ceil (t + 1)))).subset ?_
    rintro j ⟨y, hy_Icc, hy_ball⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy_ball
    have hjt : (j : ℝ) < t + 1 := by linarith [hy_Icc.1, hy_ball.1]
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr hjt))
  rw [hcover]
  exact hlf.continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun j ↦
    (continuous_samplingPiece j).continuousOn.congr (samplingState_eqOn_Icc j)

/-- Non-zero state and control piecewise-affine/piecewise-constant witness for
`IsSamplingClosedLoop` with $V(x) = \|x\|^2$ and parameter set `(P1)`
$(\gamma, \varepsilon, k_1, k_2) = (0.05, 1, 0.5, 8)$:
$x(t) = ((9/10)^{\lfloor t \rfloor} (1 - (t - \lfloor t \rfloor)/10), 0, 0)^\top$ and
$u(t) = (-(1/10)(9/10)^{\lfloor t \rfloor}, 0)^\top$. -/
theorem samplingClosedLoop_piecewise_witness :
    (fun t : ℝ ↦
      WithLp.toLp 2
        (![(9 / 10 : ℝ) ^ Nat.floor t * (1 - (t - (Nat.floor t : ℝ)) / 10), 0, 0] :
          Fin 3 → ℝ)) 0 ≠ 0 ∧
      (fun t : ℝ ↦
        WithLp.toLp 2 (![-(1 / 10 : ℝ) * (9 / 10 : ℝ) ^ Nat.floor t, 0] : Fin 2 → ℝ)) 0 ≠ 0 ∧
      IsSamplingClosedLoop (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0.05 1 0.5 8
        (fun t : ℝ ↦
          WithLp.toLp 2
            (![(9 / 10 : ℝ) ^ Nat.floor t * (1 - (t - (Nat.floor t : ℝ)) / 10), 0, 0] :
              Fin 3 → ℝ))
        (fun t : ℝ ↦
          WithLp.toLp 2 (![-(1 / 10 : ℝ) * (9 / 10 : ℝ) ^ Nat.floor t, 0] : Fin 2 → ℝ)) := by
  change samplingState 0 ≠ 0 ∧ samplingControl 0 ≠ 0 ∧
    IsSamplingClosedLoop (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0.05 1 0.5 8
      samplingState samplingControl
  rw [isSamplingClosedLoop_iff]
  refine ⟨?_, ?_, by norm_num, continuousOn_samplingState, fun j ↦ ⟨?_, ?_⟩⟩
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [samplingState, samplingPiece] at h0
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [samplingControl, Nat.floor_zero, pow_zero, mul_one, Matrix.cons_val_zero,
      PiLp.zero_apply] at h0
    norm_num at h0
  · intro t ht
    have ht' : t ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := by simpa only [mul_one] using ht
    have hfloor : Nat.floor t = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) ht'.1)).mpr ⟨ht'.1, ht'.2⟩
    have hx_at_j :
        samplingState ((j : ℝ) * 1) =
          WithLp.toLp 2 (![(9 / 10 : ℝ) ^ j, 0, 0] : Fin 3 → ℝ) := by
      simp [samplingState, samplingPiece, Nat.floor_natCast]
    obtain ⟨ha1, ha2, ha12⟩ := controlAmplitude_norm_sq_e0 ((9 / 10 : ℝ) ^ j)
    rw [hx_at_j]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, samplingControl, hfloor, Matrix.cons_val_zero,
        oscillatoryControl_apply_zero, ha1, ha12, abs_zero, mul_zero, Real.sqrt_zero,
        Real.sign_zero, zero_mul, add_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, samplingControl, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, oscillatoryControl_apply_one, ha2, ha12, abs_zero, mul_zero,
        Real.sqrt_zero, zero_mul, add_zero]
  · rw [isUnicycleTrajectory_iff]
    intro t ht
    have ht' : t ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := by simpa only [mul_one] using ht
    have hfloor : Nat.floor t = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) ht'.1)).mpr ⟨ht'.1, ht'.2⟩
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
    have hpiece_eq :
        samplingPiece j =
          fun s : ℝ ↦ ((9 / 10 : ℝ) ^ j * (1 - (s - (j : ℝ)) / 10)) • e₀ := by
      ext s i
      fin_cases i <;> simp [samplingPiece, e₀]
    have hd_scalar :
        HasDerivAt (fun s : ℝ ↦ (9 / 10 : ℝ) ^ j * (1 - (s - (j : ℝ)) / 10))
          ((9 / 10 : ℝ) ^ j * (0 - 1 / 10)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id t).sub_const (j : ℝ)).div_const (10 : ℝ))).const_mul ((9 / 10 : ℝ) ^ j)
    have hd_piece :
        HasDerivAt (samplingPiece j) (((9 / 10 : ℝ) ^ j * (0 - 1 / 10)) • e₀) t := by
      rw [hpiece_eq]
      exact hd_scalar.smul_const e₀
    have hrhs_eq :
        ((9 / 10 : ℝ) ^ j * (0 - 1 / 10)) • e₀ =
          unicycleRHS (samplingState t) (samplingControl t) := by
      ext i
      fin_cases i <;>
        simp [samplingState, samplingPiece, samplingControl, hfloor, e₀]
      ring
    rw [hrhs_eq] at hd_piece
    have h_eqOn :
        Set.EqOn samplingState (samplingPiece j) (Set.Ico ((j : ℝ) * 1) (((j : ℝ) + 1) * 1)) :=
      (samplingState_eqOn_Icc j).mono fun s hs ↦ by
        simp only [mul_one, Set.mem_Ico] at hs
        exact ⟨hs.1, le_of_lt hs.2⟩
    exact hd_piece.hasDerivWithinAt.congr h_eqOn (h_eqOn ht)

end ClosedLoopWitness

end Papers.arxiv_2602_19334

end

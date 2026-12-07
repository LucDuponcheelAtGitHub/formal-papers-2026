module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness or
   uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_26503.ClarkeConservative
import Papers.arxiv_2603_26503.ClarkeKKT
import Papers.arxiv_2603_26503.ConicDefinability
import Papers.arxiv_2603_26503.ConicKKT
import Papers.arxiv_2603_26503.ConicRegularity
import Papers.arxiv_2603_26503.DefinableChainRule
import Papers.arxiv_2603_26503.DefinableClarke
import Papers.arxiv_2603_26503.DefinableConservative
import Papers.arxiv_2603_26503.DefinableToolkit
import Papers.arxiv_2603_26503.ValueRegularity

/-!
# Main Theorems for the Definable Adjoint State Method

Establishes the main theoretical results of `arXiv:2603.26503` (2026-04-22 snapshot) under
standard Lean axioms:

1. `asmOutputSet_isPaperConservativeField` and
   `clarkeGradSubdiff_valueFun_subset_convexHull_asmOutputSet` (Theorem 4.9,
   `paper.tex:833–845`): under `StandingAssumptions`, `P.asmOutputSet D_F` is a conservative
   field for the optimal value function `P.valueFun`, and `∂^c f(θ) ⊆ conv D_f(θ)` everywhere.
2. `standingAssumptions_toConic_of_smoothStandingAssumptionsGen`,
   `asmOutputSet_smooth_isPaperConservativeField_gen`,
   `asmOutputSet_smooth_isPaperConservativeField`,
   `ae_hasDerivAt_valueFun_of_smoothStandingAssumptions`, and
   `asmSelection_ae_hasDerivAt_of_smoothStandingAssumptions` (Theorem 2.4,
   `paper.tex:471–480`, and Remark 2.6, `paper.tex:505–507`): in the smooth definable and
   semialgebraic NLP settings under MFCQ, `P.asmOutputSet` is a conservative field for
   `P.valueFun`, and any ASM selection satisfies the chain rule almost everywhere along every
   locally Lipschitz curve.
3. `dini_deriv_bounds_of_asmOutputSet` (Remark 2.5(iv), `paper.tex:496–500`): upper and lower Dini
   directional derivative sandwich bounds via `asmOutputSet`.
4. `standingAssumptions_clarkeGradSubdiff`, `partialClarkeMultMap`, `partialClarkeAsmOutputSet`,
   `nonempty_partialClarkeAsmOutputSet`, `partialClarkeAsmOutputSet_subset_asmOutputSet`, and
   `partialClarkeAsmOutputSet_selection_ae_hasDerivAt` (Example 4.10, `paper.tex:847–850`, and
   Equation (4.7), `paper.tex:822–824`): realizing `D_F = ∂^c F` and the optional
   partial-subdifferential multiplier restriction.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Theorem 2.4 (`paper.tex:471–480`), Remark 2.5(iv) (`paper.tex:496–500`), Remark 2.6
    (`paper.tex:505–507`).
  - Equation (4.7) (`paper.tex:822–824`), Theorem 4.9 (`paper.tex:833–845`), Example 4.10
    (`paper.tex:847–850`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section MainConicTheorem

private lemma isCellFunOn_real_contDiffOn {O : Real.OMinimalStructure}
    {τ : Real.OMinimalStructure.CellType 1} {C : Set (Fin 1 → ℝ)}
    {f : (Fin 1 → ℝ) → ℝ} (hf : O.IsCellFunOn 1 τ C f) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ f (fun _ ↦ t)) {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} := by
  obtain ⟨_, g, hg_cd, hgf⟩ := hf
  have h1 : ContDiffOn ℝ (1 : WithTop ℕ∞) f C :=
    (hg_cd.comp (τ.contDiff_openProj.of_le le_top).contDiffOn
      (Set.mapsTo_image τ.openProj C)).congr (fun z hz ↦ hgf z hz)
  have hline : ContDiff ℝ 1 (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  have h2 := h1.comp hline.contDiffOn
    (show Set.MapsTo (fun (t : ℝ) (_ : Fin 1) ↦ t) {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} C from
      fun _ ht ↦ ht)
  simpa only [Nat.cast_one, Function.comp_def] using h2

private lemma open_cell_piece_chainRule {n q m : ℕ} {P : ParamConicProgram n q m}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hF_conv : IsPaperConservativeField P.objF (fun z ↦ _root_.convexHull ℝ (D_F z)))
    (hC : ContDiff ℝ 1 P.conC)
    {γ : ℝ → Eucl q} (hγ_cd : ContDiff ℝ 1 γ)
    {x : ℝ → Eucl n} {lam : ℝ → Eucl m}
    (hpd : ∀ t : ℝ, WithLp.toLp 2 (x t, lam t) ∈ P.primalDualSol D_F (γ t))
    {g : ℝ → JointSpace n q}
    (hg_mem : ∀ t : ℝ, g t ∈ _root_.convexHull ℝ (D_F (toJoint (x t) (γ t))))
    {U : Set ℝ} (hUo : IsOpen U)
    (hx_cd : ContDiffOn ℝ 1 x U) (hlam_cd : ContDiffOn ℝ 1 lam U) :
    volume {t : ℝ | t ∈ U ∧
      ¬ HasDerivAt (P.valueFun ∘ γ)
        (⟪deriv x t, (g t).fst + (partialFDerivX P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ +
          ⟪deriv γ t, (g t).snd + (partialFDerivTheta P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ) t} =
      0 := by
  let Bad : Set ℝ := {t : ℝ | t ∈ U ∧
    ¬ HasDerivAt (P.valueFun ∘ γ)
      (⟪deriv x t, (g t).fst + (partialFDerivX P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ +
        ⟪deriv γ t, (g t).snd + (partialFDerivTheta P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ) t}
  let Iset : Set (ℚ × ℚ) := {p : ℚ × ℚ | (p.1 : ℝ) < p.2 ∧ Set.Icc (p.1 : ℝ) p.2 ⊆ U}
  have hcov : U ⊆ ⋃ p ∈ Iset, Set.Ioo (p.1 : ℝ) p.2 := by
    intro t htU
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo t htU
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self t hr_pos)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hr_pos)
    refine Set.mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨hq₁_lt.trans hq₂_gt, fun s hs ↦ hr_ball ?_⟩,
      hq₁_lt, hq₂_gt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_cov : Bad ⊆ ⋃ p ∈ Iset, {t : ℝ | t ∈ Set.Ioo (p.1 : ℝ) p.2 ∧
      ¬ HasDerivAt (P.valueFun ∘ γ)
        (⟪deriv x t, (g t).fst + (partialFDerivX P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ +
          ⟪deriv γ t,
            (g t).snd + (partialFDerivTheta P.conC (x t) (γ t)).adjoint (lam t)⟫_ℝ) t} := by
    intro t ⟨htU, hbad⟩
    obtain ⟨p, hp, htp⟩ := Set.mem_iUnion₂.mp (hcov htU)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, htp, hbad⟩
  refine measure_mono_null hsub_cov ?_
  refine (measure_biUnion_null_iff (Set.to_countable Iset)).mpr fun ⟨q₁, q₂⟩ hqp ↦ ?_
  obtain ⟨hab, hIcc_sub⟩ := hqp
  set a : ℝ := (q₁ : ℝ)
  set b : ℝ := (q₂ : ℝ)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun s ↦ a + (b - a) * s
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hφ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∈ Set.Icc a b := fun s hs ↦
    ⟨by dsimp [φ]; nlinarith [hs.1], by dsimp [φ]; nlinarith [hs.2]⟩
  have hφ_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∈ U := fun s hs ↦ hIcc_sub (hφ_mem s hs)
  have hxφ_cd : ContDiffOn ℝ 1 (x ∘ φ) (Set.Icc (0 : ℝ) 1) :=
    hx_cd.comp hφ_cd.contDiffOn (fun s hs ↦ hφ_U s hs)
  let u : ℝ → JointSpace n q := fun s ↦ toJoint (x (φ s)) (γ (φ s))
  let w : ℝ → JointSpace n q := fun s ↦ (b - a) • toJoint (deriv x (φ s)) (deriv γ (φ s))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (b - a) s := fun s ↦ by
    simpa [φ] using ((hasDerivAt_id s).const_mul (b - a)).const_add a
  have hu_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (w s) s := by
    intro s hs
    have hx_at : DifferentiableAt ℝ x (φ s) :=
      (hx_cd.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hφ_U s hs))
    have hγ_at : DifferentiableAt ℝ γ (φ s) := hγ_cd.differentiable one_ne_zero (φ s)
    have hxs := hx_at.hasDerivAt.scomp s (hφ_deriv s)
    have hγs := hγ_at.hasDerivAt.scomp s (hφ_deriv s)
    have hu_sum : ⇑(inlJoint n q) ∘ x ∘ φ + ⇑(inrJoint n q) ∘ γ ∘ φ = u := by
      ext s'; simp [u, inlJoint_apply, inrJoint_apply, ← toJoint_add]
    have h1 := ((inlJoint n q).hasFDerivAt.comp_hasDerivAt s hxs).add
      ((inrJoint n q).hasFDerivAt.comp_hasDerivAt s hγs)
    rw [hu_sum] at h1
    refine h1.congr_deriv ?_
    simp [w, inlJoint_apply, inrJoint_apply, ← toJoint_add, ← toJoint_smul]
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := by
    have hdx_cont : ContinuousOn (fun t : ℝ ↦ deriv x t) U := by
      have hfd : ContinuousOn (fderivWithin ℝ x U) U :=
        hx_cd.continuousOn_fderivWithin hUo.uniqueDiffOn le_rfl
      have hfd' : ContinuousOn (fun t ↦ fderiv ℝ x t (1 : ℝ)) U :=
        (hfd.congr fun t ht ↦ (fderivWithin_of_isOpen hUo ht).symm).clm_apply continuousOn_const
      exact hfd'.congr fun t _ ↦ fderiv_apply_one_eq_deriv
    have hdγ_cont : Continuous (fun t : ℝ ↦ deriv γ t) := by
      have hfd : Continuous (fun t ↦ fderiv ℝ γ t (1 : ℝ)) :=
        (hγ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact hfd.congr fun t ↦ fderiv_apply_one_eq_deriv
    have hdx_s := hdx_cont.comp hφ_cd.continuous.continuousOn (fun s hs ↦ hφ_U s hs)
    have hdγ_s : ContinuousOn ((fun t : ℝ ↦ deriv γ t) ∘ φ) (Set.Icc (0 : ℝ) 1) :=
      (hdγ_cont.comp hφ_cd.continuous).continuousOn
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ b - a) (Set.Icc (0 : ℝ) 1)).smul
      (continuous_toJoint.continuousOn.comp (hdx_s.prodMk hdγ_s) (Set.mapsTo_univ _ _))
  have hw_int : IntervalIntegrable w volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  have hu_rep : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s = u 0 + ∫ σ in (0 : ℝ)..s, w σ := by
    intro s hs
    have hw_sub : IntervalIntegrable w volume 0 s :=
      hw_int.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hs.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ hσ ↦ hu_deriv σ (by rw [uIcc_of_le hs.1] at hσ; exact ⟨hσ.1, hσ.2.trans hs.2⟩))
      hw_sub
    rw [hftc, add_sub_cancel]
  have hae_obj := (isPaperConservativeField_iff.mp hF_conv).2.2.2.2 u w hw_int hu_rep
  rw [ae_restrict_iff' measurableSet_Icc] at hae_obj
  let S_bad : Set ℝ := {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬ HasDerivAt (P.objF ∘ u) ⟪w s, g (φ s)⟫_ℝ s}
  have hS_null : volume S_bad = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_obj] with s hs hbad
    exact hbad.2 (hs hbad.1 (g (φ s)) (by simpa [u] using hg_mem (φ s)))
  let ψ : ℝ → ℝ := fun t ↦ (b - a)⁻¹ * (t + -a)
  have hψ_null : volume (ψ ⁻¹' S_bad) = 0 := by
    have heq : ψ ⁻¹' S_bad = (fun t : ℝ ↦ t + -a) ⁻¹' ((fun y : ℝ ↦ (b - a)⁻¹ * y) ⁻¹' S_bad) :=
      rfl
    rw [heq, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hba_pos.ne'),
      hS_null, mul_zero]
  refine measure_mono_null (fun t ht ↦ ?_) hψ_null
  obtain ⟨htIoo, ht_not⟩ := ht
  by_contra hnot_bad
  apply ht_not
  have hs_mem : ψ t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hba_pos.le) (by linarith [htIoo.1]), ?_⟩
    rw [inv_mul_le_iff₀ hba_pos]
    linarith [htIoo.2]
  have hs_good : HasDerivAt (P.objF ∘ u) ⟪w (ψ t), g (φ (ψ t))⟫_ℝ (ψ t) := by
    by_contra hcon
    exact hnot_bad ⟨hs_mem, hcon⟩
  have hφψ : ∀ r : ℝ, φ (ψ r) = r := fun r ↦ by
    dsimp [φ, ψ]
    calc
      a + (b - a) * ((b - a)⁻¹ * (r + -a)) = ((b - a) * (b - a)⁻¹) * (r + -a) + a := by ring
      _ = r := by rw [mul_inv_cancel₀ hba_pos.ne']; ring
  have hψ_deriv : HasDerivAt ψ (b - a)⁻¹ t := by
    have h1 := (hasDerivAt_id t).add_const (-a)
    simpa [ψ] using h1.const_mul (b - a)⁻¹
  have hd_F : HasDerivAt (fun t' ↦ P.objF (toJoint (x t') (γ t')))
      ⟪toJoint (deriv x t) (deriv γ t), g t⟫_ℝ t := by
    have hc := hs_good.comp t hψ_deriv
    have hfun : (P.objF ∘ u) ∘ ψ = fun t' ↦ P.objF (toJoint (x t') (γ t')) := by
      ext t'; simp [u, hφψ t']
    have hval : ⟪w (ψ t), g (φ (ψ t))⟫_ℝ * (b - a)⁻¹ =
        ⟪toJoint (deriv x t) (deriv γ t), g t⟫_ℝ := by
      dsimp only [w]
      rw [hφψ t, real_inner_smul_left, mul_right_comm, mul_inv_cancel₀ hba_pos.ne', one_mul]
    rwa [hfun, hval] at hc
  have htU : t ∈ U := hIcc_sub (Set.Ioo_subset_Icc_self htIoo)
  have hx_at : DifferentiableAt ℝ x t :=
    (hx_cd.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds htU)
  have hlam_at : DifferentiableAt ℝ lam t :=
    (hlam_cd.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds htU)
  have hγ_at : DifferentiableAt ℝ γ t := hγ_cd.differentiable one_ne_zero t
  have hz_cd : ContDiffOn ℝ 1 (fun t' ↦ P.conC (toJoint (x t') (γ t'))) U := by
    have hto : ContDiffOn ℝ 1 (fun t' ↦ toJoint (x t') (γ t')) U := by
      rw [show (fun t' ↦ toJoint (x t') (γ t')) =
          fun t' ↦ inlJoint n q (x t') + inrJoint n q (γ t') from by
        ext t'; simp [inlJoint_apply, inrJoint_apply, ← toJoint_add]]
      exact ((inlJoint n q).contDiff.contDiffOn.comp hx_cd (Set.mapsTo_univ _ _)).add
        ((inrJoint n q).contDiff.contDiffOn.comp hγ_cd.contDiffOn (Set.mapsTo_univ _ _))
    exact hC.contDiffOn.comp hto (Set.mapsTo_univ _ _)
  have hcomp_curves := complementarity_deriv_eq_zero_on P.coneK hUo hz_cd hlam_cd (fun s _ ↦ by
    have hpd_s := hpd s
    rw [ParamConicProgram.mem_primalDualSol_iff] at hpd_s
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hpd_s
    rw [ParamConicProgram.mem_multMap_iff] at hpd_s
    have hfeas_s := P.mem_feasibleSet_iff.mp (P.mem_primalSol_iff.mp hpd_s.1).1
    refine ⟨hfeas_s, hpd_s.2.1, ?_⟩
    rw [convexNormalCone_properCone_eq P.coneK hfeas_s]
    exact ⟨hpd_s.2.1, by rw [real_inner_comm]; exact hpd_s.2.2.1⟩) htU
  have hz_deriv : HasDerivAt (fun t' ↦ P.conC (toJoint (x t') (γ t')))
      (fderiv ℝ P.conC (toJoint (x t) (γ t)) (toJoint (deriv x t) (deriv γ t))) t := by
    have hjoint_d : HasDerivAt (fun t' ↦ toJoint (x t') (γ t'))
        (toJoint (deriv x t) (deriv γ t)) t := by
      have hu_sum : (fun t' ↦ toJoint (x t') (γ t')) =
          fun t' ↦ inlJoint n q (x t') + inrJoint n q (γ t') := by
        ext t'; simp [inlJoint_apply, inrJoint_apply, ← toJoint_add]
      rw [hu_sum]
      have h1 := ((inlJoint n q).hasFDerivAt.comp_hasDerivAt t hx_at.hasDerivAt).add
        ((inrJoint n q).hasFDerivAt.comp_hasDerivAt t hγ_at.hasDerivAt)
      exact h1.congr_deriv (by simp [inlJoint_apply, inrJoint_apply, ← toJoint_add])
    exact ((hC.differentiable one_ne_zero (toJoint (x t) (γ t))).hasFDerivAt).comp_hasDerivAt
      t hjoint_d
  have hlam_deriv : HasDerivAt lam (deriv lam t) t := hlam_at.hasDerivAt
  have hinner_d := hlam_deriv.inner ℝ hz_deriv
  have h0_eq : ⟪deriv lam t, P.conC (toJoint (x t) (γ t))⟫_ℝ = 0 := hcomp_curves.1
  have hadj_eq :
      ⟪lam t, fderiv ℝ P.conC (toJoint (x t) (γ t)) (toJoint (deriv x t) (deriv γ t))⟫_ℝ =
        ⟪toJoint (deriv x t) (deriv γ t),
          (fderiv ℝ P.conC (toJoint (x t) (γ t))).adjoint (lam t)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [h0_eq, add_zero, hadj_eq] at hinner_d
  have hL_deriv := hd_F.add hinner_d
  have hval_eq : ((fun t' ↦ P.objF (toJoint (x t') (γ t'))) +
      fun t' ↦ ⟪lam t', P.conC (toJoint (x t') (γ t'))⟫_ℝ) = P.valueFun ∘ γ := by
    ext t'
    have hv := valueFun_eq_lagrangian_of_mem_primalDualSol (hpd t')
    exact (hv.1.trans (hv.2.trans (P.lagrangian_def (x t') (lam t') (γ t')))).symm
  rw [hval_eq] at hL_deriv
  refine hL_deriv.congr_deriv ?_
  have hC_at := (hC.differentiable one_ne_zero) (toJoint (x t) (γ t))
  rw [fderiv_adjoint_eq_toJoint hC_at, ← toJoint_fst_snd (g t), toJoint_inner, toJoint_inner,
    toJoint_fst, toJoint_snd]
  simp only [inner_add_right]
  ring

private lemma curve_selection_chainRule {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (hF_conv : IsPaperConservativeField P.objF (fun z ↦ _root_.convexHull ℝ (D_F z)))
    (hC : ContDiff ℝ 1 P.conC)
    {γ : ℝ → Eucl q} (hγ_cd : ContDiff ℝ 1 γ)
    (hγ_def : IsDefinableMapIn O (euclToFin 1) (euclToFin q)
      (fun z : Eucl 1 ↦ γ (z.ofLp 0)))
    {x : Eucl q → Eucl n} {lam : Eucl q → Eucl m}
    (hx_def : IsDefinableMapIn O (euclToFin q) (euclToFin n) x)
    (hlam_def : IsDefinableMapIn O (euclToFin q) (euclToFin m) lam)
    (hpd : ∀ θ : Eucl q, WithLp.toLp 2 (x θ, lam θ) ∈ P.primalDualSol D_F θ)
    {G : JointSpace n q → JointSpace n q}
    (hG_mem : ∀ z : JointSpace n q, G z ∈ _root_.convexHull ℝ (D_F z)) :
    ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (P.valueFun ∘ γ)
        (⟪deriv (x ∘ γ) t,
            (G (toJoint (x (γ t)) (γ t))).fst +
              (partialFDerivX P.conC (x (γ t)) (γ t)).adjoint (lam (γ t))⟫_ℝ +
          ⟪deriv γ t,
            (G (toJoint (x (γ t)) (γ t))).snd +
              (partialFDerivTheta P.conC (x (γ t)) (γ t)).adjoint (lam (γ t))⟫_ℝ) t := by
  let γ_e : Eucl 1 → Eucl q := fun z ↦ γ (z.ofLp 0)
  have hxγ_def : IsDefinableMapIn O (euclToFin 1) (euclToFin n) (x ∘ γ_e) := hx_def.comp hγ_def
  have hlamγ_def : IsDefinableMapIn O (euclToFin 1) (euclToFin m) (lam ∘ γ_e) :=
    hlam_def.comp hγ_def
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hxγ_def hlamγ_def
  let ℱ : Fin (n + m) → (Fin 1 → ℝ) → ℝ :=
    Fin.addCases (fun i u ↦ (x (γ (u 0))).ofLp i) (fun j u ↦ (lam (γ (u 0))).ofLp j)
  have hℱ_def : ∀ k : Fin (n + m), O.IsDefinableFun Set.univ (ℱ k) := fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (hxγ_def.2 i).congr fun u _ ↦ by simp [ℱ, γ_e]
    · exact (hlamγ_def.2 j).congr fun u _ ↦ by simp [ℱ, γ_e]
  obtain ⟨𝒟, ⟨hcells, _, hcov⟩, _, _, hcell_funs⟩ :=
    O.exists_cellPartition_smooth_fin (k := 1) (hk := by omega) ∅
      (fun _ hA ↦ absurd hA (Finset.notMem_empty _))
      (fun _ : Fin (n + m) ↦ Set.univ) ℱ hℱ_def
  let Bad : Set ℝ := {t : ℝ |
    ¬ HasDerivAt (P.valueFun ∘ γ)
      (⟪deriv (x ∘ γ) t,
          (G (toJoint (x (γ t)) (γ t))).fst +
            (partialFDerivX P.conC (x (γ t)) (γ t)).adjoint (lam (γ t))⟫_ℝ +
        ⟪deriv γ t,
          (G (toJoint (x (γ t)) (γ t))).snd +
            (partialFDerivTheta P.conC (x (γ t)) (γ t)).adjoint (lam (γ t))⟫_ℝ) t}
  have hbad_cov : Bad ⊆ ⋃ C ∈ 𝒟, {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C} ∩ Bad := by
    intro t ht
    have ht_cov : (fun _ : Fin 1 ↦ t) ∈ ⋃ C ∈ 𝒟, C := hcov ▸ Set.mem_univ _
    obtain ⟨C, hC_mem, hC_pt⟩ := Set.mem_iUnion₂.mp ht_cov
    exact Set.mem_iUnion₂.mpr ⟨C, hC_mem, hC_pt, ht⟩
  have hbad_null : volume Bad = 0 := by
    refine measure_mono_null hbad_cov ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet 𝒟)).mpr fun C hC_mem ↦ ?_
    obtain ⟨τ, hC_cell⟩ := hcells C hC_mem
    cases τ with
    | graph τ' =>
      cases τ'
      cases hC_cell with
      | @graph _ _ B f _ _ =>
        have hsub : ({t : ℝ | (fun _ : Fin 1 ↦ t) ∈
            {z : Fin 1 → ℝ | Fin.init z ∈ B ∧ z (Fin.last 0) = f (Fin.init z)}} ∩
              Bad).Subsingleton := by
          rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, _⟩
          have h1 : t₁ = f (Fin.init (fun _ : Fin 1 ↦ t₁)) := by simpa using ht₁.2
          have h2 : t₂ = f (Fin.init (fun _ : Fin 1 ↦ t₂)) := by simpa using ht₂.2
          have hinit : Fin.init (fun _ : Fin 1 ↦ t₁) = Fin.init (fun _ : Fin 1 ↦ t₂) :=
            Subsingleton.elim _ _
          rw [h1, h2, hinit]
        exact hsub.countable.measure_zero volume
    | band τ' =>
      have hτ' : τ' = .nil := by cases τ'; rfl
      subst hτ'
      have hCo : IsOpen C := hC_cell.isOpen_of_dim_eq rfl
      let U : Set ℝ := {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ C}
      have hUo : IsOpen U := hCo.preimage (continuous_pi fun _ ↦ continuous_id)
      have hx_cd : ContDiffOn ℝ 1 (x ∘ γ) U := by
        have hcomp_pi : ContDiffOn ℝ 1 (fun t : ℝ ↦ fun i : Fin n ↦ (x (γ t)).ofLp i) U :=
          contDiffOn_pi.mpr fun i ↦ by
            have hf := isCellFunOn_real_contDiffOn
              (hcell_funs C hC_mem (.band .nil) hC_cell (Fin.castAdd m i) (Set.subset_univ C))
            simpa only [ℱ, Fin.addCases_left] using hf
        have heq : x ∘ γ = fun t ↦ (euclToFin n).symm (fun i ↦ (x (γ t)).ofLp i) := by
          ext t i; simp
        rw [heq]
        exact (euclToFin n).symm.contDiff.contDiffOn.comp hcomp_pi (Set.mapsTo_univ _ _)
      have hlam_cd : ContDiffOn ℝ 1 (lam ∘ γ) U := by
        have hcomp_pi : ContDiffOn ℝ 1 (fun t : ℝ ↦ fun j : Fin m ↦ (lam (γ t)).ofLp j) U :=
          contDiffOn_pi.mpr fun j ↦ by
            have hf := isCellFunOn_real_contDiffOn
              (hcell_funs C hC_mem (.band .nil) hC_cell (Fin.natAdd n j) (Set.subset_univ C))
            simpa only [ℱ, Fin.addCases_right] using hf
        have heq : lam ∘ γ = fun t ↦ (euclToFin m).symm (fun j ↦ (lam (γ t)).ofLp j) := by
          ext t j; simp
        rw [heq]
        exact (euclToFin m).symm.contDiff.contDiffOn.comp hcomp_pi (Set.mapsTo_univ _ _)
      exact open_cell_piece_chainRule hF_conv hC hγ_cd (fun t ↦ hpd (γ t))
        (fun t ↦ hG_mem (toJoint (x (γ t)) (γ t))) hUo hx_cd hlam_cd
  exact (measure_eq_zero_iff_ae_notMem.mp hbad_null).mono fun t ht ↦ by
    by_contra hnot; exact ht hnot

/-- **Main Theorem (Theorem 4.9, `paper.tex:833–845`, part 1)**: under `StandingAssumptions`, the
adjoint state method output set `P.asmOutputSet D_F` is a conservative field for the value
function `P.valueFun`. -/
theorem asmOutputSet_isPaperConservativeField {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsPaperConservativeField P.valueFun (P.asmOutputSet D_F) := by
  have hs := standingAssumptions_iff.mp h
  have hF_cons := isPaperConservativeField_iff.mp hs.1
  have hF_conv := hs.1.convexHull
  have hconv_cpt : ∀ z : JointSpace n q, IsCompact (_root_.convexHull ℝ (D_F z)) := by
    have hconv_i := isPaperConservativeField_iff.mp hF_conv
    exact isCompact_of_isLocallyBounded_hasClosedGraph hconv_i.2.1 hconv_i.2.2.1
  have hconv_ne : ∀ z : JointSpace n q, (_root_.convexHull ℝ (D_F z)).Nonempty :=
    (isPaperConservativeField_iff.mp hF_conv).2.2.2.1
  obtain ⟨G, hG_def, hG_mem, hG_dense⟩ :=
    exists_definable_castaing (jointToFin n q) (jointToFin n q) hs.2.2.1.convexHull hconv_cpt
      hconv_ne
  obtain ⟨xSeq, lamSeq, hx_def, hlam_def, hpd_mem, hasm_dense⟩ :=
    exists_definable_castaing_primalDualSol h
  have hf_lip := locallyLipschitz_valueFun_of_standingAssumptions h
  have hf_def := isDefinableFunIn_valueFun hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
  have hbdd_asm := isLocallyBoundedMap_asmOutputSet h
  have hcl_asm := hasClosedGraph_asmOutputSet h
  have hne_asm := nonempty_asmOutputSet_of_standingAssumptions h
  have hasm_def := isDefinableSetValuedIn_asmOutputSet h
  refine isPaperConservativeField_of_definable_curve_chainRule O (euclToFin q) hf_lip hf_def
    hbdd_asm hcl_asm hne_asm hasm_def ?_
  intro γ hγ_cd hγ_def
  have hae_lk : ∀ ℓ k : ℕ, ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (P.valueFun ∘ γ)
        (⟪deriv (xSeq ℓ ∘ γ) t,
            (G k (toJoint (xSeq ℓ (γ t)) (γ t))).fst +
              (partialFDerivX P.conC (xSeq ℓ (γ t)) (γ t)).adjoint (lamSeq ℓ (γ t))⟫_ℝ +
          ⟪deriv γ t,
            (G k (toJoint (xSeq ℓ (γ t)) (γ t))).snd +
              (partialFDerivTheta P.conC (xSeq ℓ (γ t)) (γ t)).adjoint (lamSeq ℓ (γ t))⟫_ℝ) t :=
    fun ℓ k ↦ curve_selection_chainRule hF_conv hs.2.2.2.1 hγ_cd hγ_def (hx_def ℓ) (hlam_def ℓ)
      (hpd_mem ℓ) (hG_mem k)
  filter_upwards [ae_all_iff.mpr fun ℓ ↦ ae_all_iff.mpr (hae_lk ℓ)] with t ht u hu
  have hu_base := ht 0 0
  have hd_diff : HasDerivAt (P.valueFun ∘ γ) (deriv (P.valueFun ∘ γ) t) t := by
    rw [hu_base.deriv]; exact hu_base
  have hdense_u : ∀ ℓ : ℕ, ∀ u' : Eucl q,
      toJoint (0 : Eucl n) u' ∈ _root_.convexHull ℝ (D_F (toJoint (xSeq ℓ (γ t)) (γ t))) +
        ({(fderiv ℝ P.conC (toJoint (xSeq ℓ (γ t)) (γ t))).adjoint (lamSeq ℓ (γ t))} :
          Set (JointSpace n q)) →
      ⟪deriv γ t, u'⟫_ℝ = deriv (P.valueFun ∘ γ) t := by
    intro ℓ u' hu'
    obtain ⟨g₀, hg₀, w, hw, hsum⟩ := Set.mem_add.mp hu'
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hC_at := (hs.2.2.2.1.differentiable one_ne_zero) (toJoint (xSeq ℓ (γ t)) (γ t))
    let Φ : JointSpace n q → ℝ := fun g ↦
      ⟪deriv (xSeq ℓ ∘ γ) t,
          g.fst + (partialFDerivX P.conC (xSeq ℓ (γ t)) (γ t)).adjoint (lamSeq ℓ (γ t))⟫_ℝ +
        ⟪deriv γ t,
          g.snd + (partialFDerivTheta P.conC (xSeq ℓ (γ t)) (γ t)).adjoint (lamSeq ℓ (γ t))⟫_ℝ
    have hΦ_cont : Continuous Φ :=
      (continuous_const.inner (𝕜 := ℝ)
        (((ContinuousLinearMap.fst ℝ (Eucl n) (Eucl q)).continuous.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).continuous).add
          continuous_const)).add
        (continuous_const.inner (𝕜 := ℝ)
          (((ContinuousLinearMap.snd ℝ (Eucl n) (Eucl q)).continuous.comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).continuous).add
            continuous_const))
    have hg₀_cl : g₀ ∈ _root_.closure (Set.range fun k : ℕ ↦ G k (toJoint (xSeq ℓ (γ t)) (γ t))) :=
      hG_dense _ ▸ hg₀
    rw [Metric.mem_closure_iff] at hg₀_cl
    have hΦ_eq : Φ g₀ = deriv (P.valueFun ∘ γ) t := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := g₀)) ε hε
      obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := hg₀_cl δ hδ_pos
      have hle := (hδ (by rwa [dist_comm] at hdist)).le
      dsimp only [Φ] at hle
      rwa [← (ht ℓ k).deriv, dist_comm] at hle
    have hsum_adj : g₀ + (fderiv ℝ P.conC (toJoint (xSeq ℓ (γ t)) (γ t))).adjoint (lamSeq ℓ (γ t)) =
        toJoint 0 u' := hsum
    rw [fderiv_adjoint_eq_toJoint hC_at, ← toJoint_fst_snd g₀, ← toJoint_add,
      toJoint_inj] at hsum_adj
    dsimp only [Φ] at hΦ_eq
    rw [hsum_adj.1, hsum_adj.2, inner_zero_right, zero_add] at hΦ_eq
    exact hΦ_eq
  rw [hasm_dense (γ t), Metric.mem_closure_iff] at hu
  have hcont_u : Continuous (fun v : Eucl q ↦ ⟪deriv γ t, v⟫_ℝ) :=
    continuous_const.inner (𝕜 := ℝ) continuous_id
  have hval_u : ⟪deriv γ t, u⟫_ℝ = deriv (P.valueFun ∘ γ) t := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_u.continuousAt (x := u)) ε hε
    obtain ⟨u', hu'_mem, hdist⟩ := hu δ hδ_pos
    obtain ⟨ℓ, hu'ℓ⟩ := Set.mem_iUnion.mp hu'_mem
    have hle := (hδ (by rwa [dist_comm] at hdist)).le
    rw [hdense_u ℓ u' hu'ℓ, dist_comm] at hle
    exact hle
  rwa [hval_u]

/-- **Main Theorem (Theorem 4.9, `paper.tex:833–845`, part 2)**: under `StandingAssumptions`, the
Clarke generalized gradient of `P.valueFun` is everywhere contained in
`conv (P.asmOutputSet D_F θ)`. -/
theorem clarkeGradSubdiff_valueFun_subset_convexHull_asmOutputSet {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) (θ : EuclideanSpace ℝ (Fin q)) :
    VariationalAnalysis.clarkeGradSubdiff P.valueFun θ ⊆
      _root_.convexHull ℝ (P.asmOutputSet D_F θ) :=
  clarkeGradSubdiff_subset_convexHull_of_conservative (asmOutputSet_isPaperConservativeField h) θ

end MainConicTheorem

section SmoothReductionAndCorollaries

/-- Reduction of `SmoothStandingAssumptionsGen` (for an arbitrary o-minimal structure `O`) to
conic `StandingAssumptions` on `P.toConic` with conservative field `{gradient P.objF ·}`. -/
theorem standingAssumptions_toConic_of_smoothStandingAssumptionsGen {n q m p : ℕ}
    {P : ParamNLP n q m p} {O : Real.OMinimalStructure}
    (h : SmoothStandingAssumptionsGen P O) :
    StandingAssumptions P.toConic O (fun z ↦ {gradient P.objF z}) := by
  obtain ⟨hF_cd, hG_cd, hH_cd, hF_def, hG_def, hH_def, hMFCQ, hne, hbdd⟩ :=
    smoothStandingAssumptionsGen_iff.mp h
  have hDF_cons : IsPaperConservativeField P.toConic.objF (fun z ↦ {gradient P.objF z}) := by
    rw [ParamNLP.toConic_objF]
    exact isPaperConservativeField_gradient_of_contDiff hF_cd
  have hgrad_def : IsDefinableMapIn O (jointToFin n q) (jointToFin n q) (gradient P.objF) :=
    isDefinableMapIn_gradient_of_contDiff (jointToFin n q) hF_cd hF_def
  have hDF_def : IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q)
      (fun z ↦ {gradient P.objF z}) := by
    rw [isDefinableSetValuedIn_iff]
    refine (isDefinableMap_iff_graph.mp (isDefinableMapIn_iff.mp hgrad_def)).of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ContinuousLinearEquiv.symm_apply_eq]
    rfl
  have hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin (m + p)) P.toConic.conC := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hG_def hH_def ⊢
    refine ⟨Real.OMinimalStructure.IsDefinable.univ O (n + q), fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (hG_def.2 i).congr fun v _ ↦ by simp [ParamNLP.toConic_conC]
    · exact (hH_def.2 j).congr fun v _ ↦ by simp [ParamNLP.toConic_conC]
  have hK_def : IsDefinableIn O (euclToFin (m + p))
      (P.toConic.coneK : Set (EuclideanSpace ℝ (Fin (m + p)))) := by
    rw [isDefinableIn_iff, P.toConic_coneK]
    have hU := Real.OMinimalStructure.IsDefinable.univ O (m + p)
    have h1 : O.IsDefinable {v : Fin (m + p) → ℝ | ∀ i : Fin m, v (Fin.castAdd p i) ≤ 0} :=
      (Real.OMinimalStructure.IsDefinable.iInter_fin (k := m) fun i ↦
        Real.OMinimalStructure.IsDefinable.le_fun
          (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd p i))
          (Real.OMinimalStructure.IsDefinableFun.const hU 0)).of_eq (by ext v; simp)
    have h2 : O.IsDefinable {v : Fin (m + p) → ℝ | ∀ j : Fin p, v (Fin.natAdd m j) = 0} :=
      (Real.OMinimalStructure.IsDefinable.iInter_fin (k := p) fun j ↦
        Real.OMinimalStructure.IsDefinable.eq_fun
          (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd m j))
          (Real.OMinimalStructure.IsDefinableFun.const hU 0)).of_eq (by ext v; simp)
    refine (h1.inter h2).of_eq ?_
    ext v
    rw [Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨hvm, hvp⟩
      refine ⟨(euclToFin (m + p)).symm v, ?_, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      rw [SetLike.mem_coe, mem_coneOrthantEq_iff]
      exact ⟨fun i ↦ by simpa using hvm i, fun j ↦ by simpa using hvp j⟩
    · rintro ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, mem_coneOrthantEq_iff] at hw
      exact ⟨fun i ↦ by simpa using hw.1 i, fun j ↦ by simpa using hw.2 j⟩
  have hRCQ : ∀ θ x, x ∈ P.toConic.feasibleSet θ → P.toConic.HasRCQ x θ := fun θ x hx ↦
    (hasMFCQ_iff_toConic_hasRCQ hG_cd hH_cd x θ).mp
      (hMFCQ θ x (P.mem_feasibleSet_iff.mp (P.toConic_feasibleSet θ ▸ hx)))
  have hne' : ∀ θ, (P.toConic.primalSol θ).Nonempty := fun θ ↦ P.toConic_primalSol θ ▸ hne θ
  have hbdd' : IsLocallyBoundedMap P.toConic.primalSol := by
    have heq : P.toConic.primalSol = P.primalSol := funext P.toConic_primalSol
    rwa [heq]
  exact standingAssumptions_iff.mpr ⟨hDF_cons, P.toConic_objF ▸ hF_def, hDF_def,
    contDiff_toConic_conC hG_cd hH_cd, hC_def, hK_def, hRCQ, hne', hbdd'⟩

/-- **Smooth Definable Adjoint Theorem** (Remark 2.6, `paper.tex:505–507`): for `ParamNLP` under
`SmoothStandingAssumptionsGen P O`, `P.asmOutputSet` is a conservative field for `P.valueFun`. -/
theorem asmOutputSet_smooth_isPaperConservativeField_gen {n q m p : ℕ} {P : ParamNLP n q m p}
    {O : Real.OMinimalStructure} (h : SmoothStandingAssumptionsGen P O) :
    IsPaperConservativeField P.valueFun P.asmOutputSet := by
  have hs := smoothStandingAssumptionsGen_iff.mp h
  have hcon := asmOutputSet_isPaperConservativeField
    (standingAssumptions_toConic_of_smoothStandingAssumptionsGen h)
  have hval : P.toConic.valueFun = P.valueFun := funext P.toConic_valueFun
  have hasm : P.toConic.asmOutputSet (fun z ↦ {gradient P.objF z}) = P.asmOutputSet :=
    funext fun θ ↦ (asmOutputSet_eq_toConic hs.1 hs.2.1 hs.2.2.1 θ).symm
  rwa [hval, hasm] at hcon

/-- **Smooth Semialgebraic Adjoint Theorem (Theorem 2.4, `paper.tex:471–480`, part 1)**: under
`SmoothStandingAssumptions P`, `P.asmOutputSet` is a conservative field for `P.valueFun`. -/
theorem asmOutputSet_smooth_isPaperConservativeField {n q m p : ℕ} {P : ParamNLP n q m p}
    (h : SmoothStandingAssumptions P) :
    IsPaperConservativeField P.valueFun P.asmOutputSet :=
  asmOutputSet_smooth_isPaperConservativeField_gen (smoothStandingAssumptions_iff.mp h)

/-- **Smooth Semialgebraic Chain Rule (Theorem 2.4, `paper.tex:471–480`, part 2)**: along any
locally Lipschitz curve `θ : ℝ → ℝ^q`, `f ∘ θ` satisfies the chain rule with every
`u ∈ P.asmOutputSet (θ t)` for almost all `t ∈ ℝ`. -/
theorem ae_hasDerivAt_valueFun_of_smoothStandingAssumptions {n q m p : ℕ} {P : ParamNLP n q m p}
    {O : Real.OMinimalStructure} (h : SmoothStandingAssumptionsGen P O)
    {θ : ℝ → EuclideanSpace ℝ (Fin q)} (hθ : LocallyLipschitz θ) :
    ∀ᵐ t : ℝ ∂volume, ∀ u ∈ P.asmOutputSet (θ t),
      HasDerivAt (P.valueFun ∘ θ) ⟪deriv θ t, u⟫_ℝ t :=
  (asmOutputSet_smooth_isPaperConservativeField_gen h).ae_hasDerivAt_comp_locallyLipschitz hθ

/-- **ASM Selection Chain Rule (Theorem 2.4, `paper.tex:471–480`, selection form)**: for any
selection `ASM : ℝ^q → ℝ^q` with `∀ θ, ASM θ ∈ P.asmOutputSet θ` and any locally Lipschitz curve
`θ`, `d/dt f(θ(t)) = ⟨ASM(θ(t)), deriv θ t⟩` almost everywhere on `ℝ`. -/
theorem asmSelection_ae_hasDerivAt_of_smoothStandingAssumptions {n q m p : ℕ}
    {P : ParamNLP n q m p} {O : Real.OMinimalStructure} (h : SmoothStandingAssumptionsGen P O)
    {ASM : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hASM : ∀ x : EuclideanSpace ℝ (Fin q), ASM x ∈ P.asmOutputSet x)
    {θ : ℝ → EuclideanSpace ℝ (Fin q)} (hθ : LocallyLipschitz θ) :
    ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (P.valueFun ∘ θ) ⟪ASM (θ t), deriv θ t⟫_ℝ t := by
  filter_upwards [ae_hasDerivAt_valueFun_of_smoothStandingAssumptions h hθ] with t ht
  rw [real_inner_comm]
  exact ht (ASM (θ t)) (hASM (θ t))

/-- **Dini Directional Derivative Bounds (Remark 2.5(iv), `paper.tex:496–500`)**: the extrema of
`u ↦ ⟪u, d⟫_ℝ` over `P.asmOutputSet D_F θ` sandwich the lower and upper right Dini directional
derivatives of `P.valueFun` at `θ` in direction `d`. -/
theorem dini_deriv_bounds_of_asmOutputSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) (θ d : EuclideanSpace ℝ (Fin q)) :
    (P.asmOutputSet D_F θ).Nonempty ∧ IsCompact (P.asmOutputSet D_F θ) ∧
      IsLeast ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ)
        (sInf ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ)) ∧
      IsGreatest ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ)
        (sSup ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ)) ∧
      sInf ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ) ≤
        Filter.liminf (fun t : ℝ ↦ (P.valueFun (θ + t • d) - P.valueFun θ) / t) (𝓝[>] 0) ∧
      Filter.liminf (fun t : ℝ ↦ (P.valueFun (θ + t • d) - P.valueFun θ) / t) (𝓝[>] 0) ≤
        Filter.limsup (fun t : ℝ ↦ (P.valueFun (θ + t • d) - P.valueFun θ) / t) (𝓝[>] 0) ∧
      Filter.limsup (fun t : ℝ ↦ (P.valueFun (θ + t • d) - P.valueFun θ) / t) (𝓝[>] 0) ≤
        sSup ((fun v : EuclideanSpace ℝ (Fin q) ↦ ⟪v, d⟫_ℝ) '' P.asmOutputSet D_F θ) :=
  dini_deriv_bounds_of_conservative (asmOutputSet_isPaperConservativeField h) θ d

end SmoothReductionAndCorollaries

section ClarkeInstantiationAndPartialCase

/-- Realizing `D_F = ∂^c F` in `StandingAssumptions` (Example 4.10, `paper.tex:847–850`): any
locally Lipschitz, o-minimal definable objective `P.objF` yields a conservative, definable field
`VariationalAnalysis.clarkeGradSubdiff P.objF` satisfying `StandingAssumptions`. -/
theorem standingAssumptions_clarkeGradSubdiff {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} (hF_lip : LocallyLipschitz P.objF)
    (hF_def : IsDefinableFunIn O (jointToFin n q) P.objF)
    (hC_cd : ContDiff ℝ 1 P.conC)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))))
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol) :
    StandingAssumptions P O (VariationalAnalysis.clarkeGradSubdiff P.objF) :=
  standingAssumptions_iff.mpr
    ⟨clarkeGradSubdiff_isPaperConservativeField O (jointToFin n q) hF_lip hF_def,
      hF_def, isDefinableSetValuedIn_clarkeGradSubdiff (jointToFin n q) hF_def,
      hC_cd, hC_def, hK_def, hRCQ, hne, hbdd⟩

/-- Parametric subdifferentiation formula (Equation (4.7), `paper.tex:822–824`, and Example 4.10,
`paper.tex:847–850`): with `D_F = ∂^c F`, `conv (P.asmOutputSet (∂^c F))` is a conservative field
for `P.valueFun` containing `∂^c (P.valueFun) θ`. -/
theorem convexHull_asmOutputSet_clarke_isPaperConservativeField {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    (hF_lip : LocallyLipschitz P.objF)
    (hF_def : IsDefinableFunIn O (jointToFin n q) P.objF)
    (hC_cd : ContDiff ℝ 1 P.conC)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))))
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol) :
    IsPaperConservativeField P.valueFun
      (fun θ ↦ _root_.convexHull ℝ
        (P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff P.objF) θ)) ∧
      ∀ θ : EuclideanSpace ℝ (Fin q),
        VariationalAnalysis.clarkeGradSubdiff P.valueFun θ ⊆
          _root_.convexHull ℝ
            (P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff P.objF) θ) := by
  have hst := standingAssumptions_clarkeGradSubdiff hF_lip hF_def hC_cd hC_def hK_def hRCQ hne hbdd
  exact ⟨(asmOutputSet_isPaperConservativeField hst).convexHull,
    clarkeGradSubdiff_valueFun_subset_convexHull_asmOutputSet hst⟩

/-- Optional Lagrange multiplier set using the Clarke partial subdifferential `∂_x^c F(x, θ)`
(Example 4.10, `paper.tex:847–850`). -/
def partialClarkeMultMap {n q m : ℕ} (P : ParamConicProgram n q m)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {lam ∈ P.coneK.polar | ⟪lam, P.conC (toJoint x θ)⟫_ℝ = 0 ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      partialClarkeSubdiff P.objF x θ +
        ({(partialFDerivX P.conC x θ).adjoint lam} : Set (EuclideanSpace ℝ (Fin n)))}

/-- Optional ASM output set using multipliers in `partialClarkeMultMap` (Example 4.10,
`paper.tex:847–850`). -/
def partialClarkeAsmOutputSet {n q m : ℕ} (P : ParamConicProgram n q m)
    (θ : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin q)) :=
  {u | ∃ (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)),
    x ∈ P.primalSol θ ∧ lam ∈ partialClarkeMultMap P x θ ∧
    toJoint (0 : EuclideanSpace ℝ (Fin n)) u ∈
      VariationalAnalysis.clarkeGradSubdiff P.objF (toJoint x θ) +
        ({(fderiv ℝ P.conC (toJoint x θ)).adjoint lam} : Set (JointSpace n q))}

theorem partialClarkeMultMap_subset_multMap {n q m : ℕ} (P : ParamConicProgram n q m)
    (hF : LocallyLipschitz P.objF) (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin q)) :
    partialClarkeMultMap P x θ ⊆ P.multMap (VariationalAnalysis.clarkeGradSubdiff P.objF) x θ := by
  rintro lam ⟨hpol, hcomp, hstat⟩
  rw [ParamConicProgram.mem_multMap_iff]
  refine ⟨hpol, hcomp, ?_⟩
  obtain ⟨v, hv, w, hw, hsum⟩ := Set.mem_add.mp hstat
  have hv' : v ∈ _root_.convexHull ℝ
      (partialField (VariationalAnalysis.clarkeGradSubdiff P.objF) x θ) :=
    subset_convexHull ℝ _ (partialClarkeSubdiff_subset_partialField_clarkeGradSubdiff hF x θ hv)
  exact Set.mem_add.mpr ⟨v, hv', w, hw, hsum⟩

theorem nonempty_partialClarkeMultMap {n q m : ℕ} {P : ParamConicProgram n q m}
    (hF : LocallyLipschitz P.objF) (hC : ContDiff ℝ 1 P.conC)
    {θ : EuclideanSpace ℝ (Fin q)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.primalSol θ) (hRCQ : P.HasRCQ x θ) :
    (partialClarkeMultMap P x θ).Nonempty := by
  obtain ⟨lam, hpol, hcomp, hstat⟩ := exists_clarke_kkt_multiplier_of_mem_primalSol hF hC hx hRCQ
  exact ⟨lam, hpol, hcomp, hstat⟩

theorem nonempty_partialClarkeAsmOutputSet {n q m : ℕ} {P : ParamConicProgram n q m}
    (hF : LocallyLipschitz P.objF) (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty) (θ : EuclideanSpace ℝ (Fin q)) :
    (partialClarkeAsmOutputSet P θ).Nonempty := by
  obtain ⟨x, hx⟩ := hne θ
  obtain ⟨lam, hpol, hcomp, hstat⟩ :=
    nonempty_partialClarkeMultMap hF hC hx (hRCQ θ x (P.mem_primalSol_iff.mp hx).1)
  obtain ⟨v, hv, w1, hw1, hsum⟩ := Set.mem_add.mp hstat
  rw [Set.mem_singleton_iff] at hw1
  subst hw1
  have hv_proj := partialClarkeSubdiff_subset_partialField_clarkeGradSubdiff hF x θ hv
  rw [mem_partialField_iff] at hv_proj
  obtain ⟨wθ, hwθ⟩ := hv_proj
  have hC_at := (hC.differentiable one_ne_zero) (toJoint x θ)
  let u : Eucl q := wθ + (partialFDerivTheta P.conC x θ).adjoint lam
  refine ⟨u, x, lam, hx, ⟨hpol, hcomp, hstat⟩, ?_⟩
  refine Set.mem_add.mpr ⟨toJoint v wθ, hwθ, (fderiv ℝ P.conC (toJoint x θ)).adjoint lam,
    Set.mem_singleton _, ?_⟩
  rw [fderiv_adjoint_eq_toJoint hC_at, ← toJoint_add, toJoint_inj]
  exact ⟨hsum, rfl⟩

theorem partialClarkeAsmOutputSet_subset_asmOutputSet {n q m : ℕ} (P : ParamConicProgram n q m)
    (hF : LocallyLipschitz P.objF) (θ : EuclideanSpace ℝ (Fin q)) :
    partialClarkeAsmOutputSet P θ ⊆
      P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff P.objF) θ := by
  rintro u ⟨x, lam, hx, hlam, hu⟩
  rw [ParamConicProgram.mem_asmOutputSet_iff]
  refine ⟨x, lam, ?_, ?_⟩
  · simpa [← toJoint_def] using
      And.intro hx (partialClarkeMultMap_subset_multMap P hF x θ hlam)
  · obtain ⟨g, hg, w, hw, hsum⟩ := Set.mem_add.mp hu
    exact Set.mem_add.mpr ⟨g, subset_convexHull ℝ _ hg, w, hw, hsum⟩

/-- Any selection from the partial Clarke adjoint state output set `partialClarkeAsmOutputSet`
(Example 4.10, `paper.tex:847–850`) is a selection of the conservative field
`P.asmOutputSet (VariationalAnalysis.clarkeGradSubdiff P.objF)` and satisfies the chain rule
almost everywhere along every locally Lipschitz curve. -/
theorem partialClarkeAsmOutputSet_selection_ae_hasDerivAt {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    (hF_lip : LocallyLipschitz P.objF)
    (hF_def : IsDefinableFunIn O (jointToFin n q) P.objF)
    (hC_cd : ContDiff ℝ 1 P.conC)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))))
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol)
    {ASM : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hASM : ∀ θ : EuclideanSpace ℝ (Fin q), ASM θ ∈ partialClarkeAsmOutputSet P θ)
    {γ : ℝ → EuclideanSpace ℝ (Fin q)} (hγ : LocallyLipschitz γ) :
    ∀ᵐ t : ℝ ∂volume,
      HasDerivAt (P.valueFun ∘ γ) ⟪ASM (γ t), deriv γ t⟫_ℝ t := by
  have hst := standingAssumptions_clarkeGradSubdiff hF_lip hF_def hC_cd hC_def hK_def hRCQ hne hbdd
  have hcons := asmOutputSet_isPaperConservativeField hst
  filter_upwards [hcons.ae_hasDerivAt_comp_locallyLipschitz hγ] with t ht
  rw [real_inner_comm]
  exact ht (ASM (γ t)) (partialClarkeAsmOutputSet_subset_asmOutputSet P hF_lip (γ t) (hASM (γ t)))

end ClarkeInstantiationAndPartialCase

end Papers.arxiv_2603_26503

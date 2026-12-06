module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Papers.arxiv_2609_01034.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Multiscale Taylor Expansions and Sharp-Valley Order Hierarchy (`arXiv:2609.01034v1`)

This module formalizes the multiscale Taylor expansions across $(t_1, t_2, t_3) =
(k, \varepsilon^{1/2} k, \varepsilon k)$, the order-by-order gradient descent hierarchy, the
sharp-valley coordinate equations along $V = \{0\} \times Y$, the spectral split on
$C \oplus^\perp C^\perp$, the Loewner kernel derivative vanishing identity on $V_{\mathrm{S}}$,
and the codimension-one scalar sharpness bridges (including
`nonneg_iff_traceCLM_nonneg_of_finrank_eq_one`) in Raphaël Berthier, *"The Multiple Timescales of
Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow"*
(`arXiv:2609.01034v1`), under standard Lean axioms (`notes.tex`, Section 4.2 and Appendices A--C).
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Asymptotic Order-Matching Extraction at $\varepsilon \to 0^+$ -/

private theorem tendsto_sqrt_Ioi_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem isLittleO_one_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] {l : Filter ℝ}
    {f : ℝ → E} (hf : Tendsto f l (𝓝 0)) : f =o[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_iff]; intro c hc
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds hc)] with x hx
  simpa using hx.le

section AsymptoticExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eq_zero_of_smul_isLittleO_Ioi {φ : ℝ → ℝ} {c : E}
    (hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < φ ε) (ho : (fun ε : ℝ ↦ φ ε • c) =o[𝓝[>] (0 : ℝ)] φ) :
    c = 0 := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  by_contra hc
  obtain ⟨ε, hle, hφ⟩ := ((ho.def (half_pos (norm_pos_iff.mpr hc))).and hpos).exists
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hφ] at hle
  nlinarith [norm_pos_iff.mpr hc]

private theorem isLittleO_smul_const_Ioi {φ ψ : ℝ → ℝ} (h : φ =o[𝓝[>] (0 : ℝ)] ψ) (c : E) :
    (fun ε : ℝ ↦ φ ε • c) =o[𝓝[>] (0 : ℝ)] ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [isLittleO_iff]; intro δ hδ
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    filter_upwards [h.def (div_pos hδ hc_pos)] with ε hε
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hε (norm_nonneg c)).trans_eq (by field_simp [hc_pos.ne'])

private theorem isLittleO_id_sqrt_Ioi : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] Real.sqrt := by
  rw [isLittleO_iff]; intro δ hδ
  filter_upwards [self_mem_nhdsWithin, tendsto_sqrt_Ioi_zero.eventually (gt_mem_nhds hδ)] with ε
    hε hεδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, abs_of_pos (Real.sqrt_pos.mpr hε)]
  conv_lhs => rw [← Real.mul_self_sqrt hε.le]
  exact mul_le_mul_of_nonneg_right hεδ.le (Real.sqrt_nonneg ε)

private theorem isLittleO_sqrt_one_Ioi : Real.sqrt =o[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isLittleO_one_of_tendsto_zero tendsto_sqrt_Ioi_zero

/-- Order-matching extraction up to $o(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem extract_orders_2 {c₀ c₁ c₂ : E}
    (h : (fun ε : ℝ ↦ c₀ + Real.sqrt ε • c₁ + ε • c₂) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hid_one := isLittleO_id_sqrt_Ioi.trans isLittleO_sqrt_one_Ioi
  have hc₀_one : (fun _ : ℝ ↦ (1 : ℝ) • c₀) =o[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa using ((h.trans hid_one).sub (isLittleO_smul_const_Ioi hid_one c₂)).sub
      (isLittleO_smul_const_Ioi isLittleO_sqrt_one_Ioi c₁)
  have hc₀ : c₀ = 0 :=
    eq_zero_of_smul_isLittleO_Ioi (Filter.Eventually.of_forall fun _ ↦ one_pos) hc₀_one
  subst hc₀
  have hc₁_sqrt : (fun ε : ℝ ↦ Real.sqrt ε • c₁) =o[𝓝[>] (0 : ℝ)] Real.sqrt := by
    simpa using (h.trans isLittleO_id_sqrt_Ioi).sub
      (isLittleO_smul_const_Ioi isLittleO_id_sqrt_Ioi c₂)
  have hc₁ : c₁ = 0 := eq_zero_of_smul_isLittleO_Ioi
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using Real.sqrt_pos.mpr hε) hc₁_sqrt
  subst hc₁
  exact ⟨rfl, rfl, eq_zero_of_smul_isLittleO_Ioi self_mem_nhdsWithin (by simpa using h)⟩

/-- Order-matching extraction up to $o(\varepsilon^{3/2})$ as $\varepsilon \to 0^+$. -/
theorem extract_orders_3 {c₀ c₁ c₂ c₃ : E}
    (h : (fun ε : ℝ ↦ c₀ + Real.sqrt ε • c₁ + ε • c₂ + (ε * Real.sqrt ε) • c₃)
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε)) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hmul : (fun ε : ℝ ↦ ε * Real.sqrt ε) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    simpa [mul_comm] using
      (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).mul_isLittleO isLittleO_sqrt_one_Ioi
  have h012 : (fun ε : ℝ ↦ c₀ + Real.sqrt ε • c₁ + ε • c₂) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    simpa using (h.trans hmul).sub (isLittleO_smul_const_Ioi hmul c₃)
  obtain ⟨rfl, rfl, rfl⟩ := extract_orders_2 h012
  refine ⟨rfl, rfl, rfl, eq_zero_of_smul_isLittleO_Ioi ?_ (by simpa using h)⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos hε (Real.sqrt_pos.mpr hε)

end AsymptoticExtraction

/-! ### 2. LHS Multiscale Shift Taylor Expansion -/

section LHSShiftTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partialT2_eq_fderiv {F : ℝ → ℝ → E}
    (hF : Differentiable ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    partialT2 F t₂ t₃ = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (t₂, t₃) (1, 0) := by
  rw [partialT2_def]
  simpa [Function.comp_def] using ((hF (t₂, t₃)).hasFDerivAt.comp_hasDerivAt t₂
    ((hasDerivAt_id' t₂).prodMk (hasDerivAt_const t₂ t₃))).deriv

private theorem partialT3_eq_fderiv {F : ℝ → ℝ → E}
    (hF : Differentiable ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    partialT3 F t₂ t₃ = fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (t₂, t₃) (0, 1) := by
  rw [partialT3_def]
  simpa [Function.comp_def] using ((hF (t₂, t₃)).hasFDerivAt.comp_hasDerivAt t₃
    ((hasDerivAt_const t₃ t₂).prodMk (hasDerivAt_id' t₃))).deriv

private theorem contDiff_partial_aux {F : ℝ → ℝ → E} {m n : WithTop ℕ∞}
    (hF : ContDiff ℝ n (fun p : ℝ × ℝ ↦ F p.1 p.2)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialT2 F p.1 p.2) ∧
      ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialT3 F p.1 p.2) := by
  have hd := hF.differentiable fun h0 ↦ not_le_of_gt (by simp : (0 : WithTop ℕ∞) < m + 1) (h0 ▸ hmn)
  have h1 : (fun p : ℝ × ℝ ↦ partialT2 F p.1 p.2) =
      (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    funext fun p ↦ partialT2_eq_fderiv hd p.1 p.2
  have h2 : (fun p : ℝ × ℝ ↦ partialT3 F p.1 p.2) =
      (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    funext fun p ↦ partialT3_eq_fderiv hd p.1 p.2
  exact ⟨h1 ▸ (ContinuousLinearMap.apply ℝ E _).contDiff.comp (hF.fderiv_right hmn),
    h2 ▸ (ContinuousLinearMap.apply ℝ E _).contDiff.comp (hF.fderiv_right hmn)⟩

private theorem partialT3_partialT2_eq {F : ℝ → ℝ → E}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    partialT3 (partialT2 F) t₂ t₃ = partialT2 (partialT3 F) t₂ t₃ := by
  set G := fun p : ℝ × ℝ ↦ F p.1 p.2
  have hdG := hF.differentiable (by norm_num)
  have hd1 := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  obtain ⟨hp2, hp3⟩ := contDiff_partial_aux hF (m := 1) (by norm_num)
  have h1 : (fun p : ℝ × ℝ ↦ partialT2 F p.1 p.2) =
      (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ G :=
    funext fun p ↦ partialT2_eq_fderiv hdG p.1 p.2
  have h2 : (fun p : ℝ × ℝ ↦ partialT3 F p.1 p.2) =
      (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ G :=
    funext fun p ↦ partialT3_eq_fderiv hdG p.1 p.2
  rw [partialT3_eq_fderiv (hp2.differentiable one_ne_zero),
    partialT2_eq_fderiv (hp3.differentiable one_ne_zero), h1, h2,
    (HasFDerivAt.comp (t₂, t₃) (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt
      (hd1 (t₂, t₃)).hasFDerivAt).fderiv,
    (HasFDerivAt.comp (t₂, t₃) (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt
      (hd1 (t₂, t₃)).hasFDerivAt).fderiv]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private theorem hasDerivAt_parabolic {F : ℝ → ℝ → E}
    (hF : Differentiable ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ F (t₂ + r) (t₃ + r ^ 2))
      (partialT2 F (t₂ + s) (t₃ + s ^ 2) + (2 * s) • partialT3 F (t₂ + s) (t₃ + s ^ 2)) s := by
  have hγ₂ : HasDerivAt (fun r : ℝ ↦ t₃ + r ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id' s).pow 2).const_add t₃
  have hcomp := (hF (t₂ + s, t₃ + s ^ 2)).hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id' s).const_add t₂).prodMk hγ₂)
  change HasDerivAt (fun r : ℝ ↦ F (t₂ + r) (t₃ + r ^ 2)) _ s at hcomp
  have hsplit : ((1 : ℝ), 2 * s) = ((1 : ℝ), (0 : ℝ)) + (2 * s) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  exact hcomp.congr_deriv
    (by rw [hsplit, map_add, map_smul, partialT2_eq_fderiv hF, partialT3_eq_fderiv hF])

omit [NormedSpace ℝ E] in
private theorem shift_sub_isLittleO_one {F : ℝ → ℝ → E}
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ F (t₂ + Real.sqrt ε) (t₃ + ε) - F t₂ t₃)
      =o[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine isLittleO_one_of_tendsto_zero (tendsto_sub_nhds_zero_iff.mpr
    (hF.continuousAt.tendsto.comp (Filter.Tendsto.prodMk_nhds ?_ ?_)))
  · simpa using tendsto_const_nhds.add tendsto_sqrt_Ioi_zero
  · simpa using tendsto_const_nhds.add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)))

private theorem shift_sub_taylor1_isLittleO {F : ℝ → ℝ → E}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ (F (t₂ + Real.sqrt ε) (t₃ + ε) - F t₂ t₃) - Real.sqrt ε • partialT2 F t₂ t₃)
      =o[𝓝[>] (0 : ℝ)] Real.sqrt := by
  let ψ : ℝ → E := fun s ↦ F (t₂ + s) (t₃ + s ^ 2)
  have hψ : ContDiff ℝ 1 ψ :=
    hF.comp ((contDiff_const.add contDiff_id).prodMk (contDiff_const.add (contDiff_id.pow 2)))
  have hdψ0 : deriv ψ 0 = partialT2 F t₂ t₃ := by
    simpa [ψ] using (hasDerivAt_parabolic (hF.differentiable one_ne_zero) t₂ t₃ 0).deriv
  refine ((taylor_isLittleO_univ (x₀ := 0) (n := 1) hψ).comp_tendsto
    tendsto_sqrt_Ioi_zero).congr' ?_ (by filter_upwards with ε; simp)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
    Nat.factorial_zero, Nat.cast_one, zero_add, mul_one, sub_zero, pow_one,
    iteratedDerivWithin_univ, iteratedDeriv_one, hdψ0, ψ, Real.sq_sqrt hε.le, add_zero]
  norm_num; module

private theorem hasDerivAt_deriv_parabolic {F : ℝ → ℝ → E}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ s : ℝ) :
    HasDerivAt (deriv (fun r : ℝ ↦ F (t₂ + r) (t₃ + r ^ 2)))
      ((partialT2 (partialT2 F) (t₂ + s) (t₃ + s ^ 2) +
          (2 * s) • partialT3 (partialT2 F) (t₂ + s) (t₃ + s ^ 2)) +
        ((2 * s) • (partialT2 (partialT3 F) (t₂ + s) (t₃ + s ^ 2) +
            (2 * s) • partialT3 (partialT3 F) (t₂ + s) (t₃ + s ^ 2)) +
          (2 : ℝ) • partialT3 F (t₂ + s) (t₃ + s ^ 2))) s := by
  obtain ⟨hp2, hp3⟩ := contDiff_partial_aux hF (m := 1) (by norm_num)
  rw [show deriv (fun r : ℝ ↦ F (t₂ + r) (t₃ + r ^ 2)) = fun r ↦
      partialT2 F (t₂ + r) (t₃ + r ^ 2) + (2 * r) • partialT3 F (t₂ + r) (t₃ + r ^ 2) from
    funext fun r ↦ (hasDerivAt_parabolic (hF.differentiable (by norm_num)) t₂ t₃ r).deriv]
  exact (hasDerivAt_parabolic (hp2.differentiable one_ne_zero) t₂ t₃ s).add
    ((((hasDerivAt_id' s).const_mul 2).smul
      (hasDerivAt_parabolic (hp3.differentiable one_ne_zero) t₂ t₃ s)).congr_deriv (by simp))

/-- Second-order parabolic Taylor expansion of $F(t_2 + \varepsilon^{1/2}, t_3 + \varepsilon) -
F(t_2, t_3)$ up to $o(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem shift_sub_taylor2_isLittleO {F : ℝ → ℝ → E}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ (F (t₂ + Real.sqrt ε) (t₃ + ε) - F t₂ t₃) -
      (Real.sqrt ε • partialT2 F t₂ t₃ +
        ε • (partialT3 F t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 F) t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  let ψ : ℝ → E := fun s ↦ F (t₂ + s) (t₃ + s ^ 2)
  have hψ : ContDiff ℝ 2 ψ :=
    hF.comp ((contDiff_const.add contDiff_id).prodMk (contDiff_const.add (contDiff_id.pow 2)))
  have hdψ0 : deriv ψ 0 = partialT2 F t₂ t₃ := by
    simpa [ψ] using (hasDerivAt_parabolic (hF.differentiable (by norm_num)) t₂ t₃ 0).deriv
  have hiter2 : iteratedDeriv 2 ψ 0 =
      partialT2 (partialT2 F) t₂ t₃ + (2 : ℝ) • partialT3 F t₂ t₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [ψ] using (hasDerivAt_deriv_parabolic hF t₂ t₃ 0).deriv
  refine ((taylor_isLittleO_univ (x₀ := 0) (n := 2) hψ).comp_tendsto
    tendsto_sqrt_Ioi_zero).congr' ?_
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using by simp [Real.sq_sqrt hε.le])
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, mul_one,
    sub_zero, pow_one, iteratedDerivWithin_univ, iteratedDeriv_one, hdψ0, hiter2,
    ψ, Real.sq_sqrt hε.le, add_zero]
  norm_num; module

/-- Third-order parabolic Taylor expansion of $F(t_2 + \varepsilon^{1/2}, t_3 + \varepsilon) -
F(t_2, t_3)$ up to $o(\varepsilon^{3/2})$ as $\varepsilon \to 0^+$. -/
theorem shift_sub_taylor3_isLittleO {F : ℝ → ℝ → E}
    (hF : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ (F (t₂ + Real.sqrt ε) (t₃ + ε) - F t₂ t₃) -
      (Real.sqrt ε • partialT2 F t₂ t₃ +
        ε • (partialT3 F t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 F) t₂ t₃) +
        (ε * Real.sqrt ε) • (partialT2 (partialT3 F) t₂ t₃ +
          (6⁻¹ : ℝ) • partialT2 (partialT2 (partialT2 F)) t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) := by
  let ψ : ℝ → E := fun s ↦ F (t₂ + s) (t₃ + s ^ 2)
  have hψ : ContDiff ℝ 3 ψ :=
    hF.comp ((contDiff_const.add contDiff_id).prodMk (contDiff_const.add (contDiff_id.pow 2)))
  have hF2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) := hF.of_le (by norm_num)
  obtain ⟨hp2, hp3⟩ := contDiff_partial_aux hF (m := 2) (by norm_num)
  obtain ⟨hp22, hp32⟩ := contDiff_partial_aux hp2 (m := 1) (by norm_num)
  obtain ⟨hp23, hp33⟩ := contDiff_partial_aux hp3 (m := 1) (by norm_num)
  have hdψ0 : deriv ψ 0 = partialT2 F t₂ t₃ := by
    simpa [ψ] using (hasDerivAt_parabolic (hF.differentiable (by norm_num)) t₂ t₃ 0).deriv
  have hiter2 : iteratedDeriv 2 ψ 0 =
      partialT2 (partialT2 F) t₂ t₃ + (2 : ℝ) • partialT3 F t₂ t₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [ψ] using (hasDerivAt_deriv_parabolic hF2 t₂ t₃ 0).deriv
  have hd3_at0 : HasDerivAt (deriv (deriv ψ))
      (partialT2 (partialT2 (partialT2 F)) t₂ t₃ + (6 : ℝ) • partialT2 (partialT3 F) t₂ t₃) 0 := by
    rw [show deriv (deriv ψ) = fun s ↦ _ from
      funext fun s ↦ (hasDerivAt_deriv_parabolic hF2 t₂ t₃ s).deriv]
    have h1 := hasDerivAt_parabolic (hp22.differentiable one_ne_zero) t₂ t₃ 0
    have h2 : HasDerivAt (fun r ↦ (2 * r) • partialT3 (partialT2 F) (t₂ + r) (t₃ + r ^ 2))
        ((2 : ℝ) • partialT3 (partialT2 F) t₂ t₃) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul
        (hasDerivAt_parabolic (hp32.differentiable one_ne_zero) t₂ t₃ 0)).congr_deriv (by simp)
    have h3 : HasDerivAt (fun r ↦ (2 * r) •
        (partialT2 (partialT3 F) (t₂ + r) (t₃ + r ^ 2) +
          (2 * r) • partialT3 (partialT3 F) (t₂ + r) (t₃ + r ^ 2)))
        ((2 : ℝ) • partialT2 (partialT3 F) t₂ t₃) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul
        ((hasDerivAt_parabolic (hp23.differentiable one_ne_zero) t₂ t₃ 0).add
          (((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul
            (hasDerivAt_parabolic (hp33.differentiable one_ne_zero) t₂ t₃ 0)))).congr_deriv
        (by simp)
    have h4 := (hasDerivAt_parabolic (hp3.differentiable (by norm_num)) t₂ t₃ 0).const_smul (2 : ℝ)
    refine ((h1.add h2).add (h3.add h4)).congr_deriv ?_
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_smul]
    rw [partialT3_partialT2_eq hF2 t₂ t₃]; module
  have hiter3 : iteratedDeriv 3 ψ 0 =
      partialT2 (partialT2 (partialT2 F)) t₂ t₃ + (6 : ℝ) • partialT2 (partialT3 F) t₂ t₃ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3_at0.deriv]
  refine ((taylor_isLittleO_univ (x₀ := 0) (n := 3) hψ).comp_tendsto
    tendsto_sqrt_Ioi_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hcube : Real.sqrt ε ^ 3 = ε * Real.sqrt ε := by rw [pow_succ, hsq]
    simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      zero_add, mul_one, sub_zero, pow_one, iteratedDerivWithin_univ,
      iteratedDeriv_one, hdψ0, hiter2, hiter3, ψ, hsq, hcube, add_zero]
    norm_num; module
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, sub_zero]; rw [pow_succ, Real.sq_sqrt hε.le]

end LHSShiftTaylor

private theorem approx3_rearrange {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {s ε : ℝ}
    (hs : s * s = ε) (w0_s w0 w0_1s w0_1 w1_s w1 w1_1s w1_1 w2_s w2 w2_1s w2_1 w3_s w3 w3_1s w3_1
      p2_0 p2_d0 p3_0 p22_0 p3_d0 p22_d0 p23_0 p222_0 p23_d0 p222_d0
      p2_1 p2_d1 p3_1 p22_1 p3_d1 p22_d1 p2_2 p2_d2 : Z) :
    ((((w0_s - w0 - (s • p2_0 + ε • (p3_0 + (2⁻¹ : ℝ) • p22_0) +
          (ε * s) • (p23_0 + (6⁻¹ : ℝ) • p222_0))) +
        ((w0_1s - w0_s) - (w0_1 - w0) - (s • p2_d0 + ε • (p3_d0 + (2⁻¹ : ℝ) • p22_d0) +
          (ε * s) • (p23_d0 + (6⁻¹ : ℝ) • p222_d0)))) +
      (s • (w1_s - w1 - (s • p2_1 + ε • (p3_1 + (2⁻¹ : ℝ) • p22_1))) +
        s • ((w1_1s - w1_s) - (w1_1 - w1) - (s • p2_d1 + ε • (p3_d1 + (2⁻¹ : ℝ) • p22_d1))))) +
      (ε • (w2_s - w2 - s • p2_2) + ε • ((w2_1s - w2_s) - (w2_1 - w2) - s • p2_d2))) +
    ((ε * s) • (w3_s - w3) + (ε * s) • ((w3_1s - w3_s) - (w3_1 - w3))) =
    ((w0_1s + s • w1_1s + ε • w2_1s + (ε * s) • w3_1s) -
        (w0 + s • w1 + ε • w2 + (ε * s) • w3)) -
      ((w0_1 - w0) + s • ((w1_1 - w1) + p2_0 + p2_d0) +
        ε • ((w2_1 - w2) + p2_1 + p2_d1 + p3_0 + (2⁻¹ : ℝ) • p22_0 +
          p3_d0 + (2⁻¹ : ℝ) • p22_d0) +
        (ε * s) • ((w3_1 - w3) + p2_2 + p2_d2 + p3_1 + (2⁻¹ : ℝ) • p22_1 +
          p3_d1 + (2⁻¹ : ℝ) • p22_d1 + p23_0 + (6⁻¹ : ℝ) • p222_0 +
          p23_d0 + (6⁻¹ : ℝ) • p222_d0)) := by
  subst hs; module

section LHSMultiscale

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem scale_shift_sub_isLittleO {F : ℝ → ℝ → Z} (φ : ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ φ ε • (F (t₂ + Real.sqrt ε) (t₃ + ε) - F t₂ t₃)) =o[𝓝[>] (0 : ℝ)] φ := by
  simpa using (Asymptotics.isBigO_refl φ (𝓝[>] (0 : ℝ))).smul_isLittleO
    (shift_sub_isLittleO_one hF t₂ t₃)

/-- Multiscale LHS expansion of $\Delta_k Z_\varepsilon$ up to $o(\varepsilon)$ (Eq. (4.9)). -/
theorem lhs_multiscaleApprox2_isLittleO {z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z}
    (hz₀ : ∀ t₁ : ℕ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ z₀ t₁ p.1 p.2))
    (hz₁ : ∀ t₁ : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ z₁ t₁ p.1 p.2))
    (hz₂ : ∀ t₁ : ℕ, Continuous (fun p : ℝ × ℝ ↦ z₂ t₁ p.1 p.2)) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦
      (multiscaleApprox2 z₀ z₁ z₂ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) -
        multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (discreteDiff (fun k ↦ z₀ k t₂ t₃) t₁ +
        Real.sqrt ε • (discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁ + partialT2 (z₀ t₁) t₂ t₃ +
          partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃) +
        ε • (discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
          partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
          partialT3 (z₀ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₀ t₁)) t₂ t₃ +
          partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ +
          (2⁻¹ : ℝ) •
            partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hd₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₀ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₀ (t₁ + 1)).sub (hz₀ t₁)
  have hd₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₁ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₁ (t₁ + 1)).sub (hz₁ t₁)
  have hd₂ : Continuous (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₂ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₂ (t₁ + 1)).sub (hz₂ t₁)
  have h1a := ((Asymptotics.isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).smul_isLittleO
    (shift_sub_taylor1_isLittleO (hz₁ t₁) t₂ t₃)).congr' EventuallyEq.rfl
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using Real.mul_self_sqrt hε.le)
  have h1b := ((Asymptotics.isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).smul_isLittleO
    (shift_sub_taylor1_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) hd₁
      t₂ t₃)).congr' EventuallyEq.rfl
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using Real.mul_self_sqrt hε.le)
  refine ((((shift_sub_taylor2_isLittleO (hz₀ t₁) t₂ t₃).add
      (shift_sub_taylor2_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)
        hd₀ t₂ t₃)).add (h1a.add h1b)).add
      ((scale_shift_sub_isLittleO (fun ε ↦ ε) (hz₂ t₁) t₂ t₃).add
        (scale_shift_sub_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₂ k u v) t₁)
          (fun ε ↦ ε) hd₂ t₂ t₃))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [multiscaleApprox2_apply, discreteDiff_apply, smul_add, smul_sub, smul_smul,
    Real.mul_self_sqrt hε.le]; abel

/-- Multiscale LHS expansion of $\Delta_k Z_\varepsilon$ up to $o(\varepsilon^{3/2})$
(`notes.tex`, lines 653--659). -/
theorem lhs_multiscaleApprox3_isLittleO {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z}
    (hz₀ : ∀ t₁ : ℕ, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ z₀ t₁ p.1 p.2))
    (hz₁ : ∀ t₁ : ℕ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ z₁ t₁ p.1 p.2))
    (hz₂ : ∀ t₁ : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ z₂ t₁ p.1 p.2))
    (hz₃ : ∀ t₁ : ℕ, Continuous (fun p : ℝ × ℝ ↦ z₃ t₁ p.1 p.2)) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦
      (multiscaleApprox3 z₀ z₁ z₂ z₃ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) -
        multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃) -
      (discreteDiff (fun k ↦ z₀ k t₂ t₃) t₁ +
        Real.sqrt ε • (discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁ + partialT2 (z₀ t₁) t₂ t₃ +
          partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃) +
        ε • (discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
          partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
          partialT3 (z₀ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₀ t₁)) t₂ t₃ +
          partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ +
          (2⁻¹ : ℝ) •
            partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃) +
        (ε * Real.sqrt ε) • (discreteDiff (fun k ↦ z₃ k t₂ t₃) t₁ +
          partialT2 (z₂ t₁) t₂ t₃ +
          partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₂ k u v) t₁) t₂ t₃ +
          partialT3 (z₁ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₁ t₁)) t₂ t₃ +
          partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
          (2⁻¹ : ℝ) •
            partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃ +
          partialT2 (partialT3 (z₀ t₁)) t₂ t₃ +
          (6⁻¹ : ℝ) • partialT2 (partialT2 (partialT2 (z₀ t₁))) t₂ t₃ +
          partialT2 (partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃ +
          (6⁻¹ : ℝ) • partialT2 (partialT2 (partialT2
            (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁))) t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) := by
  have hd₀ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₀ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₀ (t₁ + 1)).sub (hz₀ t₁)
  have hd₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₁ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₁ (t₁ + 1)).sub (hz₁ t₁)
  have hd₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₂ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₂ (t₁ + 1)).sub (hz₂ t₁)
  have hd₃ : Continuous (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₃ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]; exact (hz₃ (t₁ + 1)).sub (hz₃ t₁)
  have h1a : (fun ε : ℝ ↦ Real.sqrt ε • ((z₁ t₁ (t₂ + Real.sqrt ε) (t₃ + ε) - z₁ t₁ t₂ t₃) -
      (Real.sqrt ε • partialT2 (z₁ t₁) t₂ t₃ +
        ε • (partialT3 (z₁ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₁ t₁)) t₂ t₃))))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) :=
    ((Asymptotics.isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).smul_isLittleO
      (shift_sub_taylor2_isLittleO (hz₁ t₁) t₂ t₃)).congr' EventuallyEq.rfl
        (by filter_upwards with ε; exact mul_comm _ _)
  have h1b : (fun ε : ℝ ↦ Real.sqrt ε • ((discreteDiff (fun k ↦ z₁ k (t₂ + Real.sqrt ε)
      (t₃ + ε)) t₁ - discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁) -
      (Real.sqrt ε • partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        ε • (partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
          (2⁻¹ : ℝ) • partialT2 (partialT2
            (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃))))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) :=
    ((Asymptotics.isBigO_refl Real.sqrt (𝓝[>] (0 : ℝ))).smul_isLittleO
      (shift_sub_taylor2_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) hd₁
        t₂ t₃)).congr' EventuallyEq.rfl (by filter_upwards with ε; exact mul_comm _ _)
  have h2a := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
    (shift_sub_taylor1_isLittleO (hz₂ t₁) t₂ t₃)
  have h2b := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
    (shift_sub_taylor1_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₂ k u v) t₁) hd₂ t₂ t₃)
  refine (((((shift_sub_taylor3_isLittleO (hz₀ t₁) t₂ t₃).add
      (shift_sub_taylor3_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)
        hd₀ t₂ t₃)).add (h1a.add h1b)).add (h2a.add h2b)).add
      ((scale_shift_sub_isLittleO (fun ε ↦ ε * Real.sqrt ε) (hz₃ t₁) t₂ t₃).add
        (scale_shift_sub_isLittleO (F := fun u v ↦ discreteDiff (fun k ↦ z₃ k u v) t₁)
          (fun ε ↦ ε * Real.sqrt ε) hd₃ t₂ t₃))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [multiscaleApprox3_apply, multiscaleApprox2_apply, discreteDiff_apply]
  exact approx3_rearrange (Real.mul_self_sqrt hε.le)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end LHSMultiscale

/-! ### 3. RHS Perturbed-Loss Gradient Taylor Expansion & General Order Hierarchy -/

section RHSOrderHierarchy

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private theorem gradient_perturbedLoss {g h : Z → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (ε : ℝ) (z : Z) :
    gradient (perturbedLoss g h ε) z = gradient g z + ε • gradient h z := by
  rw [show perturbedLoss g h ε = g + ε • h from funext fun w ↦ by simp [perturbedLoss_apply],
    TauCeti.gradient_add (hg z) ((hh z).const_smul ε), TauCeti.gradient_const_smul]
  simp

/-- RHS Taylor expansion of $-\eta \nabla f_\varepsilon(Z_\varepsilon)$ up to $o(\varepsilon)$
(Eq. (4.5)). -/
theorem rhs_perturbedLoss_multiscaleApprox2_isLittleO {g h : Z → ℝ}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (η : ℝ) (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦
      (-η • gradient (perturbedLoss g h ε) (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃)) -
      ((-η • gradient g (z₀ t₁ t₂ t₃)) +
        Real.sqrt ε • (-η • fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₁ t₁ t₂ t₃)) +
        ε • (-η • (fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₂ t₁ t₂ t₃) +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (gradient g)) (z₀ t₁ t₂ t₃)
            (z₁ t₁ t₂ t₃) (z₁ t₁ t₂ t₃) +
          gradient h (z₀ t₁ t₂ t₃)))))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set w₀ := z₀ t₁ t₂ t₃; set w₁ := z₁ t₁ t₂ t₃; set w₂ := z₂ t₁ t₂ t₃
  have hgrad_g : ContDiff ℝ 2 (gradient g) := hg.gradient_right (m := 2) (by norm_num)
  let γ : ℝ → Z := fun s ↦ w₀ + s • w₁ + (s ^ 2) • w₂
  let φ : ℝ → Z := gradient g ∘ γ
  have hφ : ContDiff ℝ 2 φ := hgrad_g.comp
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const))
  have hd_grad := hgrad_g.differentiable (by norm_num)
  have hd_fderiv := (hgrad_g.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (w₁ + (2 * s) • w₂) s := fun s ↦
    (by simpa using ((hasDerivAt_id' s).smul_const w₁).const_add w₀ :
      HasDerivAt (fun r : ℝ ↦ w₀ + r • w₁) w₁ s).add
      (by simpa using ((hasDerivAt_id' s).pow 2).smul_const w₂)
  have hd1 : deriv φ = fun s ↦
      fderiv ℝ (gradient g) (γ s) w₁ + (2 * s) • fderiv ℝ (gradient g) (γ s) w₂ :=
    funext fun s ↦ by
      simpa only [map_add, map_smul] using
        ((hd_grad (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hdφ0 : deriv φ 0 = fderiv ℝ (gradient g) w₀ w₁ := by simpa [γ] using congrFun hd1 0
  have hd2_at0 : HasDerivAt (deriv φ)
      (fderiv ℝ (fderiv ℝ (gradient g)) w₀ w₁ w₁ + (2 : ℝ) • fderiv ℝ (gradient g) w₀ w₂) 0 := by
    rw [hd1]
    have hA := (HasFDerivAt.comp (γ 0) (ContinuousLinearMap.apply ℝ Z w₁).hasFDerivAt
      (hd_fderiv (γ 0)).hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
    have hB := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul
      ((HasFDerivAt.comp (γ 0) (ContinuousLinearMap.apply ℝ Z w₂).hasFDerivAt
        (hd_fderiv (γ 0)).hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0))
    exact (hA.add hB).congr_deriv (by simp [γ])
  have hiter2 : iteratedDeriv 2 φ 0 =
      fderiv ℝ (fderiv ℝ (gradient g)) w₀ w₁ w₁ + (2 : ℝ) • fderiv ℝ (gradient g) w₀ w₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_at0.deriv]
  have hg_o : (fun ε : ℝ ↦ gradient g (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (gradient g w₀ + Real.sqrt ε • fderiv ℝ (gradient g) w₀ w₁ +
        ε • (fderiv ℝ (gradient g) w₀ w₂ +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (gradient g)) w₀ w₁ w₁)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    refine ((taylor_isLittleO_univ (x₀ := 0) (n := 2) hφ).comp_tendsto
      tendsto_sqrt_Ioi_zero).congr' ?_
        (by filter_upwards [self_mem_nhdsWithin] with ε hε using by simp [Real.sq_sqrt hε.le])
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, taylorWithinEval_succ, taylor_within_zero_eval,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, mul_one,
      sub_zero, pow_one, iteratedDerivWithin_univ, iteratedDeriv_one, hdφ0, hiter2,
      φ, γ, Real.sq_sqrt hε.le, multiscaleApprox2_apply, w₀, w₁, w₂, zero_smul, add_zero]
    norm_num; module
  have hh_tendsto : Tendsto (fun ε : ℝ ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    simpa [multiscaleApprox2_apply, w₀, w₁, w₂] using
      (tendsto_const_nhds.add (tendsto_sqrt_Ioi_zero.smul_const w₁)).add
        ((tendsto_id.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).smul_const w₂)
  have hh_o : (fun ε : ℝ ↦ ε • (gradient h (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      gradient h w₀)) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
      (isLittleO_one_of_tendsto_zero (tendsto_sub_nhds_zero_iff.mpr
        (((hh.continuous_gradient one_ne_zero).continuousAt).tendsto.comp hh_tendsto)))
  refine ((hg_o.add hh_o).const_smul_left (-η)).congr' ?_ EventuallyEq.rfl
  filter_upwards with ε
  simp only [Pi.smul_apply,
    gradient_perturbedLoss (hg.differentiable (by norm_num)) (hh.differentiable one_ne_zero)]
  module

private theorem order_hierarchy_of_isMultiscaleExpansion2 {g h : Z → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₀ k t₂ t₃) t₁ - (-η • gradient g (z₀ t₁ t₂ t₃)) = 0 ∧
    (discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁ + partialT2 (z₀ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃) -
      (-η • fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₁ t₁ t₂ t₃)) = 0 ∧
    (discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        partialT3 (z₀ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₀ t₁)) t₂ t₃ +
        partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ +
        (2⁻¹ : ℝ) •
          partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃) -
      (-η • (fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₂ t₁ t₂ t₃) +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (gradient g)) (z₀ t₁ t₂ t₃)
          (z₁ t₁ t₂ t₃) (z₁ t₁ t₂ t₃) +
        gradient h (z₀ t₁ t₂ t₃))) = 0 := by
  have hlhs := lhs_multiscaleApprox2_isLittleO he.contDiff_z₀ he.contDiff_z₁ he.continuous_z₂
    t₁ t₂ t₃
  have hrhs := rhs_perturbedLoss_multiscaleApprox2_isLittleO hg hh η z₀ z₁ z₂ t₁ t₂ t₃
  refine extract_orders_2 ((((he.residual_isLittleO t₁ t₂ t₃).sub hlhs).add hrhs).congr' ?_
    EventuallyEq.rfl)
  filter_upwards with ε; simp only [smul_sub]; abel

/-- Order-$1$ equation: $\Delta_{t_1} z_0 = -\eta \nabla g(z_0)$. -/
theorem IsMultiscaleExpansion2.order_zero {g h : Z → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₀ k t₂ t₃) t₁ = -η • gradient g (z₀ t₁ t₂ t₃) :=
  sub_eq_zero.mp (order_hierarchy_of_isMultiscaleExpansion2 hg hh he t₁ t₂ t₃).1

/-- Order-$\varepsilon^{1/2}$ equation: $\Delta_{t_1} z_1 + \partial_{t_2} z_0 +
\partial_{t_2} \Delta_{t_1} z_0 = -\eta \nabla^2 g(z_0) z_1$. -/
theorem IsMultiscaleExpansion2.order_half {g h : Z → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁ + partialT2 (z₀ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ =
      -η • fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₁ t₁ t₂ t₃) :=
  sub_eq_zero.mp (order_hierarchy_of_isMultiscaleExpansion2 hg hh he t₁ t₂ t₃).2.1

/-- Order-$\varepsilon$ equation (`notes.tex`, Eqs. (4.5) and (4.9)). -/
theorem IsMultiscaleExpansion2.order_one {g h : Z → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        partialT3 (z₀ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₀ t₁)) t₂ t₃ +
        partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ +
        (2⁻¹ : ℝ) •
          partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃ =
      -η • (fderiv ℝ (gradient g) (z₀ t₁ t₂ t₃) (z₂ t₁ t₂ t₃) +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (gradient g)) (z₀ t₁ t₂ t₃)
          (z₁ t₁ t₂ t₃) (z₁ t₁ t₂ t₃) +
        gradient h (z₀ t₁ t₂ t₃)) :=
  sub_eq_zero.mp (order_hierarchy_of_isMultiscaleExpansion2 hg hh he t₁ t₂ t₃).2.2

end RHSOrderHierarchy

/-! ### 4. Sharp-Valley Derivatives & Coordinate Order Equations -/

/-- When $V = \{0\} \times Y$ is the minimizer valley of $g$, the origin is a global minimizer. -/
theorem le_apply_of_minimizerValley_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {g : ValleySpace X Y → ℝ} (hV : minimizerValley g = zeroSharpSubspace X Y)
    (z : ValleySpace X Y) : g 0 ≤ g z := by
  have hmem : (0 : ValleySpace X Y) ∈ minimizerValley g := by
    rw [hV, mem_zeroSharpSubspace_iff, valleyX_zero]
  exact (mem_minimizerValley_iff g 0).mp hmem (Set.mem_univ z)

/-- Every point $(0, y) \in V = \{0\} \times Y$ achieves the minimum value $g(0)$. -/
theorem apply_valleyPoint_zero_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {g : ValleySpace X Y → ℝ} (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) :
    g (valleyPoint 0 y) = g 0 := by
  have hmem : valleyPoint 0 y ∈ minimizerValley g := by
    rw [hV, valleyPoint_mem_zeroSharpSubspace_iff]
  exact le_antisymm ((mem_minimizerValley_iff g _).mp hmem (Set.mem_univ 0))
    (le_apply_of_minimizerValley_eq hV (valleyPoint 0 y))

private theorem gradient_eq_zero_of_forall_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ : E}
    (hle : ∀ x : E, f x₀ ≤ f x) : gradient f x₀ = 0 := by
  by_cases hdf : DifferentiableAt ℝ f x₀
  · have hneg : (0 : E) = gradient (-f) x₀ :=
      TauCeti.eq_gradient_of_forall_le Filter.univ_mem hdf.neg fun x _ ↦ by simp [hle x]
    rw [TauCeti.gradient_neg] at hneg
    exact neg_eq_zero.mp hneg.symm
  · exact gradient_eq_zero_of_not_differentiableAt hdf

/-- Along $V = \{0\} \times Y$, the sharp partial gradient $\nabla_x g(0, y)$ vanishes. -/
theorem gradX_zero_eq_zero {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [AddCommGroup Y] {g : ValleySpace X Y → ℝ}
    (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) : gradX g 0 y = 0 := by
  rw [gradX_def]
  exact gradient_eq_zero_of_forall_le fun x ↦
    (apply_valleyPoint_zero_eq hV y).trans_le (le_apply_of_minimizerValley_eq hV _)

/-- Along $V = \{0\} \times Y$, the valley partial gradient $\nabla_y g(0, y)$ vanishes. -/
theorem gradY_zero_eq_zero {X Y : Type*} [AddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : ValleySpace X Y → ℝ}
    (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) : gradY g 0 y = 0 := by
  rw [gradY_def, show (fun y' : Y ↦ g (valleyPoint 0 y')) = fun _ ↦ g 0 from
    funext (apply_valleyPoint_zero_eq hV), gradient_fun_const]

private theorem gradient_valleyPoint_zero_eq_zero {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : ValleySpace X Y → ℝ}
    (hV : minimizerValley g = zeroSharpSubspace X Y) (y : Y) :
    gradient g (valleyPoint 0 y) = 0 :=
  gradient_eq_zero_of_forall_le fun z ↦
    (apply_valleyPoint_zero_eq hV y).trans_le (le_apply_of_minimizerValley_eq hV z)

/-- For $C^2$ loss $g$, `sharpHessianOp g z` is symmetric. -/
theorem isSymmetric_sharpHessianOp {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    (sharpHessianOp g z : X →ₗ[ℝ] X).IsSymmetric := by
  let gx : X → ℝ := fun x' ↦ g (valleyInl X Y x' + valleyPoint 0 (valleyY z))
  have hgx_eq : (fun x' ↦ g (valleyPoint x' (valleyY z))) = gx :=
    funext fun x' ↦ by simp only [gx, valleyInl_apply, ← valleyPoint_add, add_zero, zero_add]
  have hgx : ContDiff ℝ 2 gx := hg.comp ((valleyInl X Y).contDiff.add contDiff_const)
  rw [show sharpHessianOp g z = fderiv ℝ (gradient gx) (valleyX z) by
    simp only [sharpHessianOp_def, gradX_def, hgx_eq]]
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall (hgx.differentiable (by norm_num)))
    ((hgx.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero (valleyX z)).hasFDerivAt

/-- For $C^2$ loss $g$, `sharpHessianOp g z` is self-adjoint on $X$. -/
theorem isSelfAdjoint_sharpHessianOp {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    IsSelfAdjoint (sharpHessianOp g z) :=
  (isSymmetric_sharpHessianOp hg z).isSelfAdjoint

/-- For $C^2$ loss $g$, `(sharpHessian g z).toCLM = sharpHessianOp g z`. -/
theorem toCLM_sharpHessian_eq_sharpHessianOp {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    (sharpHessian g z).toCLM = sharpHessianOp g z :=
  (sharpHessian_def g z).symm ▸
    SymmetricFrobenius.symmPartCLM_of_isSelfAdjoint (isSelfAdjoint_sharpHessianOp hg z)

private theorem hasFDerivAt_valleyPoint_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) (x : X) :
    HasFDerivAt (fun x' : X ↦ valleyPoint x' y) (valleyInl X Y) x := by
  convert ((valleyInl X Y).hasFDerivAt (x := x)).add
    (hasFDerivAt_const (valleyPoint (0 : X) y) x) using 1 <;> [ext x'; skip] <;> simp

private theorem hasFDerivAt_valleyPoint_right {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ valleyPoint x y') (valleyInr X Y) y := by
  convert (hasFDerivAt_const (valleyPoint x (0 : Y)) y).add
    ((valleyInr X Y).hasFDerivAt (x := y)) using 1 <;> [ext y'; skip] <;> simp

private theorem clm_partialT2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E)
    (hw : Differentiable ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₂ t₃ : ℝ) :
    L (partialT2 w t₂ t₃) = partialT2 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT2_eq_fderiv hw, partialT2_eq_fderiv (L.differentiable.comp hw),
    show (fun p : ℝ × ℝ ↦ L (w p.1 p.2)) = L ∘ (fun p : ℝ × ℝ ↦ w p.1 p.2) from rfl,
    ((L.hasFDerivAt (x := w t₂ t₃)).comp (t₂, t₃) (hw (t₂, t₃)).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]

private theorem clm_partialT3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E)
    (hw : Differentiable ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₂ t₃ : ℝ) :
    L (partialT3 w t₂ t₃) = partialT3 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT3_eq_fderiv hw, partialT3_eq_fderiv (L.differentiable.comp hw),
    show (fun p : ℝ × ℝ ↦ L (w p.1 p.2)) = L ∘ (fun p : ℝ × ℝ ↦ w p.1 p.2) from rfl,
    ((L.hasFDerivAt (x := w t₂ t₃)).comp (t₂, t₃) (hw (t₂, t₃)).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]

section SharpValleyOrderHierarchy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem eq_inl_valleyX_add_inr_valleyY (z : ValleySpace X Y) :
    z = valleyInl X Y (valleyX z) + valleyInr X Y (valleyY z) := by
  rw [valleyInl_apply, valleyInr_apply, ← valleyPoint_add, add_zero, zero_add,
    valleyPoint_valleyX_valleyY]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem inner_valleyInl_right (z : ValleySpace X Y) (dx : X) :
    ⟪z, valleyInl X Y dx⟫_ℝ = ⟪valleyX z, dx⟫_ℝ := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [valleyInl_apply, inner_valleyPoint, inner_zero_right, add_zero]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem inner_valleyInr_right (z : ValleySpace X Y) (dy : Y) :
    ⟪z, valleyInr X Y dy⟫_ℝ = ⟪valleyY z, dy⟫_ℝ := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [valleyInr_apply, inner_valleyPoint, inner_zero_right, zero_add]

private theorem sharpHessianOp_eq_comp_fderiv_gradient {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    sharpHessianOp g z =
      (valleyFst X Y).comp ((fderiv ℝ (gradient g) z).comp (valleyInl X Y)) := by
  have hdg := hg.differentiable (by norm_num)
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [sharpHessianOp_def, show (fun x' : X ↦ gradX g x' (valleyY z)) =
      ((valleyFst X Y) ∘ gradient g) ∘ (fun x' : X ↦ valleyPoint x' (valleyY z)) from
    funext fun x' ↦ by rw [Function.comp_apply, Function.comp_apply, gradient_valleyPoint (hdg _),
      valleyFst_apply, valleyX_valleyPoint]]
  have h1 : HasFDerivAt ((valleyFst X Y) ∘ gradient g)
      ((valleyFst X Y).comp (fderiv ℝ (gradient g) z)) (valleyPoint (valleyX z) (valleyY z)) := by
    rw [valleyPoint_valleyX_valleyY]
    exact HasFDerivAt.comp z (valleyFst X Y).hasFDerivAt (hd_grad z).hasFDerivAt
  exact (h1.comp (valleyX z) (hasFDerivAt_valleyPoint_left (valleyY z) (valleyX z))).fderiv

private theorem contDiff_sharpHessian {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (sharpHessian g) := by
  let L : (ValleySpace X Y →L[ℝ] ValleySpace X Y) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X (ValleySpace X Y) X (valleyFst X Y)).comp
      ((ContinuousLinearMap.compL ℝ X (ValleySpace X Y) (ValleySpace X Y)).flip (valleyInl X Y))
  rw [show sharpHessian g = (SymmetricFrobenius.symmPartCLM.comp L) ∘ fderiv ℝ (gradient g) from
    funext fun z ↦ by simp [L, sharpHessian_def,
      sharpHessianOp_eq_comp_fderiv_gradient (hg.of_le (by norm_num))]]
  exact (SymmetricFrobenius.symmPartCLM.comp L).contDiff.comp
    ((hg.gradient_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))

private theorem toCLM_fderiv_sharpHessian_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) {ι : E → ValleySpace X Y}
    {ι' : E →L[ℝ] ValleySpace X Y} {e de : E} (hι : HasFDerivAt ι ι' e) (u : X) :
    (fderiv ℝ (fun e' ↦ sharpHessian g (ι e')) e de).toCLM u =
      valleyX (fderiv ℝ (fderiv ℝ (gradient g)) (ι e) (ι' de) (valleyInl X Y u)) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd_H1 := ((hg.gradient_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiable one_ne_zero
  have hS : HasFDerivAt (fun e' ↦ sharpHessian g (ι e'))
      (fderiv ℝ (fun e' ↦ sharpHessian g (ι e')) e) e := by
    have hc := ((contDiff_sharpHessian hg).differentiable one_ne_zero (ι e)).hasFDerivAt.comp e hι
    exact hc.fderiv ▸ hc
  let E_u := (ContinuousLinearMap.apply ℝ X u).comp SymmetricFrobenius.toCLMCLM
  have h1 := (E_u.hasFDerivAt (x := sharpHessian g (ι e))).comp e hS
  let M : (ValleySpace X Y →L[ℝ] ValleySpace X Y) →L[ℝ] X :=
    (valleyFst X Y).comp (ContinuousLinearMap.apply ℝ (ValleySpace X Y) (valleyInl X Y u))
  have h2 := ((M.hasFDerivAt (x := fderiv ℝ (gradient g) (ι e))).comp (ι e)
    (hd_H1 (ι e)).hasFDerivAt).comp e hι
  rw [show (E_u ∘ fun e' ↦ sharpHessian g (ι e')) = (M ∘ fderiv ℝ (gradient g)) ∘ ι from
    funext fun e' ↦ by simp [E_u, M, toCLM_sharpHessian_eq_sharpHessianOp hg2,
      sharpHessianOp_eq_comp_fderiv_gradient hg2]] at h1
  simpa [E_u, M] using DFunLike.congr_fun (h1.unique h2) de

private theorem fderiv_gradient_valleyPoint_zero {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (hV : minimizerValley g = zeroSharpSubspace X Y)
    (y₀ : Y) (z : ValleySpace X Y) :
    fderiv ℝ (gradient g) (valleyPoint 0 y₀) z =
      valleyPoint (sharpHessianOp g (valleyPoint 0 y₀) (valleyX z)) 0 := by
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall (hg.differentiable (by norm_num)))
    (hd_grad (valleyPoint 0 y₀)).hasFDerivAt
  have hinr_zero : ∀ dy : Y,
      fderiv ℝ (gradient g) (valleyPoint 0 y₀) (valleyInr X Y dy) = 0 := fun dy ↦ by
    have hg0 : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) (valleyPoint 0 y₀))
        (valleyInr X Y y₀) := by rw [valleyInr_apply]; exact (hd_grad _).hasFDerivAt
    have hconst := hg0.comp y₀ ((valleyInr X Y).hasFDerivAt (x := y₀))
    have hzero : HasFDerivAt (gradient g ∘ valleyInr X Y) (0 : Y →L[ℝ] ValleySpace X Y) y₀ := by
      rw [show (gradient g ∘ valleyInr X Y) = fun _ : Y ↦ (0 : ValleySpace X Y) from
        funext fun y ↦ by simp [Function.comp_apply, gradient_valleyPoint_zero_eq_zero hV y]]
      exact hasFDerivAt_const 0 y₀
    exact DFunLike.congr_fun (hconst.unique hzero) dy
  nth_rw 1 [eq_inl_valleyX_add_inr_valleyY z]
  rw [map_add, hinr_zero, add_zero]
  refine ValleySpace.ext (by simpa using (DFunLike.congr_fun
      (sharpHessianOp_eq_comp_fderiv_gradient hg (valleyPoint 0 y₀)) (valleyX z)).symm) ?_
  rw [valleyY_valleyPoint]
  refine ext_inner_right ℝ fun dy ↦ ?_
  rw [← inner_valleyInr_right, inner_zero_left]
  exact (hsymm (valleyInl X Y (valleyX z)) (valleyInr X Y dy)).trans
    (by simp only [ContinuousLinearMap.coe_coe, hinr_zero, inner_zero_right])

private theorem fderiv2_gradient_valleyPoint_zero {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 3 g) (hV : minimizerValley g = zeroSharpSubspace X Y)
    (y₀ : Y) (z₁ : ValleySpace X Y) :
    fderiv ℝ (fderiv ℝ (gradient g)) (valleyPoint 0 y₀) z₁ z₁ =
      valleyPoint
        ((sharpHessianDerivX g 0 y₀ (valleyX z₁)).toCLM (valleyX z₁) +
          (2 : ℝ) • (sharpHessianDerivY g 0 y₀ (valleyY z₁)).toCLM (valleyX z₁))
        ((sharpHessianDerivY g 0 y₀).adjoint
          (SymmetricFrobenius.rankOneSelf (valleyX z₁))) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hgrad2 : ContDiff ℝ 2 (gradient g) := hg.gradient_right (m := 2) (by norm_num)
  have hd_H1 := (hgrad2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  set z₀ := valleyPoint (0 : X) y₀
  set H₂ := fderiv ℝ (fderiv ℝ (gradient g)) z₀
  have hsymm1 : ∀ u v : ValleySpace X Y, H₂ u v = H₂ v u :=
    (hgrad2.contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hsymm2 : ∀ u v w : ValleySpace X Y, ⟪H₂ u v, w⟫_ℝ = ⟪H₂ u w, v⟫_ℝ := fun u v w ↦ by
    let L₁ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (ValleySpace X Y) v)
    let L₂ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (ValleySpace X Y) w)
    have hd1 := (L₁.hasFDerivAt (x := fderiv ℝ (gradient g) z₀)).comp z₀ (hd_H1 z₀).hasFDerivAt
    have hd2 := (L₂.hasFDerivAt (x := fderiv ℝ (gradient g) z₀)).comp z₀ (hd_H1 z₀).hasFDerivAt
    rw [show L₁ ∘ fderiv ℝ (gradient g) = L₂ ∘ fderiv ℝ (gradient g) from funext fun z ↦ by
      simpa [L₁, L₂, real_inner_comm] using TauCeti.isSymmetric_of_hasFDerivAt_gradient
        (Filter.Eventually.of_forall (hg2.differentiable (by norm_num)))
        (hgrad2.differentiable (by norm_num) z).hasFDerivAt v w] at hd1
    simpa [L₁, L₂, real_inner_comm] using DFunLike.congr_fun (hd1.unique hd2) u
  have hyy_zero : ∀ dy₁ dy₂ : Y, H₂ (valleyInr X Y dy₁) (valleyInr X Y dy₂) = 0 := fun dy₁ dy₂ ↦ by
    let A := ContinuousLinearMap.apply ℝ (ValleySpace X Y) (valleyInr X Y dy₂)
    have hA : HasFDerivAt (A ∘ fderiv ℝ (gradient g)) (A.comp H₂) (valleyInr X Y y₀) := by
      rw [valleyInr_apply]
      exact (A.hasFDerivAt (x := fderiv ℝ (gradient g) z₀)).comp z₀ (hd_H1 z₀).hasFDerivAt
    have hd1 := hA.comp y₀ ((valleyInr X Y).hasFDerivAt (x := y₀))
    rw [show ((A ∘ fderiv ℝ (gradient g)) ∘ valleyInr X Y) = fun _ : Y ↦ (0 : ValleySpace X Y) from
      funext fun y ↦ by simp [A, Function.comp_apply, fderiv_gradient_valleyPoint_zero hg2 hV y]]
        at hd1
    exact DFunLike.congr_fun (hd1.unique (hasFDerivAt_const 0 y₀)) dy₁
  set x₁ := valleyX z₁; set y₁ := valleyY z₁
  have hexp : H₂ z₁ z₁ = H₂ (valleyInl X Y x₁) (valleyInl X Y x₁) +
      (2 : ℝ) • H₂ (valleyInr X Y y₁) (valleyInl X Y x₁) := by
    conv_lhs => rw [eq_inl_valleyX_add_inr_valleyY z₁]
    simp only [map_add, add_apply, hyy_zero, add_zero]
    rw [hsymm1 (valleyInl X Y x₁) (valleyInr X Y y₁)]; module
  rw [hexp]
  refine ValleySpace.ext ?_ ?_
  · rw [valleyX_add, valleyX_smul, valleyX_valleyPoint, sharpHessianDerivX_def,
      sharpHessianDerivY_def,
      toCLM_fderiv_sharpHessian_comp hg (hasFDerivAt_valleyPoint_left y₀ 0),
      toCLM_fderiv_sharpHessian_comp hg (hasFDerivAt_valleyPoint_right 0 y₀)]
  · have hy_mix : valleyY (H₂ (valleyInr X Y y₁) (valleyInl X Y x₁)) = 0 :=
      ext_inner_right ℝ fun dy ↦ by
        rw [← inner_valleyInr_right, hsymm2, hyy_zero, inner_zero_left, inner_zero_left]
    rw [valleyY_add, valleyY_smul, valleyY_valleyPoint, hy_mix, smul_zero, add_zero]
    refine ext_inner_right ℝ fun dy ↦ ?_
    have hix : ⟪H₂ (valleyInr X Y dy) (valleyInl X Y x₁), valleyInl X Y x₁⟫_ℝ =
        ⟪(sharpHessianDerivY g 0 y₀ dy).toCLM x₁, x₁⟫_ℝ := by
      rw [inner_valleyInl_right, sharpHessianDerivY_def,
        toCLM_fderiv_sharpHessian_comp hg (hasFDerivAt_valleyPoint_right 0 y₀)]
    rw [← inner_valleyInr_right, hsymm2, hsymm1 (valleyInl X Y x₁) (valleyInr X Y dy), hix,
      ← SymmetricFrobenius.inner_rankOneSelf, real_inner_comm,
      ← ContinuousLinearMap.adjoint_inner_left]

variable {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}

private theorem valleyY_z₀_and_z₁_aux (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) :
    (∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = z₀ 0 t₂ t₃) ∧
    (∀ t₂ t₃, partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0) ∧
    (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃)) := by
  have hz₀_pt : ∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) := fun t₁ t₂ t₃ ↦ by
    nth_rw 1 [← valleyPoint_valleyX_valleyY (z₀ t₁ t₂ t₃), hx₀]
  have hz₀_t₁ : ∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = z₀ 0 t₂ t₃ := fun t₁ t₂ t₃ ↦
    apply_eq_zero_of_discreteDiff_eq_zero (φ := fun k ↦ z₀ k t₂ t₃)
      (fun k ↦ by
        rw [he.order_zero hg hh k t₂ t₃, hz₀_pt, gradient_valleyPoint_zero_eq_zero hV, smul_zero])
      t₁
  have hdz₀ : ∀ t₁ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun t₁ u v ↦ by
    rw [discreteDiff_apply, hz₀_t₁ (t₁ + 1), hz₀_t₁ t₁, sub_self]
  have hy_step : ∀ t₂ t₃, partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0 ∧
      ∀ t₁, valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃) := fun t₂ t₃ ↦ by
    have hbddY : Bornology.IsBounded (Set.range fun k : ℕ ↦ valleyY (z₁ k t₂ t₃)) :=
      ((valleySnd X Y).lipschitzWith.isBounded_image (he.isBounded_t₁_z₁ t₂ t₃)).subset <| by
        rintro _ ⟨k, rfl⟩; exact ⟨z₁ k t₂ t₃, Set.mem_range_self k, valleySnd_apply X Y _⟩
    have hdiffY : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₁ m t₂ t₃)) k =
        -partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ := fun k ↦ by
      have hh_eq := congrArg valleyY (he.order_half hg hh k t₂ t₃)
      have hp2_0 : partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₀ m u v) k) t₂ t₃ = 0 := by
        simp_rw [hdz₀, partialT2_def, deriv_const]
      have hp2_y := clm_partialT2 (valleySnd X Y) (z₀ k)
        ((he.contDiff_z₀ k).differentiable (by norm_num)) t₂ t₃
      simp only [valleySnd_apply] at hp2_y
      rw [hp2_0, add_zero, valleyY_add, discreteDiff_apply, valleyY_sub, hp2_y, hz₀_pt k t₂ t₃,
        fderiv_gradient_valleyPoint_zero (hg.of_le (by norm_num)) hV,
        valleyY_smul, valleyY_valleyPoint, smul_zero] at hh_eq
      simp_rw [hz₀_t₁ k] at hh_eq
      rw [discreteDiff_apply]; exact eq_neg_of_add_eq_zero_left hh_eq
    have hres := eq_zero_and_const_of_discreteDiff_eq_const_of_isBounded hdiffY hbddY
    exact ⟨neg_eq_zero.mp hres.1, hres.2⟩
  exact ⟨hz₀_t₁, fun t₂ t₃ ↦ (hy_step t₂ t₃).1, fun t₁ t₂ t₃ ↦ (hy_step t₂ t₃).2 t₁⟩

/-- Under $V = \{0\} \times Y$ and $x_0 \equiv 0$, $y_0$ is independent of $t_1$ and $t_2$. -/
theorem valleyY_z₀_eq_of_isMultiscaleExpansion2 (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    valleyY (z₀ t₁ t₂ t₃) = valleyY (z₀ 0 0 t₃) := by
  obtain ⟨hz₀_t₁, hp2_zero, _⟩ := valleyY_z₀_and_z₁_aux hg hh hV he hx₀
  rw [hz₀_t₁ t₁ t₂ t₃]
  have hd : Differentiable ℝ (fun s : ℝ ↦ valleyY (z₀ 0 s t₃)) := by
    have h2 : Differentiable ℝ (fun s : ℝ ↦ valleySnd X Y (z₀ 0 s t₃)) :=
      ((valleySnd X Y).contDiff.comp ((he.contDiff_z₀ 0).comp
        (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable (by norm_num)
    simpa only [Function.comp_def, valleySnd_apply] using h2
  exact is_const_of_deriv_eq_zero hd
    (fun r ↦ (partialT2_def (fun u v ↦ valleyY (z₀ 0 u v)) r t₃).symm.trans (hp2_zero r t₃)) t₂ 0

/-- Under $V = \{0\} \times Y$ and $x_0 \equiv 0$, $\partial_{t_2} y_0$ vanishes identically. -/
theorem partialT2_valleyY_z₀_eq_zero_of_isMultiscaleExpansion2 (hg : ContDiff ℝ 3 g)
    (hh : ContDiff ℝ 1 h) (hV : minimizerValley g = zeroSharpSubspace X Y)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₂ t₃ : ℝ) :
    partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0 :=
  (valleyY_z₀_and_z₁_aux hg hh hV he hx₀).2.1 t₂ t₃

/-- Under $V = \{0\} \times Y$ and $x_0 \equiv 0$, $y_1$ is independent of $t_1$. -/
theorem valleyY_z₁_eq_of_isMultiscaleExpansion2 (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃) :=
  (valleyY_z₀_and_z₁_aux hg hh hV he hx₀).2.2 t₁ t₂ t₃

private theorem z₀_eq_valleyPoint_zero (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    z₀ t₁ t₂ t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃)) :=
  ValleySpace.ext (by simp [hx₀]) (by
    rw [valleyY_valleyPoint]; exact valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ _ _ _)

/-- Order-$\varepsilon^{1/2}$ sharp-direction ($X$) difference equation (`notes.tex`, line 861). -/
theorem order_half_sharp_eq (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ valleyX (z₁ k t₂ t₃)) t₁ =
      -η • sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) (valleyX (z₁ t₁ t₂ t₃)) := by
  have hz₀_eq := z₀_eq_valleyPoint_zero hg hh hV he hx₀
  have hh_eq := congrArg valleyX (he.order_half hg hh t₁ t₂ t₃)
  have hp2_d0 : partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ = 0 := by
    simp_rw [discreteDiff_apply, hz₀_eq (t₁ + 1), hz₀_eq t₁, sub_self, partialT2_def, deriv_const]
  have hp2_x := clm_partialT2 (valleyFst X Y) (z₀ t₁)
    ((he.contDiff_z₀ t₁).differentiable (by norm_num)) t₂ t₃
  simp only [valleyFst_apply] at hp2_x
  have hp2_x0 : partialT2 (fun u v ↦ valleyX (z₀ t₁ u v)) t₂ t₃ = 0 := by
    simp_rw [hx₀, partialT2_def, deriv_const]
  rw [hp2_d0, add_zero, valleyX_add, hp2_x, hp2_x0, add_zero, hz₀_eq t₁ t₂ t₃,
    fderiv_gradient_valleyPoint_zero (hg.of_le (by norm_num)) hV,
    valleyX_smul, valleyX_valleyPoint] at hh_eq
  simpa [discreteDiff_apply] using hh_eq

private theorem order_one_reduced (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        partialT3 (z₀ t₁) t₂ t₃ =
      -η • (valleyPoint
          (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) (valleyX (z₂ t₁ t₂ t₃))) 0 +
        (2⁻¹ : ℝ) • valleyPoint
          ((sharpHessianDerivX g 0 (valleyY (z₀ 0 0 t₃))
              (valleyX (z₁ t₁ t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)) +
            (2 : ℝ) • (sharpHessianDerivY g 0 (valleyY (z₀ 0 0 t₃))
              (valleyY (z₁ 0 t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)))
          ((sharpHessianDerivY g 0 (valleyY (z₀ 0 0 t₃))).adjoint
            (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃)))) +
        valleyPoint (gradX h 0 (valleyY (z₀ 0 0 t₃))) (gradY h 0 (valleyY (z₀ 0 0 t₃)))) := by
  have hz₀_eq := z₀_eq_valleyPoint_zero hg hh hV he hx₀
  have hdz₀ : ∀ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun u v ↦ by
    rw [discreteDiff_apply, hz₀_eq (t₁ + 1) u v, hz₀_eq t₁ u v, sub_self]
  have hp2_z₀ : ∀ u v, partialT2 (z₀ t₁) u v = 0 := fun u v ↦ by
    rw [partialT2_def, show (fun s ↦ z₀ t₁ s v) = fun _ ↦ valleyPoint 0 (valleyY (z₀ 0 0 v)) from
      funext fun s ↦ hz₀_eq t₁ s v, deriv_const]
  have hp22_z₀ : partialT2 (partialT2 (z₀ t₁)) t₂ t₃ = 0 := by
    rw [partialT2_def]; simp_rw [hp2_z₀, deriv_const]
  have hp3_d0 : partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ = 0 := by
    simp_rw [hdz₀, partialT3_def, deriv_const]
  have hp22_d0 :
      partialT2 (partialT2 (fun a b ↦ discreteDiff (fun k ↦ z₀ k a b) t₁)) t₂ t₃ = 0 := by
    rw [partialT2_def]; simp_rw [partialT2_def, hdz₀, deriv_const]
  have hone := he.order_one hg hh t₁ t₂ t₃
  simp only [hp22_z₀, hp3_d0, hp22_d0, smul_zero, add_zero] at hone
  rwa [hz₀_eq t₁ t₂ t₃, fderiv_gradient_valleyPoint_zero (hg.of_le (by norm_num)) hV,
    fderiv2_gradient_valleyPoint_zero hg hV,
    gradient_valleyPoint (hh.differentiable one_ne_zero _),
    valleyY_z₁_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃] at hone

/-- Order-$\varepsilon$ sharp-direction ($X$) difference equation (`notes.tex`, lines 851, 871). -/
theorem order_one_sharp_eq (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ valleyX (z₂ k t₂ t₃)) t₁ +
        partialT2 (fun u v ↦ valleyX (z₁ t₁ u v)) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ valleyX (z₁ k u v)) t₁) t₂ t₃ =
      -η • (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃))) (valleyX (z₂ t₁ t₂ t₃)) +
        (2⁻¹ : ℝ) • (sharpHessianDerivX g 0 (valleyY (z₀ 0 0 t₃))
          (valleyX (z₁ t₁ t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)) +
        (sharpHessianDerivY g 0 (valleyY (z₀ 0 0 t₃))
          (valleyY (z₁ 0 t₂ t₃))).toCLM (valleyX (z₁ t₁ t₂ t₃)) +
        gradX h 0 (valleyY (z₀ 0 0 t₃))) := by
  have hx := congrArg (valleyFst X Y) (order_one_reduced hg hh hV he hx₀ t₁ t₂ t₃)
  have hd_dz₁ : Differentiable ℝ (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₁ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]
    exact ((he.contDiff_z₁ (t₁ + 1)).sub (he.contDiff_z₁ t₁)).differentiable one_ne_zero
  simp only [map_add, map_smul, clm_partialT2 (valleyFst X Y) (z₁ t₁)
      ((he.contDiff_z₁ t₁).differentiable one_ne_zero),
    clm_partialT2 (valleyFst X Y) (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) hd_dz₁,
    clm_partialT3 (valleyFst X Y) (z₀ t₁) ((he.contDiff_z₀ t₁).differentiable (by norm_num)),
    valleyFst_apply, valleyX_valleyPoint] at hx
  have hp3_x0 : partialT3 (fun u v ↦ valleyX (z₀ t₁ u v)) t₂ t₃ = 0 := by
    simp_rw [hx₀, partialT3_def, deriv_const]
  have hdx : (fun u v ↦ valleyX (discreteDiff (fun k ↦ z₁ k u v) t₁)) =
      fun u v ↦ discreteDiff (fun k ↦ valleyX (z₁ k u v)) t₁ := by
    funext u v; simp [discreteDiff_apply]
  have hdz₂ : valleyX (discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁) =
      discreteDiff (fun k ↦ valleyX (z₂ k t₂ t₃)) t₁ := by simp [discreteDiff_apply]
  rw [hp3_x0, add_zero, hdx, hdz₂] at hx
  rw [hx]; simp only [smul_add, smul_smul]; norm_num; module

/-- Order-$\varepsilon$ valley-direction ($Y$) difference equation (`notes.tex`, lines 853, 922). -/
theorem order_one_valley_eq (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ valleyY (z₂ k t₂ t₃)) t₁ +
        partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ +
        deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ =
      -η • ((2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (valleyY (z₀ 0 0 t₃))).adjoint
          (SymmetricFrobenius.rankOneSelf (valleyX (z₁ t₁ t₂ t₃))) +
        gradY h 0 (valleyY (z₀ 0 0 t₃))) := by
  have hy := congrArg (valleySnd X Y) (order_one_reduced hg hh hV he hx₀ t₁ t₂ t₃)
  have hy₁_eq := valleyY_z₁_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀
  have hd_dz₁ : Differentiable ℝ (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₁ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]
    exact ((he.contDiff_z₁ (t₁ + 1)).sub (he.contDiff_z₁ t₁)).differentiable one_ne_zero
  simp only [map_add, map_smul, clm_partialT2 (valleySnd X Y) (z₁ t₁)
      ((he.contDiff_z₁ t₁).differentiable one_ne_zero),
    clm_partialT2 (valleySnd X Y) (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) hd_dz₁,
    clm_partialT3 (valleySnd X Y) (z₀ t₁) ((he.contDiff_z₀ t₁).differentiable (by norm_num)),
    valleySnd_apply, valleyY_valleyPoint, zero_add] at hy
  have hp2_dy1 : partialT2 (fun u v ↦ valleyY (discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃ = 0 := by
    have h0 : (fun u v ↦ valleyY (discreteDiff (fun k ↦ z₁ k u v) t₁)) =
        fun (_ _ : ℝ) ↦ (0 : Y) := by
      funext u v; simp [discreteDiff_apply, hy₁_eq]
    rw [h0, partialT2_def, deriv_const]
  have hp3_y0 : partialT3 (fun u v ↦ valleyY (z₀ t₁ u v)) t₂ t₃ =
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ := by
    rw [partialT3_def, show (fun s ↦ valleyY (z₀ t₁ t₂ s)) = fun s ↦ valleyY (z₀ 0 0 s) from
      funext fun s ↦ valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ s]
  have hy₁_fun : (fun u v ↦ valleyY (z₁ t₁ u v)) = fun u v ↦ valleyY (z₁ 0 u v) := by
    funext u v; exact hy₁_eq t₁ u v
  rw [hp2_dy1, add_zero, hp3_y0, hy₁_fun] at hy
  simpa [discreteDiff_apply] using hy

end SharpValleyOrderHierarchy

/-! ### 5. Spectral Split on $C \oplus^\perp C^\perp$, Loewner Kernel & Codimension-One -/

/-- Orthogonal decomposition $x = \iota_U P_U x + \iota_{U^\perp} P_{U^\perp} x$. -/
theorem eq_subtypeL_orthogonalProjection_add_orthogonal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (U : Submodule ℝ X) [U.HasOrthogonalProjection] (x : X) :
    x = U.subtypeL (U.orthogonalProjectionOnto x) +
      Uᗮ.subtypeL (Uᗮ.orthogonalProjectionOnto x) := by
  simp only [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  exact (Submodule.starProjection_add_starProjection_orthogonal x).symm

section SpectralX

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

private theorem isStrictlyPositive_iff_forall_inner_pos_of_isSymmetric
    {T : X →L[ℝ] X} (hT : (T : X →ₗ[ℝ] X).IsSymmetric) :
    IsStrictlyPositive T ↔ ∀ x : X, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ := by
  constructor
  · intro hsp x hx
    obtain ⟨hnonneg, u, hu⟩ := IsStrictlyPositive.iff_of_unital.mp hsp
    have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg
    refine lt_of_le_of_ne (hpos.inner_nonneg_left x) fun h0 ↦ hx ?_
    set w := T x
    have hw_zero : w = 0 := by
      by_contra hw
      set A := ‖w‖ ^ 2; set B := ⟪T w, w⟫_ℝ
      have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hB : 0 ≤ B := hpos.inner_nonneg_left w
      have hB1 : 0 < B + 1 := by linarith
      let t := A / (B + 1)
      have hq : 0 ≤ ⟪T (x - t • w), x - t • w⟫_ℝ := hpos.inner_nonneg_left (x - t • w)
      have hsym : ⟪T w, x⟫_ℝ = A := by simpa [w, A, real_inner_self_eq_norm_sq] using hT w x
      have hx_w : ⟪T x, w⟫_ℝ = A := by simp [w, A]
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← h0, hx_w, hsym] at hq
      have ht : t * (B + 1) = A := div_mul_cancel₀ A hB1.ne'
      have h2A : 2 * A ≤ t * B := by have ht_pos : 0 < t := div_pos hA hB1; nlinarith
      have hmul : 2 * A * (B + 1) ≤ (t * (B + 1)) * B := by nlinarith
      nlinarith [ht]
    have hinv : ((u⁻¹ * u : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) x = x := by simp
    rw [Units.val_mul, mul_apply_eq_comp, hu, show T x = 0 from hw_zero, map_zero] at hinv
    exact hinv.symm
  · intro h
    have hpos : T.IsPositive := (ContinuousLinearMap.isPositive_iff T).mpr ⟨hT, fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx; · simp
      · exact (h x hx).le⟩
    have hLpos : (T : X →ₗ[ℝ] X).IsPositive :=
      (LinearMap.isPositive_iff (T : X →ₗ[ℝ] X)).mpr ⟨hT, hpos.inner_nonneg_left⟩
    have hker : LinearMap.ker (T : X →ₗ[ℝ] X) = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
      by_contra hne; have hp := h x hne; change T x = 0 at hx
      rw [hx, inner_zero_left] at hp; exact lt_irrefl 0 hp
    obtain ⟨c, hc, hle⟩ := hLpos.exists_pos_mul_norm_sq_le_re_inner hker
    let c_nn : NNReal := ⟨c, hc.le⟩
    rw [IsStrictlyPositive.iff_of_unital, ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨hpos, T.isUnit_of_forall_le_norm_inner_map (c := c_nn) hc fun x ↦ ?_⟩
    have hx := hle x
    simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe] at hx
    rw [Real.norm_eq_abs, show (c_nn : ℝ) = c from rfl, mul_comm]
    exact hx.trans (le_abs_self _)

/-- Quadratic-form characterization of strict positivity for `S : SymmetricFrobenius X`. -/
theorem isStrictlyPositive_toCLM_iff_forall_inner_pos (S : SymmetricFrobenius X) :
    IsStrictlyPositive S.toCLM ↔ ∀ x : X, x ≠ 0 → 0 < ⟪S.toCLM x, x⟫_ℝ :=
  isStrictlyPositive_iff_forall_inner_pos_of_isSymmetric S.isSymmetric_toCLM

/-- Along $\Delta_{t_1} \varphi = -\eta S \varphi$, $P_K \varphi(t_1) = (-1)^{t_1} P_K \varphi(0)$
on $K = \ker(2\,\mathrm{Id}_X - \eta S)$. -/
theorem orthogonalProjection_ker_two_sub_eq_alternating (S : SymmetricFrobenius X) {η : ℝ}
    {φ : ℕ → X} (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • S.toCLM (φ t₁)) (t₁ : ℕ) :
    (LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • S.toCLM).toLinearMap).orthogonalProjectionOnto (φ t₁) =
      (-1 : ℝ) ^ t₁ • (LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • S.toCLM).toLinearMap).orthogonalProjectionOnto (φ 0) := by
  set K := LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X - η • S.toCLM).toLinearMap
  induction t₁ with
  | zero => rw [pow_zero, one_smul]
  | succ k ih =>
    have hnext : φ (k + 1) = φ k - η • S.toCLM (φ k) := by
      have h := hstep k; rw [discreteDiff_apply, sub_eq_iff_eq_add] at h; rw [h]; module
    have hproj : K.orthogonalProjectionOnto (φ (k + 1)) = -K.orthogonalProjectionOnto (φ k) := by
      refine ext_inner_right ℝ fun u ↦ ?_
      have hTu : η • S.toCLM u = (2 : ℝ) • (u : X) := (sub_eq_zero.mp u.2).symm
      have hsym : ⟪S.toCLM (φ k), (u : X)⟫_ℝ = ⟪φ k, S.toCLM u⟫_ℝ := S.isSymmetric_toCLM (φ k) u
      rw [inner_neg_left, K.inner_orthogonalProjectionOnto_eq_of_mem_right,
        K.inner_orthogonalProjectionOnto_eq_of_mem_right, hnext, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, hsym, ← inner_smul_right, hTu, inner_smul_right]
      ring
    rw [hproj, ih, pow_succ, mul_comm _ (-1 : ℝ), mul_smul, neg_one_smul]

/-- Uniform summable decay factor on $\ker(2\,\mathrm{Id}_X - \eta S)^\perp$ when $0 < \eta$,
$S \succ 0$, and $\eta S \preccurlyeq 2\,\mathrm{Id}_X$. -/
theorem exists_summable_bound_orthogonalProjection_ker_two_sub_orthogonal
    (S : SymmetricFrobenius X) {η : ℝ} (hη : 0 < η) (hsp : IsStrictlyPositive S.toCLM)
    (hle : η • S.toCLM ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X) :
    ∃ c : ℕ → ℝ, (∀ t₁, 0 ≤ c t₁) ∧ Summable c ∧
      ∀ (φ : ℕ → X), (∀ t₁ : ℕ, discreteDiff φ t₁ = -η • S.toCLM (φ t₁)) →
        ∀ t₁ : ℕ,
          ‖(LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
            η • S.toCLM).toLinearMap)ᗮ.orthogonalProjectionOnto (φ t₁)‖ ≤ c t₁ * ‖φ 0‖ := by
  set K := LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X - η • S.toCLM).toLinearMap
  have hT := S.isSymmetric_toCLM
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ X = Module.finrank ℝ X)
  let μ : Fin (Module.finrank ℝ X) → ℝ := fun i ↦ hT.eigenvalues rfl i
  have hb_eig : ∀ i, S.toCLM (b i) = μ i • b i := fun i ↦ hT.apply_eigenvectorBasis rfl i
  have hpos_q := (isStrictlyPositive_toCLM_iff_forall_inner_pos S).mp hsp
  have hle_pos := ContinuousLinearMap.le_def.mp hle
  let S_idx := Finset.univ.filter fun i : Fin (Module.finrank ℝ X) ↦ η * μ i ≠ 2
  refine ⟨fun t₁ ↦ ∑ i ∈ S_idx, |1 - η * μ i| ^ t₁ * ‖Kᗮ.orthogonalProjectionOnto (b i)‖,
    fun t₁ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _),
    summable_sum fun i hi ↦ ?_, fun φ hstep t₁ ↦ ?_⟩
  · have hi' : η * μ i ≠ 2 := (Finset.mem_filter.mp hi).2
    have hμ_pos : 0 < μ i := by
      have hp := hpos_q (b i) (b.orthonormal.ne_zero i)
      rwa [hb_eig i, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hp
    have hμ_le : η * μ i ≤ 2 := by
      have hq := hle_pos.inner_nonneg_left (b i)
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hb_eig i, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one] at hq
      linarith
    have hμ_lt : η * μ i < 2 := lt_of_le_of_ne hμ_le hi'
    exact (summable_geometric_of_lt_one (abs_nonneg _)
      (abs_lt.mpr ⟨by linarith, by nlinarith⟩)).mul_right _
  · have hcoord : ∀ i t₁, ⟪b i, φ t₁⟫_ℝ = (1 - η * μ i) ^ t₁ * ⟪b i, φ 0⟫_ℝ := fun i k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hnext : φ (k + 1) = φ k - η • S.toCLM (φ k) := by
          have h := hstep k; rw [discreteDiff_apply, sub_eq_iff_eq_add] at h; rw [h]; module
        have hsym : ⟪b i, S.toCLM (φ k)⟫_ℝ = ⟪S.toCLM (b i), φ k⟫_ℝ := (hT (b i) (φ k)).symm
        rw [hnext, inner_sub_right, inner_smul_right, hsym, hb_eig i,
          inner_smul_left, RCLike.conj_to_real, ih, pow_succ]; ring
    have hproj_eq : Kᗮ.orthogonalProjectionOnto (φ t₁) =
        ∑ i ∈ S_idx, ((1 - η * μ i) ^ t₁ * ⟪b i, φ 0⟫_ℝ) • Kᗮ.orthogonalProjectionOnto (b i) := by
      conv_lhs => rw [← b.sum_repr (φ t₁)]
      rw [map_sum, Finset.sum_subset (Finset.filter_subset _ _)]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, b.repr_apply_apply, hcoord i t₁]
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        have hmemK : b i ∈ K := by
          change (2 : ℝ) • b i - η • S.toCLM (b i) = 0; rw [hb_eig i, smul_smul, hi, sub_self]
        have hp0 : Kᗮ.orthogonalProjectionOnto (b i) = 0 := ext_inner_right ℝ fun v ↦ by
          rw [Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_zero_left]
          exact Submodule.inner_right_of_mem_orthogonal hmemK v.2
        simp [hp0]
    rw [hproj_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg (1 - η * μ i)) t₁)
    have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    calc |⟪b i, φ 0⟫_ℝ| * ‖Kᗮ.orthogonalProjectionOnto (b i)‖
        ≤ (‖b i‖ * ‖φ 0‖) * ‖Kᗮ.orthogonalProjectionOnto (b i)‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (b i) (φ 0)) (norm_nonneg _)
      _ = ‖Kᗮ.orthogonalProjectionOnto (b i)‖ * ‖φ 0‖ := by rw [hbi, one_mul, mul_comm]

/-- Summable decay on $\ker(2\,\mathrm{Id}_X - \eta S)^\perp$ when $0 < \eta$, $S \succ 0$, and
$\eta S \preccurlyeq 2\,\mathrm{Id}_X$. -/
theorem summable_norm_orthogonalProjection_ker_two_sub_orthogonal (S : SymmetricFrobenius X)
    {η : ℝ} (hη : 0 < η) (hsp : IsStrictlyPositive S.toCLM)
    (hle : η • S.toCLM ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X)
    {φ : ℕ → X} (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • S.toCLM (φ t₁)) :
    Summable (fun t₁ : ℕ ↦
      ‖(LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • S.toCLM).toLinearMap)ᗮ.orthogonalProjectionOnto (φ t₁)‖) := by
  obtain ⟨c, _, hc, hbound⟩ :=
    exists_summable_bound_orthogonalProjection_ker_two_sub_orthogonal S hη hsp hle
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t₁ ↦ hbound φ hstep t₁)
    (hc.mul_right ‖φ 0‖)

/-- Convergence to zero on $\ker(2\,\mathrm{Id}_X - \eta S)^\perp$ as $t_1 \to +\infty$. -/
theorem tendsto_orthogonalProjection_ker_two_sub_orthogonal (S : SymmetricFrobenius X)
    {η : ℝ} (hη : 0 < η) (hsp : IsStrictlyPositive S.toCLM)
    (hle : η • S.toCLM ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X)
    {φ : ℕ → X} (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • S.toCLM (φ t₁)) :
    Tendsto (fun t₁ : ℕ ↦
      (LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • S.toCLM).toLinearMap)ᗮ.orthogonalProjectionOnto (φ t₁)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (summable_norm_orthogonalProjection_ker_two_sub_orthogonal S hη hsp hle
      hstep).tendsto_atTop_zero

/-- When $\dim_{\mathbb{R}} X = 1$, every $M \in \mathrm{Sym}\,X$ equals
$\mathrm{Tr}(M)\,\mathrm{Id}_X$. -/
theorem eq_traceCLM_smul_id_of_finrank_eq_one (hdim : Module.finrank ℝ X = 1)
    (M : SymmetricFrobenius X) :
    M = SymmetricFrobenius.traceCLM M • SymmetricFrobenius.id X := by
  let b : OrthonormalBasis (Fin 1) ℝ X := LinearMap.IsSymmetric.id.eigenvectorBasis hdim
  set e := b 0
  have htr : SymmetricFrobenius.traceCLM M = ⟪e, M.toCLM e⟫_ℝ := by
    rw [SymmetricFrobenius.traceCLM_def, innerSL_apply_apply,
      SymmetricFrobenius.inner_eq_sum_orthonormalBasis b, Fin.sum_univ_one,
      SymmetricFrobenius.toCLM_id, ContinuousLinearMap.id_apply]
  have hMe : M.toCLM e = SymmetricFrobenius.traceCLM M • e := by
    have hrepr := (b.sum_repr (M.toCLM e)).symm
    rwa [Fin.sum_univ_one, b.repr_apply_apply, ← htr] at hrepr
  apply SymmetricFrobenius.toCLM_inj.mp; ext x
  have hx := (b.sum_repr x).symm; rw [Fin.sum_univ_one, b.repr_apply_apply] at hx
  conv_lhs => rw [hx]
  rw [map_smul, hMe, smul_comm, ← hx, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id,
    smul_apply, ContinuousLinearMap.id_apply]

/-- When $\dim_{\mathbb{R}} X = 1$, `rankOneSelf x = ‖x‖ ^ 2 • SymmetricFrobenius.id X`. -/
theorem rankOneSelf_eq_norm_sq_smul_id_of_finrank_eq_one (hdim : Module.finrank ℝ X = 1) (x : X) :
    SymmetricFrobenius.rankOneSelf x = ‖x‖ ^ 2 • SymmetricFrobenius.id X := by
  rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim (SymmetricFrobenius.rankOneSelf x),
    SymmetricFrobenius.traceCLM_rankOneSelf]

/-- When $\dim_{\mathbb{R}} X = 1$, $M \in \mathrm{Sym}\,X$ is positive iff
$\mathrm{Tr}(M) \ge 0$. -/
theorem isPositive_iff_traceCLM_nonneg_of_finrank_eq_one (hdim : Module.finrank ℝ X = 1)
    (M : SymmetricFrobenius X) :
    M.IsPositive ↔ 0 ≤ SymmetricFrobenius.traceCLM M := by
  let b : OrthonormalBasis (Fin 1) ℝ X := LinearMap.IsSymmetric.id.eigenvectorBasis hdim
  rw [SymmetricFrobenius.isPositive_iff_forall_inner_nonneg]
  conv_lhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim M]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one] using h (b 0)
  · simp only [SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg h (sq_nonneg ‖x‖)

/-- Loewner nonnegativity $0 \le M$ in codimension one reduces to $0 \le \mathrm{Tr}(M)$. -/
theorem nonneg_iff_traceCLM_nonneg_of_finrank_eq_one (hdim : Module.finrank ℝ X = 1)
    (M : SymmetricFrobenius X) :
    0 ≤ M ↔ 0 ≤ SymmetricFrobenius.traceCLM M :=
  SymmetricFrobenius.nonneg_iff_isPositive.trans
    (isPositive_iff_traceCLM_nonneg_of_finrank_eq_one hdim M)

end SpectralX

section ValleySpectral

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Quadratic-form characterization of strict positivity for `sharpHessianOp g z` ($g \in C^2$). -/
theorem isStrictlyPositive_sharpHessianOp_iff_forall_inner_pos {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    IsStrictlyPositive (sharpHessianOp g z) ↔
      ∀ x : X, x ≠ 0 → 0 < ⟪sharpHessianOp g z x, x⟫_ℝ :=
  isStrictlyPositive_iff_forall_inner_pos_of_isSymmetric (isSymmetric_sharpHessianOp hg z)

/-- Alternating dynamics $P_C \varphi(t_1) = (-1)^{t_1} P_C \varphi(0)$ on $C$ (`notes.tex`,
line 865). -/
theorem orthogonalProjection_criticalSubspace_eq_alternating {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) {η : ℝ} {y₀ : Y} {φ : ℕ → X}
    (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • sharpHessianOp g (valleyPoint 0 y₀) (φ t₁))
    (t₁ : ℕ) :
    (criticalSubspace g η y₀).orthogonalProjectionOnto (φ t₁) =
      (-1 : ℝ) ^ t₁ • (criticalSubspace g η y₀).orthogonalProjectionOnto (φ 0) := by
  rw [criticalSubspace_def, ← toCLM_sharpHessian_eq_sharpHessianOp hg]
  exact orthogonalProjection_ker_two_sub_eq_alternating (sharpHessian g (valleyPoint 0 y₀))
    (by simpa [toCLM_sharpHessian_eq_sharpHessianOp hg] using hstep) t₁

/-- Summability $\sum_{t_1 = 0}^\infty \|P_{C^\perp} \varphi(t_1)\| < \infty$ on $C^\perp$
(`notes.tex`, line 865). -/
theorem summable_norm_orthogonalProjection_criticalSubspace_orthogonal {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) {η : ℝ} (hη : 0 < η) {y₀ : Y}
    (hsp : IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 y₀)))
    (hle : η • sharpHessianOp g (valleyPoint 0 y₀) ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X)
    {φ : ℕ → X}
    (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • sharpHessianOp g (valleyPoint 0 y₀) (φ t₁)) :
    Summable (fun t₁ : ℕ ↦ ‖(criticalSubspace g η y₀)ᗮ.orthogonalProjectionOnto (φ t₁)‖) := by
  rw [criticalSubspace_def, ← toCLM_sharpHessian_eq_sharpHessianOp hg]
  exact summable_norm_orthogonalProjection_ker_two_sub_orthogonal
    (sharpHessian g (valleyPoint 0 y₀)) hη
    (by rwa [toCLM_sharpHessian_eq_sharpHessianOp hg])
    (by rwa [toCLM_sharpHessian_eq_sharpHessianOp hg])
    (by simpa [toCLM_sharpHessian_eq_sharpHessianOp hg] using hstep)

/-- Decay $P_{C^\perp} \varphi(t_1) \to 0$ as $t_1 \to +\infty$ (`notes.tex`, line 865). -/
theorem tendsto_orthogonalProjection_criticalSubspace_orthogonal {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) {η : ℝ} (hη : 0 < η) {y₀ : Y}
    (hsp : IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 y₀)))
    (hle : η • sharpHessianOp g (valleyPoint 0 y₀) ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X)
    {φ : ℕ → X}
    (hstep : ∀ t₁ : ℕ, discreteDiff φ t₁ = -η • sharpHessianOp g (valleyPoint 0 y₀) (φ t₁)) :
    Tendsto (fun t₁ : ℕ ↦ (criticalSubspace g η y₀)ᗮ.orthogonalProjectionOnto (φ t₁))
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (summable_norm_orthogonalProjection_criticalSubspace_orthogonal hg hη hsp hle
      hstep).tendsto_atTop_zero

/-- When $\dim_{\mathbb{R}} X = 1$ and $g \in C^2$, `sharpHessianOp g z = sharpScalar g z • id`. -/
theorem sharpHessianOp_eq_sharpScalar_smul_id (hdim : Module.finrank ℝ X = 1)
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    sharpHessianOp g z = sharpScalar g z • ContinuousLinearMap.id ℝ X := by
  rw [← toCLM_sharpHessian_eq_sharpHessianOp hg z, sharpScalar_def]
  conv_lhs => rw [eq_traceCLM_smul_id_of_finrank_eq_one hdim (sharpHessian g z)]
  rw [SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]

/-- Strict positivity of `sharpHessianOp g z` in codimension one reduces to
`0 < sharpScalar g z`. -/
theorem isStrictlyPositive_sharpHessianOp_iff_sharpScalar_pos (hdim : Module.finrank ℝ X = 1)
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g) (z : ValleySpace X Y) :
    IsStrictlyPositive (sharpHessianOp g z) ↔ 0 < sharpScalar g z := by
  let b : OrthonormalBasis (Fin 1) ℝ X := LinearMap.IsSymmetric.id.eigenvectorBasis hdim
  rw [isStrictlyPositive_sharpHessianOp_iff_forall_inner_pos hg z,
    sharpHessianOp_eq_sharpScalar_smul_id hdim hg z]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one] using
      h (b 0) (b.orthonormal.ne_zero 0)
  · simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_pos h (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Operator stability $\eta S(z) \preccurlyeq 2\,\mathrm{Id}_X$ in codimension one reduces to
$\eta\,\mathrm{sharpScalar}(z) \le 2$. -/
theorem smul_sharpHessianOp_le_two_iff (hdim : Module.finrank ℝ X = 1) {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 2 g) (η : ℝ) (z : ValleySpace X Y) :
    η • sharpHessianOp g z ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X ↔
      η * sharpScalar g z ≤ 2 := by
  rw [sharpHessianOp_eq_sharpScalar_smul_id hdim hg z, smul_smul, ContinuousLinearMap.le_def,
    ← sub_smul]
  have hM : ((2 - η * sharpScalar g z) • SymmetricFrobenius.id X).toCLM =
      (2 - η * sharpScalar g z) • ContinuousLinearMap.id ℝ X := by
    rw [SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]
  rw [← hM, ← SymmetricFrobenius.isPositive_iff,
    isPositive_iff_traceCLM_nonneg_of_finrank_eq_one hdim, map_smul, smul_eq_mul]
  let b : OrthonormalBasis (Fin 1) ℝ X := LinearMap.IsSymmetric.id.eigenvectorBasis hdim
  have htr1 : SymmetricFrobenius.traceCLM (SymmetricFrobenius.id X) = 1 := by
    rw [SymmetricFrobenius.traceCLM_def, innerSL_apply_apply,
      SymmetricFrobenius.inner_eq_sum_orthonormalBasis b, Fin.sum_univ_one,
      SymmetricFrobenius.toCLM_id, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  rw [htr1, mul_one, sub_nonneg]

end ValleySpectral

/-- Loewner kernel derivative vanishing (`notes.tex`, lines 955--958): if $(0, y_0(s_3)) \in
V_{\mathrm{S}}$ for all $s_3$, then $\Psi[\partial_{t_3} y_0(t_3)] = 0$. -/
theorem criticalCompression_deriv_eq_zero {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : ValleySpace X Y → ℝ}
    (hg : ContDiff ℝ 3 g) {η : ℝ} {y₀ : ℝ → Y} {t₃ : ℝ} (hy₀ : DifferentiableAt ℝ y₀ t₃)
    (hstable : ∀ s₃ : ℝ, valleyPoint 0 (y₀ s₃) ∈ stableValley g η) :
    criticalCompression g η (y₀ t₃) (deriv y₀ t₃) = 0 := by
  apply SymmetricFrobenius.toCLM_inj.mp
  rw [toCLM_criticalCompression_apply, SymmetricFrobenius.toCLM_zero]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [zero_apply, inner_zero_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.subtypeL_apply]
  rcases eq_or_ne η 0 with rfl | hη
  · have hm := (mem_criticalSubspace_iff g 0 (y₀ t₃) u).mp u.2
    rw [zero_smul] at hm
    simp [(smul_eq_zero.mp hm.symm).resolve_left two_ne_zero]
  · have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    set S' := sharpHessianDerivY g 0 (y₀ t₃) (deriv y₀ t₃)
    have hS_fderiv : HasFDerivAt (fun y' : Y ↦ sharpHessian g (valleyPoint 0 y'))
        (sharpHessianDerivY g 0 (y₀ t₃)) (y₀ t₃) := by
      have hc := ((contDiff_sharpHessian hg).differentiable one_ne_zero
        (valleyPoint 0 (y₀ t₃))).hasFDerivAt.comp (y₀ t₃)
        (hasFDerivAt_valleyPoint_right 0 (y₀ t₃))
      rw [sharpHessianDerivY_def]; exact hc.fderiv ▸ hc
    have hS_deriv : HasDerivAt (fun s₃ : ℝ ↦ sharpHessian g (valleyPoint 0 (y₀ s₃))) S' t₃ :=
      hS_fderiv.comp_hasDerivAt t₃ hy₀.hasDerivAt
    have hdiag : ∀ w ∈ criticalSubspace g η (y₀ t₃), ⟪S'.toCLM w, w⟫_ℝ = 0 := fun w hw ↦ by
      let L_w : SymmetricFrobenius X →L[ℝ] ℝ := innerSL ℝ (SymmetricFrobenius.rankOneSelf w)
      have hL : HasDerivAt
          (fun s₃ : ℝ ↦ ⟪sharpHessianOp g (valleyPoint 0 (y₀ s₃)) w, w⟫_ℝ)
          ⟪S'.toCLM w, w⟫_ℝ t₃ := by
        simpa [L_w, Function.comp_def, real_inner_comm, SymmetricFrobenius.inner_rankOneSelf,
          toCLM_sharpHessian_eq_sharpHessianOp hg2] using
          (L_w.hasFDerivAt (x := sharpHessian g (valleyPoint 0 (y₀ t₃)))).comp_hasDerivAt
            t₃ hS_deriv
      have hq_deriv : HasDerivAt
          (fun s₃ : ℝ ↦ ⟪(2 : ℝ) • w - η • sharpHessianOp g (valleyPoint 0 (y₀ s₃)) w, w⟫_ℝ)
          (0 - η * ⟪S'.toCLM w, w⟫_ℝ) t₃ :=
        ((hasDerivAt_const t₃ (2 * ⟪w, w⟫_ℝ)).sub (hL.const_mul η)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s₃ ↦ by simp [inner_sub_left, inner_smul_left])
      have hmin : IsLocalMin
          (fun s₃ : ℝ ↦ ⟪(2 : ℝ) • w - η • sharpHessianOp g (valleyPoint 0 (y₀ s₃)) w, w⟫_ℝ)
          t₃ := Filter.Eventually.of_forall fun s₃ ↦ by
        have hw0 : (2 : ℝ) • w - η • sharpHessianOp g (valleyPoint 0 (y₀ t₃)) w = 0 :=
          sub_eq_zero.mpr ((mem_criticalSubspace_iff g η (y₀ t₃) w).mp hw).symm
        simp only [hw0, inner_zero_left]
        exact (ContinuousLinearMap.le_def.mp
          ((mem_stableValley_iff g η _).mp (hstable s₃)).2).inner_nonneg_left w
      have h0 := hmin.hasDerivAt_eq_zero hq_deriv
      rw [zero_sub, neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_left hη
    have huv := hdiag (u + v) (Submodule.add_mem _ u.2 v.2)
    have hsym : ⟪S'.toCLM (v : X), (u : X)⟫_ℝ = ⟪S'.toCLM u, v⟫_ℝ :=
      (S'.isSymmetric_toCLM v u).trans (real_inner_comm _ _)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      hdiag u u.2, hdiag v v.2, hsym] at huv
    linarith

end Papers.arxiv_2609_01034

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

public import Papers.arxiv_2603_26503.DefinableConservative
public import Papers.arxiv_2603_26503.DefinableToolkit
public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definable Curve Criterion for Conservative Set-Valued Fields

Formalizes the o-minimal `C¹` definable curve test for conservative set-valued fields
(`[Pauwels 2023, Theorem 2 & Lemma 6]`, cited in Theorem 4.9, `paper.tex:865`): a locally
bounded, graph-closed, nonempty-valued definable set-valued map `D` is a conservative field for a
locally Lipschitz definable function `f` whenever the chain rule holds almost everywhere along
every `C¹` definable curve for `arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `isPaperConservativeField_of_definable_curve_chainRule`: sufficient `C¹` definable-curve chain
  rule criterion for conservativity of definable set-valued maps.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Proof of Theorem 4.9 (`paper.tex:852–922`) invoking `[Pauwels 2023, Theorem 2 and Lemma 6]`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section DefinableChainRule

private lemma exists_lipschitzOnWith_of_isCompact' {E F : Type*} [MetricSpace E]
    [MetricSpace F] {f : E → F} (hf : LocallyLipschitz f) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ p : E × E,
      p ∈ K ×ˢ K ∧ (n : ℝ) * dist p.1 p.2 < dist (f p.1) (f p.2) := by
    intro n
    have hn := hnot n
    rw [lipschitzOnWith_iff_dist_le_mul] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hlt⟩ := hn
    exact ⟨(x, y), ⟨hx, hy⟩, by simpa using hlt⟩
  choose p hp_mem hp_gt using hex
  obtain ⟨⟨x₀, y₀⟩, ⟨_, _⟩, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq hp_mem
  rw [Prod.tendsto_iff] at hlim
  obtain ⟨hx_lim, hy_lim⟩ := hlim
  by_cases hxy : x₀ = y₀
  · subst hxy
    obtain ⟨L₀, U, hU, hL₀⟩ := hf x₀
    rw [lipschitzOnWith_iff_dist_le_mul] at hL₀
    have hev : ∀ᶠ k in atTop, (p (φ k)).1 ∈ U ∧ (p (φ k)).2 ∈ U ∧ (L₀ : ℝ) ≤ φ k := by
      filter_upwards [hx_lim.eventually hU, hy_lim.eventually hU,
        hφ.tendsto_atTop.eventually_ge_atTop ⌈(L₀ : ℝ)⌉₊] with k hk1 hk2 hk3
      exact ⟨hk1, hk2, (Nat.le_ceil _).trans (by exact_mod_cast hk3)⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := hev.exists
    have hle := hL₀ (p (φ k)).1 hk1 (p (φ k)).2 hk2
    have hmul : (L₀ : ℝ) * dist (p (φ k)).1 (p (φ k)).2 ≤
        (φ k : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
      mul_le_mul_of_nonneg_right hk3 dist_nonneg
    linarith [hp_gt (φ k)]
  · have hd_pos : 0 < dist x₀ y₀ := dist_pos.mpr hxy
    have hd_lim : Tendsto (fun k ↦ dist (p (φ k)).1 (p (φ k)).2) atTop (𝓝 (dist x₀ y₀)) :=
      hx_lim.dist hy_lim
    have hfd_lim : Tendsto (fun k ↦ dist (f (p (φ k)).1) (f (p (φ k)).2)) atTop
        (𝓝 (dist (f x₀) (f y₀))) :=
      (hf.continuous.tendsto x₀ |>.comp hx_lim).dist (hf.continuous.tendsto y₀ |>.comp hy_lim)
    have hev1 : ∀ᶠ k in atTop, dist x₀ y₀ / 2 ≤ dist (p (φ k)).1 (p (φ k)).2 :=
      hd_lim.eventually (Ici_mem_nhds (half_lt_self hd_pos))
    have hev2 : ∀ᶠ k in atTop,
        dist (f (p (φ k)).1) (f (p (φ k)).2) ≤ dist (f x₀) (f y₀) + 1 :=
      hfd_lim.eventually (Iic_mem_nhds (lt_add_one _))
    let N₀ : ℕ := ⌈(dist (f x₀) (f y₀) + 2) / (dist x₀ y₀ / 2)⌉₊
    have hev3 : ∀ᶠ k in atTop, N₀ ≤ φ k := hφ.tendsto_atTop.eventually_ge_atTop N₀
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hN₀ : (dist (f x₀) (f y₀) + 2) / (dist x₀ y₀ / 2) ≤ (φ k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk3)
    have hge : dist (f x₀) (f y₀) + 2 ≤ (φ k : ℝ) * (dist x₀ y₀ / 2) :=
      (div_le_iff₀ (half_pos hd_pos)).mp hN₀
    have hge2 : (φ k : ℝ) * (dist x₀ y₀ / 2) ≤ (φ k : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
      mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _)
    linarith [hp_gt (φ k)]

private lemma squash_eq_div (y : ℝ) :
    Real.OMinimalStructure.squash y = y / Real.sqrt (1 + y ^ 2) := by
  symm
  rw [Real.OMinimalStructure.squash_eq_iff]
  have hpos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hlt1 : |y / Real.sqrt (1 + y ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos, ← abs_of_pos hpos]
    exact sq_lt_sq.mp (by rw [hsq]; linarith)
  refine ⟨(abs_lt.mp hlt1).1, (abs_lt.mp hlt1).2, ?_, ?_⟩
  · rw [div_pow, hsq]; field_simp
  · rw [div_mul_eq_mul_div, ← sq]; exact div_nonneg (sq_nonneg y) hpos.le

private lemma squash_zero : Real.OMinimalStructure.squash 0 = 0 := by
  rw [squash_eq_div, zero_div]

private lemma hasDerivAt_squash_zero :
    HasDerivAt Real.OMinimalStructure.squash 1 0 := by
  have hpow := (hasDerivAt_id' (0 : ℝ)).pow 2
  have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hpow
  have hsqrt := h1.sqrt (by norm_num)
  have hdiv := (hasDerivAt_id' (0 : ℝ)).div hsqrt
    (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)
  convert hdiv using 1
  · ext y; exact squash_eq_div y
  · norm_num

private lemma continuous_eq_of_ae_eq {h₁ h₂ : ℝ → ℝ} (hc₁ : Continuous h₁)
    (hc₂ : Continuous h₂) (hae : h₁ =ᵐ[volume] h₂) (t₀ : ℝ) : h₁ t₀ = h₂ t₀ := by
  by_contra hne
  have hopen : IsOpen {s : ℝ | h₁ s ≠ h₂ s} := isOpen_ne_fun hc₁ hc₂
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen t₀ hne
  have hnull : volume {s : ℝ | h₁ s ≠ h₂ s} = 0 := ae_iff.mp hae
  have hvol : volume (Metric.ball t₀ r) = 0 := measure_mono_null hsub hnull
  have hpos : 0 < volume (Metric.ball t₀ r) := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.ne' hvol

private lemma exists_smooth_ball_curve {O : Real.OMinimalStructure} {m : ℕ}
    (y₀ w : Fin m → ℝ) {U : Set (Fin m → ℝ)} (hUo : IsOpen U) (hy₀ : y₀ ∈ U) :
    ∃ (ε : ℝ) (α : ℝ → (Fin m → ℝ)),
      0 < ε ∧
      (∀ s : ℝ, α s ∈ U) ∧
      ContDiff ℝ 1 α ∧
      O.IsDefinableMap Set.univ (fun v : Fin 1 → ℝ ↦ α (v 0)) ∧
      α 0 = y₀ ∧
      HasDerivAt α (ε • w) 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo y₀ hy₀
  let ε : ℝ := r / (‖w‖ + 1)
  have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
  let α : ℝ → (Fin m → ℝ) := fun s ↦ y₀ + (ε * Real.OMinimalStructure.squash s) • w
  refine ⟨ε, α, hε_pos, fun s ↦ hr_sub ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : α s - y₀ = (ε * Real.OMinimalStructure.squash s) • w := by
      dsimp only [α]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have habs : |Real.OMinimalStructure.squash s| ≤ 1 :=
      (abs_lt.mpr (Real.OMinimalStructure.squash_mem_Ioo s)).le
    calc ε * |Real.OMinimalStructure.squash s| * ‖w‖
        ≤ ε * 1 * ‖w‖ := by gcongr
      _ = r * (‖w‖ / (‖w‖ + 1)) := by dsimp [ε]; ring
      _ < r * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = r := mul_one r
  · have hsq_cd : ContDiff ℝ 1 Real.OMinimalStructure.squash :=
      Real.OMinimalStructure.contDiff_squash.of_le (by simp)
    exact contDiff_const.add ((contDiff_const.mul hsq_cd).smul contDiff_const)
  · have hU₁ := Real.OMinimalStructure.IsDefinable.univ O 1
    refine ⟨hU₁, fun j ↦ ?_⟩
    have hsq_u := Real.OMinimalStructure.IsDefinableFun.squash_unary O
    have hcoord : O.IsDefinableFun Set.univ
        (fun v : Fin 1 → ℝ ↦ y₀ j + ε * Real.OMinimalStructure.squash (v 0) * w j) :=
      (Real.OMinimalStructure.IsDefinableFun.const hU₁ (y₀ j)).add
        (((Real.OMinimalStructure.IsDefinableFun.const hU₁ ε).mul hsq_u).mul
          (Real.OMinimalStructure.IsDefinableFun.const hU₁ (w j)))
    exact hcoord.congr fun v _ ↦ by
      simp [α, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp [α, squash_zero]
  · have hsc : HasDerivAt (fun s : ℝ ↦ ε * Real.OMinimalStructure.squash s) ε 0 := by
      simpa using hasDerivAt_squash_zero.const_mul ε
    simpa [α] using (hsc.smul_const w).const_add y₀

private lemma cell_chainRule_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {f : E → ℝ} {V₀ : E → E}
    (hchain_V₀ : ∀ γ : ℝ → E, ContDiff ℝ 1 γ →
      IsDefinableMapIn O (euclToFin 1) e (fun z : EuclideanSpace ℝ (Fin 1) ↦ γ (z.ofLp 0)) →
      ∀ᵐ s : ℝ ∂volume, HasDerivAt (f ∘ γ) ⟪deriv γ s, V₀ (γ s)⟫_ℝ s)
    {τ : Real.OMinimalStructure.CellType d} {C : Set (Fin d → ℝ)}
    (hC : O.IsSmoothCell 1 τ C)
    (hf_cell : O.IsCellFunOn 1 τ C (fun u ↦ f (e.symm u)))
    (hV_cell : ∀ j : Fin d, O.IsCellFunOn 1 τ C (fun u ↦ e (V₀ (e.symm u)) j)) :
    ∃ (Ψ : (Fin τ.dim → ℝ) → (Fin d → ℝ)) (g_f : (Fin τ.dim → ℝ) → ℝ),
      ContDiffOn ℝ 1 Ψ (τ.openProj '' C) ∧
      ContDiffOn ℝ 1 g_f (τ.openProj '' C) ∧
      (∀ z ∈ C, Ψ (τ.openProj z) = z) ∧
      (∀ z ∈ C, f (e.symm z) = g_f (τ.openProj z)) ∧
      (∀ y₀ ∈ τ.openProj '' C, ∀ w : Fin τ.dim → ℝ,
        fderiv ℝ g_f y₀ w = ⟪e.symm (fderiv ℝ Ψ y₀ w), V₀ (e.symm (Ψ y₀))⟫_ℝ) := by
  obtain ⟨hUo, Ψ, hΨ_def, hΨ_cd, hΨ_in, hΨ_inv⟩ := hC.exists_param
  obtain ⟨_, g_f, hgf_cd, hgf_eq⟩ := hf_cell
  have hΨ_cd1 : ContDiffOn ℝ (1 : ℕ) Ψ (τ.openProj '' C) := by
    simpa only [Nat.cast_one] using hΨ_cd
  have hgf_cd1 : ContDiffOn ℝ (1 : ℕ) g_f (τ.openProj '' C) := by
    simpa only [Nat.cast_one] using hgf_cd
  refine ⟨Ψ, g_f, hΨ_cd1, hgf_cd1, hΨ_inv, hgf_eq, fun y₀ hy₀ w ↦ ?_⟩
  obtain ⟨ε, α, hε_pos, hα_in, hα_cd, hα_def, hα0, hdα⟩ :=
    exists_smooth_ball_curve y₀ w hUo hy₀
  let γ_C : ℝ → E := fun s ↦ e.symm (Ψ (α s))
  have hγ_cd : ContDiff ℝ 1 γ_C := by
    have hcomp_on : ContDiffOn ℝ 1 (Ψ ∘ α) Set.univ :=
      hΨ_cd1.comp hα_cd.contDiffOn fun s _ ↦ hα_in s
    exact e.symm.contDiff.comp (contDiffOn_univ.mp hcomp_on)
  have hγ_def : IsDefinableMapIn O (euclToFin 1) e
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ γ_C (z.ofLp 0)) := by
    rw [isDefinableMapIn_iff]
    have hcomp := hΨ_def.comp hα_def (fun v _ ↦ hα_in (v 0))
    refine ⟨hcomp.1, fun j ↦ (hcomp.2 j).congr fun v _ ↦ ?_⟩
    dsimp only [Function.comp_apply, γ_C]
    rw [e.apply_symm_apply, euclToFin_symm_apply]
  have hae : ∀ᵐ s : ℝ ∂volume,
      deriv (f ∘ γ_C) s = ⟪deriv γ_C s, V₀ (γ_C s)⟫_ℝ :=
    (hchain_V₀ γ_C hγ_cd hγ_def).mono fun s hs ↦ hs.deriv
  have hfg_eq : f ∘ γ_C = g_f ∘ α := by
    ext s
    have hmem := hΨ_in (α s) (hα_in s)
    simp only [Function.comp_apply, γ_C]
    have heq_f : f (e.symm (Ψ (α s))) = (fun u ↦ f (e.symm u)) (Ψ (α s)) := rfl
    rw [heq_f, hgf_eq _ hmem.1, hmem.2]
  have hfg_cd : ContDiff ℝ 1 (f ∘ γ_C) := by
    rw [hfg_eq]
    have hcomp_on : ContDiffOn ℝ 1 (g_f ∘ α) Set.univ :=
      hgf_cd1.comp hα_cd.contDiffOn fun s _ ↦ hα_in s
    exact contDiffOn_univ.mp hcomp_on
  have hc₁ : Continuous (fun s ↦ deriv (f ∘ γ_C) s) := by
    have hfderiv : Continuous (fun s ↦ fderiv ℝ (f ∘ γ_C) s) :=
      hfg_cd.continuous_fderiv one_ne_zero
    have heq : (fun s ↦ deriv (f ∘ γ_C) s) = fun s ↦ fderiv ℝ (f ∘ γ_C) s 1 := by
      ext s; rw [← fderiv_apply_one_eq_deriv]
    rw [heq]
    exact hfderiv.clm_apply continuous_const
  have hc_V₀ : Continuous (fun s ↦ V₀ (γ_C s)) := by
    have hcont_on_e : ContinuousOn (fun u ↦ e (V₀ (e.symm u))) C :=
      continuousOn_pi.mpr fun j ↦ (hV_cell j).continuousOn
    have hcont_e : Continuous (fun s ↦ e (V₀ (γ_C s))) := by
      have hψ_cont : Continuous (fun s ↦ Ψ (α s)) := by
        have hcomp_on : ContDiffOn ℝ 1 (Ψ ∘ α) Set.univ :=
          hΨ_cd1.comp hα_cd.contDiffOn fun s _ ↦ hα_in s
        exact (contDiffOn_univ.mp hcomp_on).continuous
      exact hcont_on_e.comp_continuous hψ_cont fun s ↦ (hΨ_in (α s) (hα_in s)).1
    have heq : (fun s ↦ V₀ (γ_C s)) = fun s ↦ e.symm (e (V₀ (γ_C s))) := by
      ext s; simp
    rw [heq]
    exact e.symm.continuous.comp hcont_e
  have hc_dγ : Continuous (fun s ↦ deriv γ_C s) := by
    have hfderiv : Continuous (fun s ↦ fderiv ℝ γ_C s) :=
      hγ_cd.continuous_fderiv one_ne_zero
    have heq : (fun s ↦ deriv γ_C s) = fun s ↦ fderiv ℝ γ_C s 1 := by
      ext s; rw [← fderiv_apply_one_eq_deriv]
    rw [heq]
    exact hfderiv.clm_apply continuous_const
  have hc₂ : Continuous (fun s ↦ ⟪deriv γ_C s, V₀ (γ_C s)⟫_ℝ) := hc_dγ.inner hc_V₀
  have h0 := continuous_eq_of_ae_eq hc₁ hc₂ hae 0
  have hgf_diff : DifferentiableAt ℝ g_f (α 0) :=
    (hgf_cd1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hα0 ▸ hy₀))
  have hΨ_diff : DifferentiableAt ℝ Ψ (α 0) :=
    (hΨ_cd1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hα0 ▸ hy₀))
  have hd_fg0 : HasDerivAt (f ∘ γ_C) (fderiv ℝ g_f y₀ (ε • w)) 0 := by
    rw [hfg_eq]
    have hc := hgf_diff.hasFDerivAt.comp_hasDerivAt 0 hdα
    simpa [Function.comp_def, hα0] using hc
  have hd_γ0 : HasDerivAt γ_C (e.symm (fderiv ℝ Ψ y₀ (ε • w))) 0 := by
    have h1 := hΨ_diff.hasFDerivAt.comp_hasDerivAt 0 hdα
    have h2 := e.symm.hasFDerivAt.comp_hasDerivAt 0 h1
    simpa [Function.comp_def, γ_C, hα0] using h2
  rw [hd_fg0.deriv, hd_γ0.deriv] at h0
  simp only [γ_C, hα0, map_smul, real_inner_smul_left] at h0
  exact mul_left_cancel₀ hε_pos.ne' h0

private lemma countable_isolated_points (S : Set ℝ) :
    ({t ∈ S | ∃ ε > 0, ∀ s ∈ S, |s - t| < ε → s = t}).Countable := by
  let Iso := {t ∈ S | ∃ ε > 0, ∀ s ∈ S, |s - t| < ε → s = t}
  have hex : ∀ t : Iso, ∃ p : ℚ × ℚ,
      (p.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < p.2 ∧ ∀ s ∈ S, (p.1 : ℝ) < s → s < p.2 → s = t.1 := by
    rintro ⟨t, _, ε, hε, huniq⟩
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self t (half_pos hε))
    obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hε))
    refine ⟨(q₁, q₂), hq₁_gt, hq₂_lt, fun s hs hs1 hs2 ↦ huniq s hs ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro t₁ t₂ heq
    have h1 := hφ t₁
    have h2 := hφ t₂
    rw [heq] at h1
    exact Subtype.ext (h2.2.2 t₁.1 t₁.2.1 h1.1 h1.2.1)
  exact hinj.countable

private lemma hasDerivAt_unique_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h₁ h₂ : ℝ → F} {a b : F} {S : Set ℝ} {t₀ : ℝ}
    (hd₁ : HasDerivAt h₁ a t₀) (hd₂ : HasDerivAt h₂ b t₀)
    (ht₀ : t₀ ∈ S) (hnoniso : ¬ ∃ ε > 0, ∀ s ∈ S, |s - t₀| < ε → s = t₀)
    (heq : ∀ s ∈ S, h₁ s = h₂ s) : a = b := by
  have hne : Filter.NeBot (𝓝[S \ {t₀}] t₀) := by
    rw [Filter.neBot_iff, ne_eq]
    intro hemp
    rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hemp
    obtain ⟨U, hU, hdisj⟩ := hemp
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    apply hnoniso
    refine ⟨ε, hε_pos, fun s hs hlt ↦ ?_⟩
    by_contra hs_ne
    have hsU : s ∈ U := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hlt)
    have hmem : s ∈ U ∩ (S \ {t₀}) := ⟨hsU, hs, hs_ne⟩
    exact hdisj hmem
  have ht1 : Tendsto (slope h₁ t₀) (𝓝[S \ {t₀}] t₀) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.mp hd₁).mono_left (nhdsWithin_mono t₀ fun _ h ↦ h.2)
  have ht2 : Tendsto (slope h₂ t₀) (𝓝[S \ {t₀}] t₀) (𝓝 b) :=
    (hasDerivAt_iff_tendsto_slope.mp hd₂).mono_left (nhdsWithin_mono t₀ fun _ h ↦ h.2)
  have hslope_eq : slope h₁ t₀ =ᶠ[𝓝[S \ {t₀}] t₀] slope h₂ t₀ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_module, heq s hs.1, heq t₀ ht₀]
  exact tendsto_nhds_unique (ht1.congr' hslope_eq) ht2

private lemma definable_selection_ae_chainRule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {f : E → ℝ} (hf_def : IsDefinableFunIn O e f)
    {V₀ : E → E} (hV₀_def : IsDefinableMapIn O e e V₀)
    (hchain_V₀ : ∀ γ : ℝ → E, ContDiff ℝ 1 γ →
      IsDefinableMapIn O (euclToFin 1) e (fun z : EuclideanSpace ℝ (Fin 1) ↦ γ (z.ofLp 0)) →
      ∀ᵐ s : ℝ ∂volume, HasDerivAt (f ∘ γ) ⟪deriv γ s, V₀ (γ s)⟫_ℝ s)
    {T : ℝ} {γ v : ℝ → E}
    (hγ_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt γ (v t) t)
    (hfg_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv (f ∘ γ) t = ⟪V₀ (γ t), v t⟫_ℝ := by
  let fCoord : (Fin d → ℝ) → ℝ := fun u ↦ f (e.symm u)
  let Ffam : Fin (d + 1) → (Fin d → ℝ) → ℝ :=
    Fin.cases fCoord (fun j u ↦ e (V₀ (e.symm u)) j)
  have hFfam_def : ∀ j : Fin (d + 1), O.IsDefinableFun Set.univ (Ffam j) := fun k ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [isDefinableFunIn_iff, fCoord, Ffam] using hf_def
    · rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hV₀_def
      simpa [Ffam] using hV₀_def.2 j
  obtain ⟨𝒟, ⟨hcells, _, hcov⟩, _, _, hcell_funs⟩ :=
    O.exists_cellPartition_smooth_fin (k := 1) (hk := by omega) ∅
      (fun _ hA ↦ absurd hA (Finset.notMem_empty _))
      (fun _ : Fin (d + 1) ↦ Set.univ) Ffam hFfam_def
  let isoAll : Set ℝ := ⋃ C ∈ 𝒟,
    {t ∈ {s ∈ Set.Ioo 0 T | e (γ s) ∈ C} |
      ∃ ε > 0, ∀ s ∈ {s ∈ Set.Ioo 0 T | e (γ s) ∈ C}, |s - t| < ε → s = t}
  have hiso_null : volume isoAll = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet 𝒟)).mpr fun C _ ↦
      (countable_isolated_points _).measure_zero volume
  have h_not_iso : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∉ isoAll :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hiso_null)
  have h_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ∈ Set.Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have hTne : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff]
    filter_upwards [h0, hTne] with t ht0 htT htIcc
    exact ⟨htIcc.1.lt_of_ne' ht0, htIcc.2.lt_of_ne htT⟩
  filter_upwards [hγ_ae, hfg_ae, h_not_iso, h_Ioo] with t htγ htfg htnot_iso htIoo
  have ht_cov : e (γ t) ∈ ⋃ C ∈ 𝒟, C := hcov ▸ Set.mem_univ _
  obtain ⟨C, hC_mem, hC_pt⟩ := Set.mem_iUnion₂.mp ht_cov
  obtain ⟨τ, hC_cell⟩ := hcells C hC_mem
  have hf_cell : O.IsCellFunOn 1 τ C fCoord := by
    simpa [Ffam] using hcell_funs C hC_mem τ hC_cell 0 (Set.subset_univ C)
  have hV_cell : ∀ j : Fin d, O.IsCellFunOn 1 τ C (fun u ↦ e (V₀ (e.symm u)) j) := fun j ↦ by
    simpa [Ffam] using hcell_funs C hC_mem τ hC_cell j.succ (Set.subset_univ C)
  obtain ⟨Ψ, g_f, hΨ_cd, hgf_cd, hΨ_inv, hgf_eq, hid_cell⟩ :=
    cell_chainRule_identity O e hchain_V₀ hC_cell hf_cell hV_cell
  let E_C : Set ℝ := {s ∈ Set.Ioo 0 T | e (γ s) ∈ C}
  have ht_EC : t ∈ E_C := ⟨htIoo, hC_pt⟩
  have ht_noniso : ¬ ∃ ε > 0, ∀ s ∈ E_C, |s - t| < ε → s = t := fun hex ↦
    htnot_iso (Set.mem_iUnion₂.mpr ⟨C, hC_mem, ht_EC, hex⟩)
  let β : ℝ → (Fin τ.dim → ℝ) := fun s ↦ τ.openProj (e (γ s))
  let w : Fin τ.dim → ℝ := fderiv ℝ τ.openProj (e (γ t)) (e (v t))
  have hβ_deriv : HasDerivAt β w t := by
    have h1 := e.hasFDerivAt.comp_hasDerivAt t htγ
    have h2 := (τ.contDiff_openProj.differentiable (by simp) (e (γ t))).hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hy₀_mem : β t ∈ τ.openProj '' C := ⟨e (γ t), hC_pt, rfl⟩
  have hUo := hC_cell.isOpen_openProj_image
  have hgf_diff : DifferentiableAt ℝ g_f (β t) :=
    (hgf_cd.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hy₀_mem)
  have hΨ_diff : DifferentiableAt ℝ Ψ (β t) :=
    (hΨ_cd.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hy₀_mem)
  have h1_deriv : HasDerivAt (g_f ∘ β) (fderiv ℝ g_f (β t) w) t :=
    hgf_diff.hasFDerivAt.comp_hasDerivAt t hβ_deriv
  have h2_deriv : HasDerivAt (fun s ↦ e.symm (Ψ (β s))) (e.symm (fderiv ℝ Ψ (β t) w)) t :=
    e.symm.hasFDerivAt.comp_hasDerivAt t (hΨ_diff.hasFDerivAt.comp_hasDerivAt t hβ_deriv)
  have hfg_eq_EC : ∀ s ∈ E_C, (f ∘ γ) s = (g_f ∘ β) s := fun s hs ↦ by
    change f (γ s) = g_f (τ.openProj (e (γ s)))
    rw [← hgf_eq (e (γ s)) hs.2]
    simp
  have hγ_eq_EC : ∀ s ∈ E_C, γ s = e.symm (Ψ (β s)) := fun s hs ↦ by
    dsimp only [β]
    rw [hΨ_inv (e (γ s)) hs.2, e.symm_apply_apply]
  have hdfg_eq := hasDerivAt_unique_of_eqOn htfg h1_deriv ht_EC ht_noniso hfg_eq_EC
  have hdγ_eq := hasDerivAt_unique_of_eqOn htγ h2_deriv ht_EC ht_noniso hγ_eq_EC
  have hΨ_pt : e.symm (Ψ (β t)) = γ t := (hγ_eq_EC t ht_EC).symm
  rw [hdfg_eq, hid_cell (β t) hy₀_mem w, ← hdγ_eq, hΨ_pt, real_inner_comm]

/-- O-minimal `C¹` definable curve criterion for conservative set-valued fields
(`Pauwels 2023, Theorem 2 & Lemma 6`, cited in Theorem 4.9, `paper.tex:865`): a locally bounded,
graph-closed, nonempty-valued definable set-valued map `D` is a conservative field for a locally
Lipschitz definable function `f` whenever the chain rule holds almost everywhere along every `C¹`
definable curve. -/
theorem isPaperConservativeField_of_definable_curve_chainRule {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (O : Real.OMinimalStructure) {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {f : E → ℝ} {D : E → Set E}
    (hfl : LocallyLipschitz f) (hf_def : IsDefinableFunIn O e f)
    (hbdd : IsLocallyBoundedMap D) (hcl : HasClosedGraphMap D)
    (hne : ∀ x : E, (D x).Nonempty) (hD_def : IsDefinableSetValuedIn O e e D)
    (hchain : ∀ γ : ℝ → E, ContDiff ℝ 1 γ →
      IsDefinableMapIn O (euclToFin 1) e (fun z : EuclideanSpace ℝ (Fin 1) ↦ γ (z.ofLp 0)) →
      ∀ᵐ t : ℝ ∂volume, ∀ d ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪deriv γ t, d⟫_ℝ t) :
    IsPaperConservativeField f D := by
  rw [isPaperConservativeField_iff_ode]
  refine ⟨hfl, hbdd, hcl, hne, ?_⟩
  rw [ODE.isConservativeField_iff]
  have hD_cpt : ∀ x : E, IsCompact (D x) :=
    isCompact_of_isLocallyBounded_hasClosedGraph hbdd hcl
  obtain ⟨V, hV_def, hV_mem, hV_dense⟩ := exists_definable_castaing e e hD_def hD_cpt hne
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let Mnn : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_isCompact' hfl
    (isCompact_Icc.image_of_continuousOn hγ_lip.continuousOn)
  have hcomp_ac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 T := by
    have hcomp_lip : LipschitzOnWith (L * Mnn) (f ∘ γ) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact hL.comp hγ_lip (Set.mapsTo_image γ _)
    exact hcomp_lip.absolutelyContinuousOnInterval
  have hγ_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep
  have hfg_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcomp_ac.ae_differentiableAt] with t ht htIcc
    exact (ht (by rwa [uIcc_of_le hT.le])).hasDerivAt
  have hV_ae : ∀ ℓ : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      deriv (f ∘ γ) t = ⟪V ℓ (γ t), v t⟫_ℝ := fun ℓ ↦
    definable_selection_ae_chainRule O e hf_def (hV_def ℓ)
      (fun γ₀ hcd hdef ↦ (hchain γ₀ hcd hdef).mono fun s hs ↦ hs (V ℓ (γ₀ s)) (hV_mem ℓ _))
      hγ_ae hfg_ae
  refine ⟨deriv (f ∘ γ), hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
      hcomp_ac.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right ht.2)
    have hftc := hsub.integral_deriv_eq_sub
    simp only [Function.comp_apply] at hftc
    linarith
  · filter_upwards [ae_all_iff.mpr hV_ae] with t ht d hd
    rw [hV_dense (γ t)] at hd
    rw [Metric.mem_closure_iff] at hd
    have hcont : Continuous (fun w : E ↦ ⟪w, v t⟫_ℝ) :=
      continuous_id.inner (𝕜 := ℝ) continuous_const
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := d)) ε hε
    obtain ⟨w, ⟨ℓ, rfl⟩, hwd⟩ := hd δ hδ_pos
    rw [ht ℓ]
    simpa [dist_comm] using (hδ (by simpa [dist_comm] using hwd)).le

end DefinableChainRule

end Papers.arxiv_2603_26503

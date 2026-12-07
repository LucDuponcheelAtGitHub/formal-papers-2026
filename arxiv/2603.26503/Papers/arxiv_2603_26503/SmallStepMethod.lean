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

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2603_26503.ConicDefinability
import Papers.arxiv_2603_26503.ConicKKT
import Papers.arxiv_2603_26503.DefinableConservative
import Papers.arxiv_2603_26503.DefinableToolkit
import Papers.arxiv_2603_26503.MainTheorem

/-!
# Definable Morse–Sard Theorem, Lyapunov Descent, and Repaired Small-Step Method

Establishes the definable Morse–Sard theorem for conservative set-valued fields, global
differential-inclusion Lyapunov descent for conservative potentials, and the repaired small-step
adjoint gradient method (Section 4.4, Proposition 4.11, `paper.tex:927–939`) of
`arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `definable_sard_finite_critical_values`: finiteness of the set of critical values
  `f '' {x | 0 ∈ conv D(x)}` for an o-minimal definable conservative field `D` of `f`.
- `isDiffInclusionLyapunov_of_conservative`: for a conservative field `D` of `f`,
  `H := conv D` is a Marchaud map and `f` is a global Lyapunov function for `γ̇ ∈ -H(γ)` relative
  to the closed critical set `{x | 0 ∈ conv D(x)}`.
- `smallStepMethod_repaired`, `smallStepMethod_repaired_ae`, `smallStepMethod_smooth_repaired`:
  repaired statements of Proposition 4.11 (`paper.tex:931–939`) supplying the omitted
  non-summability condition `¬ Summable α` and target critical set `{θ̄ | 0 ∈ conv D_f(θ̄)}`.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Section 4.4 (`paper.tex:927–942`), Proposition 4.11 (`paper.tex:931–939`), citing
    `[Bolte–Pauwels 2021, Theorem 9]`, `[Bolte–Pauwels–Ríos-Zertuche 2023, Theorem 7]`, and
    `[Pauwels 2023, Theorem 4]`.

## Formalization notes

- Proposition 4.11 (`paper.tex:931–939`) omits `¬ Summable α` (refuted in `SmallStepErrata`)
  and states criticality as `0 ∈ ∂^c f(θ̄)` instead of `0 ∈ conv D_f(θ̄)` (refuted in
  `ClarkeStepErratum`). Both omissions are repaired here.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section DefinableSard

private lemma squash_eq_div_sard (y : ℝ) :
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

private lemma squash_zero_sard : Real.OMinimalStructure.squash 0 = 0 := by
  rw [squash_eq_div_sard, zero_div]

private lemma hasDerivAt_squash_zero_sard :
    HasDerivAt Real.OMinimalStructure.squash 1 0 := by
  have hpow := (hasDerivAt_id' (0 : ℝ)).pow 2
  have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hpow
  have hsqrt := h1.sqrt (by norm_num)
  have hdiv := (hasDerivAt_id' (0 : ℝ)).div hsqrt
    (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)
  convert hdiv using 1
  · ext y; exact squash_eq_div_sard y
  · norm_num

private lemma continuous_eq_of_ae_eq_sard {h₁ h₂ : ℝ → ℝ} (hc₁ : Continuous h₁)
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

private lemma exists_smooth_curve_in_open {m : ℕ} (y₀ w : Fin m → ℝ)
    {V : Set (Fin m → ℝ)} (hVo : IsOpen V) (hy₀ : y₀ ∈ V) :
    ∃ (ε : ℝ) (α : ℝ → (Fin m → ℝ)),
      0 < ε ∧ (∀ s : ℝ, α s ∈ V) ∧ ContDiff ℝ 1 α ∧
      α 0 = y₀ ∧ HasDerivAt α (ε • w) 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVo y₀ hy₀
  let ε : ℝ := r / (‖w‖ + 1)
  have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
  let α : ℝ → (Fin m → ℝ) := fun s ↦ y₀ + (ε * Real.OMinimalStructure.squash s) • w
  refine ⟨ε, α, hε_pos, fun s ↦ hr_sub ?_, ?_, ?_, ?_⟩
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
  · simp [α, squash_zero_sard]
  · have hsc : HasDerivAt (fun s : ℝ ↦ ε * Real.OMinimalStructure.squash s) ε 0 := by
      simpa using hasDerivAt_squash_zero_sard.const_mul ε
    simpa [α] using (hsc.smul_const w).const_add y₀

private lemma isDefinable_zeroSet_of_definableSetValued {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {H : E → Set E}
    (hH : IsDefinableSetValuedIn O e e H) :
    O.IsDefinable (e '' {x : E | (0 : E) ∈ H x}) := by
  rw [isDefinableSetValuedIn_iff] at hH
  have hU := Real.OMinimalStructure.IsDefinable.univ O d
  let L : (Fin d → ℝ) → (Fin (d + d) → ℝ) := fun u ↦ Fin.append u (fun _ ↦ 0)
  have hL : O.IsDefinableMap Set.univ L := by
    refine ⟨hU, fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (Real.OMinimalStructure.IsDefinableFun.proj hU i).congr fun u _ ↦ by
        simp [L, Fin.append_left]
    · exact (Real.OMinimalStructure.IsDefinableFun.const hU 0).congr fun u _ ↦ by
        change 0 = L u (Fin.natAdd d j)
        dsimp [L]; rw [Fin.append_right]
  refine (Real.OMinimalStructure.IsDefinable.preimage_map hL hH).of_eq ?_
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_image, L]
  have hleft : (fun i : Fin d ↦ Fin.append u (fun _ ↦ (0 : ℝ)) (Fin.castAdd d i)) = u :=
    funext fun i ↦ Fin.append_left _ _ i
  have hright : (fun j : Fin d ↦ Fin.append u (fun _ ↦ (0 : ℝ)) (Fin.natAdd d j)) = 0 :=
    funext fun j ↦ Fin.append_right _ _ j
  rw [hleft, hright, map_zero]
  exact ⟨fun hu ↦ ⟨e.symm u, hu, e.apply_symm_apply u⟩,
    fun ⟨x, hx, hxu⟩ ↦ by simpa [← hxu] using hx⟩

/-- **Definable Morse–Sard Theorem**: for any locally Lipschitz definable potential `f : E → ℝ`
and any o-minimal definable conservative set-valued field `D : E → Set E`, the set of critical
values `f '' {x | 0 ∈ conv D(x)}` is finite (`[Bolte–Pauwels 2021]`, cited in
Proposition 4.11, `paper.tex:931–939`). -/
theorem definable_sard_finite_critical_values {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D)
    (hf_def : IsDefinableFunIn O e f)
    (hD_def : IsDefinableSetValuedIn O e e D) :
    (f '' {x : E | (0 : E) ∈ _root_.convexHull ℝ (D x)}).Finite := by
  classical
  let H : E → Set E := fun x ↦ _root_.convexHull ℝ (D x)
  have hH_cons : IsPaperConservativeField f H := hfD.convexHull
  have hH_def : IsDefinableSetValuedIn O e e H := hD_def.convexHull
  let A : Set E := {x : E | (0 : E) ∈ H x}
  let A_img : Set (Fin d → ℝ) := e '' A
  have hA_def : O.IsDefinable A_img := isDefinable_zeroSet_of_definableSetValued e hH_def
  let 𝒜 : Finset (Set (Fin d → ℝ)) := {A_img}
  have h𝒜 : ∀ S ∈ 𝒜, O.IsDefinable S := fun S hS ↦ by
    rw [Finset.mem_singleton.mp hS]; exact hA_def
  let ℱ : Fin 1 → (Fin d → ℝ) → ℝ := fun _ u ↦ f (e.symm u)
  have hℱ : ∀ j : Fin 1, O.IsDefinableFun Set.univ (ℱ j) := fun _ ↦
    isDefinableFunIn_iff.mp hf_def
  obtain ⟨𝒟, ⟨hcells, _, hcov⟩, hcompatA, _, hcell_funs⟩ :=
    O.exists_cellPartition_smooth_fin (k := 1) (hk := by omega) 𝒜 h𝒜
      (fun _ : Fin 1 ↦ Set.univ) ℱ hℱ
  let 𝒟_A : Finset (Set (Fin d → ℝ)) := 𝒟.filter (fun C ↦ C ⊆ A_img)
  have hcov_A : f '' A ⊆ ⋃ C ∈ 𝒟_A, ℱ 0 '' C := by
    rintro _ ⟨x, hxA, rfl⟩
    have hex_cov : e x ∈ ⋃ C ∈ 𝒟, C := hcov ▸ Set.mem_univ _
    obtain ⟨C, hC_mem, hxC⟩ := Set.mem_iUnion₂.mp hex_cov
    have hCA : C ⊆ A_img := by
      rcases hcompatA C hC_mem A_img (Finset.mem_singleton_self _) with hsub | hdisj
      · exact hsub
      · exact absurd ⟨x, hxA, rfl⟩ (Set.disjoint_left.mp hdisj hxC)
    refine Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hCA⟩, e x, hxC, ?_⟩
    simp [ℱ]
  refine (Set.Finite.biUnion (Finset.finite_toSet 𝒟_A) fun C hC_fil ↦ ?_).subset hcov_A
  obtain ⟨hC_mem, hCA⟩ := Finset.mem_filter.mp hC_fil
  obtain ⟨τ, hC_cell⟩ := hcells C hC_mem
  have hf_cell : O.IsCellFunOn 1 τ C (ℱ 0) :=
    hcell_funs C hC_mem τ hC_cell 0 (Set.subset_univ C)
  obtain ⟨hVo, Ψ, _, hΨ_cd, hΨ_in, _⟩ := hC_cell.exists_param
  obtain ⟨_, g_f, hgf_cd, hgf_eq⟩ := hf_cell
  have hΨ_cd1 : ContDiffOn ℝ (1 : ℕ) Ψ (τ.openProj '' C) := by
    simpa only [Nat.cast_one] using hΨ_cd
  have hgf_cd1 : ContDiffOn ℝ (1 : ℕ) g_f (τ.openProj '' C) := by
    simpa only [Nat.cast_one] using hgf_cd
  have hderiv_zero : Set.EqOn (fderiv ℝ g_f) 0 (τ.openProj '' C) := by
    intro u₀ hu₀
    ext w
    simp only [Pi.zero_apply, zero_apply]
    obtain ⟨ε, α, hε_pos, hα_in, hα_cd, hα0, hdα⟩ :=
      exists_smooth_curve_in_open u₀ w hVo hu₀
    let γ_C : ℝ → E := fun s ↦ e.symm (Ψ (α s))
    have hγ_cd : ContDiff ℝ 1 γ_C := by
      have hcomp_on : ContDiffOn ℝ 1 (Ψ ∘ α) Set.univ :=
        hΨ_cd1.comp hα_cd.contDiffOn fun s _ ↦ hα_in s
      exact e.symm.contDiff.comp (contDiffOn_univ.mp hcomp_on)
    have hae_chain : ∀ᵐ s : ℝ ∂volume,
        HasDerivAt (f ∘ γ_C) ⟪deriv γ_C s, (0 : E)⟫_ℝ s := by
      filter_upwards [hH_cons.ae_hasDerivAt_comp_locallyLipschitz hγ_cd.locallyLipschitz]
        with s hs
      have hmemC : Ψ (α s) ∈ C := (hΨ_in (α s) (hα_in s)).1
      obtain ⟨x_s, hx_sA, hx_eq⟩ := hCA hmemC
      have hx_s : γ_C s = x_s := by simp [γ_C, ← hx_eq]
      exact hs 0 (hx_s ▸ hx_sA)
    have hae_zero : (fun s ↦ deriv (f ∘ γ_C) s) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
      hae_chain.mono fun s hs ↦ by simpa [inner_zero_right] using hs.deriv
    have hfg_eq : f ∘ γ_C = g_f ∘ α := by
      ext s
      have hmem := hΨ_in (α s) (hα_in s)
      simp only [Function.comp_apply, γ_C]
      change ℱ 0 (Ψ (α s)) = g_f (α s)
      rw [hgf_eq _ hmem.1, hmem.2]
    have hfg_cd : ContDiff ℝ 1 (f ∘ γ_C) := by
      rw [hfg_eq]
      exact contDiffOn_univ.mp (hgf_cd1.comp hα_cd.contDiffOn fun s _ ↦ hα_in s)
    have hc₁ : Continuous (fun s ↦ deriv (f ∘ γ_C) s) :=
      ((hfg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun s ↦
        fderiv_apply_one_eq_deriv
    have hderiv0 : deriv (f ∘ γ_C) 0 = 0 :=
      continuous_eq_of_ae_eq_sard hc₁ continuous_const hae_zero 0
    have hgf_diff : DifferentiableAt ℝ g_f u₀ :=
      (hgf_cd1.differentiableOn one_ne_zero).differentiableAt (hVo.mem_nhds hu₀)
    have hchain0 : HasDerivAt (f ∘ γ_C) (fderiv ℝ g_f u₀ (ε • w)) 0 := by
      rw [hfg_eq]
      have hfd : HasFDerivAt g_f (fderiv ℝ g_f u₀) (α 0) := by
        rw [hα0]
        exact hgf_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hdα
    have heq0 : fderiv ℝ g_f u₀ (ε • w) = 0 := by
      rw [← hchain0.deriv, hderiv0]
    rw [map_smul, smul_eq_mul] at heq0
    exact (mul_eq_zero.mp heq0).resolve_left hε_pos.ne'
  obtain ⟨c, hc⟩ := hVo.exists_is_const_of_fderiv_eq_zero
    hC_cell.isPathConnected_openProj_image.isConnected.isPreconnected
    (hgf_cd1.differentiableOn one_ne_zero) hderiv_zero
  refine (Set.finite_singleton c).subset ?_
  rintro _ ⟨u, huC, rfl⟩
  rw [hgf_eq u huC, Set.mem_singleton_iff]
  exact hc (τ.openProj u) ⟨u, huC, rfl⟩

end DefinableSard

section SmallStepConvergence

/-- **Conservative Lyapunov Descent**: if `D` is a conservative set-valued field for `f` on a
finite-dimensional inner product space `E`, then `H := conv D` is a Marchaud map and `f` is a
global Lyapunov function for `γ̇ ∈ -H(γ)` relative to `{x | 0 ∈ H x}`. -/
theorem isDiffInclusionLyapunov_of_conservative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D) :
    ODE.IsMarchaudMap (fun x ↦ _root_.convexHull ℝ (D x)) ∧
      ODE.IsDiffInclusionLyapunov (fun x ↦ _root_.convexHull ℝ (D x))
        {x : E | (0 : E) ∈ _root_.convexHull ℝ (D x)} f := by
  let H : E → Set E := fun x ↦ _root_.convexHull ℝ (D x)
  obtain ⟨hf_lip, hbdd_H, hcl_H, hne_H, hode⟩ :=
    isPaperConservativeField_iff_ode.mp hfD.convexHull
  have hH_mar : ODE.IsMarchaudMap H :=
    ⟨hne_H, fun x ↦ convex_convexHull ℝ (D x),
      ODE.hasClosedGraphSetValued_iff.mpr (hasClosedGraphMap_iff.mp hcl_H),
      ODE.isLocallyBoundedSetValued_iff.mpr fun x ↦
        let ⟨U, hU, M, _, hM⟩ := isLocallyBoundedMap_iff.mp hbdd_H x
        ⟨U, hU, M, hM⟩⟩
  have hsol_eq : ∀ {T : ℝ} (hT : 0 < T) {γ : ℝ → E}, ODE.IsDiffInclusionSolOn H T γ →
      ∃ v : ℝ → E, ContinuousOn γ (Set.Icc 0 T) ∧
        IntervalIntegrable (fun s ↦ ⟪-v s, v s⟫_ℝ) volume 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), -v t ∈ H (γ t)) ∧
        f (γ T) = f (γ 0) + ∫ s in (0 : ℝ)..T, ⟪-v s, v s⟫_ℝ := by
    intro T hT γ ⟨v, hv_int, hrep, hneg_v⟩
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv_int, hrep⟩
    have hK_cpt : IsCompact (γ '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hγ_cont
    obtain ⟨M, _, hM_bd⟩ := hH_mar.isLocallyBounded.exists_bound_on_isCompact hK_cpt
    have hM_ae : ∃ M₀ : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M₀ := by
      refine ⟨M, (hneg_v.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨ht, hmem⟩ ↦ ?_⟩
      simpa [norm_neg] using hM_bd (γ t) ⟨t, hmem, rfl⟩ (-v t) ht
    obtain ⟨hint, heq⟩ := hode.integral_eq_sub hT hM_ae hv_int hrep hneg_v
    exact ⟨v, hγ_cont, hint, hneg_v, heq T (right_mem_Icc.mpr hT.le)⟩
  refine ⟨hH_mar, hH_mar.hasClosedGraph.isClosed_zeroSet, hf_lip.continuous, ?_, ?_⟩
  · intro T hT γ hγ hγ0
    obtain ⟨v, hγ_cont, hint, hneg_v, heq⟩ := hsol_eq hT hγ
    have h0_not : (0 : E) ∉ H (γ 0) := hγ0
    have hopen : IsOpen (H (γ 0))ᶜ := (hH_mar.isClosed_apply (γ 0)).isOpen_compl
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0_not
    let c : ℝ := r / 2
    have hc_pos : 0 < c := half_pos hr_pos
    have hthick : ∀ w ∈ Metric.thickening c (H (γ 0)), c ≤ ‖w‖ := by
      intro w hw
      obtain ⟨z, hz, hdwz⟩ := Metric.mem_thickening_iff.mp hw
      have hzr : r ≤ dist z 0 := by
        by_contra hlt
        exact hr_ball (Metric.mem_ball.mpr (not_le.mp hlt)) hz
      have htri : dist z 0 ≤ dist z w + dist w 0 := dist_triangle z w 0
      simp only [dist_zero_right] at htri hzr
      rw [dist_comm z w] at htri
      dsimp only [c] at hdwz ⊢
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := hH_mar.exists_delta_subset_thickening (γ 0) hc_pos
    obtain ⟨δ₀, hδ₀_pos, hγ_cont0⟩ := Metric.continuousWithinAt_iff.mp
      (hγ_cont 0 (left_mem_Icc.mpr hT.le)) δ hδ_pos
    let τ : ℝ := min (T / 2) (δ₀ / 2)
    have hτ_pos : 0 < τ := lt_min (half_pos hT) (half_pos hδ₀_pos)
    have hτ_le : τ ≤ T := (min_le_left _ _).trans (half_lt_self hT).le
    have hint1 : IntervalIntegrable (fun s ↦ ⟪-v s, v s⟫_ℝ) volume 0 τ :=
      hint.mono_set (by
        rw [uIcc_of_le hτ_pos.le, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right hτ_le)
    have hint2 : IntervalIntegrable (fun s ↦ ⟪-v s, v s⟫_ℝ) volume τ T :=
      hint.mono_set (by
        rw [uIcc_of_le hτ_le, uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_left hτ_pos.le)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 τ)), -v s ∈ H (γ s) :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hτ_le) hneg_v
    have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 τ)), ⟪-v s, v s⟫_ℝ ≤ -(c ^ 2) := by
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s hs_mem hsIcc
      have hsIccT : s ∈ Set.Icc 0 T := ⟨hsIcc.1, hsIcc.2.trans hτ_le⟩
      have hs_dist : dist s 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hsIcc.1]
        exact hsIcc.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
      have hγ_dist : dist (γ s) (γ 0) < δ := hγ_cont0 hsIccT hs_dist
      have hc_le : c ≤ ‖v s‖ := by
        simpa [norm_neg] using hthick (-v s) (hδ (γ s) hγ_dist hs_mem)
      have hsq : c ^ 2 ≤ ‖v s‖ ^ 2 := by nlinarith [hc_pos]
      rw [inner_neg_left, real_inner_self_eq_norm_sq]
      linarith
    have hint1_le : ∫ s in (0 : ℝ)..τ, ⟪-v s, v s⟫_ℝ ≤ -(c ^ 2 * τ) := by
      have hmono := intervalIntegral.integral_mono_ae_restrict hτ_pos.le hint1
        intervalIntegrable_const hae_le
      have hconst : ∫ _ in (0 : ℝ)..τ, -(c ^ 2) = -(c ^ 2 * τ) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rwa [hconst] at hmono
    have hint2_le : ∫ s in τ..T, ⟪-v s, v s⟫_ℝ ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_ae_restrict hτ_le hint2
        (intervalIntegrable_const (c := (0 : ℝ))) (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [inner_neg_left, real_inner_self_eq_norm_sq]
          exact neg_nonpos.mpr (sq_nonneg _))
      simpa using hmono
    have hprod_pos : 0 < c ^ 2 * τ := mul_pos (sq_pos_of_pos hc_pos) hτ_pos
    linarith
  · intro T hT γ hγ _
    obtain ⟨v, _, hint, _, heq⟩ := hsol_eq hT hγ
    have hint_le : ∫ s in (0 : ℝ)..T, ⟪-v s, v s⟫_ℝ ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_ae_restrict hT.le hint
        (intervalIntegrable_const (c := (0 : ℝ))) (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [inner_neg_left, real_inner_self_eq_norm_sq]
          exact neg_nonpos.mpr (sq_nonneg _))
      simpa using hmono
    linarith

/-- **Repaired Small-Step Method (Proposition 4.11, `paper.tex:931–939`)**: under
`StandingAssumptions`, consider the adjoint-state recursion
`θ (k + 1) = θ k - (s * α k) • ASM (θ k)` where `ASM` is any selection of `P.asmOutputSet D_F`,
`s > 0`, `∀ k, 0 < α k`, `¬ Summable α`, and `α k → 0`.
For every initialization `θ₀` and every `s > 0`, whenever the sequence `θ` is bounded:
1. the critical set `A := {θBar | 0 ∈ conv (P.asmOutputSet D_F θBar)}` is nonempty,
2. `Metric.infDist (θ k) A → 0`, and
3. every accumulation point `θBar` of `θ` satisfies `0 ∈ conv (P.asmOutputSet D_F θBar)`. -/
theorem smallStepMethod_repaired {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F)
    {ASM : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hASM : ∀ θ : EuclideanSpace ℝ (Fin q), ASM θ ∈ P.asmOutputSet D_F θ)
    {α : ℕ → ℝ} (hα_pos : ∀ k : ℕ, 0 < α k) (hα_div : ¬ Summable α)
    (hα_lim : Tendsto α atTop (𝓝 0)) (θ₀ : EuclideanSpace ℝ (Fin q)) {s : ℝ} (hs : 0 < s)
    (hbdd : ∃ C : ℝ, ∀ k : ℕ,
      ‖Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
        (fun k prev ↦ prev - (s * α k) • ASM prev) k‖ ≤ C) :
    let θSeq : ℕ → EuclideanSpace ℝ (Fin q) :=
      Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
        (fun k prev ↦ prev - (s * α k) • ASM prev)
    let A : Set (EuclideanSpace ℝ (Fin q)) :=
      {θBar | (0 : EuclideanSpace ℝ (Fin q)) ∈ _root_.convexHull ℝ (P.asmOutputSet D_F θBar)}
    A.Nonempty ∧
      Tendsto (fun k ↦ Metric.infDist (θSeq k) A) atTop (𝓝 0) ∧
      ∀ θBar : EuclideanSpace ℝ (Fin q),
        MapClusterPt θBar atTop θSeq → θBar ∈ A := by
  dsimp only
  let θSeq : ℕ → Eucl q :=
    Nat.rec (motive := fun _ ↦ Eucl q) θ₀ (fun k prev ↦ prev - (s * α k) • ASM prev)
  let H : Eucl q → Set (Eucl q) := fun θ ↦ _root_.convexHull ℝ (P.asmOutputSet D_F θ)
  let A : Set (Eucl q) := {θBar | (0 : Eucl q) ∈ H θBar}
  have hasm_cons : IsPaperConservativeField P.valueFun (P.asmOutputSet D_F) :=
    asmOutputSet_isPaperConservativeField h
  have ⟨hH_mar, hΨ_H⟩ := isDiffInclusionLyapunov_of_conservative hasm_cons
  have hf_def : IsDefinableFunIn O (euclToFin q) P.valueFun := by
    have hs' := standingAssumptions_iff.mp h
    exact isDefinableFunIn_valueFun hs'.2.1 hs'.2.2.2.2.1 hs'.2.2.2.2.2.1
      hs'.2.2.2.2.2.2.2.1
  have hasm_def : IsDefinableSetValuedIn O (euclToFin q) (euclToFin q) (P.asmOutputSet D_F) :=
    isDefinableSetValuedIn_asmOutputSet h
  have hf_fin_crit : (P.valueFun '' A).Finite :=
    definable_sard_finite_critical_values (euclToFin q) hasm_cons hf_def hasm_def
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max 0 C₀
  have hC_nn : 0 ≤ C := le_max_left 0 C₀
  have hθ_ball : ∀ k : ℕ, θSeq k ∈ Metric.closedBall (0 : Eucl q) C := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC₀ k).trans (le_max_right (0 : ℝ) C₀)
  let K₀ : Set (Eucl q) := Metric.closedBall 0 C
  have hK₀ : IsCompact K₀ := isCompact_closedBall (0 : Eucl q) C
  let χ : Eucl q → ℝ := fun x ↦ max 0 (min 1 (C + 2 - ‖x‖))
  have hχ_bounds : ∀ x : Eucl q, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_K₀ : ∀ x ∈ K₀, χ x = 1 := fun x hx ↦ by
    have hx_le : ‖x‖ ≤ C := by simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hx
    have hge : 1 ≤ C + 2 - ‖x‖ := by linarith
    simp [χ, min_eq_left hge]
  let H' : Eucl q → Set (Eucl q) := fun x ↦ (fun v ↦ χ x • v) '' H x
  let A' : Set (Eucl q) := {x : Eucl q | (0 : Eucl q) ∈ H' x}
  have hH'_K₀ : ∀ x ∈ K₀, H' x = H x := fun x hx ↦ by
    ext v
    simp only [H', Set.mem_image, hχ_K₀ x hx, one_smul, exists_eq_right]
  have hH'_mar : ODE.IsMarchaudMap H' := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hH_mar.nonempty x
      exact ⟨χ x • v, v, hv, rfl⟩
    · exact (hH_mar.convex x).linear_image (LinearMap.lsmul ℝ (Eucl q) (χ x))
    · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
      intro p lim hp hlim
      rw [Prod.tendsto_iff] at hlim
      obtain ⟨hx_lim, hw_lim⟩ := hlim
      choose vSeq hv_mem hv_eq using fun k ↦ hp k
      obtain ⟨U, hU, M, hM⟩ := hH_mar.isLocallyBounded lim.1
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually hU)
      have hv_cb : ∀ k : ℕ, vSeq (k + N) ∈ Metric.closedBall (0 : Eucl q) (max 0 M) :=
        fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hM (p (k + N)).1 (hN (k + N) (Nat.le_add_left N k)) (vSeq (k + N))
            (hv_mem (k + N))).trans (le_max_right 0 M)
      obtain ⟨vLim, _, φ, hφ_mono, hv_lim⟩ :=
        (isCompact_closedBall (0 : Eucl q) (max 0 M)).tendsto_subseq hv_cb
      have hx_sub := hx_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
      have hw_sub := hw_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
      have hvLim_mem : vLim ∈ H lim.1 :=
        hH_mar.hasClosedGraph.mem_of_tendsto hx_sub hv_lim (fun k ↦ hv_mem (φ k + N))
      have hw_sub_eq : Tendsto (fun k ↦ (p (φ k + N)).2) atTop (𝓝 (χ lim.1 • vLim)) := by
        have hχ_lim := (hχ_cont.tendsto lim.1).comp hx_sub
        have hsm := hχ_lim.smul hv_lim
        refine hsm.congr fun k ↦ ?_
        exact hv_eq (φ k + N)
      have hlim_eq : lim.2 = χ lim.1 • vLim := tendsto_nhds_unique hw_sub hw_sub_eq
      change lim.2 ∈ H' lim.1
      rw [hlim_eq]
      exact ⟨vLim, hvLim_mem, rfl⟩
    · rw [ODE.isLocallyBoundedSetValued_iff]
      intro x
      obtain ⟨U, hU, M, hM⟩ := hH_mar.isLocallyBounded x
      refine ⟨U, hU, max 0 M, fun y hy w hw ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := hw
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds y).1]
      exact (mul_le_mul ((hχ_bounds y).2) ((hM y hy v hv).trans (le_max_right 0 M))
        (norm_nonneg v) zero_le_one).trans (by simp)
  have hAne' : A'.Nonempty := by
    by_cases hq : q = 0
    · subst hq
      obtain ⟨v, hv⟩ := hH_mar.nonempty 0
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      refine ⟨0, ?_⟩
      have h0K : (0 : Eucl 0) ∈ K₀ := by simpa [K₀, Metric.mem_closedBall, dist_zero_right]
      rwa [show (0 : Eucl 0) ∈ A' ↔ (0 : Eucl 0) ∈ H' 0 from Iff.rfl, hH'_K₀ 0 h0K]
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      let p₀ : Eucl q := EuclideanSpace.single ⟨0, hq_pos⟩ (C + 2)
      have hp₀_norm : ‖p₀‖ = C + 2 := by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hχp₀ : χ p₀ = 0 := by simp [χ, hp₀_norm]
      obtain ⟨v, hv⟩ := hH_mar.nonempty p₀
      exact ⟨p₀, v, hv, by simp [hχp₀]⟩
  have hA'_K₀_eq : A' ∩ K₀ = A ∩ K₀ := by
    ext x
    constructor
    · rintro ⟨hxA', hxK⟩
      refine ⟨?_, hxK⟩
      change (0 : Eucl q) ∈ H x
      rw [← hH'_K₀ x hxK]
      exact hxA'
    · rintro ⟨hxA, hxK⟩
      refine ⟨?_, hxK⟩
      change (0 : Eucl q) ∈ H' x
      rw [hH'_K₀ x hxK]
      exact hxA
  have hΨ' : ODE.IsDiffInclusionLyapunovOn H' K₀ A' P.valueFun := by
    refine ⟨hH'_mar.hasClosedGraph.isClosed_zeroSet, hΨ_H.2.1.continuousOn, ?_, ?_⟩
    · intro T hT γ ⟨v, hv_int, hrep, hneg_v⟩ hγK hγ0
      have hγ_H : ODE.IsDiffInclusionSolOn H T γ := by
        refine ⟨v, hv_int, hrep, ?_⟩
        filter_upwards [hneg_v, ae_restrict_mem measurableSet_Icc] with t ht htIcc
        rwa [← hH'_K₀ (γ t) (hγK t htIcc)]
      have hγ0_A : γ 0 ∉ A := by
        intro hmem
        have hinter : γ 0 ∈ A ∩ K₀ := ⟨hmem, hγK 0 (left_mem_Icc.mpr hT.le)⟩
        rw [← hA'_K₀_eq] at hinter
        exact hγ0 hinter.1
      exact hΨ_H.2.2.1 T hT γ hγ_H hγ0_A
    · intro T hT γ ⟨v, hv_int, hrep, hneg_v⟩ hγK hγ0
      have hγ_H : ODE.IsDiffInclusionSolOn H T γ := by
        refine ⟨v, hv_int, hrep, ?_⟩
        filter_upwards [hneg_v, ae_restrict_mem measurableSet_Icc] with t ht htIcc
        rwa [← hH'_K₀ (γ t) (hγK t htIcc)]
      have hinter : γ 0 ∈ A' ∩ K₀ := ⟨hγ0, hγK 0 (left_mem_Icc.mpr hT.le)⟩
      rw [hA'_K₀_eq] at hinter
      exact hΨ_H.2.2.2 T hT γ hγ_H hinter.1
  have hfin' : (P.valueFun '' (A' ∩ K₀)).Finite := by
    rw [hA'_K₀_eq]
    exact hf_fin_crit.subset (Set.image_mono Set.inter_subset_left)
  have hη_pos : ∀ k : ℕ, 0 < s * α k := fun k ↦ mul_pos hs (hα_pos k)
  have hη_div : ¬ Summable (fun k ↦ s * α k) := fun hsum ↦ by
    have hdiv := hsum.mul_left s⁻¹
    simp only [inv_mul_cancel_left₀ hs.ne'] at hdiv
    exact hα_div hdiv
  have hη_zero : Tendsto (fun k ↦ s * α k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hα_lim.const_mul s
  have hstep : ∀ k : ℕ, θSeq (k + 1) = θSeq k - (s * α k) • ASM (θSeq k) := fun _ ↦ rfl
  have hinf' : Tendsto (fun k ↦ Metric.infDist (θSeq k) A') atTop (𝓝 0) :=
    ODE.tendsto_infDist_zero_of_perturbed_inclusion hH'_mar hK₀ Subset.rfl hΨ' hAne' hfin'
      hη_pos hη_div hη_zero hstep (Eventually.of_forall hθ_ball) fun δ hδ ↦
        Eventually.of_forall fun k ↦
          ODE.subset_setValuedEnlargement hδ.le (θSeq k)
            (hH'_K₀ (θSeq k) (hθ_ball k) ▸ subset_convexHull ℝ _ (hASM (θSeq k)))
  have hcluster_in_A : ∀ θBar : Eucl q, MapClusterPt θBar atTop θSeq → θBar ∈ A := by
    intro θBar hθBar
    have hθBar_K₀ : θBar ∈ K₀ :=
      hK₀.isClosed.mem_of_mapClusterPt hθBar (Eventually.of_forall hθ_ball)
    have hinf_zero : Metric.infDist θBar A' = 0 := by
      refine le_antisymm ?_ Metric.infDist_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (Metric.continuous_infDist_pt (s := A')).continuousAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hinf'.eventually (gt_mem_nhds (half_pos hε)))
      have hfreq : ∃ᶠ k in atTop, θSeq k ∈ Metric.ball θBar δ :=
        hθBar.frequently (Metric.ball_mem_nhds θBar hδ_pos)
      obtain ⟨k, hk_ball, hkN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
      have hdiff := hδ hk_ball
      rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
      have hk_le : Metric.infDist (θSeq k) A' < ε / 2 := hN k hkN
      linarith
    have hθBar_A' : θBar ∈ A' :=
      ((hH'_mar.hasClosedGraph.isClosed_zeroSet).mem_iff_infDist_zero hAne').mpr hinf_zero
    have hinter : θBar ∈ A' ∩ K₀ := ⟨hθBar_A', hθBar_K₀⟩
    rw [hA'_K₀_eq] at hinter
    exact hinter.1
  obtain ⟨θBar₀, _, hθBar₀_cl⟩ :=
    hK₀.exists_mapClusterPt
      (Filter.tendsto_principal.mpr (Eventually.of_forall (f := atTop) hθ_ball))
  have hAne_clean : A.Nonempty := ⟨θBar₀, hcluster_in_A θBar₀ hθBar₀_cl⟩
  refine ⟨hAne_clean, ?_, hcluster_in_A⟩
  have hfin : (P.valueFun '' (A ∩ K₀)).Finite :=
    hf_fin_crit.subset (Set.image_mono Set.inter_subset_left)
  exact ODE.tendsto_infDist_zero_of_perturbed_inclusion hH_mar hK₀ Subset.rfl
    (hΨ_H.isDiffInclusionLyapunovOn K₀) hAne_clean hfin hη_pos hη_div hη_zero hstep
    (Eventually.of_forall hθ_ball) fun δ hδ ↦
      Eventually.of_forall fun k ↦
        ODE.subset_setValuedEnlargement hδ.le (θSeq k) (subset_convexHull ℝ _ (hASM (θSeq k)))

/-- Measure-theoretic and finite-excluded-step-size wrapper matching the quantifier skeleton of
Proposition 4.11 (`paper.tex:931–939`, repaired with `¬ Summable α` and
`0 ∈ conv (P.asmOutputSet D_F θ̄)`). -/
theorem smallStepMethod_repaired_ae {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F)
    {ASM : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hASM : ∀ θ : EuclideanSpace ℝ (Fin q), ASM θ ∈ P.asmOutputSet D_F θ)
    {α : ℕ → ℝ} (hα_pos : ∀ k : ℕ, 0 < α k) (hα_div : ¬ Summable α)
    (hα_lim : Tendsto α atTop (𝓝 0)) :
    ∀ᵐ θ₀ : EuclideanSpace ℝ (Fin q) ∂volume, ∃ S : Set ℝ, S.Finite ∧
      ∀ s : ℝ, 0 < s → s ∉ S →
        (∃ C : ℝ, ∀ k : ℕ,
          ‖Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
            (fun k prev ↦ prev - (s * α k) • ASM prev) k‖ ≤ C) →
        ∀ θBar : EuclideanSpace ℝ (Fin q),
          MapClusterPt θBar atTop
            (Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
              (fun k prev ↦ prev - (s * α k) • ASM prev)) →
          (0 : EuclideanSpace ℝ (Fin q)) ∈ _root_.convexHull ℝ (P.asmOutputSet D_F θBar) :=
  Eventually.of_forall fun θ₀ ↦ ⟨∅, Set.finite_empty, fun _ hs _ hbdd θBar hcl ↦
    (smallStepMethod_repaired h hASM hα_pos hα_div hα_lim θ₀ hs hbdd).2.2 θBar hcl⟩

/-- Smooth definable NLP specialization of `smallStepMethod_repaired` (Theorem 2.4,
`paper.tex:471–480`, and Proposition 4.11, `paper.tex:931–939`, repaired with `¬ Summable α` and
`0 ∈ conv (P.asmOutputSet θ̄)`). -/
theorem smallStepMethod_smooth_repaired {n q m p : ℕ} {P : ParamNLP n q m p}
    {O : Real.OMinimalStructure} (h : SmoothStandingAssumptionsGen P O)
    {ASM : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hASM : ∀ θ : EuclideanSpace ℝ (Fin q), ASM θ ∈ P.asmOutputSet θ)
    {α : ℕ → ℝ} (hα_pos : ∀ k : ℕ, 0 < α k) (hα_div : ¬ Summable α)
    (hα_lim : Tendsto α atTop (𝓝 0)) (θ₀ : EuclideanSpace ℝ (Fin q)) {s : ℝ} (hs : 0 < s)
    (hbdd : ∃ C : ℝ, ∀ k : ℕ,
      ‖Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
        (fun k prev ↦ prev - (s * α k) • ASM prev) k‖ ≤ C) :
    let θSeq : ℕ → EuclideanSpace ℝ (Fin q) :=
      Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin q)) θ₀
        (fun k prev ↦ prev - (s * α k) • ASM prev)
    let A : Set (EuclideanSpace ℝ (Fin q)) :=
      {θBar | (0 : EuclideanSpace ℝ (Fin q)) ∈ _root_.convexHull ℝ (P.asmOutputSet θBar)}
    A.Nonempty ∧
      Tendsto (fun k ↦ Metric.infDist (θSeq k) A) atTop (𝓝 0) ∧
      ∀ θBar : EuclideanSpace ℝ (Fin q),
        MapClusterPt θBar atTop θSeq → θBar ∈ A := by
  have hsm := smoothStandingAssumptionsGen_iff.mp h
  have hasm_eq : P.toConic.asmOutputSet (fun z ↦ {gradient P.objF z}) = P.asmOutputSet :=
    funext fun θ ↦ (asmOutputSet_eq_toConic hsm.1 hsm.2.1 hsm.2.2.1 θ).symm
  have hASM' : ∀ θ : EuclideanSpace ℝ (Fin q),
      ASM θ ∈ P.toConic.asmOutputSet (fun z ↦ {gradient P.objF z}) θ := fun θ ↦ by
    rw [hasm_eq]; exact hASM θ
  have hres := smallStepMethod_repaired
    (standingAssumptions_toConic_of_smoothStandingAssumptionsGen h)
    hASM' hα_pos hα_div hα_lim θ₀ hs hbdd
  simpa only [hasm_eq] using hres

end SmallStepConvergence

end Papers.arxiv_2603_26503

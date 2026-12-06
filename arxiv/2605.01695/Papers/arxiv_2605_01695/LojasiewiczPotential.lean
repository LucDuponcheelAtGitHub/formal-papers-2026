module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01695.Duhamel

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticLojasiewicz
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
/-!
# Inertial Gradient-Flow Structure and Łojasiewicz Convergence (Proposition 2.1)

Formalizes Section 2.1 of `arXiv:2605.01695`:

1. The real-analytic Winfree potential $P \colon \mathbb{R}^N \to \mathbb{R}$ (Eq. (13))
   and its gradient identity $\nabla_\Theta P(\Theta) = -F(\Theta)$ casting the inertial Winfree
   system (Eq. (6)) into the inertial gradient flow
   $m\ddot{\Theta} + \dot{\Theta} = -\nabla_\Theta P(\Theta)$ (Eq. (14)).
2. The real-analytic Łojasiewicz gradient inequality $|P(\Theta) - P(\Theta^*)|^M \le
   C \|\nabla_\Theta P(\Theta)\|_2$ near every critical point $\Theta^*$, proved via real-analytic
   Łojasiewicz comparison (`Complex.exists_lojasiewicz_comparison`) and definable curve selection in
   $\mathbb{R}_{\mathrm{an}}$ (`FirstOrder.Language.exists_continuousOn_definable_curve_selection`).
3. Proposition 2.1: every $W^{1,\infty}([0, \infty))$ global solution
   $(\Theta, \dot{\Theta})$ to the inertial Winfree model converges to an equilibrium
   $(\Theta^\infty, \mathbf{0}) \in \mathcal{S}$ with algebraic decay
   $\|\Theta(t) - \Theta^\infty\|_\infty \le C(1 + t)^{-c}$ for all $t \ge 0$.

## Main declarations

* `Papers.arxiv_2605_01695.winfreePotential`: the potential $P(\Theta)$ in Eq. (13).
* `Papers.arxiv_2605_01695.hasDerivAt_winfreePotential_comp`: chain rule
  $\frac{d}{dt} P(\Theta(t)) = -\sum_i F_i(\Theta(t)) \dot{\theta}_i(t)$.
* `Papers.arxiv_2605_01695.lojasiewicz_gradient_inequality_winfreePotential`: local real-analytic
  Łojasiewicz gradient inequality around any critical point $\Theta^*$.
* `Papers.arxiv_2605_01695.inertial_winfree_lojasiewicz_convergence`: Proposition 2.1.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 2.1):
  - Eq. (13): `winfreePotential`.
  - Eq. (14): `hasDerivAt_winfreePotential_comp`.
  - Proposition 2.1: `inertial_winfree_lojasiewicz_convergence`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_01695

/-! ### 1. Winfree Potential and Gradient Structure -/

section WinfreePotential

/-- The real-analytic Winfree potential:
$P(\Theta) = -\sum_{k=1}^N \nu_k \theta_k - \frac{\kappa N}{2} R(\Theta)^2$. -/
@[expose] noncomputable def winfreePotential {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) : ℝ :=
  -(∑ k : Fin N, ν k * θ k) - (κ * (N : ℝ) / 2) * (orderParam θ) ^ 2

theorem winfreePotential_def {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    winfreePotential ν κ θ =
      -(∑ k : Fin N, ν k * θ k) - (κ * (N : ℝ) / 2) * (orderParam θ) ^ 2 := rfl

/-- Real-analyticity of `winfreePotential ν κ` on `Fin N → ℝ`. -/
theorem analyticOnNhd_winfreePotential {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) :
    AnalyticOnNhd ℝ (winfreePotential ν κ) Set.univ := by
  intro θ _
  have hlin : AnalyticAt ℝ (fun x : Fin N → ℝ ↦ ∑ k : Fin N, ν k * x k) θ :=
    Finset.analyticAt_fun_sum _ fun k _ ↦
      analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt θ)
  have hcos : ∀ j : Fin N, AnalyticAt ℝ (fun x : Fin N → ℝ ↦ 1 + Real.cos (x j)) θ := fun j ↦
    analyticAt_const.add
      (Real.analyticAt_cos.comp ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt θ))
  have hR : AnalyticAt ℝ orderParam θ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ hcos j)
  exact hlin.neg.sub (analyticAt_const.mul (hR.pow 2))

/-- Chain rule for the Winfree potential along a differentiable path $\Theta \colon \mathbb{R} \to
\mathbb{R}^N$: when $N > 0$,
$\frac{d}{dt} P(\Theta(t)) = -\sum_{i=1}^N F_i(\Theta(t)) \dot{\theta}_i(t)$. -/
theorem hasDerivAt_winfreePotential_comp {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) (κ : ℝ)
    {θ : ℝ → Fin N → ℝ} {θ' : Fin N → ℝ} {t : ℝ}
    (hθ : ∀ i : Fin N, HasDerivAt (fun s ↦ θ s i) (θ' i) t) :
    HasDerivAt (fun s ↦ winfreePotential ν κ (θ s))
      (-(∑ i : Fin N, winfreeField ν κ (θ t) i * θ' i)) t := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlin : HasDerivAt (fun s ↦ ∑ k : Fin N, ν k * θ s k)
      (∑ k : Fin N, ν k * θ' k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hθ k).const_mul (ν k)
  have hR : HasDerivAt (fun s ↦ orderParam (θ s))
      (-(1 / (N : ℝ)) * ∑ i : Fin N, Real.sin (θ t i) * θ' i) t :=
    hasDerivAt_orderParam hθ
  have hR2 : HasDerivAt (fun s ↦ (orderParam (θ s)) ^ 2)
      (2 * orderParam (θ t) * (-(1 / (N : ℝ)) * ∑ i : Fin N, Real.sin (θ t i) * θ' i)) t := by
    convert hR.pow 2 using 1
    ring
  dsimp [winfreePotential]
  convert hlin.neg.sub (hR2.const_mul (κ * (N : ℝ) / 2)) using 1
  simp only [winfreeField_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum_eq :
      (∑ i : Fin N, κ * (N : ℝ) / 2 * (2 * orderParam (θ t) *
        (-(1 / (N : ℝ)) * (Real.sin (θ t i) * θ' i)))) =
      -(∑ i : Fin N, κ * orderParam (θ t) * Real.sin (θ t i) * θ' i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hN_pos.ne']
  rw [hsum_eq]
  ring

/-- Euclidean squared gradient norm
$\sum_{i=1}^N F_i(\Theta)^2 = \|\nabla_\Theta P(\Theta)\|_2^2$. -/
@[expose] noncomputable def winfreeGradNormSq {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (winfreeField ν κ θ i) ^ 2

theorem winfreeGradNormSq_def {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    winfreeGradNormSq ν κ θ = ∑ i : Fin N, (winfreeField ν κ θ i) ^ 2 := rfl

theorem winfreeGradNormSq_nonneg {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    0 ≤ winfreeGradNormSq ν κ θ :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (winfreeField ν κ θ i)

theorem winfreeGradNormSq_eq_zero_iff {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    winfreeGradNormSq ν κ θ = 0 ↔ ∀ i : Fin N, winfreeField ν κ θ i = 0 := by
  rw [winfreeGradNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp

/-- Real-analyticity of `winfreeGradNormSq ν κ` on `Fin N → ℝ`. -/
theorem analyticOnNhd_winfreeGradNormSq {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) :
    AnalyticOnNhd ℝ (winfreeGradNormSq ν κ) Set.univ := by
  intro θ _
  exact Finset.analyticAt_fun_sum _ fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt (winfreeField ν κ θ)).comp
      (analyticOnNhd_winfreeField ν κ θ (Set.mem_univ _))).pow 2

end WinfreePotential

/-! ### 2. Real-Analytic Łojasiewicz Gradient Inequality for $P(\Theta)$ -/

section LojasiewiczInequality

private lemma eq_of_lipschitzOnWith_ae_deriv_eq_zero {g : ℝ → ℝ} {K a b : ℝ}
    (hK : 0 ≤ K) (hab : a ≤ b) (hlip : LipschitzOnWith K.toNNReal g (Set.Icc a b))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), deriv g t = 0) :
    g b = g a := by
  have hKeq : K.toNNReal = ⟨K, hK⟩ := Real.toNNReal_of_nonneg hK
  have hlip' : LipschitzOnWith ⟨K, hK⟩ g (Set.uIcc a b) := by
    rw [← hKeq, Set.uIcc_of_le hab]; exact hlip
  have hac : AbsolutelyContinuousOnInterval g a b := hlip'.absolutelyContinuousOnInterval
  have hint := hac.integral_deriv_eq_sub
  have hae_uIoc : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)), deriv g t = 0 := by
    rw [Set.uIoc_of_le hab]
    have hsub : Set.Ioc a b ⊆ Set.Ioo a b ∪ {b} := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hx.1, hlt⟩
    have hae_union : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b ∪ {b})), deriv g t = 0 := by
      rw [ae_restrict_union_iff]
      exact ⟨hderiv, by simp⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub hae_union
  have hzero : ∫ t in a..b, deriv g t = 0 := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_uIoc),
      intervalIntegral.integral_zero]
  linarith

private lemma winfreePotential_const_near_crit {N : ℕ} (hN : 0 < N) (ν : Fin N → ℝ) (κ : ℝ)
    (θStar : Fin N → ℝ) :
    ∀ᶠ θ in 𝓝 θStar, winfreeGradNormSq ν κ θ = 0 →
      (winfreePotential ν κ θ - winfreePotential ν κ θStar) ^ 2 = 0 := by
  classical
  let u₀ : Fin N → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let shift : (Fin N → ℝ) → (Fin N → ℝ) := fun u ↦ fun i ↦ θStar i + (u i - (1 / 2 : ℝ))
  have hshift_an : AnalyticOnNhd ℝ shift Set.univ := fun u _ ↦
    AnalyticAt.pi fun i ↦
      analyticAt_const.add
        (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt u).sub analyticAt_const)
  let f₁ : (Fin N → ℝ) → ℝ := fun u ↦ winfreeGradNormSq ν κ (shift u)
  let g₁ : (Fin N → ℝ) → ℝ := fun u ↦
    (winfreePotential ν κ (shift u) - winfreePotential ν κ θStar) ^ 2
  have hf₁_an : AnalyticOnNhd ℝ f₁ (Real.unitCube N) := fun u _ ↦
    (analyticOnNhd_winfreeGradNormSq ν κ (shift u) (Set.mem_univ _)).comp
      (hshift_an u (Set.mem_univ _))
  have hg₁_an : AnalyticOnNhd ℝ g₁ (Real.unitCube N) := fun u _ ↦
    ((analyticOnNhd_winfreePotential ν κ (shift u) (Set.mem_univ _)).comp
      (hshift_an u (Set.mem_univ _)) |>.sub analyticAt_const).pow 2
  let L := FirstOrder.Language.realExpansion Real.restrictedAnalyticFamily
  have : L.IsOMinimal ℝ := FirstOrder.Language.isOMinimal_restrictedAnalytic_real
  let f₁_ind := (Real.unitCube N).indicator f₁
  let g₁_ind := (Real.unitCube N).indicator g₁
  have hf₁_mem : f₁_ind ∈ Real.restrictedAnalyticFamily N :=
    Real.indicator_unitCube_mem_restrictedAnalyticFamily hf₁_an
  have hg₁_mem : g₁_ind ∈ Real.restrictedAnalyticFamily N :=
    Real.indicator_unitCube_mem_restrictedAnalyticFamily hg₁_an
  let X : Set (Fin N → ℝ) :=
    {u | (∀ i : Fin N, 0 < u i ∧ u i < 1) ∧ f₁_ind u = 0 ∧ g₁_ind u ≠ 0}
  have hu₀_notMem : u₀ ∉ X := by
    intro h
    have hshift0 : shift u₀ = θStar := funext fun i ↦ by simp [shift, u₀]
    have hu₀_cube : u₀ ∈ Real.unitCube N := by
      rw [Real.unitCube_def]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, u₀]
      intro _; constructor <;> norm_num
    have hg0 : g₁_ind u₀ = 0 := by
      simp [g₁_ind, Set.indicator_of_mem hu₀_cube, g₁, hshift0]
    exact h.2.2 hg0
  by_cases hu₀_cl : u₀ ∈ closure X
  · exfalso
    have hX_def : (Set.univ : Set ℝ).Definable L X := by
      have hbox : (Set.univ : Set ℝ).Definable L
          {u : Fin N → ℝ | ∀ i : Fin N, 0 < u i ∧ u i < 1} := by
        have heq : {u : Fin N → ℝ | ∀ i : Fin N, 0 < u i ∧ u i < 1} =
            ⋂ i : Fin N, ({u : Fin N → ℝ | (0 : ℝ) < u i} ∩
              {u : Fin N → ℝ | u i < (1 : ℝ)}) := by
          ext u; simp
        rw [heq]
        refine Set.definable_iInter_of_finite fun i ↦ ?_
        have hproj : (Set.univ : Set ℝ).DefinableFun L (fun u : Fin N → ℝ ↦ u i) :=
          Set.DefinableFun.proj L
        have hc0 : (Set.univ : Set ℝ).DefinableFun L (fun _ : Fin N → ℝ ↦ (0 : ℝ)) :=
          L.definableFun_const (Fin N) (Set.mem_univ (0 : ℝ))
        have hc1 : (Set.univ : Set ℝ).DefinableFun L (fun _ : Fin N → ℝ ↦ (1 : ℝ)) :=
          L.definableFun_const (Fin N) (Set.mem_univ (1 : ℝ))
        exact (hc0.definable_lt hproj).inter (hproj.definable_lt hc1)
      have hf₁_fun : (Set.univ : Set ℝ).DefinableFun L f₁_ind :=
        (Set.DefinableFun.fun_symbol (L := L)
          (FirstOrder.Language.RealExpansionFunc.familySym f₁_ind hf₁_mem)).of_empty
      have hg₁_fun : (Set.univ : Set ℝ).DefinableFun L g₁_ind :=
        (Set.DefinableFun.fun_symbol (L := L)
          (FirstOrder.Language.RealExpansionFunc.familySym g₁_ind hg₁_mem)).of_empty
      have heqX : X = {u : Fin N → ℝ | ∀ i : Fin N, 0 < u i ∧ u i < 1} ∩
          ({u | f₁_ind u = 0} ∩ {u | g₁_ind u ≠ 0}) := by
        ext u; simp [X]
      rw [heqX]
      exact hbox.inter ((hf₁_fun.ofPred_eq_const (Set.mem_univ (0 : ℝ))).inter
        (hg₁_fun.ofPred_eq_const (Set.mem_univ (0 : ℝ))).compl)
    have hadd : (∅ : Set ℝ).DefinableFun L (fun v : Fin 2 → ℝ ↦ v 0 + v 1) :=
      Set.DefinableFun.fun_symbol (L := L) FirstOrder.Language.RealExpansionFunc.addSym
    obtain ⟨δ, γ, hδ_pos, hγ_def, hγ_cont, hγ_X, hγ_lim⟩ :=
      FirstOrder.Language.exists_continuousOn_definable_curve_selection hadd
        (fun z ↦ ⟨z / 2, add_halves z⟩) hX_def ⟨hu₀_cl, hu₀_notMem⟩
    -- Partition `(0, δ)` into subintervals where each coordinate `t ↦ γ t i` is monotone
    have hcoord_part : ∀ i : Fin N, ∃ δ_i : ℝ, 0 < δ_i ∧ δ_i ≤ δ ∧
        (MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 δ_i) ∨
          AntitoneOn (fun t ↦ γ t i) (Set.Ioo 0 δ_i)) := by
      intro i
      have hmap1 : L.IsDefinable₁Map Set.univ (fun t ↦ γ t i) :=
        (FirstOrder.Language.isDefinable₁Map_iff_definableFun_fin_one
          (f := fun t ↦ γ t i) (A := Set.univ)).mpr (hγ_def i)
      have hIoo_def : (Set.univ : Set ℝ).Definable₁ L (Set.Ioo (0 : ℝ) δ) := by
        have heq : Set.Ioo (0 : ℝ) δ = {x : ℝ | (0 : ℝ) < x} ∩ {x : ℝ | x < δ} := Set.Ioo_def 0 δ
        rw [Set.Definable₁, heq]
        have hproj : (Set.univ : Set ℝ).DefinableFun L (fun v : Fin 1 → ℝ ↦ v 0) :=
          Set.DefinableFun.proj L
        have hc0 : (Set.univ : Set ℝ).DefinableFun L (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) :=
          L.definableFun_const (Fin 1) (Set.mem_univ (0 : ℝ))
        have hcδ : (Set.univ : Set ℝ).DefinableFun L (fun _ : Fin 1 → ℝ ↦ δ) :=
          L.definableFun_const (Fin 1) (Set.mem_univ δ)
        exact (hc0.definable_lt hproj).inter (hproj.definable_lt hcδ)
      have hdef1 : L.IsDefinable₁On Set.univ (fun t ↦ γ t i) (Set.Ioo 0 δ) :=
        (FirstOrder.Language.isDefinable₁On_univ.mpr hmap1).mono hIoo_def (Set.subset_univ _)
      obtain ⟨k, c, hc_mono, hc0, hclast, _, hpiece⟩ :=
        FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On hδ_pos hdef1
      let j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      have hj0_pos : 0 < c j0.succ := hc0 ▸ hc_mono j0.castSucc_lt_succ
      have hj0_le : c j0.succ ≤ δ := by
        rw [← hclast]
        exact hc_mono.monotone (Fin.le_last _)
      have hsub_piece : Set.Ioo 0 (c j0.succ) = Set.Ioo (c j0.castSucc) (c j0.succ) := by
        rw [show c j0.castSucc = c 0 by rfl, hc0]
      rcases (Set.hasStrictMonotonicityRegimeOn_iff.mp (hpiece j0).2) with hconst | hsm | hsa
      · refine ⟨c j0.succ, hj0_pos, hj0_le, Or.inl ?_⟩
        rw [hsub_piece]
        intro x hx y hy _
        rcases hconst with ⟨val, hval⟩
        dsimp only
        rw [hval x hx, hval y hy]
      · refine ⟨c j0.succ, hj0_pos, hj0_le, Or.inl ?_⟩
        rw [hsub_piece]
        exact hsm.monotoneOn
      · refine ⟨c j0.succ, hj0_pos, hj0_le, Or.inr ?_⟩
        rw [hsub_piece]
        exact hsa.antitoneOn
    choose δ_i hδi_pos hδi_le hδi_mono using hcoord_part
    let δ' : ℝ := if hN0 : (Finset.univ : Finset (Fin N)).Nonempty then
      (Finset.univ : Finset (Fin N)).inf' hN0 δ_i else δ
    have hδ'_pos : 0 < δ' := by
      dsimp [δ']
      split_ifs with hN0
      · rw [Finset.lt_inf'_iff]; intro i _; exact hδi_pos i
      · exact hδ_pos
    have hδ'_le : δ' ≤ δ := by
      dsimp [δ']
      split_ifs with hN0
      · obtain ⟨i₀, _⟩ := hN0
        exact (Finset.inf'_le δ_i (Finset.mem_univ i₀)).trans (hδi_le i₀)
      · exact le_rfl
    have hmono_all : ∀ i : Fin N,
        MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 δ') ∨
          AntitoneOn (fun t ↦ γ t i) (Set.Ioo 0 δ') := by
      intro i
      have hδ'_lei : δ' ≤ δ_i i := by
        dsimp [δ']
        split_ifs with hN0
        · exact Finset.inf'_le δ_i (Finset.mem_univ i)
        · exact absurd ⟨i, Finset.mem_univ i⟩ hN0
      have hsub : Set.Ioo 0 δ' ⊆ Set.Ioo 0 (δ_i i) := fun t ht ↦ ⟨ht.1, ht.2.trans_le hδ'_lei⟩
      exact (hδi_mono i).elim (fun hm ↦ Or.inl (hm.mono hsub)) (fun ha ↦ Or.inr (ha.mono hsub))
    -- Along `(0, δ')`, each coordinate `t ↦ γ t i` is differentiable a.e., so `P ∘ shift ∘ γ` is
    -- locally constant on `(0, δ')`
    let P_curve : ℝ → ℝ := fun t ↦ winfreePotential ν κ (shift (γ t))
    have hP_const : ∀ t₁ ∈ Set.Ioo 0 δ', ∀ t₂ ∈ Set.Ioo 0 δ', P_curve t₁ = P_curve t₂ := by
      suffices hordered : ∀ a b : ℝ, 0 < a → a ≤ b → b < δ' → P_curve b = P_curve a by
        intro t₁ ht₁ t₂ ht₂
        rcases le_total t₁ t₂ with h12 | h21
        · exact (hordered t₁ t₂ ht₁.1 h12 ht₂.2).symm
        · exact hordered t₂ t₁ ht₂.1 h21 ht₁.2
      intro a b ha hab hb
      have hsub_ab : Set.Icc a b ⊆ Set.Ioo 0 δ' := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
      -- Reparametrize `[a, b]` by strict monotone `φ(t) = t + ∑ i, ± γ t i`
      let sgn : Fin N → ℝ := fun i ↦
        if MonotoneOn (fun t ↦ γ t i) (Set.Ioo 0 δ') then 1 else -1
      have hsgn_mono : ∀ i : Fin N, MonotoneOn (fun t ↦ sgn i * γ t i) (Set.Ioo 0 δ') := fun i ↦ by
        dsimp [sgn]
        split_ifs with hm
        · simpa using hm
        · intro x hx y hy hxy
          have ha := (hmono_all i).resolve_left hm hx hy hxy
          linarith
      let φ : ℝ → ℝ := fun t ↦ t + ∑ i : Fin N, sgn i * γ t i
      have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
        refine continuousOn_id.add ?_
        refine Finset.induction_on Finset.univ continuousOn_const fun i s his ih ↦ ?_
        simp only [Finset.sum_insert his]
        have hsub_δ : Set.Icc a b ⊆ Set.Ioo 0 δ :=
          hsub_ab.trans (Set.Ioo_subset_Ioo_right hδ'_le)
        exact (continuousOn_const.mul
          ((continuous_apply i).comp_continuousOn (hγ_cont.mono hsub_δ))).add ih
      have hφ_smono : StrictMonoOn φ (Set.Icc a b) := by
        intro x hx y hy hxy
        have hsum_le : ∑ i : Fin N, sgn i * γ x i ≤ ∑ i : Fin N, sgn i * γ y i :=
          Finset.sum_le_sum fun i _ ↦ hsgn_mono i (hsub_ab hx) (hsub_ab hy) hxy.le
        dsimp [φ]; linarith
      have hcoord_diff : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ ≤ t₂ →
          ∀ i : Fin N, |γ t₂ i - γ t₁ i| ≤ φ t₂ - φ t₁ := by
        intro t₁ ht₁ t₂ ht₂ h12 i
        have h1 : 0 ≤ sgn i * γ t₂ i - sgn i * γ t₁ i :=
          sub_nonneg.mpr (hsgn_mono i (hsub_ab ht₁) (hsub_ab ht₂) h12)
        have h2 : sgn i * γ t₂ i - sgn i * γ t₁ i ≤
            ∑ j : Fin N, (sgn j * γ t₂ j - sgn j * γ t₁ j) :=
          Finset.single_le_sum
            (fun j _ ↦ sub_nonneg.mpr (hsgn_mono j (hsub_ab ht₁) (hsub_ab ht₂) h12))
            (Finset.mem_univ i)
        have h3 : |γ t₂ i - γ t₁ i| = sgn i * γ t₂ i - sgn i * γ t₁ i := by
          dsimp [sgn]
          split_ifs with hm
          · simp [abs_of_nonneg (sub_nonneg.mpr (hm (hsub_ab ht₁) (hsub_ab ht₂) h12))]
          · have ha := (hmono_all i).resolve_left hm (hsub_ab ht₁) (hsub_ab ht₂) h12
            rw [abs_of_nonpos (sub_nonpos.mpr ha)]
            ring
        have hφ_eq : φ t₂ - φ t₁ =
            (t₂ - t₁) + ∑ j : Fin N, (sgn j * γ t₂ j - sgn j * γ t₁ j) := by
          dsimp [φ]; rw [Finset.sum_sub_distrib]; ring
        rw [h3, hφ_eq]
        linarith
      -- Obtain continuous inverse `ψ : [φ a, φ b] → [a, b]`
      have him_eq : φ '' Set.Icc a b = Set.Icc (φ a) (φ b) :=
        hφ_cont.image_Icc_of_monotoneOn hab hφ_smono.monotoneOn
      have hψ_ex : ∀ s ∈ Set.Icc (φ a) (φ b), ∃ t ∈ Set.Icc a b, φ t = s := fun s hs ↦ by
        rw [← him_eq] at hs; exact hs
      choose ψ hψ_mem hψ_eq using hψ_ex
      have hφab : φ a ≤ φ b := by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (hφ_smono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlt).le
      have hclamp_mem : ∀ s : ℝ, max (φ a) (min (φ b) s) ∈ Set.Icc (φ a) (φ b) := fun s ↦
        ⟨le_max_left _ _, max_le hφab (min_le_left _ _)⟩
      let ψ_tot : ℝ → ℝ := fun s ↦ ψ (max (φ a) (min (φ b) s)) (hclamp_mem s)
      have hψ_tot_mem : ∀ s : ℝ, ψ_tot s ∈ Set.Icc a b := fun s ↦ hψ_mem _ (hclamp_mem s)
      have hψ_tot_eq : ∀ s ∈ Set.Icc (φ a) (φ b), φ (ψ_tot s) = s := fun s hs ↦ by
        have hc : max (φ a) (min (φ b) s) = s := by
          rw [min_eq_right hs.2, max_eq_right hs.1]
        dsimp [ψ_tot]
        have h1 : ψ (max (φ a) (min (φ b) s)) (hclamp_mem s) = ψ s hs := by
          congr 1
        rw [h1]
        exact hψ_eq s hs
      have hψ_tot_mono : Monotone ψ_tot := by
        intro s₁ s₂ h12
        by_contra hnot
        push Not at hnot
        have hlt := hφ_smono (hψ_tot_mem s₂) (hψ_tot_mem s₁) hnot
        rw [hψ_eq _ (hclamp_mem s₂), hψ_eq _ (hclamp_mem s₁)] at hlt
        have hc12 : max (φ a) (min (φ b) s₁) ≤ max (φ a) (min (φ b) s₂) :=
          max_le_max_left _ (min_le_min_left _ h12)
        linarith
      -- `g_param(s) := P_curve (ψ_tot s)` is globally Lipschitz with a.e. derivative 0
      let g_param : ℝ → ℝ := fun s ↦ P_curve (ψ_tot s)
      have hγψ_lip : ∀ i : Fin N, LipschitzWith 1 (fun s ↦ γ (ψ_tot s) i) := by
        intro i
        refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        rcases le_total s₁ s₂ with h12 | h21
        · have hψ12 : ψ_tot s₁ ≤ ψ_tot s₂ := hψ_tot_mono h12
          have h1 := hcoord_diff _ (hψ_tot_mem s₁) _ (hψ_tot_mem s₂) hψ12 i
          have h2 : φ (ψ_tot s₂) - φ (ψ_tot s₁) ≤ s₂ - s₁ := by
            rw [hψ_eq _ (hclamp_mem s₂), hψ_eq _ (hclamp_mem s₁)]
            -- Use direct case split on `max (φ a) (min (φ b) s)` clamping
            have hdiff_clamp : max (φ a) (min (φ b) s₂) - max (φ a) (min (φ b) s₁) ≤ s₂ - s₁ := by
              by_cases h1a : s₁ ≤ φ a
              · rw [min_eq_right (h1a.trans hφab), max_eq_left h1a]
                by_cases h2a : s₂ ≤ φ a
                · rw [min_eq_right (h2a.trans hφab), max_eq_left h2a]; linarith
                · push Not at h2a
                  by_cases h2b : s₂ ≤ φ b
                  · rw [min_eq_right h2b, max_eq_right h2a.le]; linarith
                  · push Not at h2b
                    rw [min_eq_left h2b.le, max_eq_right hφab]; linarith
              · push Not at h1a
                by_cases h1b : s₁ ≤ φ b
                · rw [min_eq_right h1b, max_eq_right h1a.le]
                  by_cases h2b : s₂ ≤ φ b
                  · rw [min_eq_right h2b, max_eq_right (h1a.trans_le h12).le]
                  · push Not at h2b
                    rw [min_eq_left h2b.le, max_eq_right hφab]; linarith
                · push Not at h1b
                  have h2b : φ b ≤ s₂ := h1b.le.trans h12
                  rw [min_eq_left h1b.le, min_eq_left h2b, max_eq_right hφab]; linarith
            exact hdiff_clamp
          rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h12), abs_sub_comm]
          exact h1.trans h2
        · have hψ21 : ψ_tot s₂ ≤ ψ_tot s₁ := hψ_tot_mono h21
          have h1 := hcoord_diff _ (hψ_tot_mem s₂) _ (hψ_tot_mem s₁) hψ21 i
          have hdiff_clamp : max (φ a) (min (φ b) s₁) - max (φ a) (min (φ b) s₂) ≤ s₁ - s₂ := by
            by_cases h2a : s₂ ≤ φ a
            · rw [min_eq_right (h2a.trans hφab), max_eq_left h2a]
              by_cases h1a : s₁ ≤ φ a
              · rw [min_eq_right (h1a.trans hφab), max_eq_left h1a]; linarith
              · push Not at h1a
                by_cases h1b : s₁ ≤ φ b
                · rw [min_eq_right h1b, max_eq_right h1a.le]; linarith
                · push Not at h1b
                  rw [min_eq_left h1b.le, max_eq_right hφab]; linarith
            · push Not at h2a
              by_cases h2b : s₂ ≤ φ b
              · rw [min_eq_right h2b, max_eq_right h2a.le]
                by_cases h1b : s₁ ≤ φ b
                · rw [min_eq_right h1b, max_eq_right (h2a.trans_le h21).le]
                · push Not at h1b
                  rw [min_eq_left h1b.le, max_eq_right hφab]; linarith
              · push Not at h2b
                have h1b : φ b ≤ s₁ := h2b.le.trans h21
                rw [min_eq_left h2b.le, min_eq_left h1b, max_eq_right hφab]; linarith
          rw [abs_of_nonneg (sub_nonneg.mpr h21)]
          have hφ_sub : φ (ψ_tot s₁) - φ (ψ_tot s₂) =
              max (φ a) (min (φ b) s₁) - max (φ a) (min (φ b) s₂) := by
            dsimp [ψ_tot]
            rw [hψ_eq _ (hclamp_mem s₁), hψ_eq _ (hclamp_mem s₂)]
          rw [hφ_sub] at h1
          exact h1.trans hdiff_clamp
      -- `g_param` is Lipschitz on `[φ a, φ b]`
      have hP_lip_on : ∃ K_P : ℝ, 0 ≤ K_P ∧
          LipschitzOnWith K_P.toNNReal g_param (Set.Icc (φ a) (φ b)) := by
        let K_P : ℝ := (N : ℝ) * (‖ν‖ + 2 * |κ|)
        refine ⟨K_P, by positivity, LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ ?_⟩
        rw [Real.coe_toNNReal K_P (by positivity), Real.dist_eq, Real.dist_eq]
        let x₁ : Fin N → ℝ := shift (γ (ψ_tot s₁))
        let x₂ : Fin N → ℝ := shift (γ (ψ_tot s₂))
        have hx_diff : ∀ i : Fin N, |x₁ i - x₂ i| ≤ |s₁ - s₂| := fun i ↦ by
          have h1 := LipschitzWith.dist_le_mul (hγψ_lip i) s₁ s₂
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
          simpa [x₁, x₂, shift] using h1
        have hlin_diff : |(∑ k : Fin N, ν k * x₁ k) - (∑ k : Fin N, ν k * x₂ k)| ≤
            (N : ℝ) * ‖ν‖ * |s₁ - s₂| := by
          rw [← Finset.sum_sub_distrib]
          calc |∑ k : Fin N, (ν k * x₁ k - ν k * x₂ k)|
              ≤ ∑ k : Fin N, |ν k * x₁ k - ν k * x₂ k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin N, ‖ν‖ * |s₁ - s₂| := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have : ν k * x₁ k - ν k * x₂ k = ν k * (x₁ k - x₂ k) := by ring
                rw [this, abs_mul]
                have hνk : |ν k| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν k
                exact mul_le_mul hνk (hx_diff k) (abs_nonneg _) (norm_nonneg _)
            _ = (N : ℝ) * ‖ν‖ * |s₁ - s₂| := by simp [mul_assoc]
        have hR_diff : |orderParam x₁ - orderParam x₂| ≤ |s₁ - s₂| := by
          calc |orderParam x₁ - orderParam x₂|
              ≤ ‖x₁ - x₂‖ := abs_orderParam_sub_le x₁ x₂
            _ ≤ |s₁ - s₂| := by
                rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
                intro i; simpa [Real.norm_eq_abs] using hx_diff i
        have hR2_diff : |(orderParam x₁) ^ 2 - (orderParam x₂) ^ 2| ≤ 4 * |s₁ - s₂| := by
          have hfac : (orderParam x₁) ^ 2 - (orderParam x₂) ^ 2 =
              (orderParam x₁ + orderParam x₂) * (orderParam x₁ - orderParam x₂) := by ring
          rw [hfac, abs_mul]
          have hsum4 : |orderParam x₁ + orderParam x₂| ≤ 4 := by
            rw [abs_of_nonneg (add_nonneg (orderParam_nonneg x₁) (orderParam_nonneg x₂))]
            linarith [orderParam_le_two x₁, orderParam_le_two x₂]
          exact mul_le_mul hsum4 hR_diff (abs_nonneg _) (by norm_num)
        have hpot_eq : g_param s₁ - g_param s₂ =
            -((∑ k : Fin N, ν k * x₁ k) - (∑ k : Fin N, ν k * x₂ k)) -
              (κ * (N : ℝ) / 2) * ((orderParam x₁) ^ 2 - (orderParam x₂) ^ 2) := by
          dsimp [g_param, P_curve, x₁, x₂, winfreePotential]; ring
        have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
        have h2_abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
        rw [hpot_eq]
        calc |-((∑ k : Fin N, ν k * x₁ k) - (∑ k : Fin N, ν k * x₂ k)) -
                (κ * (N : ℝ) / 2) * ((orderParam x₁) ^ 2 - (orderParam x₂) ^ 2)|
            ≤ |-((∑ k : Fin N, ν k * x₁ k) - (∑ k : Fin N, ν k * x₂ k))| +
                |(κ * (N : ℝ) / 2) * ((orderParam x₁) ^ 2 - (orderParam x₂) ^ 2)| :=
              abs_sub _ _
          _ = |((∑ k : Fin N, ν k * x₁ k) - (∑ k : Fin N, ν k * x₂ k))| +
                |(κ * (N : ℝ) / 2) * ((orderParam x₁) ^ 2 - (orderParam x₂) ^ 2)| := by
              rw [abs_neg]
          _ ≤ (N : ℝ) * ‖ν‖ * |s₁ - s₂| + (|κ| * (N : ℝ) / 2) * (4 * |s₁ - s₂|) := by
              rw [abs_mul, abs_div, abs_mul, hN_abs, h2_abs]
              gcongr
          _ = K_P * |s₁ - s₂| := by dsimp [K_P]; ring
      obtain ⟨K_P, hKP_nn, hg_lip⟩ := hP_lip_on
      have hae_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioo (φ a) (φ b))),
          ∀ i : Fin N, DifferentiableAt ℝ (fun u ↦ γ (ψ_tot u) i) s := by
        rw [ae_all_iff]
        intro i
        exact Filter.Eventually.filter_mono
          (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self)
          (LipschitzWith.ae_differentiableAt (hγψ_lip i))
      have hae_zero : ∀ᵐ s ∂(volume.restrict (Set.Ioo (φ a) (φ b))), deriv g_param s = 0 := by
        filter_upwards [hae_diff] with s hs
        have hshift_d : ∀ i : Fin N,
            HasDerivAt (fun u ↦ shift (γ (ψ_tot u)) i) (deriv (fun u ↦ γ (ψ_tot u) i) s) s :=
          fun i ↦ by
            simpa [shift] using ((hs i).hasDerivAt.sub_const (1 / 2 : ℝ)).const_add (θStar i)
        have hP_d := hasDerivAt_winfreePotential_comp hN ν κ hshift_d
        have hmem_X : γ (ψ_tot s) ∈ X :=
          hγ_X (ψ_tot s) ⟨(hsub_ab (hψ_tot_mem s)).1, (hsub_ab (hψ_tot_mem s)).2.trans_le hδ'_le⟩
        have hmem_cube : γ (ψ_tot s) ∈ Real.unitCube N := by
          rw [Real.unitCube_def]
          simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
          intro i; exact ⟨by linarith [(hmem_X.1 i).1], (hmem_X.1 i).2.le⟩
        have hf_eq0 : winfreeGradNormSq ν κ (shift (γ (ψ_tot s))) = 0 := by
          have := hmem_X.2.1
          simpa [f₁_ind, Set.indicator_of_mem hmem_cube, f₁] using this
        have hF0 := (winfreeGradNormSq_eq_zero_iff ν κ _).mp hf_eq0
        rw [hP_d.deriv]
        simp [hF0]
      have hg_eq := eq_of_lipschitzOnWith_ae_deriv_eq_zero hKP_nn hφab hg_lip hae_zero
      dsimp [g_param] at hg_eq
      have hψa : ψ_tot (φ a) = a :=
        hφ_smono.injOn (hψ_tot_mem (φ a)) ⟨le_rfl, hab⟩ (hψ_tot_eq (φ a) ⟨le_rfl, hφab⟩)
      have hψb : ψ_tot (φ b) = b :=
        hφ_smono.injOn (hψ_tot_mem (φ b)) ⟨hab, le_rfl⟩ (hψ_tot_eq (φ b) ⟨hφab, le_rfl⟩)
      rw [hψa, hψb] at hg_eq
      exact hg_eq
    -- By continuity at `t → 0+`, `P_curve t = P(θStar)` on `(0, δ')`, contradicting `γ t ∈ X`
    have ht0 : δ' / 2 ∈ Set.Ioo 0 δ' := ⟨half_pos hδ'_pos, half_lt_self hδ'_pos⟩
    have hP_lim : Tendsto P_curve (𝓝[>] 0) (𝓝 (winfreePotential ν κ θStar)) := by
      have hP_cont : Continuous (fun u ↦ winfreePotential ν κ (shift u)) :=
        (continuousOn_univ.mp (analyticOnNhd_winfreePotential ν κ).continuousOn).comp
          (continuousOn_univ.mp hshift_an.continuousOn)
      have hshift0 : shift u₀ = θStar := funext fun i ↦ by simp [shift, u₀]
      rw [← hshift0]
      exact (hP_cont.tendsto u₀).comp hγ_lim
    have hP_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), P_curve t = P_curve (δ' / 2) := by
      filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with t ht
      exact hP_const t ht (δ' / 2) ht0
    have heq_val : P_curve (δ' / 2) = winfreePotential ν κ θStar :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hP_ev.mono fun _ h ↦ h.symm)) hP_lim
    have hmem_X0 : γ (δ' / 2) ∈ X := hγ_X (δ' / 2) ⟨ht0.1, ht0.2.trans_le hδ'_le⟩
    have hmem_cube0 : γ (δ' / 2) ∈ Real.unitCube N := by
      rw [Real.unitCube_def]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
      intro i; exact ⟨by linarith [(hmem_X0.1 i).1], (hmem_X0.1 i).2.le⟩
    have hg_ne0 := hmem_X0.2.2
    simp only [g₁_ind, Set.indicator_of_mem hmem_cube0, g₁] at hg_ne0
    exact hg_ne0 (by dsimp [P_curve] at heq_val; rw [heq_val, sub_self, sq_eq_zero_iff])
  · -- `u₀ ∉ closure X`, so `(closure X)ᶜ` is a neighborhood of `u₀` disjoint from `X`
    have hopen_u : IsOpen ((closure X)ᶜ ∩ Set.pi Set.univ fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) :=
      isClosed_closure.isOpen_compl.inter (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have hu₀_mem_open : u₀ ∈ (closure X)ᶜ ∩ Set.pi Set.univ fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨hu₀_cl, ?_⟩
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left, u₀]
      intro _; norm_num
    let inv_shift : (Fin N → ℝ) → (Fin N → ℝ) := fun θ i ↦ θ i - θStar i + (1 / 2 : ℝ)
    have hinv_cont : Continuous inv_shift :=
      continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).add continuous_const
    have hinv_u₀ : inv_shift θStar = u₀ := funext fun i ↦ by simp [inv_shift, u₀]
    have hnhds : inv_shift ⁻¹' ((closure X)ᶜ ∩ Set.pi Set.univ fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) ∈
        𝓝 θStar :=
      hinv_cont.continuousAt.preimage_mem_nhds
        (by rw [hinv_u₀]; exact hopen_u.mem_nhds hu₀_mem_open)
    filter_upwards [hnhds] with θ hθ hf0
    have hbox_u : ∀ i : Fin N, 0 < inv_shift θ i ∧ inv_shift θ i < 1 := fun i ↦ by
      simpa using hθ.2 i (Set.mem_univ i)
    have hcube_u : inv_shift θ ∈ Real.unitCube N := by
      rw [Real.unitCube_def]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
      intro i; exact ⟨by linarith [(hbox_u i).1], (hbox_u i).2.le⟩
    have hshift_inv : shift (inv_shift θ) = θ := funext fun i ↦ by simp [shift, inv_shift]
    by_contra hg_ne
    have hmem_X : inv_shift θ ∈ X := by
      refine ⟨hbox_u, ?_, ?_⟩
      · simp [f₁_ind, Set.indicator_of_mem hcube_u, f₁, hshift_inv, hf0]
      · simp [g₁_ind, Set.indicator_of_mem hcube_u, g₁, hshift_inv, hg_ne]
    exact hθ.1 (subset_closure hmem_X)

/-- **Real-analytic Łojasiewicz gradient inequality for the Winfree potential $P(\Theta)$**:
near every point $\Theta^* \in \mathbb{R}^N$, there exist $C > 0$ and an integer $M \ge 2$ such
that $|P(\Theta) - P(\Theta^*)|^M \le C \sqrt{\sum_{i=1}^N F_i(\Theta)^2}$ near $\Theta^*$. -/
theorem lojasiewicz_gradient_inequality_winfreePotential {N : ℕ} (hN : 0 < N)
    (ν : Fin N → ℝ) (κ : ℝ) (θStar : Fin N → ℝ) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ 2 ≤ M ∧
      ∀ᶠ θ in 𝓝 θStar,
        |winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ M ≤
          C * Real.sqrt (winfreeGradNormSq ν κ θ) := by
  let f : (Fin N → ℝ) → ℝ := winfreeGradNormSq ν κ
  let g : (Fin N → ℝ) → ℝ := fun θ ↦ (winfreePotential ν κ θ - winfreePotential ν κ θStar) ^ 2
  have hf_an : AnalyticAt ℝ f θStar := analyticOnNhd_winfreeGradNormSq ν κ θStar (Set.mem_univ _)
  have hg_an : AnalyticAt ℝ g θStar :=
    ((analyticOnNhd_winfreePotential ν κ θStar (Set.mem_univ _)).sub analyticAt_const).pow 2
  obtain ⟨C₀, M₀, hC₀, hM₀, hbnd⟩ := Complex.exists_lojasiewicz_comparison hf_an hg_an
    (Eventually.of_forall fun θ ↦ winfreeGradNormSq_nonneg ν κ θ)
    (Eventually.of_forall fun θ ↦ sq_nonneg _)
    (winfreePotential_const_near_crit hN ν κ θStar)
  have hcont : Continuous (fun θ ↦ |winfreePotential ν κ θ - winfreePotential ν κ θStar|) :=
    Continuous.abs ((continuousOn_univ.mp (analyticOnNhd_winfreePotential ν κ).continuousOn).sub
      continuous_const)
  have hsmall : ∀ᶠ θ in 𝓝 θStar, |winfreePotential ν κ θ - winfreePotential ν κ θStar| ≤ 1 :=
    hcont.continuousAt.eventually (Iic_mem_nhds (by simp))
  refine ⟨Real.sqrt C₀ + 1, M₀ + 1, by positivity, by omega, ?_⟩
  filter_upwards [hbnd, hsmall] with θ hθ h1
  have hpow : (|winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ (M₀ + 1)) ^ 2 ≤
      ((Real.sqrt C₀ + 1) * Real.sqrt (winfreeGradNormSq ν κ θ)) ^ 2 := by
    have hle1 : |winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ (M₀ + 1) ≤
        |winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ M₀ :=
      pow_le_pow_of_le_one (abs_nonneg _) h1 (Nat.le_succ M₀)
    calc (|winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ (M₀ + 1)) ^ 2
        ≤ (|winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ M₀) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) hle1 2
      _ = ((winfreePotential ν κ θ - winfreePotential ν κ θStar) ^ 2) ^ M₀ := by
          rw [← pow_mul, mul_comm, pow_mul, sq_abs]
      _ ≤ C₀ * winfreeGradNormSq ν κ θ := hθ
      _ = (Real.sqrt C₀) ^ 2 * (Real.sqrt (winfreeGradNormSq ν κ θ)) ^ 2 := by
          rw [Real.sq_sqrt hC₀.le, Real.sq_sqrt (winfreeGradNormSq_nonneg ν κ θ)]
      _ ≤ ((Real.sqrt C₀ + 1) * Real.sqrt (winfreeGradNormSq ν κ θ)) ^ 2 := by
          rw [mul_pow]
          gcongr
          linarith [Real.sqrt_nonneg C₀]
  have hsq := sq_le_sq.mp hpow
  rwa [abs_of_nonneg (pow_nonneg (abs_nonneg _) (M₀ + 1)),
    abs_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))] at hsq

end LojasiewiczInequality

end Papers.arxiv_2605_01695

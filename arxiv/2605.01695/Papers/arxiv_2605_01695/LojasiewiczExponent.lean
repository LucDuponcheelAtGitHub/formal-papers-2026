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

public import Papers.arxiv_2605_01695.LojasiewiczPotential

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPuiseux
import PaperLib.Analysis.AnalyticOMinimality.AnalyticSublevel
import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
import PaperLib.Analysis.AnalyticOMinimality.OrderedFieldCalculus
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection

/-!
# Sharpened Real-Analytic Łojasiewicz Gradient Exponent for the Winfree Potential

Proves the real-analytic Łojasiewicz gradient inequality with exponent $\theta_L \in [3/4, 1)$
near every critical point $\Theta^*$ of the Winfree potential $P(\Theta)$ (Eq. (13)):
$|P(\Theta) - P(\Theta^*)|^{\theta_L} \le C \sqrt{\sum_{i=1}^N F_i(\Theta)^2}$.

The proof selects a minimal-gradient curve in $\mathbb{R}_{\mathrm{an}}^*$ via
`FirstOrder.Language.exists_continuousOn_definable_curve_selection`, reparametrizes each
coordinate via Puiseux series (`Real.isPuiseuxAtTop_of_isDefinableFun_anStar`) to obtain a
1-dimensional real-analytic curve, and applies `AnalyticAt.exists_hasLocalLojasiewiczGradientAt`.

## Main declarations

* `Papers.arxiv_2605_01695.lojasiewicz_gradient_exponent_winfreePotential`: local Łojasiewicz
  gradient inequality for `winfreePotential` with exponent $\theta_L \in [3/4, 1)$.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 2.1):
  real-analytic Łojasiewicz gradient inequality (Eq. (13)) used in Proposition 2.1.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2605_01695

section SharpenedLojasiewicz

/-- Sharpened real-analytic Łojasiewicz gradient inequality with exponent
`θ_L ∈ [3/4, 1)` for `winfreePotential ν κ`: proved via O-minimal curve selection in
`ℝ_an^*` along the minimal-gradient sublevel locus, Puiseux reparametrization to a 1D
real-analytic curve, and 1D `AnalyticAt.exists_hasLocalLojasiewiczGradientAt`. -/
theorem lojasiewicz_gradient_exponent_winfreePotential {N : ℕ} (hN : 0 < N)
    (ν : Fin N → ℝ) (κ : ℝ) (θStar : Fin N → ℝ) :
    ∃ (C : ℝ) (θ_L : ℝ), 0 < C ∧ θ_L ∈ Set.Ico (3 / 4 : ℝ) 1 ∧
      ∀ᶠ θ in 𝓝 θStar,
        |winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ θ_L ≤
          C * Real.sqrt (winfreeGradNormSq ν κ θ) := by
  let shift : (Fin N → ℝ) → (Fin N → ℝ) := fun u i ↦ θStar i + u i - 1 / 2
  let inv_shift : (Fin N → ℝ) → (Fin N → ℝ) := fun θ i ↦ θ i - θStar i + 1 / 2
  let u₀ : Fin N → ℝ := fun _ ↦ 1 / 2
  have hshift_u₀ : shift u₀ = θStar := funext fun i ↦ by simp [shift, u₀]
  have hshift_inv : ∀ θ : Fin N → ℝ, shift (inv_shift θ) = θ :=
    fun θ ↦ funext fun i ↦ by dsimp [shift, inv_shift]; ring
  have hinv_u₀ : inv_shift θStar = u₀ := funext fun i ↦ by simp [inv_shift, u₀]
  have hshift_an : AnalyticOnNhd ℝ shift Set.univ := fun u _ ↦
    analyticAt_pi_iff.mpr fun i ↦ (analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).analyticAt u)).sub
      analyticAt_const
  let g₁ : (Fin N → ℝ) → ℝ :=
    fun u ↦ (winfreePotential ν κ (shift u) - winfreePotential ν κ θStar) ^ 2
  let f₁ : (Fin N → ℝ) → ℝ := fun u ↦ winfreeGradNormSq ν κ (shift u)
  have hg₁_an : AnalyticOnNhd ℝ g₁ Set.univ := fun u _ ↦
    (((analyticOnNhd_winfreePotential ν κ (shift u) (Set.mem_univ _)).comp
      (hshift_an u (Set.mem_univ _))).sub analyticAt_const).pow 2
  have hf₁_an : AnalyticOnNhd ℝ f₁ Set.univ := fun u _ ↦
    (analyticOnNhd_winfreeGradNormSq ν κ (shift u) (Set.mem_univ _)).comp
      (hshift_an u (Set.mem_univ _))
  have hg₁_cont : Continuous g₁ := continuousOn_univ.mp hg₁_an.continuousOn
  have hf₁_cont : Continuous f₁ := continuousOn_univ.mp hf₁_an.continuousOn
  let a_box : Fin N → ℝ := fun _ ↦ 1 / 4
  let b_box : Fin N → ℝ := fun _ ↦ 3 / 4
  let K_box : Set (Fin N → ℝ) := Real.compactBox a_box b_box
  have hK_compact : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨T_g, hTg_an, hTg_eq⟩ :=
    FirstOrder.Language.exists_isTermFun_eqOn_compactBox (hg₁_an.mono (Set.subset_univ _))
  obtain ⟨T_f, hTf_an, hTf_eq⟩ :=
    FirstOrder.Language.exists_isTermFun_eqOn_compactBox (hf₁_an.mono (Set.subset_univ _))
  have hTg_star : FirstOrder.Language.IsTermFun Real.anStarFamily T_g :=
    hTg_an.mono fun n _ hf ↦
      Real.anInvFamily_subset_anStarFamily n (Real.restrictedAnalyticFamily_subset_anInvFamily n hf)
  have hTf_star : FirstOrder.Language.IsTermFun Real.anStarFamily T_f :=
    hTf_an.mono fun n _ hf ↦
      Real.anInvFamily_subset_anStarFamily n (Real.restrictedAnalyticFamily_subset_anInvFamily n hf)
  let L := FirstOrder.Language.realExpansion Real.anStarFamily
  have : L.IsOMinimal ℝ := Real.isStronglyOMinimal_anStarFamily.isOMinimal
  -- Minimal-gradient locus `Z ⊆ K_box × (0, 1)` in `Fin (N + 1) → ℝ`
  let Z : Set (Fin (N + 1) → ℝ) :=
    {w | Fin.init w ∈ K_box ∧ 0 < w (Fin.last N) ∧ w (Fin.last N) < 1 ∧
      T_g (Fin.init w) = w (Fin.last N) ∧
      ∀ v : Fin N → ℝ, v ∈ K_box → T_g v = w (Fin.last N) → T_f (Fin.init w) ≤ T_f v}
  have hZ_def : (Set.univ : Set ℝ).Definable L Z := by
    let Z₀ : Set (Fin (N + 1) → ℝ) :=
      {w | Fin.init w ∈ K_box ∧ 0 < w (Fin.last N) ∧ w (Fin.last N) < 1 ∧
        T_g (Fin.init w) = w (Fin.last N)}
    have hZ₀_qf : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily Z₀ := by
      have hbox : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
          {w : Fin (N + 1) → ℝ | Fin.init w ∈ K_box} := by
        have heq : {w : Fin (N + 1) → ℝ | Fin.init w ∈ K_box} =
            ⋂ i : Fin N, ({w | 1 / 4 ≤ w i.castSucc} ∩ {w | w i.castSucc ≤ 3 / 4}) := by
          ext w; simp [K_box, Real.mem_compactBox_iff, a_box, b_box, Fin.init]
        rw [heq]
        refine FirstOrder.Language.IsQFDefinableIn.iInter_finite fun i ↦ ?_
        exact (FirstOrder.Language.IsQFDefinableIn.sublevel
          (FirstOrder.Language.IsTermFun.const (1 / 4 : ℝ))
          (FirstOrder.Language.IsTermFun.proj i.castSucc)).inter
          (FirstOrder.Language.IsQFDefinableIn.sublevel
          (FirstOrder.Language.IsTermFun.proj i.castSucc)
          (FirstOrder.Language.IsTermFun.const (3 / 4 : ℝ)))
      have hr0 : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
          {w : Fin (N + 1) → ℝ | 0 < w (Fin.last N)} :=
        (FirstOrder.Language.IsQFDefinableIn.sublevel
          (FirstOrder.Language.IsTermFun.proj (Fin.last N))
          (FirstOrder.Language.IsTermFun.const (0 : ℝ))).compl.of_eq (by ext w; simp [not_le])
      have hr1 : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
          {w : Fin (N + 1) → ℝ | w (Fin.last N) < 1} :=
        (FirstOrder.Language.IsQFDefinableIn.sublevel
          (FirstOrder.Language.IsTermFun.const (1 : ℝ))
          (FirstOrder.Language.IsTermFun.proj (Fin.last N))).compl.of_eq (by ext w; simp [not_le])
      have hTg_w : FirstOrder.Language.IsTermFun Real.anStarFamily
          (fun w : Fin (N + 1) → ℝ ↦ T_g (Fin.init w)) :=
        hTg_star.comp_vec fun i ↦ FirstOrder.Language.IsTermFun.proj i.castSucc
      have hgeq : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
          {w : Fin (N + 1) → ℝ | T_g (Fin.init w) = w (Fin.last N)} :=
        ((FirstOrder.Language.IsQFDefinableIn.sublevel hTg_w
          (FirstOrder.Language.IsTermFun.proj (Fin.last N))).inter
          (FirstOrder.Language.IsQFDefinableIn.sublevel
            (FirstOrder.Language.IsTermFun.proj (Fin.last N)) hTg_w)).of_eq (by
          ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
            FirstOrder.Language.mem_basicSublevelSet_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
      exact (hbox.inter (hr0.inter (hr1.inter hgeq))).of_eq (by ext w; simp [Z₀])
    let Bad_ext : Set (Fin (N + 1) ⊕ Fin N → ℝ) :=
      {y | (fun i : Fin N ↦ y (Sum.inr i)) ∈ K_box ∧
        T_g (fun i ↦ y (Sum.inr i)) = y (Sum.inl (Fin.last N)) ∧
        T_f (fun i ↦ y (Sum.inr i)) < T_f (fun i ↦ y (Sum.inl i.castSucc))}
    have hBad_ext_def : (Set.univ : Set ℝ).Definable L Bad_ext := by
      let e : Fin ((N + 1) + N) ≃ Fin (N + 1) ⊕ Fin N := finSumFinEquiv.symm
      let S_fin : Set (Fin ((N + 1) + N) → ℝ) := {z | z ∘ e.symm ∈ Bad_ext}
      have hS_qf : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily S_fin := by
        let p_in : Fin N → (Fin ((N + 1) + N) → ℝ) → ℝ :=
          fun i z ↦ z (e.symm (Sum.inl i.castSucc))
        let p_v : Fin N → (Fin ((N + 1) + N) → ℝ) → ℝ :=
          fun i z ↦ z (e.symm (Sum.inr i))
        let p_r : (Fin ((N + 1) + N) → ℝ) → ℝ :=
          fun z ↦ z (e.symm (Sum.inl (Fin.last N)))
        have hbox_v : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
            {z : Fin ((N + 1) + N) → ℝ | (fun i ↦ z (e.symm (Sum.inr i))) ∈ K_box} := by
          have heq : {z : Fin ((N + 1) + N) → ℝ | (fun i ↦ z (e.symm (Sum.inr i))) ∈ K_box} =
              ⋂ i : Fin N, ({z | 1 / 4 ≤ p_v i z} ∩ {z | p_v i z ≤ 3 / 4}) := by
            ext z; simp [K_box, Real.mem_compactBox_iff, a_box, b_box, p_v]
          rw [heq]
          refine FirstOrder.Language.IsQFDefinableIn.iInter_finite fun i ↦ ?_
          exact (FirstOrder.Language.IsQFDefinableIn.sublevel
            (FirstOrder.Language.IsTermFun.const (1 / 4 : ℝ))
            (FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inr i)))).inter
            (FirstOrder.Language.IsQFDefinableIn.sublevel
            (FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inr i)))
            (FirstOrder.Language.IsTermFun.const (3 / 4 : ℝ)))
        have hTg_v : FirstOrder.Language.IsTermFun Real.anStarFamily
            (fun z ↦ T_g (fun i ↦ p_v i z)) :=
          hTg_star.comp_vec fun i ↦ FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inr i))
        have hTf_v : FirstOrder.Language.IsTermFun Real.anStarFamily
            (fun z ↦ T_f (fun i ↦ p_v i z)) :=
          hTf_star.comp_vec fun i ↦ FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inr i))
        have hTf_in : FirstOrder.Language.IsTermFun Real.anStarFamily
            (fun z ↦ T_f (fun i ↦ p_in i z)) :=
          hTf_star.comp_vec fun i ↦ FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inl i.castSucc))
        have hgeq : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
            {z | T_g (fun i ↦ p_v i z) = p_r z} :=
          ((FirstOrder.Language.IsQFDefinableIn.sublevel hTg_v
            (FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inl (Fin.last N))))).inter
            (FirstOrder.Language.IsQFDefinableIn.sublevel
              (FirstOrder.Language.IsTermFun.proj (e.symm (Sum.inl (Fin.last N)))) hTg_v)).of_eq (by
            ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
              FirstOrder.Language.mem_basicSublevelSet_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
        have hflt : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
            {z | T_f (fun i ↦ p_v i z) < T_f (fun i ↦ p_in i z)} :=
          (FirstOrder.Language.IsQFDefinableIn.sublevel hTf_in hTf_v).compl.of_eq
            (by ext z; simp [not_le])
        exact (hbox_v.inter (hgeq.inter hflt)).of_eq
          (by ext z; simp [S_fin, Bad_ext, p_in, p_v, p_r])
      have hS_def : (Set.univ : Set ℝ).Definable L S_fin :=
        Real.anStarOMinimalStructure_isDefinable_iff.mp
          (Real.anStarOMinimalStructure_isDefinable_iff_isQF.mpr hS_qf)
      convert hS_def.preimage_comp e using 1
      ext y; simp [S_fin, Function.comp_def]
    let Bad : Set (Fin (N + 1) → ℝ) :=
      {w | ∃ v : Fin N → ℝ, v ∈ K_box ∧ T_g v = w (Fin.last N) ∧ T_f v < T_f (Fin.init w)}
    have hBad_def : (Set.univ : Set ℝ).Definable L Bad := by
      convert hBad_ext_def.exists_of_finite using 1
      ext w
      simp only [Bad, Bad_ext, Set.mem_ofPred_eq]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv⟩⟩
    have hZ₀_def : (Set.univ : Set ℝ).Definable L Z₀ :=
      Real.anStarOMinimalStructure_isDefinable_iff.mp
        (Real.anStarOMinimalStructure_isDefinable_iff_isQF.mpr hZ₀_qf)
    have heqZ : Z = Z₀ \ Bad := by
      ext w
      simp only [Z, Z₀, Bad, Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
      tauto
    rw [heqZ]
    exact hZ₀_def.sdiff hBad_def
  let pi_r : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u ∈ K_box, g₁ u = r}
  have hpi_r_to_Z : ∀ r ∈ pi_r, ∃ v : Fin N → ℝ, Fin.snoc v r ∈ Z := by
    rintro r ⟨hr0, hr1, u, hu, hgu⟩
    let Fib : Set (Fin N → ℝ) := {w ∈ K_box | g₁ w = r}
    have hFib_comp : IsCompact Fib :=
      hK_compact.inter_right (isClosed_singleton.preimage hg₁_cont)
    obtain ⟨v, hv_mem, hv_min⟩ :=
      hFib_comp.exists_isMinOn ⟨u, hu, hgu⟩ hf₁_cont.continuousOn
    refine ⟨v, ?_⟩
    have hinit : Fin.init (Fin.snoc v r : Fin (N + 1) → ℝ) = v := by ext j; simp [Fin.init]
    have hlast : (Fin.snoc v r : Fin (N + 1) → ℝ) (Fin.last N) = r := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinit]; exact hv_mem.1
    · rw [hlast]; exact hr0
    · rw [hlast]; exact hr1
    · rw [hinit, hlast, hTg_eq hv_mem.1]; exact hv_mem.2
    · intro w hwK hTgw
      rw [hlast] at hTgw
      rw [hinit]
      rw [hTg_eq hwK] at hTgw
      rw [hTf_eq hv_mem.1, hTf_eq hwK]
      exact hv_min ⟨hwK, hTgw⟩
  have hK_box_nhds : inv_shift ⁻¹' {u : Fin N → ℝ | ∀ i, 1 / 4 < u i ∧ u i < 3 / 4} ∈ 𝓝 θStar := by
    have hopen : IsOpen {u : Fin N → ℝ | ∀ i : Fin N, 1 / 4 < u i ∧ u i < 3 / 4} := by
      have heq : {u : Fin N → ℝ | ∀ i : Fin N, 1 / 4 < u i ∧ u i < 3 / 4} =
          Set.pi Set.univ fun _ : Fin N ↦ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
        ext u; simp
      rw [heq]
      exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hinv_cont : Continuous inv_shift :=
      continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).add continuous_const
    have hu₀_in : inv_shift θStar ∈ {u : Fin N → ℝ | ∀ i : Fin N, 1 / 4 < u i ∧ u i < 3 / 4} := by
      rw [hinv_u₀]; intro _; dsimp [u₀]; constructor <;> norm_num
    exact hinv_cont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu₀_in)
  by_cases h0_cl : (0 : ℝ) ∈ closure pi_r
  · -- Extract `uStar ∈ K_box` with `wStar := Fin.snoc uStar 0 ∈ closure Z \ Z`
    let K_Z : Set (Fin (N + 1) → ℝ) :=
      {w | Fin.init w ∈ K_box ∧ 0 ≤ w (Fin.last N) ∧ w (Fin.last N) ≤ 1}
    have hKZ_comp : IsCompact K_Z := by
      let a_Z : Fin (N + 1) → ℝ := Fin.snoc a_box 0
      let b_Z : Fin (N + 1) → ℝ := Fin.snoc b_box 1
      have heq : K_Z = Set.pi Set.univ fun j : Fin (N + 1) ↦ Set.Icc (a_Z j) (b_Z j) := by
        ext w
        simp only [K_Z, K_box, Real.mem_compactBox_iff, Fin.init,
          Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
        refine ⟨fun ⟨h1, h2, h3⟩ j ↦ Fin.lastCases ?_ ?_ j, fun h ↦ ?_⟩
        · simpa [a_Z, b_Z] using ⟨h2, h3⟩
        · intro i; simpa [a_Z, b_Z] using h1 i
        · refine ⟨fun i ↦ ?_, ?_, ?_⟩
          · simpa [a_Z, b_Z] using h i.castSucc
          · simpa [a_Z, b_Z] using (h (Fin.last N)).1
          · simpa [a_Z, b_Z] using (h (Fin.last N)).2
      rw [heq]
      exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hZ_sub : Z ⊆ K_Z := fun w hw ↦ ⟨hw.1, hw.2.1.le, hw.2.2.1.le⟩
    have hclZ_comp : IsCompact (closure Z) :=
      hKZ_comp.of_isClosed_subset isClosed_closure (closure_minimal hZ_sub hKZ_comp.isClosed)
    have hseq_ex : ∀ k : ℕ, ∃ w ∈ Z, w (Fin.last N) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨r, hr_pi, hr_lt⟩ := Metric.mem_closure_iff.mp h0_cl (1 / ((k : ℝ) + 1)) hpos
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pi.1] at hr_lt
      obtain ⟨v, hvZ⟩ := hpi_r_to_Z r hr_pi
      exact ⟨Fin.snoc v r, hvZ, by simpa using hr_lt⟩
    choose w_seq hw_Z hw_last_lt using hseq_ex
    obtain ⟨wStar, hwStar_cl, φ, _, hφ_lim⟩ :=
      hclZ_comp.tendsto_subseq fun k ↦ subset_closure (hw_Z k)
    have hwStar_KZ : wStar ∈ K_Z := closure_minimal hZ_sub hKZ_comp.isClosed hwStar_cl
    have hwStar_last0 : wStar (Fin.last N) = 0 := by
      have hlim_last : Tendsto (fun k ↦ w_seq (φ k) (Fin.last N)) atTop (𝓝 (wStar (Fin.last N))) :=
        (continuous_apply (Fin.last N)).continuousAt.tendsto.comp hφ_lim
      refine le_antisymm ?_ hwStar_KZ.2.1
      refine le_of_tendsto_of_tendsto hlim_last tendsto_one_div_add_atTop_nhds_zero_nat ?_
      filter_upwards with k
      have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        have : k ≤ φ k := StrictMono.id_le ‹StrictMono φ› k
        exact_mod_cast Nat.succ_le_succ this
      have h1 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk_le
      exact (hw_last_lt (φ k)).le.trans h1
    have hwStar_notZ : wStar ∉ Z := fun hwZ ↦ by linarith [hwZ.2.1, hwStar_last0]
    let uStar : Fin N → ℝ := Fin.init wStar
    have huStar_K : uStar ∈ K_box := hwStar_KZ.1
    have hguStar : g₁ uStar = 0 := by
      have hinit_cont : Continuous (Fin.init : (Fin (N + 1) → ℝ) → Fin N → ℝ) :=
        continuous_pi fun i : Fin N ↦ continuous_apply i.castSucc
      have hlim_g : Tendsto (fun k ↦ g₁ (Fin.init (w_seq (φ k)))) atTop (𝓝 (g₁ uStar)) :=
        hg₁_cont.continuousAt.tendsto.comp (hinit_cont.continuousAt.tendsto.comp hφ_lim)
      have heq_g : (fun k ↦ g₁ (Fin.init (w_seq (φ k)))) =
          (fun k ↦ w_seq (φ k) (Fin.last N)) := funext fun k ↦ by
        rw [← hTg_eq (hw_Z (φ k)).1]
        exact (hw_Z (φ k)).2.2.2.1
      rw [heq_g] at hlim_g
      have hlim_last : Tendsto (fun k ↦ w_seq (φ k) (Fin.last N)) atTop (𝓝 0) :=
        hwStar_last0 ▸ (continuous_apply (Fin.last N)).continuousAt.tendsto.comp hφ_lim
      exact tendsto_nhds_unique hlim_g hlim_last
    have hP_uStar : winfreePotential ν κ (shift uStar) = winfreePotential ν κ θStar := by
      have : (winfreePotential ν κ (shift uStar) - winfreePotential ν κ θStar) ^ 2 = 0 := hguStar
      linarith [sq_eq_zero_iff.mp this]
    -- Apply definable curve selection in `ℝ_an^*` to `Z` at `wStar`
    have hadd : (∅ : Set ℝ).DefinableFun L (fun v : Fin 2 → ℝ ↦ v 0 + v 1) :=
      Set.DefinableFun.fun_symbol (L := L) FirstOrder.Language.RealExpansionFunc.addSym
    obtain ⟨δ, γ, hδ_pos, hγ_def, hγ_cont, hγ_Z, hγ_lim⟩ :=
      FirstOrder.Language.exists_continuousOn_definable_curve_selection hadd
        (fun z ↦ ⟨z / 2, add_halves z⟩) hZ_def ⟨hwStar_cl, hwStar_notZ⟩
    -- Extract Puiseux / analytic reparametrization for each coordinate `i : Fin N`
    have hcoord_puiseux : ∀ i : Fin N, ∃ (d : ℕ) (α : ℝ → ℝ),
        0 < d ∧ AnalyticAt ℝ α 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (t ^ d) i.castSucc = α t := by
      intro i
      let f_inv : ℝ → ℝ := fun x ↦ γ x⁻¹ i.castSucc
      have hf_inv_def : Real.anStarOMinimalStructure.IsDefinableFun Set.univ
          (fun v : Fin 1 → ℝ ↦ f_inv (v 0)) := by
        have hγ_graph : (Set.univ : Set ℝ).Definable L
            {w : Fin 2 → ℝ | γ (w 0) i.castSucc = w 1} := by
          let opt2 : Option (Fin 1) → Fin 2 := fun x ↦ x.elim 1 (fun _ ↦ 0)
          convert (hγ_def i.castSucc).preimage_comp opt2 using 1
          ext w
          simp [Function.tupleGraph, opt2, Function.comp_def]
        let Lift3 : Set (Fin 3 → ℝ) :=
          {z : Fin 3 → ℝ | (z 0)⁻¹ = z 2 ∧ γ (z 2) i.castSucc = z 1}
        have hLift3_def : (Set.univ : Set ℝ).Definable L Lift3 := by
          have hinv_term : FirstOrder.Language.IsTermFun Real.anStarFamily
              (fun z : Fin 3 → ℝ ↦ (z 0)⁻¹) :=
            FirstOrder.Language.IsTermFun.apply Real.dmmInvFun Real.anStarFamily_inv_mem
              (fun _ : Fin 1 ↦ fun z : Fin 3 → ℝ ↦ z 0)
              (fun _ ↦ FirstOrder.Language.IsTermFun.proj 0)
          have hinv_qf : FirstOrder.Language.IsQFDefinableIn Real.anStarFamily
              {z : Fin 3 → ℝ | (z 0)⁻¹ = z 2} :=
            ((FirstOrder.Language.IsQFDefinableIn.sublevel hinv_term
              (FirstOrder.Language.IsTermFun.proj 2)).inter
              (FirstOrder.Language.IsQFDefinableIn.sublevel
                (FirstOrder.Language.IsTermFun.proj 2) hinv_term)).of_eq (by
              ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
                FirstOrder.Language.mem_basicSublevelSet_iff]
              exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩)
          have hinv_L : (Set.univ : Set ℝ).Definable L {z : Fin 3 → ℝ | (z 0)⁻¹ = z 2} :=
            Real.anStarOMinimalStructure_isDefinable_iff.mp
              (Real.anStarOMinimalStructure_isDefinable_iff_isQF.mpr hinv_qf)
          let idx : Fin 2 → Fin 3 := ![2, 1]
          have hγ_L : (Set.univ : Set ℝ).Definable L
              {z : Fin 3 → ℝ | γ (z 2) i.castSucc = z 1} := by
            convert hγ_graph.preimage_comp idx using 1
            ext z; simp [idx, Function.comp_def]
          exact hinv_L.inter hγ_L
        have hgraph2 : (Set.univ : Set ℝ).Definable L
            {w : Fin 2 → ℝ | f_inv (w 0) = w 1} := by
          let LiftSum : Set (Fin 2 ⊕ Fin 1 → ℝ) :=
            {p | ![p (Sum.inl 0), p (Sum.inl 1), p (Sum.inr 0)] ∈ Lift3}
          have hLiftSum_def : (Set.univ : Set ℝ).Definable L LiftSum := by
            let e3 : Fin 3 ≃ Fin 2 ⊕ Fin 1 := (finSumFinEquiv (m := 2) (n := 1)).symm
            convert hLift3_def.preimage_comp e3 using 1
            ext p
            simp only [LiftSum, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def]
            have hvec : (fun j : Fin 3 ↦ p (e3 j)) =
                ![p (Sum.inl 0), p (Sum.inl 1), p (Sum.inr 0)] := by
              ext j; fin_cases j <;> rfl
            rw [hvec]
          convert hLiftSum_def.exists_of_finite using 1
          ext w
          simp only [LiftSum, Lift3, Set.mem_ofPred_eq, f_inv]
          constructor
          · intro h; exact ⟨![(w 0)⁻¹], rfl, h⟩
          · rintro ⟨u, hu1, hu2⟩
            have hu1' : (w 0)⁻¹ = u 0 := by simpa using hu1
            have hu2' : γ (u 0) i.castSucc = w 1 := by simpa using hu2
            rw [hu1']
            exact hu2'
        rw [Real.OMinimalStructure.isDefinableFun_iff, Real.anStarOMinimalStructure_isDefinable_iff]
        convert hgraph2 using 1
        ext w
        simp [Fin.init, eq_comm]
      obtain ⟨d, e, u_raw, hd_pos, hu_raw_an, hev_raw⟩ :=
        Real.isPuiseuxAtTop_of_definable_anStar hf_inv_def
      rcases eq_or_ne (analyticOrderAt u_raw 0) ⊤ with htop | hfin
      · refine ⟨d, fun _ ↦ 0, hd_pos, analyticAt_const, ?_⟩
        have hu0_ev : ∀ᶠ t in 𝓝 (0 : ℝ), u_raw t = 0 := analyticOrderAt_eq_top.mp htop
        filter_upwards [hev_raw, nhdsWithin_le_nhds hu0_ev] with t ht1 ht2
        have hfeq : γ (t ^ d) i.castSucc = t ^ e * u_raw t := by
          simpa [f_inv, inv_inv] using ht1
        rw [hfeq, ht2, mul_zero]
      · obtain ⟨u, hu_an, hu0, hu_fac⟩ := (hu_raw_an.analyticOrderNatAt_eq_iff hfin).mp rfl
        let m₀ : ℕ := analyticOrderNatAt u_raw 0
        let e' : ℤ := e + (m₀ : ℤ)
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (t ^ d) i.castSucc = t ^ e' * u t := by
          filter_upwards [hev_raw, nhdsWithin_le_nhds hu_fac, self_mem_nhdsWithin] with
            t ht1 ht2 (htpos : 0 < t)
          have hfeq : γ (t ^ d) i.castSucc = t ^ e * u_raw t := by
            simpa [f_inv, inv_inv] using ht1
          rw [hfeq, ht2, sub_zero]
          dsimp [e', m₀]
          rw [zpow_add₀ htpos.ne', zpow_natCast]
          ring
        have hpow_gt : Tendsto (fun t : ℝ ↦ t ^ d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht d⟩
          have hc : ContinuousAt (fun t : ℝ ↦ t ^ d) (0 : ℝ) := (continuous_pow d).continuousAt
          have h0 : (0 : ℝ) ^ d = 0 := zero_pow hd_pos.ne'
          exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
        have hlim_i : Tendsto (fun t : ℝ ↦ γ (t ^ d) i.castSucc) (𝓝[>] (0 : ℝ))
            (𝓝 (wStar i.castSucc)) :=
          ((continuous_apply i.castSucc).continuousAt.tendsto.comp hγ_lim).comp hpow_gt
        have he_nonneg : 0 ≤ e' := by
          by_contra hneg
          have he1 : e' ≤ -1 := by omega
          have hhalf_lt : |u 0| / 2 < |u 0| := half_lt_self (abs_pos.mpr hu0)
          have hu_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |u 0| / 2 < |u t| :=
            nhdsWithin_le_nhds (hu_an.continuousAt.abs.eventually (Ioi_mem_nhds hhalf_lt))
          have ht_lt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
            nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
          have hbdd_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              |γ (t ^ d) i.castSucc| < |wStar i.castSucc| + 1 :=
            hlim_i.abs.eventually (Iio_mem_nhds (lt_add_one _))
          have hsmall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              t < (|u 0| / 2) / (|wStar i.castSucc| + 1) :=
            nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (half_pos (abs_pos.mpr hu0)) (by positivity)))
          obtain ⟨t, ht1, ht2, ht3, ht4, ht5, htpos⟩ :=
            (hev.and
              (hu_ev.and (ht_lt1.and (hbdd_ev.and (hsmall_ev.and self_mem_nhdsWithin))))).exists
          have hte_ge : t⁻¹ ≤ t ^ e' := by
            have h1 : t ^ (-1 : ℤ) ≤ t ^ e' :=
              (zpow_le_zpow_iff_right_of_lt_one₀ htpos ht3).mpr he1
            simpa [zpow_neg_one] using h1
          rw [ht1, abs_mul, abs_of_pos (zpow_pos htpos e')] at ht4
          have hprod : t⁻¹ * (|u 0| / 2) ≤ t ^ e' * |u t| :=
            mul_le_mul hte_ge ht2.le (by positivity) (zpow_pos htpos e').le
          have hbig : |wStar i.castSucc| + 1 < t⁻¹ * (|u 0| / 2) := by
            rw [inv_mul_eq_div, lt_div_iff₀ htpos]
            rw [lt_div_iff₀ (by positivity)] at ht5
            nlinarith
          linarith
        let m : ℕ := e'.toNat
        have hm_eq : (m : ℤ) = e' := Int.toNat_of_nonneg he_nonneg
        refine ⟨d, fun t ↦ t ^ m * u t, hd_pos, (analyticAt_id.pow m).mul hu_an, ?_⟩
        filter_upwards [hev] with t ht
        rw [ht, ← hm_eq, zpow_natCast]
    choose d_i α_i hd_pos hα_an hα_eq using hcoord_puiseux
    let D : ℕ := ∏ i : Fin N, d_i i
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hd_pos i
    let β_i : Fin N → ℝ → ℝ := fun i t ↦ α_i i (t ^ (D / d_i i))
    have hβ_an : ∀ i : Fin N, AnalyticAt ℝ (β_i i) 0 := fun i ↦ by
      have hd_dvd : d_i i ∣ D := Finset.dvd_prod_of_mem d_i (Finset.mem_univ i)
      have hdiv_pos : 0 < D / d_i i := Nat.div_pos (Nat.le_of_dvd hD_pos hd_dvd) (hd_pos i)
      exact (hα_an i).comp_of_eq (analyticAt_id.pow (D / d_i i)) (zero_pow hdiv_pos.ne')
    have hβ_eq : ∀ i : Fin N, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (t ^ D) i.castSucc = β_i i t := by
      intro i
      have hd_dvd : d_i i ∣ D := Finset.dvd_prod_of_mem d_i (Finset.mem_univ i)
      have hdiv_pos : 0 < D / d_i i := Nat.div_pos (Nat.le_of_dvd hD_pos hd_dvd) (hd_pos i)
      have hpow_gt : Tendsto (fun t : ℝ ↦ t ^ (D / d_i i)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht _⟩
        have hc : ContinuousAt (fun t : ℝ ↦ t ^ (D / d_i i)) (0 : ℝ) :=
          (continuous_pow _).continuousAt
        have h0 : (0 : ℝ) ^ (D / d_i i) = 0 := zero_pow hdiv_pos.ne'
        exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      filter_upwards [hpow_gt.eventually (hα_eq i)] with t ht
      have hpow_eq : (t ^ (D / d_i i)) ^ d_i i = t ^ D := by
        rw [← pow_mul, Nat.div_mul_cancel hd_dvd]
      simpa [β_i, hpow_eq] using ht
    have hβ_zero : (fun i : Fin N ↦ β_i i 0) = uStar := by
      ext i
      have hpow_gt : Tendsto (fun t : ℝ ↦ t ^ D) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht D⟩
        have hc : ContinuousAt (fun t : ℝ ↦ t ^ D) (0 : ℝ) := (continuous_pow D).continuousAt
        have h0 : (0 : ℝ) ^ D = 0 := zero_pow hD_pos.ne'
        exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      have hlim1 : Tendsto (fun t : ℝ ↦ γ (t ^ D) i.castSucc) (𝓝[>] (0 : ℝ)) (𝓝 (uStar i)) :=
        ((continuous_apply i.castSucc).continuousAt.tendsto.comp hγ_lim).comp hpow_gt
      have hlim2 : Tendsto (β_i i) (𝓝[>] (0 : ℝ)) (𝓝 (β_i i 0)) :=
        (hβ_an i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_nhds_unique hlim1 (hlim2.congr' (Filter.EventuallyEq.symm (hβ_eq i)))).symm
    -- Apply 1D real-analytic Łojasiewicz inequality to `P_curve(t) = P(shift(β t))` at `0`
    let P_curve : ℝ → ℝ := fun t ↦ winfreePotential ν κ (shift (fun i ↦ β_i i t))
    have hP_curve_an : AnalyticAt ℝ P_curve 0 :=
      (analyticOnNhd_winfreePotential ν κ _ (Set.mem_univ _)).comp
        ((hshift_an _ (Set.mem_univ _)).comp (analyticAt_pi_iff.mpr hβ_an))
    have hP_curve_0 : P_curve 0 = winfreePotential ν κ θStar := by
      dsimp [P_curve]; rw [hβ_zero, hP_uStar]
    obtain ⟨θ₀_L, hθ₀_mem, _, C₁, hC₁_pos, δ₁, hδ₁_pos, hLoj_1d⟩ :=
      hP_curve_an.exists_hasLocalLojasiewiczGradientAt
    let θ_L : ℝ := max θ₀_L (3 / 4)
    have hθ_L_mem : θ_L ∈ Set.Ico (3 / 4 : ℝ) 1 :=
      ⟨le_max_right _ _, max_lt hθ₀_mem.2 (by norm_num)⟩
    have hθ_L_pos : 0 < θ_L := by linarith [hθ_L_mem.1]
    -- Uniform bound on `|deriv β_i t|` near `0`
    have hβ_deriv_bdd : ∃ (M_β δ₂ : ℝ), 0 < M_β ∧ 0 < δ₂ ∧
        ∀ t ∈ Set.Ioo (-δ₂) δ₂, ∀ i : Fin N,
          HasDerivAt (β_i i) (deriv (β_i i) t) t ∧ |deriv (β_i i) t| ≤ M_β := by
      have hloc : ∀ i : Fin N, ∃ δi : ℝ, 0 < δi ∧
          ∀ t ∈ Set.Ioo (-δi) δi,
            DifferentiableAt ℝ (β_i i) t ∧ |deriv (β_i i) t| ≤ |deriv (β_i i) 0| + 1 := by
        intro i
        obtain ⟨δa, hδa, h_an_ball⟩ := Metric.mem_nhds_iff.mp (hβ_an i).eventually_analyticAt
        have hcont_d : ContinuousAt (deriv (β_i i)) 0 := (hβ_an i).deriv.continuousAt
        obtain ⟨δb, hδb, h_d_ball⟩ := Metric.mem_nhds_iff.mp
          (hcont_d.abs.eventually (Iio_mem_nhds (lt_add_one _)))
        refine ⟨min δa δb, lt_min hδa hδb, fun t ht ↦ ?_⟩
        have hba : t ∈ Metric.ball (0 : ℝ) δa := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [ht.1, min_le_left δa δb], by linarith [ht.2, min_le_left δa δb]⟩
        have hbb : t ∈ Metric.ball (0 : ℝ) δb := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [ht.1, min_le_right δa δb], by linarith [ht.2, min_le_right δa δb]⟩
        exact ⟨(h_an_ball hba).differentiableAt, (h_d_ball hbb).le⟩
      choose δi hδi_pos hδi_bd using hloc
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let δ₂ : ℝ := (Finset.univ : Finset (Fin N)).inf' hne δi
      have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i
      let M_β : ℝ := (Finset.univ : Finset (Fin N)).sup' hne (fun i ↦ |deriv (β_i i) 0| + 1)
      have hMβ_pos : 0 < M_β :=
        lt_of_lt_of_le (by positivity) (Finset.le_sup' (fun i ↦ |deriv (β_i i) 0| + 1)
          (Finset.mem_univ ⟨0, hN⟩))
      refine ⟨M_β, δ₂, hMβ_pos, hδ₂_pos, fun t ht i ↦ ?_⟩
      have hle_i : δ₂ ≤ δi i := Finset.inf'_le δi (Finset.mem_univ i)
      have hti : t ∈ Set.Ioo (-(δi i)) (δi i) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hd, hbd⟩ := hδi_bd i t hti
      exact ⟨hd.hasDerivAt, hbd.trans (Finset.le_sup' (fun j ↦ |deriv (β_i j) 0| + 1)
        (Finset.mem_univ i))⟩
    obtain ⟨M_β, δ₂, hMβ_pos, hδ₂_pos, hβ_d_bd⟩ := hβ_deriv_bdd
    -- Combine small-`t` conditions on `(0, δ₃)`
    have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t < min δ₁ δ₂ ∧ t ^ D < δ ∧ |P_curve t - P_curve 0| ≤ 1 ∧
        ∀ i : Fin N, γ (t ^ D) i.castSucc = β_i i t := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min δ₁ δ₂ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ₁_pos hδ₂_pos))
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ D < δ := by
        have hc : ContinuousAt (fun t : ℝ ↦ t ^ D) (0 : ℝ) := (continuous_pow D).continuousAt
        have h0 : (0 : ℝ) ^ D = 0 := zero_pow hD_pos.ne'
        exact nhdsWithin_le_nhds ((h0 ▸ hc.tendsto).eventually (Iio_mem_nhds hδ_pos))
      have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |P_curve t - P_curve 0| ≤ 1 := by
        have hlim : Tendsto (fun t ↦ |P_curve t - P_curve 0|) (𝓝 0) (𝓝 0) := by
          have hlim0 :=
            (hP_curve_an.continuousAt.sub (continuousAt_const (y := P_curve 0))).abs.tendsto
          simpa using hlim0
        exact nhdsWithin_le_nhds (hlim.eventually (Iic_mem_nhds zero_lt_one))
      have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin N, γ (t ^ D) i.castSucc = β_i i t :=
        eventually_all.mpr hβ_eq
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨δ₃', hδ₃'_pos, hsub_ev⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
    let t_mid : ℝ := δ₃' / 2
    have ht_mid_pos : 0 < t_mid := half_pos hδ₃'_pos
    have h_in_ev : ∀ t ∈ Set.Ioc 0 t_mid,
        t < min δ₁ δ₂ ∧ t ^ D < δ ∧ |P_curve t - P_curve 0| ≤ 1 ∧
        ∀ i : Fin N, γ (t ^ D) i.castSucc = β_i i t := fun t ht ↦ by
      refine hsub_ev ⟨?_, ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt (half_lt_self hδ₃'_pos)
    -- Apply Intermediate Value Theorem to `ρ(t) = γ(t^D)(Fin.last N)` on `[0, t_mid]`
    let ρ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else γ (t ^ D) (Fin.last N)
    have hρ_cont : ContinuousOn ρ (Set.Icc 0 t_mid) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hpow_gt : Tendsto (fun s : ℝ ↦ s ^ D) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ pow_pos hs D⟩
          have hc : ContinuousAt (fun s : ℝ ↦ s ^ D) (0 : ℝ) := (continuous_pow D).continuousAt
          have h0 : (0 : ℝ) ^ D = 0 := zero_pow hD_pos.ne'
          exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
        have hlim_last : Tendsto (fun s : ℝ ↦ γ (s ^ D) (Fin.last N)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hlim_w : Tendsto (fun s : ℝ ↦ γ (s ^ D) (Fin.last N)) (𝓝[>] (0 : ℝ))
              (𝓝 (wStar (Fin.last N))) :=
            ((continuous_apply (Fin.last N)).continuousAt.tendsto.comp hγ_lim).comp hpow_gt
          rwa [hwStar_last0] at hlim_w
        have hlim_ρ : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 (ρ 0)) := by
          have : ρ 0 = 0 := by simp [ρ]
          rw [this]
          refine hlim_last.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [ρ, hs.ne']
        exact (continuousWithinAt_Ioi_iff_Ici.mp hlim_ρ).mono Set.Icc_subset_Ici_self
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htD_mem : t ^ D ∈ Set.Ioo 0 δ :=
          ⟨pow_pos ht_pos D, (h_in_ev t ⟨ht_pos, ht.2⟩).2.1⟩
        have hcont_at : ContinuousAt (fun s : ℝ ↦ γ (s ^ D) (Fin.last N)) t := by
          have hc2 : ContinuousAt γ (t ^ D) :=
            (hγ_cont (t ^ D) htD_mem).continuousAt (Ioo_mem_nhds htD_mem.1 htD_mem.2)
          have hc_pow : ContinuousAt (fun s : ℝ ↦ s ^ D) t := (continuous_pow D).continuousAt
          have hc_coord : ContinuousAt (fun z : Fin (N + 1) → ℝ ↦ z (Fin.last N)) (γ (t ^ D)) :=
            (continuous_apply (Fin.last N)).continuousAt
          exact ContinuousAt.comp (g := fun x : ℝ ↦ γ x (Fin.last N)) (f := fun s : ℝ ↦ s ^ D)
            (hc_coord.comp hc2) hc_pow
        refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [ρ, ht0])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht_pos)] with s hs
        simp [ρ, (show s ≠ 0 from ne_of_gt hs)]
    have ht_mid_D_mem : t_mid ^ D ∈ Set.Ioo 0 δ :=
      ⟨pow_pos ht_mid_pos D, (h_in_ev t_mid ⟨ht_mid_pos, le_rfl⟩).2.1⟩
    let r_max : ℝ := ρ t_mid
    have hr_max_pos : 0 < r_max := by
      dsimp [r_max, ρ]
      rw [ite_eq_right ht_mid_pos.ne']
      exact (hγ_Z (t_mid ^ D) ht_mid_D_mem).2.1
    let C_final : ℝ := C₁ * ((N : ℝ) * M_β)
    have hC_final_pos : 0 < C_final := by positivity
    have hg_cont_θ : Continuous (fun θ ↦ g₁ (inv_shift θ)) :=
      hg₁_cont.comp
        (continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).add continuous_const)
    have hg₀ : g₁ (inv_shift θStar) = 0 := by
      rw [hinv_u₀]; simp [g₁, hshift_u₀]
    have hg_small : ∀ᶠ θ in 𝓝 θStar, g₁ (inv_shift θ) < r_max :=
      hg_cont_θ.continuousAt.eventually
        (Iio_mem_nhds (by dsimp; rw [hg₀]; exact hr_max_pos))
    refine ⟨C_final, θ_L, hC_final_pos, hθ_L_mem, ?_⟩
    filter_upwards [hK_box_nhds, hg_small] with θ hbox hg_lt
    let w : Fin N → ℝ := inv_shift θ
    have hwK : w ∈ K_box := Real.mem_compactBox_iff.mpr fun i ↦ ⟨(hbox i).1.le, (hbox i).2.le⟩
    have hP_eq_w : |winfreePotential ν κ θ - winfreePotential ν κ θStar| =
        |winfreePotential ν κ (shift w) - winfreePotential ν κ θStar| := by
      dsimp [w]; rw [hshift_inv]
    by_cases hg0 : g₁ w = 0
    · have hP0 : |winfreePotential ν κ θ - winfreePotential ν κ θStar| = 0 := by
        rw [hP_eq_w]
        exact abs_eq_zero.mpr (sq_eq_zero_iff.mp hg0)
      rw [hP0, Real.zero_rpow hθ_L_pos.ne']
      exact mul_nonneg hC_final_pos.le (Real.sqrt_nonneg _)
    · have hg_pos : 0 < g₁ w := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg0)
      have hr_mem_Icc : g₁ w ∈ Set.Icc (ρ 0) (ρ t_mid) := by
        have hρ0 : ρ 0 = 0 := by simp [ρ]
        rw [hρ0]; exact ⟨hg_pos.le, hg_lt.le⟩
      obtain ⟨t, ht_Icc, hρ_t⟩ := intermediate_value_Icc ht_mid_pos.le hρ_cont hr_mem_Icc
      have ht_ne0 : t ≠ 0 := by
        intro h; subst h; simp [ρ] at hρ_t; linarith
      have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne0)
      have ht_Ioc : t ∈ Set.Ioc 0 t_mid := ⟨ht_pos, ht_Icc.2⟩
      obtain ⟨ht_lt_min, htD_lt_δ, hP_le1, hγ_eq_β⟩ := h_in_ev t ht_Ioc
      have htD_mem : t ^ D ∈ Set.Ioo 0 δ := ⟨pow_pos ht_pos D, htD_lt_δ⟩
      have hγt_Z := hγ_Z (t ^ D) htD_mem
      have hlast_eq : γ (t ^ D) (Fin.last N) = g₁ w := by
        simpa [ρ, ht_ne0] using hρ_t
      have hinit_eq : Fin.init (γ (t ^ D)) = fun i : Fin N ↦ β_i i t :=
        funext fun i ↦ hγ_eq_β i
      -- `f₁ (β t) ≤ f₁ w` because `γ(t^D) ∈ Z` minimizes `T_f` on the `T_g = g₁ w` fiber in `K_box`
      have hf_min : f₁ (fun i : Fin N ↦ β_i i t) ≤ f₁ w := by
        have hβK : (fun i : Fin N ↦ β_i i t) ∈ K_box := hinit_eq ▸ hγt_Z.1
        have hTg_β : T_g (fun i : Fin N ↦ β_i i t) = g₁ w := by
          rw [← hinit_eq, ← hlast_eq]; exact hγt_Z.2.2.2.1
        have hTg_w : T_g w = g₁ w := hTg_eq hwK
        have hTf_le := hγt_Z.2.2.2.2 w hwK (hTg_w.trans hlast_eq.symm)
        rw [hinit_eq, hTf_eq hβK, hTf_eq hwK] at hTf_le
        exact hTf_le
      -- Apply 1D Łojasiewicz inequality at `t ∈ (-δ₁, δ₁)` and chain rule at `t ∈ (-δ₂, δ₂)`
      have ht_Ioo1 : t ∈ Set.Ioo (0 - δ₁) (0 + δ₁) :=
        ⟨by linarith [ht_pos, hδ₁_pos], by linarith [ht_lt_min, min_le_left δ₁ δ₂]⟩
      have ht_Ioo2 : t ∈ Set.Ioo (-δ₂) δ₂ :=
        ⟨by linarith [ht_pos, hδ₂_pos], ht_lt_min.trans_le (min_le_right δ₁ δ₂)⟩
      have h1d := hLoj_1d t ht_Ioo1
      have hP_curve_t_eq : |P_curve t - P_curve 0| =
          |winfreePotential ν κ θ - winfreePotential ν κ θStar| := by
        have hsq1 : (P_curve t - P_curve 0) ^ 2 = g₁ w := by
          have h1 : g₁ (fun i : Fin N ↦ β_i i t) = T_g (fun i : Fin N ↦ β_i i t) :=
            (hTg_eq (hinit_eq ▸ hγt_Z.1)).symm
          have h2 : T_g (fun i : Fin N ↦ β_i i t) = g₁ w := by
            rw [← hinit_eq, ← hlast_eq]; exact hγt_Z.2.2.2.1
          rw [hP_curve_0]
          dsimp [P_curve, g₁] at h1 ⊢
          exact h1.trans h2
        have hsq2 : (winfreePotential ν κ θ - winfreePotential ν κ θStar) ^ 2 = g₁ w := by
          dsimp [g₁, w]; rw [hshift_inv]
        have habs_sq : |P_curve t - P_curve 0| ^ 2 =
            |winfreePotential ν κ θ - winfreePotential ν κ θStar| ^ 2 := by
          rw [sq_abs, sq_abs, hsq1, hsq2]
        exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp habs_sq
      have hpow_mono : |P_curve t - P_curve 0| ^ θ_L ≤ |P_curve t - P_curve 0| ^ θ₀_L := by
        rcases eq_or_lt_of_le (abs_nonneg (P_curve t - P_curve 0)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hθ_L_pos.ne']
          exact Real.rpow_nonneg le_rfl _
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hP_le1 (le_max_left _ _)
      have hP_d : HasDerivAt P_curve
          (-∑ i : Fin N, winfreeField ν κ (shift (fun j ↦ β_i j t)) i * deriv (β_i i) t) t := by
        have hcoord : ∀ i : Fin N,
            HasDerivAt (fun s ↦ shift (fun j ↦ β_i j s) i) (deriv (β_i i) t) t := fun i ↦ by
          simpa [shift] using ((hβ_d_bd t ht_Ioo2 i).1.sub_const (1 / 2 : ℝ)).const_add (θStar i)
        exact hasDerivAt_winfreePotential_comp hN ν κ hcoord
      have hderiv_le : |deriv P_curve t| ≤ ((N : ℝ) * M_β) * Real.sqrt (f₁ w) := by
        rw [hP_d.deriv, abs_neg]
        calc |∑ i : Fin N, winfreeField ν κ (shift (fun j ↦ β_i j t)) i * deriv (β_i i) t|
            ≤ ∑ i : Fin N, |winfreeField ν κ (shift (fun j ↦ β_i j t)) i * deriv (β_i i) t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, Real.sqrt (f₁ (fun j ↦ β_i j t)) * M_β := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hFi : |winfreeField ν κ (shift (fun j ↦ β_i j t)) i| ≤
                  Real.sqrt (f₁ (fun j ↦ β_i j t)) := by
                have hsq : winfreeField ν κ (shift (fun j ↦ β_i j t)) i ^ 2 ≤
                    f₁ (fun j ↦ β_i j t) :=
                  Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
                simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
              exact mul_le_mul hFi (hβ_d_bd t ht_Ioo2 i).2 (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = ((N : ℝ) * M_β) * Real.sqrt (f₁ (fun j ↦ β_i j t)) := by
              simp [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ ((N : ℝ) * M_β) * Real.sqrt (f₁ w) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf_min) (by positivity)
      rw [← hP_curve_t_eq]
      calc |P_curve t - P_curve 0| ^ θ_L
          ≤ |P_curve t - P_curve 0| ^ θ₀_L := hpow_mono
        _ ≤ C₁ * |deriv P_curve t| := h1d
        _ ≤ C₁ * (((N : ℝ) * M_β) * Real.sqrt (f₁ w)) :=
            mul_le_mul_of_nonneg_left hderiv_le hC₁_pos.le
        _ = C_final * Real.sqrt (winfreeGradNormSq ν κ θ) := by
            dsimp [C_final, f₁, w]; rw [hshift_inv]; ring
  · -- `0 ∉ closure pi_r`: `g₁ (inv_shift θ) = 0` near `θStar`
    have hnot_ex : ¬ ∀ ε > 0, ∃ y ∈ pi_r, dist 0 y < ε :=
      fun h ↦ h0_cl (Metric.mem_closure_iff.mpr h)
    push Not at hnot_ex
    obtain ⟨δ_r, hδr_pos, hdisj⟩ := hnot_ex
    have hg_cont_θ : Continuous (fun θ ↦ g₁ (inv_shift θ)) :=
      hg₁_cont.comp
        (continuous_pi fun i ↦ ((continuous_apply i).sub continuous_const).add continuous_const)
    have hg₀ : g₁ (inv_shift θStar) = 0 := by
      rw [hinv_u₀]; simp [g₁, hshift_u₀]
    have hg_small : ∀ᶠ θ in 𝓝 θStar, g₁ (inv_shift θ) < min δ_r 1 :=
      hg_cont_θ.continuousAt.eventually
        (Iio_mem_nhds (by dsimp; rw [hg₀]; exact lt_min hδr_pos zero_lt_one))
    refine ⟨1, 3 / 4, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_⟩
    filter_upwards [hK_box_nhds, hg_small] with θ hbox hg_lt
    have huK : inv_shift θ ∈ K_box :=
      Real.mem_compactBox_iff.mpr fun i ↦ ⟨(hbox i).1.le, (hbox i).2.le⟩
    have hg0 : g₁ (inv_shift θ) = 0 := by
      by_contra hne
      have hg_pos : 0 < g₁ (inv_shift θ) := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hmem_pi : g₁ (inv_shift θ) ∈ pi_r :=
        ⟨hg_pos, hg_lt.trans_le (min_le_right _ _), inv_shift θ, huK, rfl⟩
      have hdist_lt : dist 0 (g₁ (inv_shift θ)) < δ_r := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hg_pos]
        exact hg_lt.trans_le (min_le_left _ _)
      exact not_lt_of_ge (hdisj _ hmem_pi) hdist_lt
    have hP_eq0 : |winfreePotential ν κ θ - winfreePotential ν κ θStar| = 0 := by
      have : (winfreePotential ν κ θ - winfreePotential ν κ θStar) ^ 2 = 0 := by
        simpa [g₁, hshift_inv] using hg0
      exact abs_eq_zero.mpr (sq_eq_zero_iff.mp this)
    rw [hP_eq0, Real.zero_rpow (by norm_num)]
    exact mul_nonneg zero_le_one (Real.sqrt_nonneg _)

end SharpenedLojasiewicz

end Papers.arxiv_2605_01695

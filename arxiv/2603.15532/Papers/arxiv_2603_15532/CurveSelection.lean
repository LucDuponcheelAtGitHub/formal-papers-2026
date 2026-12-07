module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.WeierstrassDistance
public import Papers.arxiv_2603_15532.SeparationTheorem

/-!
# Curve Selection, Separation Asymptotics, Puiseux Equation (10), and Theorem 3.1

Completes Section 2.1 (`\label{distant-sliding}`) and the Puiseux-arc core of Section 3
(`\label{Section3}`) of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz exponents
of real analytic sets in the real plane* (`arXiv:2603.15532v2`, lines 186–407), proved entirely
under standard Lean axioms:

1. **Lemma 2.3 specializations (`lemma_distant_sliding_part1_miniRegular`,
   `lemma_distant_sliding_part2_of_gt_psi`, `orderDist_eq_top_iff_mem`)**:
   - Exact mini-regular formulation of Lemma 2.3(i) assuming only the standing order hypothesis
     `1 ≤ puiseuxOrder ϕ`.
   - Verification that the first disjunct $\rho > \mathrm{ord}\,d(\psi, V_f)$ of Lemma 2.3(ii)
     (line 192) holds unconditionally.
2. **Separation asymptotics along convergent Puiseux arcs (`arc_separation_asymptotic`,
   `arc_separation_asymptotic_reflectY`)**:
   - Proves Equations (11) (`\label{lphi-separation}`) and lines 280–281 along any convergent real
     Puiseux arc $(x = \varphi(y), y = \pm y)$ of order $\ge 1$ outside $V_f \cap V_g$: there is a
     rational exponent $\ell(\phi) \ge 1$ with $d((\varphi(y), \pm y), V_f) +
     d((\varphi(y), \pm y), V_g) \asymp d((\varphi(y), \pm y), V_f \cap V_g)^{\ell(\phi)}$ as
     $y \to 0^+$.
3. **Puiseux Equation (10) and Theorem 3.1 (`hasSeparationLojasiewiczBound_iff_max`,
   `separation_theorem`, `puiseuxArcExps`, `separationLojasiewiczExp_eq_sSup_puiseux_arcs`)**:
   - Proves Theorem 3.1 (`\label{separation-theorem}`):
     $\mathscr{L}(V_f, V_g) = \max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$ and
     Equation (10) (`\label{Eqn10}`) over Puiseux arcs (the full real-analytic curve version is
     proved in `AnalyticCurveSelection.lean`).

## Main declarations

* `Papers.«arxiv-2603.15532».lemma_distant_sliding_part1_miniRegular`
* `Papers.«arxiv-2603.15532».lemma_distant_sliding_part2_of_gt_psi`
* `Papers.«arxiv-2603.15532».orderDist_eq_top_iff_mem`
* `Papers.«arxiv-2603.15532».arc_separation_asymptotic`
* `Papers.«arxiv-2603.15532».arc_separation_asymptotic_reflectY`
* `Papers.«arxiv-2603.15532».hasSeparationLojasiewiczBound_iff_max`
* `Papers.«arxiv-2603.15532».separation_theorem`
* `Papers.«arxiv-2603.15532».puiseuxArcExps`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp_eq_sSup_puiseux_arcs`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{subsection-key-lemmas}`
  (lines 186–196) and Section `\label{Section3}` (lines 271–407).
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Lemma 2.3 Specializations and Order-of-Distance Characterizations -/

/-- **Lemma 2.3(i) (`\label{distant-sliding}`, line 189)** under the paper's standing assumption
$\mathrm{ord}\,\phi \ge 1$ for a mini-regular germ $f$ vanishing at $(0, 0)$. -/
theorem lemma_distant_sliding_part1_miniRegular {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hϕ_not_root : substPuiseux f ϕ ≠ 0) :
    orderDist ϕ (realPuiseuxRoots f) ≤ (newtonEdgeSlope f ϕ m : WithTop ℚ) := by
  have hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  have h1 : 1 ≤ newtonEdgeSlope f ϕ m :=
    one_le_newtonEdgeSlope_of_one_le_order hf hf0 hϕ1 (fun hr ↦ hϕ_not_root hr.2)
  exact lemma_distant_sliding_part1 hf hf0 hϕ_pos hϕ_not_root
    (fun β hβ ↦ (mem_realPuiseuxRoots_iff hf).mp hβ) (Or.inr h1)

/-- **First disjunct of Lemma 2.3(ii) (`\label{distant-sliding}`, line 192)**:
if $\psi = \phi + c y^\rho + o(\rho)$ with $\mathrm{ord}\,o(\rho) > \rho$ satisfies the strict
inequality $\rho > \mathrm{ord}\,d(\psi, V_f)$, then $\mathrm{ord}\,d(\psi, V_f) =
\mathrm{ord}\,d(\phi, V_f)$ holds unconditionally. -/
theorem lemma_distant_sliding_part2_of_gt_psi {ϕ o_ρ : PuiseuxSeries}
    {realRoots : Finset PuiseuxSeries} {c : ℂ} {ρ : ℚ}
    (ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ)
    (hgt_psi :
      orderDist (ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ) realRoots < (ρ : WithTop ℚ)) :
    orderDist (ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ) realRoots =
      orderDist ϕ realRoots := by
  let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ
  let Δ := TauCeti.puiseuxField.single ℂ ρ c + o_ρ
  change orderDist ψ realRoots = orderDist ϕ realRoots
  have hΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder Δ := by
    refine le_trans (le_min ?_ ho_gt.le) (min_le_puiseuxOrder_add _ _)
    by_cases hc0 : c = 0
    · rw [coe_le_puiseuxOrder_iff]; intro r _; simp [hc0, puiseuxCoeff_single]
    · rw [puiseuxOrder_single ρ hc0]
  have hnegΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder (-Δ) := by
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hΔ_ge
  by_cases hne : realRoots.Nonempty
  · rw [orderDist_of_nonempty hne, orderDist_of_nonempty hne]
    refine Finset.sup'_congr hne rfl fun β hβ ↦ ?_
    have hψ_lt : puiseuxOrder (ψ - β) < (ρ : WithTop ℚ) := by
      have hle : puiseuxOrder (ψ - β) ≤ orderDist ψ realRoots := by
        rw [orderDist_of_nonempty hne]; exact Finset.le_sup' (fun γ ↦ puiseuxOrder (ψ - γ)) hβ
      exact hle.trans_lt hgt_psi
    have hsub : ϕ - β = (ψ - β) + (-Δ) := by dsimp only [ψ, Δ]; ring
    rw [hsub, puiseuxOrder_add_eq_left (hψ_lt.trans_le hnegΔ_ge)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderDist_empty, orderDist_empty]

/-- `orderDist ϕ R = ⊤` if and only if `ϕ ∈ R`. -/
@[simp]
theorem orderDist_eq_top_iff_mem {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries} :
    orderDist ϕ R = ⊤ ↔ ϕ ∈ R := by
  refine ⟨fun htop ↦ ?_, fun hmem ↦ ?_⟩
  · by_cases hne : R.Nonempty
    · rw [orderDist_of_nonempty hne] at htop
      obtain ⟨β, hβ, hβ_eq⟩ := Finset.exists_mem_eq_sup' hne (fun γ ↦ puiseuxOrder (ϕ - γ))
      have h0 : ϕ - β = 0 := puiseuxOrder_eq_top_iff.mp (hβ_eq.symm.trans htop)
      exact sub_eq_zero.mp h0 ▸ hβ
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderDist_empty] at htop
      exact absurd htop WithTop.coe_ne_top
  · rw [orderDist_of_nonempty ⟨ϕ, hmem⟩, eq_top_iff]
    exact (by rw [sub_self, puiseuxOrder_zero] : puiseuxOrder (ϕ - ϕ) = ⊤) ▸
      Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hmem

private theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ y : ℝ in 𝓝[>] 0, P y) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, P y := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun y hy ↦ hb ?_ hy.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2

private theorem exists_orderDist_eq_coe_of_notMem {ϕ : PuiseuxSeries}
    (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) {R : Finset PuiseuxSeries}
    (hnot : ϕ ∉ R) (hR1 : ∀ β ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder β) :
    ∃ d : ℚ, 1 ≤ d ∧ orderDist ϕ R = (d : WithTop ℚ) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (orderDist_eq_top_iff_mem.not.mpr hnot)
  exact ⟨d, one_le_of_orderDist_eq_coe hϕ1 hR1 hd.symm, hd.symm⟩

private theorem arcSeparationExp_eq_div_of_notMem {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hnot_h : ϕ ∉ (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) :
    ∃ dh q_num : ℚ, 1 ≤ dh ∧ dh ≤ q_num ∧
      orderDist ϕ (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) =
        (dh : WithTop ℚ) ∧
      min (orderDist ϕ (realPuiseuxRoots f)) (orderDist ϕ (realPuiseuxRoots g)) =
        (q_num : WithTop ℚ) ∧
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) = q_num / dh := by
  classical
  let R_f := realPuiseuxRoots f
  let R_g := realPuiseuxRoots g
  let R_h := R_f ∩ R_g
  have hRf1 : ∀ β ∈ R_f, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun _ hβ ↦
    one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ
  have hRg1 : ∀ β ∈ R_g, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun _ hβ ↦
    one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hβ
  have hRh1 : ∀ β ∈ R_h, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun β hβ ↦
    hRf1 β (Finset.inter_subset_left hβ)
  obtain ⟨dh, hdh1, hdh⟩ := exists_orderDist_eq_coe_of_notMem hϕ1 hnot_h hRh1
  have hdh_pos : 0 < dh := zero_lt_one.trans_le hdh1
  have hle_f : (dh : WithTop ℚ) ≤ orderDist ϕ R_f :=
    hdh ▸ orderDist_le_of_subset hϕ1 Finset.inter_subset_left hRf1
  have hle_g : (dh : WithTop ℚ) ≤ orderDist ϕ R_g :=
    hdh ▸ orderDist_le_of_subset hϕ1 Finset.inter_subset_right hRg1
  by_cases hmem_f : ϕ ∈ R_f
  · have hnot_g : ϕ ∉ R_g := fun hmem_g ↦ hnot_h (Finset.mem_inter.mpr ⟨hmem_f, hmem_g⟩)
    obtain ⟨dg, _, hdg⟩ := exists_orderDist_eq_coe_of_notMem hϕ1 hnot_g hRg1
    have hdh_le_dg : dh ≤ dg := WithTop.coe_le_coe.mp (hdg ▸ hle_g)
    have hmin : min (orderDist ϕ R_f) (orderDist ϕ R_g) = (dg : WithTop ℚ) := by
      rw [orderDist_eq_top_iff_mem.mpr hmem_f, hdg, min_top_left]
    refine ⟨dh, dg, hdh1, hdh_le_dg, hdh, hmin, ?_⟩
    dsimp only [R_f, R_g, R_h] at hmin hdh
    simp only [arcSeparationExp_def, hmin, hdh, hdh_pos.ne', ↓reduceIte]
  · obtain ⟨df, _, hdf⟩ := exists_orderDist_eq_coe_of_notMem hϕ1 hmem_f hRf1
    by_cases hmem_g : ϕ ∈ R_g
    · have hdh_le_df : dh ≤ df := WithTop.coe_le_coe.mp (hdf ▸ hle_f)
      have hmin : min (orderDist ϕ R_f) (orderDist ϕ R_g) = (df : WithTop ℚ) := by
        rw [hdf, orderDist_eq_top_iff_mem.mpr hmem_g, min_top_right]
      refine ⟨dh, df, hdh1, hdh_le_df, hdh, hmin, ?_⟩
      dsimp only [R_f, R_g, R_h] at hmin hdh
      simp only [arcSeparationExp_def, hmin, hdh, hdh_pos.ne', ↓reduceIte]
    · obtain ⟨dg, _, hdg⟩ := exists_orderDist_eq_coe_of_notMem hϕ1 hmem_g hRg1
      have hdh_le_min : dh ≤ min df dg := le_min
        (WithTop.coe_le_coe.mp (hdf ▸ hle_f)) (WithTop.coe_le_coe.mp (hdg ▸ hle_g))
      have hmin : min (orderDist ϕ R_f) (orderDist ϕ R_g) = ((min df dg : ℚ) : WithTop ℚ) := by
        rw [hdf, hdg, WithTop.coe_min]
      refine ⟨dh, min df dg, hdh1, hdh_le_min, hdh, hmin,
        arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne'⟩

/-! ### 2. Distance Asymptotics Along Puiseux and Analytic Curves -/

private theorem exists_setDist_eq_zero_of_mem_realPuiseuxRoots {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    (hmem : toPuiseuxOfConv φ hφ ∈ realPuiseuxRoots f) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, setDist (φ y, y) (zeroLocus2D f) = 0 := by
  obtain ⟨β_eval, δ₀, _, hδ₀, _, hconv, _, _, _, hbox, _⟩ :=
    exists_miniRegular_weierstrass_box hf hf0
  obtain ⟨hγ_puis, hγ_conv⟩ := hconv (toPuiseuxOfConv φ hφ) hmem
  have hev_eq : φ =ᶠ[𝓝[>] 0] β_eval (toPuiseuxOfConv φ hφ) :=
    (toPuiseuxOfConv_eq_iff hφ hγ_puis).mp hγ_conv.symm
  obtain ⟨δ_eq, hδ_eq, heq_on⟩ := exists_Ioo_of_eventually_nhdsGT hev_eq
  obtain ⟨M, δ_lin, hM, hδ_lin, hlin⟩ :=
    (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ).exists_abs_le_linear hord1
  let δ : ℝ := min (min δ₀ δ_eq) (min δ_lin (δ₀ / (M + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ_eq) (lt_min hδ_lin (div_pos hδ₀ (by linarith)))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hy_δ₀ : y < δ₀ := hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy_eq : y < δ_eq := hy.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy_lin : y < δ_lin := hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy_div : y < δ₀ / (M + 1) := hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hM_lt : (M + 1) * y < δ₀ := (lt_div_iff₀' (by linarith : (0 : ℝ) < M + 1)).mp hy_div
  have hφ_abs : |φ y| < δ₀ := by have := hlin y ⟨hy.1, hy_lin⟩; nlinarith [hy.1]
  exact setDist_eq_zero_of_mem
    ((hbox (φ y) y hφ_abs hy.1 hy_δ₀).mpr ⟨_, hmem, heq_on y ⟨hy.1, hy_eq⟩⟩)

private theorem exists_sum_setDist_asymptotic_puiseux {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    {q_num : ℚ}
    (hmin : min (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f))
      (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots g)) = (q_num : WithTop ℚ)) :
    ∃ A₁ A₂ δ : ℝ, 0 < A₁ ∧ A₁ ≤ A₂ ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ,
        A₁ * y ^ (q_num : ℝ) ≤ setDist (φ y, y) (zeroLocus2D f) +
          setDist (φ y, y) (zeroLocus2D g) ∧
        setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) ≤
          A₂ * y ^ (q_num : ℝ) := by
  let ϕ := toPuiseuxOfConv φ hφ
  by_cases hf_mem : ϕ ∈ realPuiseuxRoots f
  · have hg_not : ϕ ∉ realPuiseuxRoots g := by
      intro hg_mem
      rw [orderDist_eq_top_iff_mem.mpr hf_mem, orderDist_eq_top_iff_mem.mpr hg_mem,
        min_self] at hmin
      exact WithTop.top_ne_coe hmin
    have hdg : orderDist ϕ (realPuiseuxRoots g) = (q_num : WithTop ℚ) := by
      rwa [orderDist_eq_top_iff_mem.mpr hf_mem, min_top_left] at hmin
    obtain ⟨δ₀, hδ₀, hzero⟩ := exists_setDist_eq_zero_of_mem_realPuiseuxRoots hf hf0 hφ hord1 hf_mem
    obtain ⟨A₁, A₂, δ₁, hA₁, hA₁₂, hδ₁, hb⟩ := lemma_distance_miniRegular hg hg0 hφ hord1 hdg
    refine ⟨A₁, A₂, min δ₀ δ₁, hA₁, hA₁₂, lt_min hδ₀ hδ₁, fun y hy ↦ ?_⟩
    rw [hzero y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, zero_add]
    exact hb y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  · by_cases hg_mem : ϕ ∈ realPuiseuxRoots g
    · have hdf : orderDist ϕ (realPuiseuxRoots f) = (q_num : WithTop ℚ) := by
        rwa [orderDist_eq_top_iff_mem.mpr hg_mem, min_top_right] at hmin
      obtain ⟨δ₀, hδ₀, hzero⟩ :=
        exists_setDist_eq_zero_of_mem_realPuiseuxRoots hg hg0 hφ hord1 hg_mem
      obtain ⟨A₁, A₂, δ₁, hA₁, hA₁₂, hδ₁, hb⟩ := lemma_distance_miniRegular hf hf0 hφ hord1 hdf
      refine ⟨A₁, A₂, min δ₀ δ₁, hA₁, hA₁₂, lt_min hδ₀ hδ₁, fun y hy ↦ ?_⟩
      rw [hzero y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, add_zero]
      exact hb y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
    · obtain ⟨df, _, hdf⟩ := exists_orderDist_eq_coe_of_notMem hord1 hf_mem
        (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ)
      obtain ⟨dg, _, hdg⟩ := exists_orderDist_eq_coe_of_notMem hord1 hg_mem
        (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hβ)
      have hq_eq : q_num = min df dg := by
        rw [hdf, hdg, ← WithTop.coe_min] at hmin; exact (WithTop.coe_inj.mp hmin).symm
      obtain ⟨af₁, af₂, δ_f, haf₁, haf₁₂, hδ_f, hbf⟩ :=
        lemma_distance_miniRegular hf hf0 hφ hord1 hdf
      obtain ⟨ag₁, ag₂, δ_g, hag₁, hag₁₂, hδ_g, hbg⟩ :=
        lemma_distance_miniRegular hg hg0 hφ hord1 hdg
      have haf₂ : 0 < af₂ := haf₁.trans_le haf₁₂
      have hag₂ : 0 < ag₂ := hag₁.trans_le hag₁₂
      let A₁ : ℝ := min af₁ ag₁
      let A₂ : ℝ := af₂ + ag₂
      have hA₁ : 0 < A₁ := lt_min haf₁ hag₁
      have hA₁₂ : A₁ ≤ A₂ := by
        rcases le_total df dg with hfg | hgf
        · exact (min_le_left _ _).trans (haf₁₂.trans (le_add_of_nonneg_right hag₂.le))
        · exact (min_le_right _ _).trans (hag₁₂.trans (le_add_of_nonneg_left haf₂.le))
      refine ⟨A₁, A₂, min (min δ_f δ_g) 1, hA₁, hA₁₂, lt_min (lt_min hδ_f hδ_g) zero_lt_one,
        fun y hy ↦ ?_⟩
      have hy_f : y ∈ Ioo 0 δ_f :=
        ⟨hy.1, hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hy_g : y ∈ Ioo 0 δ_g :=
        ⟨hy.1, hy.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hy1 : y ≤ 1 := (hy.2.trans_le (min_le_right _ _)).le
      have hy_f_rpow : y ^ (df : ℝ) ≤ y ^ (q_num : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hy.1 hy1 (by exact_mod_cast hq_eq ▸ min_le_left df dg)
      have hy_g_rpow : y ^ (dg : ℝ) ≤ y ^ (q_num : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hy.1 hy1 (by exact_mod_cast hq_eq ▸ min_le_right df dg)
      refine ⟨?_, ?_⟩
      · rcases le_total df dg with hfg | hgf
        · have hq_df : q_num = df := hq_eq.trans (min_eq_left hfg)
          calc A₁ * y ^ (q_num : ℝ) ≤ af₁ * y ^ (df : ℝ) := by
                rw [hq_df]
                exact mul_le_mul_of_nonneg_right (min_le_left af₁ ag₁)
                  (Real.rpow_pos_of_pos hy.1 (df : ℝ)).le
            _ ≤ setDist (φ y, y) (zeroLocus2D f) := (hbf y hy_f).1
            _ ≤ setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) :=
                le_add_of_nonneg_right (setDist_nonneg _ _)
        · have hq_dg : q_num = dg := hq_eq.trans (min_eq_right hgf)
          calc A₁ * y ^ (q_num : ℝ) ≤ ag₁ * y ^ (dg : ℝ) := by
                rw [hq_dg]
                exact mul_le_mul_of_nonneg_right (min_le_right af₁ ag₁)
                  (Real.rpow_pos_of_pos hy.1 (dg : ℝ)).le
            _ ≤ setDist (φ y, y) (zeroLocus2D g) := (hbg y hy_g).1
            _ ≤ setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) :=
                le_add_of_nonneg_left (setDist_nonneg _ _)
      · calc setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g)
            ≤ af₂ * y ^ (df : ℝ) + ag₂ * y ^ (dg : ℝ) :=
              add_le_add (hbf y hy_f).2 (hbg y hy_g).2
          _ ≤ af₂ * y ^ (q_num : ℝ) + ag₂ * y ^ (q_num : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hy_f_rpow haf₂.le)
                (mul_le_mul_of_nonneg_left hy_g_rpow hag₂.le)
          _ = A₂ * y ^ (q_num : ℝ) := by dsimp only [A₂]; ring

/-- **Equation (11) and lines 280–281 (`\label{lphi-separation}`)**: along any convergent real
Puiseux arc `φ` of order at least `1` whose formal series `ϕ := toPuiseuxOfConv φ hφ` does not
belong to `realPuiseuxRoots f ∩ realPuiseuxRoots g`, we have $1 \le \ell(\phi)$ and
$d((\varphi(y), y), V_f) + d((\varphi(y), y), V_g) \asymp d((\varphi(y), y), V_f \cap
V_g)^{\ell(\phi)}$ as $y \to 0^+$. -/
theorem arc_separation_asymptotic {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    (hnot : toPuiseuxOfConv φ hφ ∉
      ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : Finset PuiseuxSeries)) :
    let ℓ := arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)
    1 ≤ ℓ ∧
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ y ∈ Ioo 0 δ,
          C₁ * setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) ≤
            setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) ∧
          setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) ≤
            C₂ * setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) := by
  classical
  intro ℓ
  obtain ⟨dh, q_num, hdh1, hle_q, hdh, hmin, hℓ_eq⟩ :=
    arcSeparationExp_eq_div_of_notMem hf hg hord1 hnot
  have hdh_pos : (0 : ℚ) < dh := zero_lt_one.trans_le hdh1
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; rw [hℓ_eq]; exact (one_le_div hdh_pos).mpr hle_q
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hℓ1)
  obtain ⟨B₁, B₂, δ_h, hB₁, hB₁₂, hδ_h, hb_h⟩ :=
    lemma_distance_inter_miniRegular hf hg hf0 hg0 hφ hord1 hdh
  obtain ⟨A₁, A₂, δ_fg, hA₁, hA₁₂, hδ_fg, hb_fg⟩ :=
    exists_sum_setDist_asymptotic_puiseux hf hg hf0 hg0 hφ hord1 hmin
  have hB₂ : 0 < B₂ := hB₁.trans_le hB₁₂
  let C₁ : ℝ := A₁ / B₂ ^ (ℓ : ℝ)
  let C₂ : ℝ := A₂ / B₁ ^ (ℓ : ℝ)
  have hC₁ : 0 < C₁ := div_pos hA₁ (Real.rpow_pos_of_pos hB₂ _)
  have hB_pow : B₁ ^ (ℓ : ℝ) ≤ B₂ ^ (ℓ : ℝ) := Real.rpow_le_rpow hB₁.le hB₁₂ hℓ_pos.le
  have hC₁₂ : C₁ ≤ C₂ :=
    div_le_div₀ (hA₁.trans_le hA₁₂).le hA₁₂ (Real.rpow_pos_of_pos hB₁ _) hB_pow
  have hq_exp : (dh : ℝ) * (ℓ : ℝ) = (q_num : ℝ) := by
    have hℓ_r : (ℓ : ℝ) = (q_num : ℝ) / (dh : ℝ) := by
      dsimp only [ℓ]; rw [hℓ_eq, Rat.cast_div]
    rw [hℓ_r, mul_div_cancel₀ _ (by exact_mod_cast hdh_pos.ne')]
  refine ⟨hℓ1, C₁, C₂, min δ_h δ_fg, hC₁, hC₁₂, lt_min hδ_h hδ_fg, fun y hy ↦ ?_⟩
  have hy_h : y ∈ Ioo 0 δ_h := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hy_fg : y ∈ Ioo 0 δ_fg := ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  have hrpow_lo : B₁ ^ (ℓ : ℝ) * y ^ (q_num : ℝ) ≤
      setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) := by
    calc B₁ ^ (ℓ : ℝ) * y ^ (q_num : ℝ)
        = B₁ ^ (ℓ : ℝ) * (y ^ (dh : ℝ)) ^ (ℓ : ℝ) := by rw [← Real.rpow_mul hy.1.le, hq_exp]
      _ = (B₁ * y ^ (dh : ℝ)) ^ (ℓ : ℝ) :=
          (Real.mul_rpow hB₁.le (Real.rpow_nonneg hy.1.le _)).symm
      _ ≤ setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hB₁.le (Real.rpow_nonneg hy.1.le _))
            (hb_h y hy_h).1 hℓ_pos.le
  have hrpow_hi : setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) ≤
      B₂ ^ (ℓ : ℝ) * y ^ (q_num : ℝ) := by
    calc setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ)
        ≤ (B₂ * y ^ (dh : ℝ)) ^ (ℓ : ℝ) :=
          Real.rpow_le_rpow (setDist_nonneg _ _) (hb_h y hy_h).2 hℓ_pos.le
      _ = B₂ ^ (ℓ : ℝ) * (y ^ (dh : ℝ)) ^ (ℓ : ℝ) :=
          Real.mul_rpow hB₂.le (Real.rpow_nonneg hy.1.le _)
      _ = B₂ ^ (ℓ : ℝ) * y ^ (q_num : ℝ) := by rw [← Real.rpow_mul hy.1.le, hq_exp]
  refine ⟨?_, ?_⟩
  · calc C₁ * setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ)
        ≤ C₁ * (B₂ ^ (ℓ : ℝ) * y ^ (q_num : ℝ)) := mul_le_mul_of_nonneg_left hrpow_hi hC₁.le
      _ = A₁ * y ^ (q_num : ℝ) := by
          dsimp only [C₁]; rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB₂ _).ne']
      _ ≤ setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) :=
          (hb_fg y hy_fg).1
  · calc setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g)
        ≤ A₂ * y ^ (q_num : ℝ) := (hb_fg y hy_fg).2
      _ = C₂ * (B₁ ^ (ℓ : ℝ) * y ^ (q_num : ℝ)) := by
          dsimp only [C₂]; rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB₁ _).ne']
      _ ≤ C₂ * setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_lo (hC₁.trans_le hC₁₂).le

private theorem dist_euclidPt_refl (p q : ℝ × ℝ) :
    dist (euclidPt (p.1, -p.2)) (euclidPt (q.1, -q.2)) = dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, euclidPt_dist]; congr 1; ring

private theorem setDist_reflY_eq (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist (p.1, -p.2) ((fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' X) = setDist p X := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
  have hinv : ∀ q : ℝ × ℝ, σ (σ q) = q := fun q ↦ by simp [σ]
  by_cases hX : X.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hX
    have hpre : (σ ⁻¹' X).Nonempty := ⟨σ q₀, by simpa [hinv] using hq₀⟩
    apply le_antisymm
    · refine le_setDist_of_forall_mem ⟨q₀, hq₀⟩ fun q hq ↦ ?_
      calc setDist (σ p) (σ ⁻¹' X) ≤ dist (euclidPt (σ p)) (euclidPt (σ q)) :=
            setDist_le_dist_of_mem (by simpa [hinv] using hq)
        _ = dist (euclidPt p) (euclidPt q) := dist_euclidPt_refl p q
    · refine le_setDist_of_forall_mem hpre fun q hq ↦ ?_
      calc setDist p X ≤ dist (euclidPt p) (euclidPt (σ q)) := setDist_le_dist_of_mem hq
        _ = dist (euclidPt (σ p)) (euclidPt q) := by
            conv_rhs => rw [← hinv q]
            exact (dist_euclidPt_refl p (σ q)).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hX; subst hX; simp

private theorem zeroLocus2D_reflectY (f : ℝ → ℝ → ℝ) :
    zeroLocus2D (reflectY f) = (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' zeroLocus2D f := by
  ext ⟨x, y⟩
  change reflectY f x y = 0 ↔ f x (-y) = 0
  rw [reflectY_apply]

/-- Negative-half-plane counterpart of `arc_separation_asymptotic`: along $(x = \varphi(y),
y = -y)$ for $y \to 0^+$. -/
theorem arc_separation_asymptotic_reflectY {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    (hnot : toPuiseuxOfConv φ hφ ∉
      ((by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
        Finset PuiseuxSeries)) :
    let ℓ := arcSeparationExp (toPuiseuxOfConv φ hφ)
      (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
      (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g))
    1 ≤ ℓ ∧
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ y ∈ Ioo 0 δ,
          C₁ * setDist (φ y, -y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) ≤
            setDist (φ y, -y) (zeroLocus2D f) + setDist (φ y, -y) (zeroLocus2D g) ∧
          setDist (φ y, -y) (zeroLocus2D f) + setDist (φ y, -y) (zeroLocus2D g) ≤
            C₂ * setDist (φ y, -y) (zeroLocus2D f ∩ zeroLocus2D g) ^ (ℓ : ℝ) := by
  intro ℓ
  obtain ⟨h1, C₁, C₂, δ, hC₁, hC₁₂, hδ, hb⟩ :=
    arc_separation_asymptotic hf.reflectY hg.reflectY (by simp [hf0]) (by simp [hg0]) hφ hord1 hnot
  refine ⟨h1, C₁, C₂, δ, hC₁, hC₁₂, hδ, fun y hy ↦ ?_⟩
  have hZf := zeroLocus2D_reflectY f
  have hZg := zeroLocus2D_reflectY g
  have hZfg : zeroLocus2D (reflectY f) ∩ zeroLocus2D (reflectY g) =
      (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' (zeroLocus2D f ∩ zeroLocus2D g) := by
    rw [hZf, hZg]; rfl
  have hby := hb y hy
  have hpt : ((φ y, -y).1, -(φ y, -y).2) = (φ y, y) := by simp
  rwa [hZfg, hZf, hZg, ← hpt, setDist_reflY_eq (φ y, -y), setDist_reflY_eq (φ y, -y),
    setDist_reflY_eq (φ y, -y)] at hby

/-! ### 3. Main Separation Theorem (Theorem 3.1) and Equation (10) -/

/-- Equivalence between `HasSeparationLojasiewiczBound` and the Puiseux separation formula
$\max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\} \le \beta$. -/
theorem hasSeparationLojasiewiczBound_iff_max {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) (β : ℝ) :
    HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β ↔
      ((max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) : ℚ) : ℝ) ≤ β := by
  classical
  have h_arc_le : ∀ {u v : ℝ → ℝ → ℝ} {mu mv : ℕ}
      (hu : IsMiniRegularInX u mu) (hv : IsMiniRegularInX v mv)
      (hu0 : u 0 0 = 0) (hv0 : v 0 0 = 0),
      HasSeparationLojasiewiczBound (zeroLocus2D u) (zeroLocus2D v) β →
      ∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
        (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) →
        toPuiseuxOfConv φ hφ ∉ realPuiseuxRoots u ∩ realPuiseuxRoots v →
        (arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots u) (realPuiseuxRoots v)
          (realPuiseuxRoots u ∩ realPuiseuxRoots v) : ℝ) ≤ β := by
    intro u v mu mv hu hv hu0 hv0 hsep φ hφ hord1 hnot
    obtain ⟨dh, q_num, _, _, hdh, hmin, hℓ⟩ := arcSeparationExp_eq_div_of_notMem hu hv hord1 hnot
    rw [hℓ]
    have hrat := puiseux_ratio_le_of_hasSeparationLojasiewiczBound hu hv hu0 hv0 hsep hφ hord1 hdh
    rcases eq_or_ne (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots u)) ⊤ with htu | hfu
    · have hnot_v : toPuiseuxOfConv φ hφ ∉ realPuiseuxRoots v := fun hv_mem ↦ hnot
        (Finset.mem_inter.mpr ⟨orderDist_eq_top_iff_mem.mp htu, hv_mem⟩)
      obtain ⟨dv, _, hdv⟩ := exists_orderDist_eq_coe_of_notMem hord1 hnot_v
        (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hv hβ)
      have hq_dv : q_num = dv := WithTop.coe_inj.mp (by rw [← hmin, htu, hdv, min_top_left])
      exact hq_dv ▸ hrat.2.1 dv htu hdv
    · obtain ⟨du, _, hdu⟩ := exists_orderDist_eq_coe_of_notMem hord1
        (orderDist_eq_top_iff_mem.not.mp hfu)
        (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hu hβ)
      rcases eq_or_ne (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots v)) ⊤ with htv | hfv
      · have hq_du : q_num = du := WithTop.coe_inj.mp (by rw [← hmin, hdu, htv, min_top_right])
        exact hq_du ▸ hrat.2.2 du hdu htv
      · obtain ⟨dv, _, hdv⟩ := exists_orderDist_eq_coe_of_notMem hord1
          (orderDist_eq_top_iff_mem.not.mp hfv)
          (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hv hβ)
        have hq_min : q_num = min du dv :=
          WithTop.coe_inj.mp (by rw [← hmin, hdu, hdv, WithTop.coe_min])
        exact hq_min ▸ hrat.1 du dv hdu hdv
  have hmax := puiseuxSeparationExp_eq_max hf hg hf0 hg0
  constructor
  · intro hsep
    have hsep_neg : HasSeparationLojasiewiczBound
        (zeroLocus2D (reflectY f)) (zeroLocus2D (reflectY g)) β := by
      rw [zeroLocus2D_reflectY f, zeroLocus2D_reflectY g]
      exact (hasSeparationLojasiewiczBound_comp_neg_snd_iff
        (zeroLocus2D f) (zeroLocus2D g) β).mpr hsep
    exact hmax.2.2.2 β
      (fun φ hφ hord1 hnot ↦ h_arc_le hf hg hf0 hg0 hsep φ hφ hord1 hnot)
      (fun φ hφ hord1 hnot ↦ h_arc_le hf.reflectY hg.reflectY
        (by simp [hf0]) (by simp [hg0]) hsep_neg φ hφ hord1 hnot)
  · intro hle
    have h1β : 1 ≤ β := le_trans (by exact_mod_cast hmax.1) hle
    refine hasSeparationLojasiewiczBound_of_root_ratios hf hg hf0 hg0 h1β ?_ ?_
    · intro ϕ hϕ_f hϕ_not_g dg dh hdg hdh
      have hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ :=
        one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hϕ_f
      have hϕ_real : IsRealPuiseux ϕ := (mem_realPuiseuxRoots_iff_mem_and f ϕ).mp hϕ_f |>.2
      have hdh_pos : 0 < dh := zero_lt_one.trans_le
        (one_le_of_orderDist_eq_coe hϕ1
          (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf
            (Finset.inter_subset_left hβ)) hdh)
      have hell_div : arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
          (realPuiseuxRoots f ∩ realPuiseuxRoots g) = dg / dh := by
        have hmin : min (orderDist ϕ (realPuiseuxRoots f)) (orderDist ϕ (realPuiseuxRoots g)) =
            (dg : WithTop ℚ) := by
          rw [orderDist_eq_top_iff_mem.mpr hϕ_f, hdg, min_top_left]
        simp only [arcSeparationExp_def, hmin, hdh, hdh_pos.ne', ↓reduceIte]
      have hell_le : ((dg / dh : ℚ) : ℝ) ≤
          ((max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) : ℚ) : ℝ) := by
        exact_mod_cast hell_div ▸ hmax.2.1 ϕ hϕ1 hϕ_real
      exact hell_le.trans hle
    · intro ϕ hϕ_f hϕ_not_g dg dh hdg hdh
      rw [← reflectY_def f] at hϕ_f
      rw [← reflectY_def g] at hϕ_not_g hdg
      dsimp only at hdh
      rw [← reflectY_def f, ← reflectY_def g] at hdh
      have hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ :=
        one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf.reflectY hϕ_f
      have hϕ_real : IsRealPuiseux ϕ :=
        (mem_realPuiseuxRoots_iff_mem_and (reflectY f) ϕ).mp hϕ_f |>.2
      have hdh_pos : 0 < dh := zero_lt_one.trans_le
        (one_le_of_orderDist_eq_coe hϕ1
          (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf.reflectY
            (Finset.inter_subset_left hβ)) hdh)
      have hell_div : arcSeparationExp ϕ (realPuiseuxRoots (reflectY f))
          (realPuiseuxRoots (reflectY g))
          (realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) = dg / dh := by
        have hmin : min (orderDist ϕ (realPuiseuxRoots (reflectY f)))
            (orderDist ϕ (realPuiseuxRoots (reflectY g))) = (dg : WithTop ℚ) := by
          rw [orderDist_eq_top_iff_mem.mpr hϕ_f, hdg, min_top_left]
        simp only [arcSeparationExp_def, hmin, hdh, hdh_pos.ne', ↓reduceIte]
      have hell_le : ((dg / dh : ℚ) : ℝ) ≤
          ((max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) : ℚ) : ℝ) := by
        exact_mod_cast hell_div ▸ hmax.2.2.1 ϕ hϕ1 hϕ_real
      exact hell_le.trans hle

/-- **Theorem 3.1 (`\label{separation-theorem}`, lines 297–300)**:
for mini-regular real analytic germs $f, g : (\mathbb{R}^2, 0) \to (\mathbb{R}, 0)$,
$\mathscr{L}(V_f, V_g) = \max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$. -/
theorem separation_theorem {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) =
      max (separationLojasiewiczPlus f g : ℝ) (separationLojasiewiczMinus f g : ℝ) := by
  rw [← Rat.cast_max]
  exact separationLojasiewiczExp_eq_of_iff (hasSeparationLojasiewiczBound_iff_max hf hg hf0 hg0)

/-- The set of rational arc separation exponents $\ell(\phi)$ attained along convergent real
Puiseux branches $(x = \phi(y), y = \pm y)$ of order at least `1` avoiding the common real root
locus. -/
def puiseuxArcExps (f g : ℝ → ℝ → ℝ) : Set ℝ :=
  {ℓ : ℝ |
    (∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
      (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) ∧
      toPuiseuxOfConv φ hφ ∉
        ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :
          Finset PuiseuxSeries) ∧
      ℓ = (arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : ℝ)) ∨
    (∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
      (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) ∧
      toPuiseuxOfConv φ hφ ∉
        ((by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
          Finset PuiseuxSeries) ∧
      ℓ = (arcSeparationExp (toPuiseuxOfConv φ hφ)
        (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
        (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
        ℝ))}

theorem puiseuxArcExps_def (f g : ℝ → ℝ → ℝ) :
    puiseuxArcExps f g =
      {ℓ : ℝ |
        (∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
          (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) ∧
          toPuiseuxOfConv φ hφ ∉
            ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :
              Finset PuiseuxSeries) ∧
          ℓ = (arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) (realPuiseuxRoots g)
            (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : ℝ)) ∨
        (∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
          (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) ∧
          toPuiseuxOfConv φ hφ ∉
            ((by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
              Finset PuiseuxSeries) ∧
          ℓ = (arcSeparationExp (toPuiseuxOfConv φ hφ)
            (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
            (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
            ℝ))} := by rfl

/-- **Equation (10) (`\label{Eqn10}`, lines 283–286)** over convergent real Puiseux arcs:
the supremum of $\ell(\phi)$ over $+y$ and $-y$ convergent Puiseux branches equals
$\mathscr{L}(V_f, V_g)$. -/
theorem separationLojasiewiczExp_eq_sSup_puiseux_arcs {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    (puiseuxArcExps f g).Nonempty ∧
      BddAbove (puiseuxArcExps f g) ∧
      separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = sSup (puiseuxArcExps f g) := by
  classical
  have hmax := puiseuxSeparationExp_eq_max hf hg hf0 hg0
  let L : ℚ := max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g)
  have hne : (puiseuxArcExps f g).Nonempty := by
    let ψ : PuiseuxSeries := rhoApprox 0 1 1
    have hψ_real : IsRealPuiseux ψ :=
      isRealPuiseux_rhoApprox_iff.mpr fun q ↦ by simp [puiseuxCoeff_truncLt]
    obtain ⟨φ, hφ, hφ_eq⟩ := exists_conv_of_isRealPuiseux_rhoApprox hψ_real
    have hψ_eq : ψ = TauCeti.puiseuxField.single ℂ 1 1 := by
      ext q; simp [ψ, rhoApprox_def, puiseuxCoeff_truncLt]
    by_cases hnot : toPuiseuxOfConv φ hφ ∉ realPuiseuxRoots f ∩ realPuiseuxRoots g
    · refine ⟨_, Or.inl ⟨φ, hφ, ?_, hnot, rfl⟩⟩
      rw [hφ_eq]; change (1 : WithTop ℚ) ≤ puiseuxOrder ψ
      rw [hψ_eq, puiseuxOrder_single 1 one_ne_zero]; exact le_rfl
    · push Not at hnot
      let bad : Finset ℝ := insert 0
        ((realPuiseuxRoots f ∪ realPuiseuxRoots g).image fun δ ↦ (puiseuxCoeff δ 1).re)
      obtain ⟨c₁, hc₁⟩ := Infinite.exists_notMem_finset bad
      have hc₁_0 : c₁ ≠ 0 := fun h0 ↦ hc₁ (by simp [bad, h0])
      let ψ₁ := rhoApprox 0 1 c₁
      have hψ₁_real : IsRealPuiseux ψ₁ :=
        isRealPuiseux_rhoApprox_iff.mpr fun q ↦ by simp [puiseuxCoeff_truncLt]
      obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := exists_conv_of_isRealPuiseux_rhoApprox hψ₁_real
      have hψ₁_eq : ψ₁ = TauCeti.puiseuxField.single ℂ 1 (c₁ : ℂ) := by
        ext q; simp [ψ₁, rhoApprox_def, puiseuxCoeff_truncLt]
      have hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ₁ hφ₁) := by
        rw [hφ₁_eq]; change (1 : WithTop ℚ) ≤ puiseuxOrder ψ₁
        rw [hψ₁_eq, puiseuxOrder_single 1 (Complex.ofReal_ne_zero.mpr hc₁_0)]; exact le_rfl
      have hnot₁ : toPuiseuxOfConv φ₁ hφ₁ ∉ realPuiseuxRoots f ∩ realPuiseuxRoots g := by
        intro hmem; apply hc₁; rw [Finset.mem_insert]; refine Or.inr (Finset.mem_image.mpr ?_)
        refine ⟨toPuiseuxOfConv φ₁ hφ₁, Finset.mem_union_left _ (Finset.inter_subset_left hmem), ?_⟩
        rw [hφ₁_eq]; change (puiseuxCoeff ψ₁ 1).re = c₁
        rw [hψ₁_eq, puiseuxCoeff_single, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
          Complex.ofReal_re]
      exact ⟨_, Or.inl ⟨φ₁, hφ₁, hord1, hnot₁, rfl⟩⟩
  have hle_L : ∀ ℓ ∈ puiseuxArcExps f g, ℓ ≤ (L : ℝ) := by
    rintro ℓ (⟨φ, hφ, hord1, _, rfl⟩ | ⟨φ, hφ, hord1, _, rfl⟩)
    · exact_mod_cast hmax.2.1 _ hord1 (isRealPuiseux_toPuiseuxOfConv φ hφ)
    · exact_mod_cast hmax.2.2.1 _ hord1 (isRealPuiseux_toPuiseuxOfConv φ hφ)
  have hbdd : BddAbove (puiseuxArcExps f g) := ⟨(L : ℝ), hle_L⟩
  have hsup_eq : sSup (puiseuxArcExps f g) = (L : ℝ) := by
    apply le_antisymm
    · exact csSup_le hne hle_L
    · refine hmax.2.2.2 (sSup (puiseuxArcExps f g)) ?_ ?_
      · intro φ hφ hord1 hnot
        exact le_csSup hbdd (Or.inl ⟨φ, hφ, hord1, hnot, rfl⟩)
      · intro φ hφ hord1 hnot
        exact le_csSup hbdd (Or.inr ⟨φ, hφ, hord1, hnot, rfl⟩)
  rw [separation_theorem hf hg hf0 hg0, ← Rat.cast_max]
  exact ⟨hne, hbdd, hsup_eq.symm⟩

end Papers.arxiv_2603_15532

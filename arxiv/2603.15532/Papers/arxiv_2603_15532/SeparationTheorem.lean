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

public import Papers.arxiv_2603_15532.SeparationFormula

/-!
# Main Puiseux Separation Łojasiewicz Exponent Theorem

Formalizes the Newton-sliding monotonicity claims, greedy sliding contradiction argument, and
canonical Puiseux-arc sharpness theorem for the separation Łojasiewicz exponent from Section 3 of
Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real analytic sets
in the real plane* (`arXiv:2603.15532v2`), proved under standard Lean axioms:

1. **Monotonicity and step-preservation along Newton sliding**:
   - `claim4_arcSeparationExp_step_ge`: $\ell(\tilde{\phi}) \ge \ell(\phi)$ along a single real
     Newton sliding step $\tilde{\phi}(y) = \phi(y) + c_0 y^{\tan\theta_{F_1}}$ when
     $\tan\theta_{F_1} = \tan\theta_{G_1}$ and $\ell(\phi) > 1$.
   - `claim3_step_slope_and_unique_real_root`: preservation of equal Newton edge slopes and unique
     real root of $\mathcal{E}_{\widetilde{F}_1}\mathcal{E}_{\widetilde{G}_1}$ when
     $\ell(\phi) > \mathscr{L}_+(V_f, V_g)$.
2. **Upper bound over all real Puiseux arcs**:
   - `arcSeparationExp_le_separationLojasiewiczPlus`: $\ell(\phi) \le \mathscr{L}_+(V_f, V_g)$ for
     every real Puiseux series $\phi$ with $\mathrm{ord}\,\phi \ge 1$.
   - `arcSeparationExp_reflectY_le_separationLojasiewiczMinus`: negative-half-plane counterpart.
3. **Convergent realization of generic pair approximations and Puiseux-arc sharpness**:
   - `realPairApproxFinset_generic_convergent`: every generic pair approximation in
     $\mathcal{V}_a(f \cdot g)$ has order $\ge 1$, is real, avoids $R_f \cap R_g$, and is realized
     by a convergent real Puiseux function at $0^+$.
   - `puiseuxSeparationExp_eq_max`: canonical Puiseux-arc sharpness of
     $\max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$.

## Main declarations

* `Papers.«arxiv-2603.15532».claim4_arcSeparationExp_step_ge`
* `Papers.«arxiv-2603.15532».claim3_step_slope_and_unique_real_root`
* `Papers.«arxiv-2603.15532».arcSeparationExp_le_separationLojasiewiczPlus`
* `Papers.«arxiv-2603.15532».arcSeparationExp_reflectY_le_separationLojasiewiczMinus`
* `Papers.«arxiv-2603.15532».realPairApproxFinset_generic_convergent`
* `Papers.«arxiv-2603.15532».puiseuxSeparationExp_eq_max`

## Source correspondence

* `Separation_Loj_8.tex`, Section `\label{Section3}`
  (lines 280–407):
  - Claim `\label{claim4}`: `claim4_arcSeparationExp_step_ge`.
  - Claim `\label{claim3}`: `claim3_step_slope_and_unique_real_root`.
  - Theorem `\label{separation-theorem}` (Puiseux-arc upper bound and sharpness):
    `arcSeparationExp_le_separationLojasiewiczPlus`,
    `realPairApproxFinset_generic_convergent`, `puiseuxSeparationExp_eq_max`.

## Formalization notes

None in Section 3 (uses the sharp repaired distant-sliding invariance
`lemma_distant_sliding_part2_sharp`).
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Monotonicity and Step Preservation Along Newton Sliding -/

private theorem exists_orderDist_eq_coe_of_ne_top {ϕ : PuiseuxSeries}
    {R : Finset PuiseuxSeries} (hne : orderDist ϕ R ≠ ⊤) :
    ∃ d : ℚ, orderDist ϕ R = (d : WithTop ℚ) := by
  cases hval : orderDist ϕ R with
  | top => exact absurd hval hne
  | coe d => exact ⟨d, rfl⟩

private theorem orderDist_eq_top_of_mem {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries}
    (hmem : ϕ ∈ R) : orderDist ϕ R = ⊤ := by
  have hne : R.Nonempty := ⟨ϕ, hmem⟩
  rw [orderDist_of_nonempty hne, eq_top_iff]
  have htop : puiseuxOrder (ϕ - ϕ) = ⊤ := by rw [sub_self, puiseuxOrder_zero]
  exact htop ▸ Finset.le_sup' (fun β ↦ puiseuxOrder (ϕ - β)) hmem

private theorem one_le_puiseuxOrder_single_of_one_le {ρ : ℚ} (hρ1 : 1 ≤ ρ) (c : ℝ) :
    (1 : WithTop ℚ) ≤ puiseuxOrder (TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) := by
  by_cases hc0 : (c : ℂ) = 0
  · change ((1 : ℚ) : WithTop ℚ) ≤ _
    rw [coe_le_puiseuxOrder_iff]; intro r _
    simp [hc0, puiseuxCoeff_single]
  · change ((1 : ℚ) : WithTop ℚ) ≤ _
    rw [puiseuxOrder_single _ hc0, WithTop.coe_le_coe]
    exact hρ1

private theorem exists_pos_orderDist_of_forall_ne {ϕ : PuiseuxSeries}
    (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) {R : Finset PuiseuxSeries}
    (hneR : ∀ β ∈ R, ϕ ≠ β) (hR1 : ∀ β ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder β) :
    ∃ d : ℚ, 0 < d ∧ orderDist ϕ R = (d : WithTop ℚ) := by
  by_cases hR : R.Nonempty
  · obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := Finset.exists_mem_eq_sup' hR (fun β ↦ puiseuxOrder (ϕ - β))
    obtain ⟨d, hd⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr (hneR β₀ hβ₀_mem))
    refine ⟨d, ?_, by rw [orderDist_of_nonempty hR, hβ₀_eq, hd]⟩
    have h1 : (1 : WithTop ℚ) ≤ (d : WithTop ℚ) := by
      rw [← hd, sub_eq_add_neg]
      refine le_trans (le_min hϕ1 ?_) (min_le_puiseuxOrder_add ϕ (-β₀))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hR1 β₀ hβ₀_mem
    exact lt_of_lt_of_le zero_lt_one (WithTop.coe_le_coe.mp h1)
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hR, orderDist_empty]

/-- When $\ell(\phi) > 1$ and $\tilde{\phi}(y) := \phi(y) + c_0 y^{\tan\theta_{F_1}}$
($c_0 \in \mathbb{R}$) with $\tan\theta_{F_1} = \tan\theta_{G_1}$ and $\phi$ not a root of $f$ or
$g$, we have $\ell(\tilde{\phi}) \ge \ell(\phi)$. -/
theorem claim4_arcSeparationExp_step_ge {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) (hg_not_root : substPuiseux g ϕ ≠ 0)
    (hslope_eq : newtonEdgeSlope f ϕ m_f = newtonEdgeSlope g ϕ m_g)
    (hell_gt_one : 1 < arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g))
    (c₀ : ℝ) :
    let ϕ_tilde := ϕ + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f ϕ m_f) (c₀ : ℂ)
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
    arcSeparationExp ϕ_tilde (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := by
  intro ϕ_tilde
  classical
  let R_f := realPuiseuxRoots f
  let R_g := realPuiseuxRoots g
  let R_h := R_f ∩ R_g
  have hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  let ρ : ℚ := newtonEdgeSlope f ϕ m_f
  have hρ1 : 1 ≤ ρ :=
    one_le_newtonEdgeSlope_of_one_le_order hf hf0 hϕ1 (fun hr ↦ hf_not_root hr.2)
  have hroots_f : ∀ β ∈ R_f, IsRealRootPuiseux f β := fun β hβ ↦
    (mem_realPuiseuxRoots_iff hf).mp hβ
  have hroots_g : ∀ β ∈ R_g, IsRealRootPuiseux g β := fun β hβ ↦
    (mem_realPuiseuxRoots_iff hg).mp hβ
  have hRf1 : ∀ β ∈ R_f, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun β hβ ↦
    one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ
  have hRg1 : ∀ β ∈ R_g, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun β hβ ↦
    one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hβ
  have hRh1 : ∀ β ∈ R_h, (1 : WithTop ℚ) ≤ puiseuxOrder β := fun β hβ ↦
    hRf1 β (Finset.inter_subset_left hβ)
  have hdist_f_le : orderDist ϕ R_f ≤ (ρ : WithTop ℚ) :=
    lemma_distant_sliding_part1 hf hf0 hϕ_pos hf_not_root hroots_f (Or.inr hρ1)
  have hdist_g_le : orderDist ϕ R_g ≤ (ρ : WithTop ℚ) := by
    rw [show ρ = newtonEdgeSlope g ϕ m_g from hslope_eq]
    exact lemma_distant_sliding_part1 hg hg0 hϕ_pos hg_not_root hroots_g (Or.inr (hslope_eq ▸ hρ1))
  have hnot_root_f : ∀ β ∈ R_f, ϕ ≠ β := fun β hβ h ↦ hf_not_root (h ▸ (hroots_f β hβ).1.2)
  have hnot_root_g : ∀ β ∈ R_g, ϕ ≠ β := fun β hβ h ↦ hg_not_root (h ▸ (hroots_g β hβ).1.2)
  have hnot_root_h : ∀ β ∈ R_h, ϕ ≠ β := fun β hβ ↦ hnot_root_f β (Finset.inter_subset_left hβ)
  obtain ⟨df, hdf_pos, hdf⟩ := exists_pos_orderDist_of_forall_ne hϕ1 hnot_root_f hRf1
  obtain ⟨dg, hdg_pos, hdg⟩ := exists_pos_orderDist_of_forall_ne hϕ1 hnot_root_g hRg1
  obtain ⟨dh, hdh_pos, hdh⟩ := exists_pos_orderDist_of_forall_ne hϕ1 hnot_root_h hRh1
  have hdh_lt_min : dh < min df dg :=
    (one_le_arcSeparationExp_and_gt_iff hϕ1 Finset.inter_subset_left Finset.inter_subset_right
      hRf1 hRg1 hdf hdg hdh hdh_pos).2.mp hell_gt_one
  have hdh_lt_df : dh < df := lt_of_lt_of_le hdh_lt_min (min_le_left _ _)
  have hdf_le_ρ : df ≤ ρ := WithTop.coe_le_coe.mp (hdf ▸ hdist_f_le)
  have hdg_le_ρ : dg ≤ ρ := WithTop.coe_le_coe.mp (hdg ▸ hdist_g_le)
  have hdh_lt_ρ : dh < ρ := lt_of_lt_of_le hdh_lt_df hdf_le_ρ
  have hdist_h_tilde : orderDist ϕ_tilde R_h = (dh : WithTop ℚ) := by
    have h0 : (ρ : WithTop ℚ) < puiseuxOrder (0 : PuiseuxSeries) := by
      rw [puiseuxOrder_zero]; exact WithTop.coe_lt_top ρ
    have hres := lemma_distant_sliding_part2_sharp (ϕ := ϕ) (o_ρ := 0) (c := c₀) (ρ := ρ) h0
      (Or.inl (hdh ▸ WithTop.coe_lt_coe.mpr hdh_lt_ρ))
    simpa [ϕ_tilde, hdh] using hres
  have hge_f_tilde : (df : WithTop ℚ) ≤ orderDist ϕ_tilde R_f := by
    by_cases hc0_zero : c₀ = 0
    · have heq_ϕ : ϕ_tilde = ϕ := by simp [ϕ_tilde, hc0_zero]
      rw [heq_ϕ, hdf]
    · have h := orderDist_add_single_ge_min (ϕ := ϕ) (R := R_f) (ρ := ρ) hc0_zero
      rw [hdf, min_eq_left (WithTop.coe_le_coe.mpr hdf_le_ρ)] at h
      exact h
  have hge_g_tilde : (dg : WithTop ℚ) ≤ orderDist ϕ_tilde R_g := by
    by_cases hc0_zero : c₀ = 0
    · have heq_ϕ : ϕ_tilde = ϕ := by simp [ϕ_tilde, hc0_zero]
      rw [heq_ϕ, hdg]
    · have h := orderDist_add_single_ge_min (ϕ := ϕ) (R := R_g) (ρ := ρ) hc0_zero
      rw [hdg, min_eq_left (WithTop.coe_le_coe.mpr hdg_le_ρ)] at h
      exact h
  rcases eq_or_ne (orderDist ϕ_tilde R_f) ⊤ with htop_f | hne_top_f
  · rcases eq_or_ne (orderDist ϕ_tilde R_g) ⊤ with htop_g | hne_top_g
    · exfalso
      have hroot_of_top : ∀ {R : Finset PuiseuxSeries}, orderDist ϕ_tilde R = ⊤ → ϕ_tilde ∈ R := by
        intro R htop
        by_cases hR_ne : R.Nonempty
        · rw [orderDist_of_nonempty hR_ne] at htop
          obtain ⟨β, hβ_mem, hβ_eq⟩ :=
            Finset.exists_mem_eq_sup' hR_ne (fun γ ↦ puiseuxOrder (ϕ_tilde - γ))
          rw [hβ_eq, puiseuxOrder_eq_top_iff, sub_eq_zero] at htop
          exact htop ▸ hβ_mem
        · rw [Finset.not_nonempty_iff_eq_empty.mp hR_ne, orderDist_empty] at htop
          exact False.elim (WithTop.coe_ne_top htop)
      have hmem_h : ϕ_tilde ∈ R_h :=
        Finset.mem_inter.mpr ⟨hroot_of_top htop_f, hroot_of_top htop_g⟩
      have htop_h : orderDist ϕ_tilde R_h = ⊤ := orderDist_eq_top_of_mem hmem_h
      rw [hdist_h_tilde] at htop_h
      exact WithTop.coe_ne_top htop_h
    · obtain ⟨dg', hdg'⟩ := exists_orderDist_eq_coe_of_ne_top hne_top_g
      have hmin_eq : min (orderDist ϕ_tilde R_f) (orderDist ϕ_tilde R_g) = (dg' : WithTop ℚ) := by
        rw [htop_f, hdg', min_top_left]
      have hdg_le' : dg ≤ dg' := WithTop.coe_le_coe.mp (hdg' ▸ hge_g_tilde)
      have hell_tilde : arcSeparationExp ϕ_tilde R_f R_g R_h = dg' / dh := by
        simp only [arcSeparationExp_def, hmin_eq, hdist_h_tilde, hdh_pos.ne', ↓reduceIte]
      rw [arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne', hell_tilde]
      exact div_le_div_of_nonneg_right ((min_le_right df dg).trans hdg_le') hdh_pos.le
  · rcases eq_or_ne (orderDist ϕ_tilde R_g) ⊤ with htop_g | hne_top_g
    · obtain ⟨df', hdf'⟩ := exists_orderDist_eq_coe_of_ne_top hne_top_f
      have hmin_eq : min (orderDist ϕ_tilde R_f) (orderDist ϕ_tilde R_g) = (df' : WithTop ℚ) := by
        rw [hdf', htop_g, min_top_right]
      have hdf_le' : df ≤ df' := WithTop.coe_le_coe.mp (hdf' ▸ hge_f_tilde)
      have hell_tilde : arcSeparationExp ϕ_tilde R_f R_g R_h = df' / dh := by
        simp only [arcSeparationExp_def, hmin_eq, hdist_h_tilde, hdh_pos.ne', ↓reduceIte]
      rw [arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne', hell_tilde]
      exact div_le_div_of_nonneg_right ((min_le_left df dg).trans hdf_le') hdh_pos.le
    · obtain ⟨df', hdf'⟩ := exists_orderDist_eq_coe_of_ne_top hne_top_f
      obtain ⟨dg', hdg'⟩ := exists_orderDist_eq_coe_of_ne_top hne_top_g
      have hdf_le' : df ≤ df' := WithTop.coe_le_coe.mp (hdf' ▸ hge_f_tilde)
      have hdg_le' : dg ≤ dg' := WithTop.coe_le_coe.mp (hdg' ▸ hge_g_tilde)
      rw [arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne',
          arcSeparationExp_eq_div hdf' hdg' hdist_h_tilde hdh_pos.ne']
      exact div_le_div_of_nonneg_right (min_le_min hdf_le' hdg_le') hdh_pos.le

/-- If $\ell(\phi) > \mathscr{L}_+(V_f, V_g)$ for a real Puiseux series $\phi$ of order at least
`1` and $\tilde{\phi}(y) := \phi(y) + c_0 y^{\tan\theta_{F_1}}$ for any $c_0 \in \mathbb{R}$, then
$\tan\theta_{\widetilde{F}_1} = \tan\theta_{\widetilde{G}_1}$ and
$\mathcal{E}_{\widetilde{F}_1}\mathcal{E}_{\widetilde{G}_1}$ has a unique complex root, which is
real. -/
theorem claim3_step_slope_and_unique_real_root {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hell_gt : separationLojasiewiczPlus f g <
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g))
    (c₀ : ℝ) :
    let ϕ_tilde := ϕ + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f ϕ m_f) (c₀ : ℂ)
    newtonEdgeSlope f ϕ_tilde m_f = newtonEdgeSlope g ϕ_tilde m_g ∧
      ∃ c₁ : ℝ,
        (newtonEdgePoly f ϕ_tilde m_f * newtonEdgePoly g ϕ_tilde m_g).eval (c₁ : ℂ) = 0 ∧
        ∀ z : ℂ, (newtonEdgePoly f ϕ_tilde m_f * newtonEdgePoly g ϕ_tilde m_g).eval z = 0 →
          z = (c₁ : ℂ) := by
  intro ϕ_tilde
  classical
  have hf_not_root : substPuiseux f ϕ ≠ 0 := fun hf0' ↦
    not_le_of_gt hell_gt
      (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left hf hg hg0 hϕ1 hϕ_real hf0')
  have hg_not_root : substPuiseux g ϕ ≠ 0 := fun hg0' ↦
    not_le_of_gt hell_gt
      (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right hf hg hf0 hϕ1 hϕ_real hg0')
  have hslope_eq := (lemma_claim1 hf hg hf0 hg0 hϕ1 hϕ_real hell_gt).1
  have hell_gt_one : 1 < arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :=
    lt_of_le_of_lt (one_le_separationLojasiewiczPlus f g) hell_gt
  have hell_tilde_ge :=
    claim4_arcSeparationExp_step_ge hf hg hf0 hg0 hϕ1 hf_not_root hg_not_root
      hslope_eq hell_gt_one c₀
  have hρ1 : 1 ≤ newtonEdgeSlope f ϕ m_f :=
    one_le_newtonEdgeSlope_of_one_le_order hf hf0 hϕ1 (fun hr ↦ hf_not_root hr.2)
  have hϕ_tilde_1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ_tilde :=
    le_trans (le_min hϕ1 (one_le_puiseuxOrder_single_of_one_le hρ1 c₀))
      (min_le_puiseuxOrder_add _ _)
  have hϕ_tilde_real : IsRealPuiseux ϕ_tilde :=
    hϕ_real.add (isRealPuiseux_single_ofReal _ c₀)
  exact lemma_claim1 hf hg hf0 hg0 hϕ_tilde_1 hϕ_tilde_real
    (lt_of_lt_of_le hell_gt hell_tilde_ge)

/-! ### 2. Greedy Sliding Contradiction and Upper Bound on Real Puiseux Arcs -/

private noncomputable def greedyClaim1Step (f g : ℝ → ℝ → ℝ) (m_f m_g : ℕ)
    (ψ : PuiseuxSeries) : PuiseuxSeries := by
  classical
  exact let ρ := newtonEdgeSlope f ψ m_f
  let P := newtonEdgePoly f ψ m_f * newtonEdgePoly g ψ m_g
  let c₀ : ℝ := if hc : ∃ c : ℝ, P.eval (c : ℂ) = 0 then Classical.choose hc else 0
  ψ + TauCeti.puiseuxField.single ℂ ρ (c₀ : ℂ)

private noncomputable def greedyClaim1Seq (f g : ℝ → ℝ → ℝ) (m_f m_g : ℕ)
    (ϕ : PuiseuxSeries) : ℕ → PuiseuxSeries
  | 0 => ϕ
  | k + 1 => greedyClaim1Step f g m_f m_g (greedyClaim1Seq f g m_f m_g ϕ k)

private theorem greedyClaim1Seq_inv {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ)
    (hnot : separationLojasiewiczPlus f g <
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) (k : ℕ) :
    let seq := greedyClaim1Seq f g m_f m_g ϕ
    (1 : WithTop ℚ) ≤ puiseuxOrder (seq k) ∧
    IsRealPuiseux (seq k) ∧
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
      arcSeparationExp (seq k) (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ∧
    substPuiseux f (seq k) ≠ 0 ∧
    substPuiseux g (seq k) ≠ 0 := by
  intro seq
  classical
  have hell_gt_one : 1 < arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :=
    lt_of_le_of_lt (one_le_separationLojasiewiczPlus f g) hnot
  induction k with
  | zero =>
    refine ⟨hϕ1, hϕ_real, le_rfl, ?_, ?_⟩
    · exact fun hf0' ↦ not_le_of_gt hnot
        (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left hf hg hg0 hϕ1 hϕ_real hf0')
    · exact fun hg0' ↦ not_le_of_gt hnot
        (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right hf hg hf0 hϕ1 hϕ_real hg0')
  | succ k ih =>
    obtain ⟨hk1, hk_real, hk_ell, hk_f, hk_g⟩ := ih
    have hk_gt := lt_of_lt_of_le hnot hk_ell
    obtain ⟨hslope_k, c_ex, hc_ex_root, _⟩ := lemma_claim1 hf hg hf0 hg0 hk1 hk_real hk_gt
    let P_k := newtonEdgePoly f (seq k) m_f * newtonEdgePoly g (seq k) m_g
    have hex_c : ∃ c : ℝ, P_k.eval (c : ℂ) = 0 := ⟨c_ex, hc_ex_root⟩
    set c_k : ℝ := Classical.choose hex_c
    have hseq_succ : seq (k + 1) =
        seq k + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f (seq k) m_f) (c_k : ℂ) := by
      change greedyClaim1Step f g m_f m_g (seq k) = _
      dsimp only [greedyClaim1Step]
      rw [dite_eq_left hex_c]
    have hρk1 : 1 ≤ newtonEdgeSlope f (seq k) m_f :=
      one_le_newtonEdgeSlope_of_one_le_order hf hf0 hk1 (fun hr ↦ hk_f hr.2)
    have hsucc1 : (1 : WithTop ℚ) ≤ puiseuxOrder (seq (k + 1)) := by
      rw [hseq_succ]
      exact le_trans (le_min hk1 (one_le_puiseuxOrder_single_of_one_le hρk1 c_k))
        (min_le_puiseuxOrder_add _ _)
    have hsucc_real : IsRealPuiseux (seq (k + 1)) := by
      rw [hseq_succ]; exact hk_real.add (isRealPuiseux_single_ofReal _ c_k)
    have hsucc_ell_step :
        arcSeparationExp (seq k) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
        arcSeparationExp (seq (k + 1)) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := by
      rw [hseq_succ]
      exact claim4_arcSeparationExp_step_ge hf hg hf0 hg0 hk1 hk_f hk_g hslope_k
        (lt_of_lt_of_le hell_gt_one hk_ell) c_k
    have hsucc_ell := hk_ell.trans hsucc_ell_step
    have hsucc_gt := lt_of_lt_of_le hnot hsucc_ell
    have hsucc_f : substPuiseux f (seq (k + 1)) ≠ 0 := fun hf0' ↦
      not_le_of_gt hsucc_gt
        (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_left
          hf hg hg0 hsucc1 hsucc_real hf0')
    have hsucc_g : substPuiseux g (seq (k + 1)) ≠ 0 := fun hg0' ↦
      not_le_of_gt hsucc_gt
        (arcSeparationExp_le_separationLojasiewiczPlus_of_isRoot_right
          hf hg hf0 hsucc1 hsucc_real hg0')
    exact ⟨hsucc1, hsucc_real, hsucc_ell, hsucc_f, hsucc_g⟩

private theorem greedyClaim1Seq_step_props {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries}
    (hinv : ∀ k : ℕ,
      let seq := greedyClaim1Seq f g m_f m_g ϕ
      (1 : WithTop ℚ) ≤ puiseuxOrder (seq k) ∧
      IsRealPuiseux (seq k) ∧
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
        arcSeparationExp (seq k) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ∧
      substPuiseux f (seq k) ≠ 0 ∧
      substPuiseux g (seq k) ≠ 0)
    (hnot : separationLojasiewiczPlus f g <
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) (k : ℕ) :
    let seq := greedyClaim1Seq f g m_f m_g ϕ
    ∃ (c_k : ℝ),
      c_k ≠ 0 ∧
      (newtonEdgePoly f (seq k) m_f).eval (c_k : ℂ) = 0 ∧
      (newtonEdgePoly g (seq k) m_g).eval (c_k : ℂ) = 0 ∧
      seq (k + 1) =
        seq k + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f (seq k) m_f) (c_k : ℂ) ∧
      ∃ γ_k ∈ puiseuxRoots f,
        (newtonEdgeSlope f (seq k) m_f : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ_k) := by
  intro seq
  classical
  obtain ⟨hk1, hk_real, hk_ell, hk_f, hk_g⟩ := hinv k
  have hk_pos : (0 : WithTop ℚ) < puiseuxOrder (seq k) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hk1
  obtain ⟨_, c_ex, hc_ex_root, hc_ex_uniq⟩ :=
    lemma_claim1 hf hg hf0 hg0 hk1 hk_real (lt_of_lt_of_le hnot hk_ell)
  let P_k := newtonEdgePoly f (seq k) m_f * newtonEdgePoly g (seq k) m_g
  have hex_c : ∃ c : ℝ, P_k.eval (c : ℂ) = 0 := ⟨c_ex, hc_ex_root⟩
  set c_k : ℝ := Classical.choose hex_c
  have hP_ck : P_k.eval (c_k : ℂ) = 0 := Classical.choose_spec hex_c
  have hck_eq : (c_k : ℂ) = (c_ex : ℂ) := hc_ex_uniq (c_k : ℂ) hP_ck
  obtain ⟨zf, hzf_ne, hzf_root⟩ := exists_nonzero_root_newtonEdgePoly hf hf0 hk_f
  have hzf_P : P_k.eval zf = 0 := by
    rw [Polynomial.eval_mul]; exact mul_eq_zero_of_left hzf_root _
  have hzf_eq : zf = (c_k : ℂ) := (hc_ex_uniq zf hzf_P).trans hck_eq.symm
  have hck_ne : c_k ≠ 0 := fun h0 ↦ hzf_ne (hzf_eq.trans (by simp [h0]))
  have hck_f : (newtonEdgePoly f (seq k) m_f).eval (c_k : ℂ) = 0 := hzf_eq ▸ hzf_root
  obtain ⟨zg, _, hzg_root⟩ := exists_nonzero_root_newtonEdgePoly hg hg0 hk_g
  have hzg_P : P_k.eval zg = 0 := by
    rw [Polynomial.eval_mul]; exact mul_eq_zero_of_right _ hzg_root
  have hzg_eq : zg = (c_k : ℂ) := (hc_ex_uniq zg hzg_P).trans hck_eq.symm
  have hck_g : (newtonEdgePoly g (seq k) m_g).eval (c_k : ℂ) = 0 := hzg_eq ▸ hzg_root
  have hseq_succ : seq (k + 1) =
      seq k + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f (seq k) m_f) (c_k : ℂ) := by
    change greedyClaim1Step f g m_f m_g (seq k) = _
    dsimp only [greedyClaim1Step]
    rw [dite_eq_left hex_c]
  obtain ⟨γ_k, hγ_k_roots, _, hγ_k_gt⟩ :=
    exists_sliding_puiseuxRoot hf hf0 hk_pos (fun hr ↦ hk_f hr.2) hck_f
  have hγ_k_gt' :
      (newtonEdgeSlope f (seq k) m_f : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ_k) := by
    have hneg : seq (k + 1) - γ_k = -(γ_k - seq (k + 1)) := by ring
    rw [hneg, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def, hseq_succ]
    exact hγ_k_gt
  exact ⟨c_k, hck_ne, hck_f, hck_g, hseq_succ, γ_k, hγ_k_roots, hγ_k_gt'⟩

private theorem greedyClaim1Seq_false {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hinv : ∀ k : ℕ,
      let seq := greedyClaim1Seq f g m_f m_g ϕ
      (1 : WithTop ℚ) ≤ puiseuxOrder (seq k) ∧
      IsRealPuiseux (seq k) ∧
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
        arcSeparationExp (seq k) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ∧
      substPuiseux f (seq k) ≠ 0 ∧
      substPuiseux g (seq k) ≠ 0)
    (hstep_props : ∀ k : ℕ,
      let seq := greedyClaim1Seq f g m_f m_g ϕ
      ∃ (c_k : ℝ),
        c_k ≠ 0 ∧
        (newtonEdgePoly f (seq k) m_f).eval (c_k : ℂ) = 0 ∧
        (newtonEdgePoly g (seq k) m_g).eval (c_k : ℂ) = 0 ∧
        seq (k + 1) =
          seq k + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope f (seq k) m_f) (c_k : ℂ) ∧
        ∃ γ_k ∈ puiseuxRoots f,
          (newtonEdgeSlope f (seq k) m_f : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ_k))
    (hnot : separationLojasiewiczPlus f g <
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g)) :
    False := by
  classical
  let seq := greedyClaim1Seq f g m_f m_g ϕ
  let R_f := realPuiseuxRoots f
  let R_g := realPuiseuxRoots g
  let R_h := R_f ∩ R_g
  have hell_gt_one : 1 < arcSeparationExp ϕ R_f R_g R_h :=
    lt_of_le_of_lt (one_le_separationLojasiewiczPlus f g) hnot
  let s : ℕ → ℚ := fun k ↦ newtonEdgeSlope f (seq k) m_f
  have hstep : ∀ k : ℕ, ∃ c_k : ℝ,
      c_k ≠ 0 ∧
      (newtonEdgePoly f (seq k) m_f).eval (c_k : ℂ) = 0 ∧
      (newtonEdgePoly g (seq k) m_g).eval (c_k : ℂ) = 0 ∧
      seq (k + 1) = seq k + TauCeti.puiseuxField.single ℂ (s k) (c_k : ℂ) ∧
      ∃ γ_k ∈ puiseuxRoots f, (s k : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ_k) :=
    hstep_props
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨_, _, _, _, _, γ_k, hγ_k_mem, hγ_k_gt⟩ := hstep k
    obtain ⟨hk1', _, _, hk1_f, _⟩ := hinv (k + 1)
    have hk1_pos : (0 : WithTop ℚ) < puiseuxOrder (seq (k + 1)) :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hk1'
    have hγ_k_root : IsRootPuiseux f γ_k := (mem_puiseuxRoots_iff hf).mp hγ_k_mem
    have hγ_ne : γ_k ≠ seq (k + 1) :=
      fun heq ↦ hk1_f (by change substPuiseux f (seq (k + 1)) = 0; rw [← heq]; exact hγ_k_root.2)
    obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hγ_ne)
    have hord_symm : puiseuxOrder (seq (k + 1) - γ_k) = (ρ : WithTop ℚ) := by
      rw [← neg_sub γ_k (seq (k + 1)), puiseuxOrder_def, AddValuation.map_neg,
        ← puiseuxOrder_def, hρ]
    have hsk_lt_ρ : s k < ρ := WithTop.coe_lt_coe.mp (hord_symm ▸ hγ_k_gt)
    have hρ_le : ρ ≤ s (k + 1) := by
      by_contra hlt; push Not at hlt
      let d : ℂ := puiseuxCoeff (γ_k - seq (k + 1)) ρ
      let o_ρ : PuiseuxSeries := (γ_k - seq (k + 1)) - TauCeti.puiseuxField.single ℂ ρ d
      have ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ := by
        rw [coe_lt_puiseuxOrder_iff]; intro r hr
        rcases lt_or_eq_of_le hr with hrlt | rfl
        · have h0 := (coe_le_puiseuxOrder_iff.mp hρ.ge) r hrlt
          simp [o_ρ, h0, ne_of_gt hrlt]
        · simp [o_ρ, d]
      have hγ_eq : γ_k = seq (k + 1) + TauCeti.puiseuxField.single ℂ ρ d + o_ρ := by
        dsimp only [o_ρ]; ring
      have heq_ord := (lemma_sliding_part1 (c := d) hf hf0 hk1_pos hk1_f ho_gt (Or.inl hlt)).1
      rw [← hγ_eq, hγ_k_root.2, puiseuxOrder_zero] at heq_ord
      exact hk1_f (puiseuxOrder_eq_top_iff.mp heq_ord.symm)
    exact hsk_lt_ρ.trans_le hρ_le
  let pickGamma : ℕ → puiseuxRoots f := fun k ↦
    ⟨(hstep k).choose_spec.2.2.2.2.choose,
     (hstep k).choose_spec.2.2.2.2.choose_spec.1⟩
  obtain ⟨γ₀, hγ₀_inf⟩ := Finite.exists_infinite_fiber pickGamma
  let γ : PuiseuxSeries := γ₀.1
  have hγ_freq : ∀ N : ℕ, ∃ k ≥ N, (s k : WithTop ℚ) < puiseuxOrder (seq (k + 1) - γ) := by
    intro N
    have hdiff_inf : ((pickGamma ⁻¹' {γ₀}) \ Set.Iic N).Infinite :=
      (Set.infinite_coe_iff.mp hγ₀_inf).sdiff (Set.toFinite (Set.Iic N))
    obtain ⟨k, hk_fib, hk_gt⟩ := hdiff_inf.nonempty
    refine ⟨k, Nat.le_of_not_ge hk_gt, ?_⟩
    have hk_eq : pickGamma k = γ₀ := hk_fib
    have hγ_eq : (hstep k).choose_spec.2.2.2.2.choose = γ := congrArg Subtype.val hk_eq
    simpa [hγ_eq] using (hstep k).choose_spec.2.2.2.2.choose_spec.2
  let D : ℕ+ := ⟨Nat.lcm (puiseuxCommonDen ϕ) (puiseuxCommonDen γ),
    Nat.lcm_pos (puiseuxCommonDen ϕ).pos (puiseuxCommonDen γ).pos⟩
  have hcoeff_after : ∀ (k m : ℕ) (q : ℚ), k ≤ m → q < s k →
      puiseuxCoeff (seq m) q = puiseuxCoeff (seq k) q := by
    intro k m q hkm hq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨_, _, _, _, hstep_kd, _⟩ := hstep (k + d)
      have hq_kd : q < s (k + d) := lt_of_lt_of_le hq (hs_strict.monotone (Nat.le_add_right k d))
      rw [← Nat.add_assoc, hstep_kd, puiseuxCoeff_add, puiseuxCoeff_single,
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh (ne_of_gt hq_kd)), add_zero]
      exact ih (Nat.le_add_right k d)
  have hden : ∀ (k : ℕ) (q : ℚ), puiseuxCoeff (seq k) q ≠ 0 → q.den ∣ (D : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro q hq
      exact dvd_trans (puiseuxCommonDen_spec ϕ q hq) (Nat.dvd_lcm_left _ _)
    | succ k ih =>
      intro q hq
      obtain ⟨c_k, hck_ne, _, _, hstep_k, _⟩ := hstep k
      by_cases hq_eq : q = s k
      · subst hq_eq
        obtain ⟨m, hkm, hm_gt⟩ := hγ_freq k
        have hsk_le : s k ≤ s m := hs_strict.monotone hkm
        have hcoeff_γ : puiseuxCoeff (seq (m + 1)) (s k) = puiseuxCoeff γ (s k) := by
          have h0 : puiseuxCoeff (seq (m + 1) - γ) (s k) = 0 :=
            (coe_lt_puiseuxOrder_iff.mp hm_gt) (s k) hsk_le
          exact sub_eq_zero.mp (puiseuxCoeff_sub (seq (m + 1)) γ (s k) ▸ h0)
        have hcoeff_m1 : puiseuxCoeff (seq (m + 1)) (s k) =
            puiseuxCoeff (seq k) (s k) + (c_k : ℂ) := by
          have hstep1 : puiseuxCoeff (seq (k + 1)) (s k) =
              puiseuxCoeff (seq k) (s k) + (c_k : ℂ) := by
            rw [hstep_k, puiseuxCoeff_add, puiseuxCoeff_single,
              ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
          by_cases hkm_eq : k = m
          · subst hkm_eq; exact hstep1
          · have hlt_km : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
            have hsk_lt : s k < s (k + 1) := hs_strict (Nat.lt_succ_self k)
            rw [hcoeff_after (k + 1) (m + 1) (s k) hlt_km hsk_lt, hstep1]
        by_cases hk_sk0 : puiseuxCoeff (seq k) (s k) = 0
        · have hγ_ne : puiseuxCoeff γ (s k) ≠ 0 := by
            rw [← hcoeff_γ, hcoeff_m1, hk_sk0, zero_add]
            exact Complex.ofReal_ne_zero.mpr hck_ne
          exact dvd_trans (puiseuxCommonDen_spec γ (s k) hγ_ne) (Nat.dvd_lcm_right _ _)
        · exact ih (s k) hk_sk0
      · have hq_prev : puiseuxCoeff (seq k) q ≠ 0 := by
          rw [hstep_k, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm hq_eq), add_zero] at hq
          exact hq
        exact ih q hq_prev
  have hslope_fg : ∀ k : ℕ, s k = newtonEdgeSlope g (seq k) m_g := fun k ↦
    (lemma_claim1 hf hg hf0 hg0 (hinv k).1 (hinv k).2.1 (lt_of_lt_of_le hnot (hinv k).2.2.1)).1
  have hseq_f : IsSlidingSequence f m_f seq := by
    intro k
    obtain ⟨c_k, hck_ne, hck_f, _, hstep_k, _⟩ := hstep k
    exact Or.inr ⟨fun hr ↦ (hinv k).2.2.2.1 hr.2,
      (c_k : ℂ), Complex.ofReal_ne_zero.mpr hck_ne, hck_f, hstep_k⟩
  have hseq_g : IsSlidingSequence g m_g seq := by
    intro k
    obtain ⟨c_k, hck_ne, _, hck_g, hstep_k, _⟩ := hstep k
    have hstep_g : seq (k + 1) =
        seq k + TauCeti.puiseuxField.single ℂ (newtonEdgeSlope g (seq k) m_g) (c_k : ℂ) := by
      rw [← hslope_fg k]; exact hstep_k
    exact Or.inr ⟨fun hr ↦ (hinv k).2.2.2.2 hr.2,
      (c_k : ℂ), Complex.ofReal_ne_zero.mpr hck_ne, hck_g, hstep_g⟩
  have h0_pos : (0 : WithTop ℚ) < puiseuxOrder (seq 0) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) hϕ1
  have hlim_real_f : IsRealRootPuiseux f (slidingLimit seq) :=
    (hseq_f.isRootPuiseux_slidingLimit hf hf0 h0_pos).2 (fun k ↦ (hinv k).2.1)
  have hlim_real_g : IsRealRootPuiseux g (slidingLimit seq) :=
    (hseq_g.isRootPuiseux_slidingLimit hg hg0 h0_pos).2 (fun k ↦ (hinv k).2.1)
  have hlim_mem_h : slidingLimit seq ∈ R_h :=
    Finset.mem_inter.mpr
      ⟨(mem_realPuiseuxRoots_iff hf).mpr hlim_real_f,
       (mem_realPuiseuxRoots_iff hg).mpr hlim_real_g⟩
  have hstep_ge : ∀ j : ℕ, ((j : ℚ) + 1) / ((D : ℕ) : ℚ) ≤ s j := by
    intro j
    induction j with
    | zero =>
      obtain ⟨_, hh_f0⟩ := exists_puiseuxOrder_eq_coe (hinv 0).2.2.2.1
      have hs0_pos : 0 < s 0 := (newtonEdgeSlope_spec hf hf0 hh_f0).2.1
      have hs0_den : (s 0).den ∣ (D : ℕ) := by
        obtain ⟨c_0, hc0_ne, _, _, hstep_0, _⟩ := hstep 0
        by_cases h0_0 : puiseuxCoeff (seq 0) (s 0) = 0
        · apply hden 1 (s 0)
          rw [hstep_0, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), h0_0, zero_add]
          exact Complex.ofReal_ne_zero.mpr hc0_ne
        · exact hden 0 (s 0) h0_0
      obtain ⟨d, hd⟩ := hs0_den
      have hd_pos : 0 < d := by
        by_contra hd0; simp only [not_lt, Nat.le_zero] at hd0
        rw [hd0, mul_zero] at hd; exact D.ne_zero hd
      have hnum1 : (1 : ℚ) ≤ ((s 0).num : ℚ) := by
        have : (1 : ℤ) ≤ (s 0).num := Rat.num_pos.mpr hs0_pos
        exact_mod_cast this
      have hD_pos : (0 : ℚ) < ((D : ℕ) : ℚ) := Nat.cast_pos.mpr D.pos
      have hs0_den0 : (((s 0).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (s 0).den_ne_zero
      simp only [Nat.cast_zero, zero_add]
      rw [div_le_iff₀ hD_pos, ← Rat.num_div_den (s 0), hd, Nat.cast_mul,
        div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hs0_den0]
      have hd_ge1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_pos
      nlinarith
    | succ j ih =>
      have hlt_j : s j < s (j + 1) := hs_strict (Nat.lt_succ_self j)
      have hs_den_j1 : (s (j + 1)).den ∣ (D : ℕ) := by
        obtain ⟨c_j, hcj_ne, _, _, hstep_j, _⟩ := hstep (j + 1)
        by_cases h0_j : puiseuxCoeff (seq (j + 1)) (s (j + 1)) = 0
        · apply hden (j + 2) (s (j + 1))
          rw [hstep_j, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), h0_j, zero_add]
          exact Complex.ofReal_ne_zero.mpr hcj_ne
        · exact hden (j + 1) (s (j + 1)) h0_j
      have hs_den_j : (s j).den ∣ (D : ℕ) := by
        obtain ⟨c_j, hcj_ne, _, _, hstep_j, _⟩ := hstep j
        by_cases h0_j : puiseuxCoeff (seq j) (s j) = 0
        · apply hden (j + 1) (s j)
          rw [hstep_j, puiseuxCoeff_add, puiseuxCoeff_single,
            ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), h0_j, zero_add]
          exact Complex.ofReal_ne_zero.mpr hcj_ne
        · exact hden j (s j) h0_j
      obtain ⟨d, hd⟩ := hs_den_j1
      obtain ⟨d', hd'⟩ := hs_den_j
      have hD_pos : (0 : ℚ) < ((D : ℕ) : ℚ) := Nat.cast_pos.mpr D.pos
      have h_int : ((j : ℚ) + 1) ≤ s j * ((D : ℕ) : ℚ) := (div_le_iff₀ hD_pos).mp ih
      have h_lt_prod : s j * ((D : ℕ) : ℚ) < s (j + 1) * ((D : ℕ) : ℚ) :=
        mul_lt_mul_of_pos_right hlt_j hD_pos
      have h1_int : s (j + 1) * ((D : ℕ) : ℚ) = ((s (j + 1)).num * (d : ℤ) : ℤ) := by
        have hden0 : (((s (j + 1)).den : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (s (j + 1)).den_ne_zero
        calc s (j + 1) * ((D : ℕ) : ℚ)
            = (((s (j + 1)).num : ℚ) / ((s (j + 1)).den : ℚ)) *
                (((s (j + 1)).den : ℚ) * (d : ℚ)) := by
              rw [Rat.num_div_den, hd, Nat.cast_mul]
          _ = ((s (j + 1)).num : ℚ) * (d : ℚ) := by field_simp [hden0]
          _ = ((s (j + 1)).num * (d : ℤ) : ℤ) := by push_cast; ring
      have h2_int : s j * ((D : ℕ) : ℚ) = ((s j).num * (d' : ℤ) : ℤ) := by
        have hden0 : (((s j).den : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (s j).den_ne_zero
        calc s j * ((D : ℕ) : ℚ)
            = (((s j).num : ℚ) / ((s j).den : ℚ)) * (((s j).den : ℚ) * (d' : ℚ)) := by
              rw [Rat.num_div_den, hd', Nat.cast_mul]
          _ = ((s j).num : ℚ) * (d' : ℚ) := by field_simp [hden0]
          _ = ((s j).num * (d' : ℤ) : ℤ) := by push_cast; ring
      rw [h1_int, h2_int] at h_lt_prod
      have h_z_lt : (s j).num * (d' : ℤ) < (s (j + 1)).num * (d : ℤ) := by
        exact_mod_cast h_lt_prod
      have h_z_le : ((j : ℤ) + 1) ≤ (s j).num * (d' : ℤ) := by
        rw [h2_int] at h_int; exact_mod_cast h_int
      have h_z_succ : (((j + 1 : ℕ) : ℚ) + 1) ≤ ((s (j + 1)).num * (d : ℤ) : ℤ) := by
        have : ((j + 1 : ℕ) : ℤ) + 1 ≤ (s (j + 1)).num * (d : ℤ) := by omega
        exact_mod_cast this
      rw [div_le_iff₀ hD_pos, h1_int]
      exact h_z_succ
  have hgt_of_ge : ∀ (r : ℚ) (n : ℕ), Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ + 1 ≤ n → r < s n := by
    intro r n hn_ge
    have hD_pos : (0 : ℚ) < ((D : ℕ) : ℚ) := Nat.cast_pos.mpr D.pos
    have hn_q : (Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ + 1 : ℚ) ≤ (n : ℚ) + 1 := by
      have : (Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ + 1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
      linarith
    have hceil_le : max r 0 * ((D : ℕ) : ℚ) ≤ (Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ : ℚ) := by
      have hnn : 0 ≤ ⌈max r 0 * ((D : ℕ) : ℚ)⌉ :=
        Int.ceil_nonneg (mul_nonneg (le_max_right r 0) hD_pos.le)
      have hcast : ((Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ : ℕ) : ℤ) =
          ⌈max r 0 * ((D : ℕ) : ℚ)⌉ := Int.toNat_of_nonneg hnn
      have hceil : max r 0 * ((D : ℕ) : ℚ) ≤ (⌈max r 0 * ((D : ℕ) : ℚ)⌉ : ℚ) := Int.le_ceil _
      have hcast_q : ((Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ : ℕ) : ℚ) =
          (⌈max r 0 * ((D : ℕ) : ℚ)⌉ : ℚ) := by exact_mod_cast hcast
      linarith
    have hlt_sn : r < ((n : ℚ) + 1) / ((D : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hD_pos]
      have hr_le : r * ((D : ℕ) : ℚ) ≤ max r 0 * ((D : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right (le_max_left r 0) hD_pos.le
      linarith
    exact lt_of_lt_of_le hlt_sn (hstep_ge n)
  have hlim_eq_γ : slidingLimit seq = γ := by
    ext q
    obtain ⟨m, hm_ge, hm_gt⟩ := hγ_freq (Int.toNat ⌈max q 0 * ((D : ℕ) : ℚ)⌉ + 1)
    have hsm_gt_q : q < s m := hgt_of_ge q m hm_ge
    have hcoeff_γ : puiseuxCoeff (seq (m + 1)) q = puiseuxCoeff γ q := by
      have h0 : puiseuxCoeff (seq (m + 1) - γ) q = 0 :=
        (coe_lt_puiseuxOrder_iff.mp hm_gt) q hsm_gt_q.le
      exact sub_eq_zero.mp (puiseuxCoeff_sub (seq (m + 1)) γ q ▸ h0)
    have hfin_not : ¬ ∃ K : ℕ, ∀ k ≥ K, seq k = seq K := by
      rintro ⟨K, hK⟩
      have heq1 := hK (K + 1) (Nat.le_succ K)
      obtain ⟨c_K, hcK_ne, _, _, hstep_K, _⟩ := hstep K
      rw [hstep_K] at heq1
      have hs0 := congrArg (fun x ↦ puiseuxCoeff (x - seq K) (s K)) heq1
      simp [hcK_ne] at hs0
    have hstab : ∀ r : ℚ, ∃ K : ℕ, ∀ k ≥ K, puiseuxCoeff (seq k) r = puiseuxCoeff (seq K) r := by
      intro r
      obtain ⟨j, hj_ge, _⟩ := hγ_freq (Int.toNat ⌈max r 0 * ((D : ℕ) : ℚ)⌉ + 1)
      refine ⟨j + 1, fun k hk ↦ ?_⟩
      exact hcoeff_after (j + 1) k r hk
        ((hgt_of_ge r j hj_ge).trans (hs_strict (Nat.lt_succ_self j)))
    have hlim_coeff : puiseuxCoeff (slidingLimit seq) q = puiseuxCoeff (seq (m + 1)) q := by
      have hstab_q : ∀ k ≥ m + 1, puiseuxCoeff (seq k) q = puiseuxCoeff (seq (m + 1)) q :=
        fun k hk ↦ hcoeff_after (m + 1) k q hk (lt_trans hsm_gt_q (hs_strict (Nat.lt_succ_self m)))
      have hmem_all : ∃ D' : ℕ+, ∀ r : ℚ,
          puiseuxCoeff (seq (Classical.choose (hstab r))) r ≠ 0 → r.den ∣ (D' : ℕ) :=
        ⟨D, fun r hr ↦ hden _ r hr⟩
      have hpwo_all :
          (Function.support fun r : ℚ ↦
            puiseuxCoeff (seq (Classical.choose (hstab r))) r).IsPWO := by
        have hsub : (Function.support fun r : ℚ ↦
            puiseuxCoeff (seq (Classical.choose (hstab r))) r) ⊆
            (fun n : ℕ ↦ (n : ℚ) / ((D : ℕ) : ℚ)) '' Set.univ := by
          intro r hr
          rw [Function.mem_support] at hr
          have hr_pos : 0 < r := by
            by_contra hle; push Not at hle
            have hk_pos : (0 : WithTop ℚ) < puiseuxOrder (seq (Classical.choose (hstab r))) :=
              lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (hinv _).1
            exact hr ((coe_lt_puiseuxOrder_iff.mp hk_pos) r hle)
          obtain ⟨d, hd⟩ := hden _ r hr
          refine ⟨(r.num * (d : ℤ)).toNat, Set.mem_univ _, ?_⟩
          dsimp only
          have hcast : (((r.num * (d : ℤ)).toNat : ℕ) : ℚ) = (r.num : ℚ) * (d : ℚ) := by
            have : (((r.num * (d : ℤ)).toNat : ℕ) : ℤ) = r.num * (d : ℤ) :=
              Int.toNat_of_nonneg (mul_nonneg (Rat.num_nonneg.mpr hr_pos.le) (Nat.cast_nonneg d))
            exact_mod_cast this
          have hD_q : ((D : ℕ) : ℚ) = (r.den : ℚ) * (d : ℚ) := by exact_mod_cast hd
          have hd0 : (d : ℚ) ≠ 0 := by
            intro hd0; rw [hd0, mul_zero] at hD_q; exact (Nat.cast_ne_zero.mpr D.ne_zero) hD_q
          rw [hcast, hD_q, mul_div_mul_right _ _ hd0, Rat.num_div_den]
        have hwf : (Set.univ : Set ℕ).IsWF := wellFounded_lt.wellFoundedOn
        exact (Set.IsPWO.image_of_monotone hwf.isPWO fun a b hab ↦
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)).mono hsub
      have hlim_c : puiseuxCoeff (slidingLimit seq) q =
          puiseuxCoeff (seq (Classical.choose (hstab q))) q := by
        rw [slidingLimit_def, dite_eq_right hfin_not, dite_eq_left hstab,
          dite_eq_left hmem_all, dite_eq_left hpwo_all]
        rfl
      rw [hlim_c]
      let M := max (m + 1) (Classical.choose (hstab q))
      have h1 := hstab_q M (le_max_left _ _)
      have h2 := Classical.choose_spec (hstab q) M (le_max_right _ _)
      exact h2.symm.trans h1
    rw [hlim_coeff, hcoeff_γ]
  have hγ_in_h : γ ∈ R_h := hlim_eq_γ ▸ hlim_mem_h
  have hγ_ord_1 : (1 : WithTop ℚ) ≤ puiseuxOrder γ :=
    one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf (Finset.inter_subset_left hγ_in_h)
  obtain ⟨c_0, hc0_ne, _, _, hstep_0, _⟩ := hstep 0
  obtain ⟨m₀, _, hm₀_gt⟩ := hγ_freq 0
  have hs0_le : s 0 ≤ s m₀ := hs_strict.monotone (Nat.zero_le m₀)
  have hseq1_γ : (s 0 : WithTop ℚ) < puiseuxOrder (seq 1 - γ) := by
    rw [coe_lt_puiseuxOrder_iff]; intro r hr
    rw [puiseuxCoeff_sub]
    have hr_le : r ≤ s m₀ := hr.trans hs0_le
    have hγ_r : puiseuxCoeff (seq (m₀ + 1)) r = puiseuxCoeff γ r := by
      have h0 := (coe_lt_puiseuxOrder_iff.mp hm₀_gt) r hr_le
      exact sub_eq_zero.mp (puiseuxCoeff_sub (seq (m₀ + 1)) γ r ▸ h0)
    by_cases hm0_eq : m₀ = 0
    · subst hm0_eq; rw [← hγ_r, sub_self]
    · have h1m : 1 ≤ m₀ + 1 := Nat.succ_le_succ (Nat.zero_le m₀)
      have hr_lt_s1 : r < s 1 := lt_of_le_of_lt hr (hs_strict zero_lt_one)
      rw [← hγ_r, hcoeff_after 1 (m₀ + 1) r h1m hr_lt_s1, sub_self]
  have hϕ_γ_ord : puiseuxOrder (ϕ - γ) = (s 0 : WithTop ℚ) := by
    have hsub : ϕ - γ =
        TauCeti.puiseuxField.single ℂ (s 0) (-(c_0 : ℂ)) + (seq 1 - γ) := by
      change seq 0 - γ = _
      rw [hstep_0]
      ext q; simp [puiseuxCoeff_sub, puiseuxCoeff_add, puiseuxCoeff_single]; split_ifs <;> ring
    rw [hsub, puiseuxOrder_add_eq_left]
    · exact puiseuxOrder_single (s 0) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc0_ne))
    · rw [puiseuxOrder_single (s 0) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc0_ne))]
      exact hseq1_γ
  have hdist_h_ge : (s 0 : WithTop ℚ) ≤ orderDist ϕ R_h := by
    rw [orderDist_of_nonempty ⟨γ, hγ_in_h⟩, ← hϕ_γ_ord]
    exact Finset.le_sup' (fun δ ↦ puiseuxOrder (ϕ - δ)) hγ_in_h
  have hdist_f_le : orderDist ϕ R_f ≤ (s 0 : WithTop ℚ) :=
    lemma_distant_sliding_part1 hf hf0 h0_pos (hinv 0).2.2.2.1
      (fun β hβ ↦ (mem_realPuiseuxRoots_iff hf).mp hβ)
      (Or.inr (one_le_newtonEdgeSlope_of_one_le_order hf hf0 hϕ1
        (fun hr ↦ (hinv 0).2.2.2.1 hr.2)))
  have hf_le_h : orderDist ϕ R_f ≤ orderDist ϕ R_h := hdist_f_le.trans hdist_h_ge
  have hell_le_one : arcSeparationExp ϕ R_f R_g R_h ≤ 1 := by
    have h1_le_dh : ((1 : ℚ) : WithTop ℚ) ≤ orderDist ϕ R_h := by
      rw [orderDist_of_nonempty ⟨γ, hγ_in_h⟩]
      refine le_trans ?_ (Finset.le_sup' (fun δ ↦ puiseuxOrder (ϕ - δ)) hγ_in_h)
      rw [sub_eq_add_neg]
      refine le_trans (le_min hϕ1 ?_) (min_le_puiseuxOrder_add ϕ (-γ))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hγ_ord_1
    cases hdf : orderDist ϕ R_f with
    | top =>
      rw [hdf] at hf_le_h
      have htop_h : orderDist ϕ R_h = ⊤ := top_le_iff.mp hf_le_h
      cases hdg : orderDist ϕ R_g <;> simp [arcSeparationExp_def, hdf, hdg, htop_h]
    | coe df =>
      cases hdg : orderDist ϕ R_g with
      | top =>
        cases hdh : orderDist ϕ R_h with
        | top => simp [arcSeparationExp_def, hdf, hdg, hdh]
        | coe dh =>
          rw [hdf, hdh, WithTop.coe_le_coe] at hf_le_h
          have hdh_pos : 0 < dh :=
            lt_of_lt_of_le zero_lt_one (WithTop.coe_le_coe.mp (hdh ▸ h1_le_dh))
          simp only [arcSeparationExp_def, hdf, hdg, hdh, min_top_right, hdh_pos.ne', ↓reduceIte]
          exact (div_le_one hdh_pos).mpr hf_le_h
      | coe dg =>
        cases hdh : orderDist ϕ R_h with
        | top =>
          rw [arcSeparationExp_def, hdf, hdg, hdh, ← WithTop.coe_min]
          simp
        | coe dh =>
          rw [hdf, hdh, WithTop.coe_le_coe] at hf_le_h
          have hdh_pos : 0 < dh :=
            lt_of_lt_of_le zero_lt_one (WithTop.coe_le_coe.mp (hdh ▸ h1_le_dh))
          rw [arcSeparationExp_eq_div hdf hdg hdh hdh_pos.ne', div_le_one hdh_pos]
          exact (min_le_left df dg).trans hf_le_h
  exact not_lt_of_ge hell_le_one hell_gt_one

/-- For mini-regular real analytic germs $f, g$ vanishing at $(0, 0)$, every real Puiseux series
$\phi$ of order at least `1` satisfies $\ell(\phi) \le \mathscr{L}_+(V_f, V_g)$. -/
theorem arcSeparationExp_le_separationLojasiewiczPlus {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ) :
    arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤
      separationLojasiewiczPlus f g := by
  by_contra hnot
  push Not at hnot
  have hinv := greedyClaim1Seq_inv hf hg hf0 hg0 hϕ1 hϕ_real hnot
  have hstep := greedyClaim1Seq_step_props hf hg hf0 hg0 hinv hnot
  exact greedyClaim1Seq_false hf hg hf0 hg0 hϕ1 hinv hstep hnot

/-- Negative-half-plane counterpart: every real Puiseux series $\phi$ of order at least `1`
satisfies $\ell_{\overline{f}, \overline{g}}(\phi) \le \mathscr{L}_-(V_f, V_g)$. -/
theorem arcSeparationExp_reflectY_le_separationLojasiewiczMinus {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ1 : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ) (hϕ_real : IsRealPuiseux ϕ) :
    arcSeparationExp ϕ (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
      (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) ≤
    separationLojasiewiczMinus f g := by
  rw [separationLojasiewiczMinus_def]
  exact arcSeparationExp_le_separationLojasiewiczPlus hf.reflectY hg.reflectY
    (by simp [hf0]) (by simp [hg0]) hϕ1 hϕ_real

/-! ### 3. Convergent Realization of Pair Approximations and Puiseux Sharpness -/

/-- Every generic pair approximation
$\gamma \in \mathcal{V}_a(f \cdot g)(\text{genericSeparationParam } f\; g)$ has order at least `1`,
is a real Puiseux series, does not belong to `realPuiseuxRoots f ∩ realPuiseuxRoots g`, and is
realized by a convergent real Puiseux function `(φ, hφ)` at $0^+$. -/
theorem realPairApproxFinset_generic_convergent {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    {γ : PuiseuxSeries}
    (hγ : γ ∈ realPairApproxFinset
      (puiseuxRoots (fun x y ↦ f x y * g x y)) (genericSeparationParam f g)) :
    (1 : WithTop ℚ) ≤ puiseuxOrder γ ∧
      IsRealPuiseux γ ∧
      γ ∉ ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : Finset PuiseuxSeries) ∧
      ∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ), toPuiseuxOfConv φ hφ = γ := by
  classical
  rw [realPairApproxFinset_def, Finset.mem_image] at hγ
  obtain ⟨⟨γ₁, γ₂⟩, hmem, rfl⟩ := hγ
  obtain ⟨hprod, hpair⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hγ₁, hγ₂⟩ := Finset.mem_product.mp hprod
  obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hpair.1)
  let c := genericSeparationParam f g
  have hp_eq : pairApprox γ₁ γ₂ c = rhoApprox γ₁ ρ c := by
    simp [pairApprox_def, hρ]
  have hreal : IsRealPuiseux (pairApprox γ₁ γ₂ c) :=
    (isRealPairApprox_iff_isRealPuiseux_pairApprox hpair.1 c).mp hpair
  have hfg : IsMiniRegularInX (fun x y ↦ f x y * g x y) (m_f + m_g) := hf.mul hg
  have hγ₁_1 : (1 : WithTop ℚ) ≤ puiseuxOrder γ₁ :=
    one_le_puiseuxOrder_of_mem_puiseuxRoots hfg hγ₁
  have hγ₂_1 : (1 : WithTop ℚ) ≤ puiseuxOrder γ₂ :=
    one_le_puiseuxOrder_of_mem_puiseuxRoots hfg hγ₂
  have hρ_1 : 1 ≤ ρ := by
    have h1 : (1 : WithTop ℚ) ≤ (ρ : WithTop ℚ) := by
      rw [← hρ, sub_eq_add_neg]
      refine le_trans (le_min hγ₁_1 ?_) (min_le_puiseuxOrder_add γ₁ (-γ₂))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hγ₂_1
    exact WithTop.coe_le_coe.mp h1
  have htr_1 : (1 : WithTop ℚ) ≤ puiseuxOrder (truncLt γ₁ ρ) := by
    change ((1 : ℚ) : WithTop ℚ) ≤ _
    rw [coe_le_puiseuxOrder_iff]; intro q hq
    rw [puiseuxCoeff_truncLt]
    split_ifs with hlt
    · exact (coe_le_puiseuxOrder_iff.mp hγ₁_1) q hq
    · rfl
  have hord_1 : (1 : WithTop ℚ) ≤ puiseuxOrder (pairApprox γ₁ γ₂ c) := by
    rw [hp_eq, rhoApprox_def]
    exact le_trans (le_min htr_1 (one_le_puiseuxOrder_single_of_one_le hρ_1 c))
      (min_le_puiseuxOrder_add _ _)
  have hnot_mem : ¬ (pairApprox γ₁ γ₂ c ∈ realPuiseuxRoots f ∧
      pairApprox γ₁ γ₂ c ∈ realPuiseuxRoots g) := by
    rintro ⟨hf_mem, hg_mem⟩
    obtain ⟨_, hgen⟩ := notMem_badGenericCoeffs_spec (genericSeparationParam_notMem f g)
    refine hgen hγ₁ hγ₂ hpair.1 hρ _
      (Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hf_mem, hg_mem⟩))) ?_
    rw [hp_eq, rhoApprox_def, add_sub_cancel_left, puiseuxCoeff_single,
      ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
  have hconv : ∃ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
      toPuiseuxOfConv φ hφ = pairApprox γ₁ γ₂ c := by
    rw [hp_eq]
    exact exists_conv_of_isRealPuiseux_rhoApprox (hp_eq ▸ hreal)
  exact ⟨hord_1, hreal, by simpa [Finset.mem_inter] using hnot_mem, hconv⟩

private theorem cast_fold_max_le_of_forall {S : Finset ℚ} {β : ℝ} (hβ1 : (1 : ℝ) ≤ β)
    (hS : ∀ q ∈ S, (q : ℝ) ≤ β) : ((S.fold max 1 id : ℚ) : ℝ) ≤ β := by
  induction S using Finset.induction with
  | empty => simpa using hβ1
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx, Rat.cast_max]
    exact max_le (hS x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))

/-- Canonical Puiseux-arc sharpness for the separation Łojasiewicz exponent: for mini-regular real
analytic germs $f, g$ vanishing at $(0, 0)$, the rational number
$L := \max\{\mathscr{L}_+(V_f, V_g), \mathscr{L}_-(V_f, V_g)\}$ satisfies $1 \le L$, dominates
`arcSeparationExp` on all $+y$ and $-y$ formal real Puiseux series of order at least `1`, and is
the least real upper bound among all $\beta \in \mathbb{R}$ dominating `arcSeparationExp` on
convergent $+y$ and $-y$ real Puiseux branches outside the common real root set. -/
theorem puiseuxSeparationExp_eq_max {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    let L : ℚ := max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g)
    1 ≤ L ∧
    (∀ ϕ : PuiseuxSeries, (1 : WithTop ℚ) ≤ puiseuxOrder ϕ → IsRealPuiseux ϕ →
      arcSeparationExp ϕ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) ≤ L) ∧
    (∀ ϕ : PuiseuxSeries, (1 : WithTop ℚ) ≤ puiseuxOrder ϕ → IsRealPuiseux ϕ →
      arcSeparationExp ϕ (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
        (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) ≤ L) ∧
    (∀ β : ℝ,
      (∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
        (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) →
        toPuiseuxOfConv φ hφ ∉
          ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : Finset PuiseuxSeries) →
        (arcSeparationExp (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) (realPuiseuxRoots g)
          (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : ℝ) ≤ β) →
      (∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
        (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) →
        toPuiseuxOfConv φ hφ ∉
          ((by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) :
            Finset PuiseuxSeries) →
        (arcSeparationExp (toPuiseuxOfConv φ hφ)
          (realPuiseuxRoots (reflectY f)) (realPuiseuxRoots (reflectY g))
          (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) : ℝ) ≤
          β) →
      (L : ℝ) ≤ β) := by
  intro L
  classical
  refine ⟨le_trans (one_le_separationLojasiewiczPlus f g) (le_max_left _ _),
    fun ϕ hϕ1 hϕ_real ↦
      (arcSeparationExp_le_separationLojasiewiczPlus hf hg hf0 hg0 hϕ1 hϕ_real).trans
        (le_max_left _ _),
    fun ϕ hϕ1 hϕ_real ↦
      (arcSeparationExp_reflectY_le_separationLojasiewiczMinus hf hg hf0 hg0 hϕ1 hϕ_real).trans
        (le_max_right _ _),
    fun β hβ_pos hβ_neg ↦ ?_⟩
  have hβ1 : (1 : ℝ) ≤ β := by
    let bad₁ : Finset ℝ := insert 0
      ((realPuiseuxRoots f ∪ realPuiseuxRoots g).image fun δ ↦ (puiseuxCoeff δ 1).re)
    obtain ⟨c₁, hc₁⟩ := Infinite.exists_notMem_finset bad₁
    have hc₁_0 : c₁ ≠ 0 := fun h0 ↦ hc₁ (by simp [bad₁, h0])
    let ψ := rhoApprox 0 1 c₁
    have hψ_eq : ψ = TauCeti.puiseuxField.single ℂ 1 (c₁ : ℂ) := by
      ext q; simp [ψ, rhoApprox_def, puiseuxCoeff_truncLt]
    have hψ_real : IsRealPuiseux ψ :=
      isRealPuiseux_rhoApprox_iff.mpr fun q ↦ by simp [puiseuxCoeff_truncLt]
    obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := exists_conv_of_isRealPuiseux_rhoApprox hψ_real
    have hψ_ord : (1 : WithTop ℚ) ≤ puiseuxOrder ψ := by
      rw [hψ_eq, puiseuxOrder_single 1 (Complex.ofReal_ne_zero.mpr hc₁_0)]
      exact le_rfl
    have hψ_ne_union : ∀ δ ∈ realPuiseuxRoots f ∪ realPuiseuxRoots g, ψ ≠ δ := by
      intro δ hδ h_eq
      apply hc₁
      rw [Finset.mem_insert]
      refine Or.inr (Finset.mem_image.mpr ⟨δ, hδ, ?_⟩)
      rw [← h_eq, hψ_eq, puiseuxCoeff_single, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
        Complex.ofReal_re]
    have hRf1 : ∀ δ ∈ realPuiseuxRoots f, (1 : WithTop ℚ) ≤ puiseuxOrder δ := fun δ hδ ↦
      one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hδ
    have hRg1 : ∀ δ ∈ realPuiseuxRoots g, (1 : WithTop ℚ) ≤ puiseuxOrder δ := fun δ hδ ↦
      one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg hδ
    obtain ⟨df, _, hdf⟩ := exists_pos_orderDist_of_forall_ne hψ_ord
      (fun δ hδ ↦ hψ_ne_union δ (Finset.mem_union_left _ hδ)) hRf1
    obtain ⟨dg, _, hdg⟩ := exists_pos_orderDist_of_forall_ne hψ_ord
      (fun δ hδ ↦ hψ_ne_union δ (Finset.mem_union_right _ hδ)) hRg1
    obtain ⟨dh, hdh_pos, hdh⟩ := exists_pos_orderDist_of_forall_ne hψ_ord
      (fun δ hδ ↦ hψ_ne_union δ (Finset.mem_union_left _ (Finset.inter_subset_left hδ)))
      (fun δ hδ ↦ hRf1 δ (Finset.inter_subset_left hδ))
    have h1_ell : 1 ≤ arcSeparationExp ψ (realPuiseuxRoots f) (realPuiseuxRoots g)
        (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) :=
      (one_le_arcSeparationExp_and_gt_iff hψ_ord Finset.inter_subset_left
        Finset.inter_subset_right hRf1 hRg1 hdf hdg hdh hdh_pos).1
    have hψ_not_inter :
        ψ ∉ (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := fun hmem ↦
      hψ_ne_union ψ (Finset.mem_union_left _ (Finset.inter_subset_left hmem)) rfl
    have hle_β := hβ_pos φ₁ hφ₁ (hφ₁_eq.symm ▸ hψ_ord) (hφ₁_eq.symm ▸ hψ_not_inter)
    rw [hφ₁_eq] at hle_β
    exact le_trans (by exact_mod_cast h1_ell) hle_β
  rw [show (L : ℝ) = max (separationLojasiewiczPlus f g : ℝ) (separationLojasiewiczMinus f g : ℝ)
    from Rat.cast_max _ _]
  refine max_le ?_ ?_
  · rw [separationLojasiewiczPlus_def, separationExpPlus_def]
    refine cast_fold_max_le_of_forall hβ1 fun q hq ↦ ?_
    obtain ⟨γ, hγ_mem, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hγ1, _, hγ_not_h, φ, hφ, hφ_eq⟩ := realPairApproxFinset_generic_convergent hf hg hγ_mem
    have hle := hβ_pos φ hφ (hφ_eq.symm ▸ hγ1) (by convert hγ_not_h using 1; rw [hφ_eq])
    simpa [hφ_eq] using hle
  · rw [separationLojasiewiczMinus_def, separationLojasiewiczPlus_def, separationExpPlus_def]
    refine cast_fold_max_le_of_forall hβ1 fun q hq ↦ ?_
    obtain ⟨γ, hγ_mem, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hγ1, _, hγ_not_h, φ, hφ, hφ_eq⟩ :=
      realPairApproxFinset_generic_convergent hf.reflectY hg.reflectY hγ_mem
    have hle := hβ_neg φ hφ (hφ_eq.symm ▸ hγ1) (by convert hγ_not_h using 1; rw [hφ_eq])
    simpa [hφ_eq] using hle

end Papers.arxiv_2603_15532

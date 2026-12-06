module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2604_14924.EnvelopeDuality

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concave Envelope Right Derivative, Conjugate Points, and Dual Growth

Formalization of the right-hand derivative `(U^{**})'_+`, the envelope Inada condition,
bounded-interval decomposition of the concavification gap, conjugate point `I(y)`, conjugate
dual point `Λ(x)`, and polynomial dual growth assumptions.

## Main declarations

* `concaveEnvRightDeriv`, `concaveEnvRightSlope`: real and extended-real right-hand derivatives
  of `U^{**}`.
* `HasEnvelopeInada`, `piecewiseHarmonicSlopeUtility`: envelope Inada condition, bounded-interval
  decomposition `exists_countable_disjoint_Ioo_concavificationGap`, and counterexample.
* `conjPoint`, `conjDualPoint`: generalized inverse `I(y)` and dual minimizer `Λ(x)`.
* `conjPoint_mem_effDom`, `conjPoint_notMem_concavificationGap`,
  `utility_conjPoint_sub_mul_eq_conj`, `utilityConj_lt_top`: attainment and finiteness.
* `antitoneOn_conjPoint`, `continuousWithinAt_Ici_conjPoint`, `tendsto_conjPoint_zero_atTop`,
  `tendsto_conjPoint_atTop`: monotonicity, right-continuity, and boundary limits.
* `HasPolynomialDualGrowth`, `global_conjPoint_poly_bound`,
  `global_concaveEnv_conjPoint_poly_bound`, `global_utilityConj_poly_bound`: polynomial bounds.

## Source correspondence

* Assumption 2 and following counterexample: `HasEnvelopeInada`,
  `piecewiseHarmonicSlopeUtility`, `isAdmissibleUtility_piecewiseHarmonicSlopeUtility`,
  `not_hasEnvelopeInada_piecewiseHarmonicSlopeUtility`.
* Lemma 3.1(c)–(d) under Inada:
  `concavificationGap_component_eq_Ioo`, `exists_countable_disjoint_Ioo_concavificationGap`.
* Lemma 3.2 and Eqs. (3.3)–(3.4): `conjPoint`,
  `conjPoint_mem_effDom`, `utility_conjPoint_sub_mul_eq_conj`, `utilityConj_lt_top`,
  `antitoneOn_conjPoint`, `continuousWithinAt_Ici_conjPoint`, `tendsto_conjPoint_zero_atTop`,
  `tendsto_conjPoint_atTop`, `exists_conjPoint_lt_of_pos`.
* Assumption 3: `HasPolynomialDualGrowth` and global polynomial bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter Set Topology

/-! ### 5. Right-Hand Slope/Derivative and Envelope Inada Condition -/

section EnvelopeRightDeriv

/-- Real right-hand derivative `(U^{**})'_+(x)` of the concave envelope. -/
def concaveEnvRightDeriv (U : ℝ → EReal) (x : ℝ) : ℝ :=
  derivWithin (concaveEnvReal U) (Set.Ioi x) x

theorem concaveEnvRightDeriv_def (U : ℝ → EReal) (x : ℝ) :
    concaveEnvRightDeriv U x = derivWithin (concaveEnvReal U) (Set.Ioi x) x := by rfl

/-- Extended-real right-hand slope `sup_{z > x} (U^{**}(z) - U^{**}(x)) / (z - x)` of `U^{**}`. -/
def concaveEnvRightSlope (U : ℝ → EReal) (x : ℝ) : EReal :=
  ⨆ z ∈ Set.Ioi x, (((concaveEnvReal U z - concaveEnvReal U x) / (z - x) : ℝ) : EReal)

theorem concaveEnvRightSlope_def (U : ℝ → EReal) (x : ℝ) :
    concaveEnvRightSlope U x =
      ⨆ z ∈ Set.Ioi x, (((concaveEnvReal U z - concaveEnvReal U x) / (z - x) : ℝ) : EReal) := by rfl

section RightDerivProps

variable {U : ℝ → EReal} {L : ℝ}

theorem hasDerivWithinAt_concaveEnvReal_Ioi (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ Set.Ioi L) :
    HasDerivWithinAt (concaveEnvReal U) (concaveEnvRightDeriv U x) (Set.Ioi x) x :=
  concaveOn_hasDerivWithinAt_right (concaveOn_concaveEnvReal hU)
    (by rw [hU.interior_effDom_eq_Ioi]; exact hx)

theorem concaveEnvReal_le_tangent_of_rightDeriv (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ Set.Ioi L) {z : ℝ} (hz : z ∈ effDom U) :
    concaveEnvReal U z ≤ concaveEnvReal U x + concaveEnvRightDeriv U x * (z - x) := by
  have hxdom := hU.Ioi_subset_effDom hx
  have hxint : x ∈ interior (effDom U) := by rw [hU.interior_effDom_eq_Ioi]; exact hx
  have hconc := concaveOn_concaveEnvReal hU
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hsl : concaveEnvRightDeriv U x ≤
        (concaveEnvReal U x - concaveEnvReal U z) / (x - z) := by
      have := (concaveOn_rightDeriv_le_leftDeriv hconc hxint).trans
        (hconc.le_slope_of_hasDerivWithinAt_Iio hz hxdom hzx
          (concaveOn_hasDerivWithinAt_left hconc hxint))
      rwa [slope_def_field] at this
    linarith [(le_div_iff₀ (sub_pos.2 hzx)).1 hsl]
  · simp
  · have hsl : (concaveEnvReal U z - concaveEnvReal U x) / (z - x) ≤ concaveEnvRightDeriv U x := by
      have := hconc.slope_le_of_hasDerivWithinAt_Ioi hxdom hz hxz
        (hasDerivWithinAt_concaveEnvReal_Ioi hU hx)
      rwa [slope_def_field] at this
    linarith [(div_le_iff₀ (sub_pos.2 hxz)).1 hsl]

theorem concaveEnvRightDeriv_pos (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ Set.Ioi L) : 0 < concaveEnvRightDeriv U x := by
  obtain ⟨M₀, hM₀⟩ := mem_atTop_sets.1 (hU.tendsto_atTop (Ioi_mem_atTop (concaveEnvReal U x)))
  let M : ℝ := max M₀ (x + 1)
  have hMx : x < M := by dsimp only [M]; linarith [le_max_right M₀ (x + 1)]
  have hMdom := hU.Ioi_subset_effDom (hx.trans hMx)
  have h1 : concaveEnvReal U x < concaveEnvReal U M :=
    lt_of_lt_of_le (hM₀ M (le_max_left M₀ (x + 1))) (le_concaveEnvReal_of_mem hU hMdom)
  exact pos_of_mul_pos_left
    (by linarith [concaveEnvReal_le_tangent_of_rightDeriv hU hx hMdom]) (sub_pos.2 hMx).le

theorem antitoneOn_concaveEnvRightDeriv (hU : IsAdmissibleUtility U L) :
    AntitoneOn (concaveEnvRightDeriv U) (Set.Ioi L) := by
  have hmono := (concaveOn_concaveEnvReal hU).neg.monotoneOn_rightDeriv
  rw [hU.interior_effDom_eq_Ioi] at hmono
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  have hconv : ∀ w, derivWithin (-concaveEnvReal U) (Set.Ioi w) w =
      -derivWithin (concaveEnvReal U) (Set.Ioi w) w := fun w ↦
    derivWithin.neg (f := concaveEnvReal U) (s := Set.Ioi w) (x := w)
  dsimp only at h
  rw [hconv x, hconv y, neg_le_neg_iff] at h
  exact h

theorem concaveEnvRightSlope_eq_coe_rightDeriv (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ Set.Ioi L) :
    concaveEnvRightSlope U x = (concaveEnvRightDeriv U x : EReal) := by
  have hle_top : concaveEnvRightSlope U x ≤ (concaveEnvRightDeriv U x : EReal) := by
    rw [concaveEnvRightSlope_def]
    refine iSup_le fun z ↦ iSup_le fun hz ↦ EReal.coe_le_coe_iff.2 ?_
    have htan := concaveEnvReal_le_tangent_of_rightDeriv hU hx
      (hU.Ioi_subset_effDom (hx.trans (Set.mem_Ioi.1 hz)))
    exact (div_le_iff₀ (sub_pos.2 (Set.mem_Ioi.1 hz))).2 (by linarith)
  refine le_antisymm hle_top ?_
  have htop : concaveEnvRightSlope U x ≠ ⊤ := fun h ↦
    EReal.coe_ne_top _ (top_le_iff.1 (h ▸ hle_top))
  have hbot : concaveEnvRightSlope U x ≠ ⊥ := by
    have hle := le_biSup (fun z ↦
      (((concaveEnvReal U z - concaveEnvReal U x) / (z - x) : ℝ) : EReal))
      (Set.mem_Ioi.2 (lt_add_one x))
    rw [← concaveEnvRightSlope_def] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  by_contra! hlt
  let ε : ℝ := (concaveEnvRightDeriv U x - (concaveEnvRightSlope U x).toReal) / 2
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_concaveEnvReal_Ioi hU hx)
  have hmem : slope (concaveEnvReal U) x ⁻¹' Set.Ioi (concaveEnvRightDeriv U x - ε) ∈
      𝓝[>] x :=
    htend (Ioi_mem_nhds (a := concaveEnvRightDeriv U x - ε) (by dsimp only [ε]; linarith))
  have hex : ∃ z, z ∈ Set.Ioi x ∧ slope (concaveEnvReal U) x z ∈
      Set.Ioi (concaveEnvRightDeriv U x - ε) :=
    (Filter.Eventually.and (f := 𝓝[>] x) self_mem_nhdsWithin hmem).exists
  obtain ⟨z, hz2, hz1⟩ := hex
  have hle := le_biSup (fun w ↦
    (((concaveEnvReal U w - concaveEnvReal U x) / (w - x) : ℝ) : EReal)) hz2
  rw [← concaveEnvRightSlope_def, ← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
  rw [Set.mem_Ioi, slope_def_field] at hz1
  dsimp only [ε] at hz1; linarith

theorem continuousWithinAt_Ici_concaveEnvRightDeriv (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ Set.Ioi L) :
    ContinuousWithinAt (concaveEnvRightDeriv U) (Set.Ici x) x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_concaveEnvReal_Ioi hU hx)
  have hmem : slope (concaveEnvReal U) x ⁻¹' Set.Ioi (concaveEnvRightDeriv U x - ε / 2) ∈
      𝓝[>] x :=
    htend (Ioi_mem_nhds (a := concaveEnvRightDeriv U x - ε / 2) (by linarith))
  have hex : ∃ y, y ∈ Set.Ioi x ∧ slope (concaveEnvReal U) x y ∈
      Set.Ioi (concaveEnvRightDeriv U x - ε / 2) :=
    (Filter.Eventually.and (f := 𝓝[>] x) self_mem_nhdsWithin hmem).exists
  obtain ⟨y, hy2, hy1⟩ := hex
  have hxy : x < y := Set.mem_Ioi.1 hy2
  have hcont_f : ContinuousAt (concaveEnvReal U) x :=
    (continuousOn_concaveEnvReal hU).continuousAt
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) hU.Ioi_subset_effDom)
  have hcont_g : ContinuousAt (fun z ↦ (concaveEnvReal U y - concaveEnvReal U z) / (y - z)) x :=
    (continuousAt_const.sub hcont_f).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.2 hxy.ne')
  have hgx : concaveEnvRightDeriv U x - ε / 2 <
      (concaveEnvReal U y - concaveEnvReal U x) / (y - x) := by
    rw [Set.mem_Ioi, slope_def_field] at hy1; exact hy1
  let η : ℝ := (concaveEnvReal U y - concaveEnvReal U x) / (y - x) -
    (concaveEnvRightDeriv U x - ε / 2)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.1 hcont_g η (sub_pos.2 hgx)
  refine ⟨min δ₁ (y - x), lt_min hδ₁ (sub_pos.2 hxy), fun z hz hdist ↦ ?_⟩
  have hxz : x ≤ z := Set.mem_Ici.1 hz
  have hzy : z < y := by
    have h1 := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxz)] at h1; linarith
  have hgz : concaveEnvRightDeriv U x - ε / 2 <
      (concaveEnvReal U y - concaveEnvReal U z) / (y - z) := by
    have h2 := hball (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h2; dsimp only [η] at h2; linarith
  have hzL : z ∈ Set.Ioi L := lt_of_lt_of_le hx hxz
  have htan := concaveEnvReal_le_tangent_of_rightDeriv hU hzL (hU.Ioi_subset_effDom (hx.trans hxy))
  have hle_dz : (concaveEnvReal U y - concaveEnvReal U z) / (y - z) ≤
      concaveEnvRightDeriv U z := (div_le_iff₀ (sub_pos.2 hzy)).2 (by linarith)
  have hdz_le := antitoneOn_concaveEnvRightDeriv hU hx hzL hxz
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hdz_le)]; linarith

theorem tendsto_concaveEnvRightDeriv_nhdsGT_of_Ioi (hU : IsAdmissibleUtility U L)
    (hIoi : effDom U = Set.Ioi L) :
    Tendsto (concaveEnvRightDeriv U) (𝓝[>] L) atTop := by
  rw [tendsto_atTop]; intro M
  let K : ℝ := concaveEnvReal U (L + 1) - max M 0 - 1
  have hK : concaveEnv U L < (K : EReal) := by
    have hbot : U L = ⊥ := eq_bot_iff_notMem_effDom.2 (by simp [hIoi])
    rw [concaveEnv_at_left_endpoint hU, hbot]; exact EReal.bot_lt_coe K
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((upperSemicontinuous_concaveEnv hU).isOpen_preimage (K : EReal)) L hK
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right L (lt_min hδ zero_lt_one))] with x hx
  have hx1 : x < L + 1 := lt_of_lt_of_le hx.2 (by linarith [min_le_right δ 1])
  have hcx := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
    exact lt_of_lt_of_le (sub_lt_iff_lt_add'.2 hx.2) (min_le_left _ _))
  rw [Set.mem_preimage, Set.mem_Iio, ← coe_concaveEnvReal_eq hU (hU.Ioi_subset_effDom hx.1),
    EReal.coe_lt_coe_iff] at hcx
  have htan := concaveEnvReal_le_tangent_of_rightDeriv hU hx.1 (hU.Ioi_subset_effDom (lt_add_one L))
  have hmul : concaveEnvRightDeriv U x * (L + 1 - x) ≤ concaveEnvRightDeriv U x :=
    mul_le_of_le_one_right (concaveEnvRightDeriv_pos hU hx.1).le (by linarith [hx.1])
  dsimp only [K] at hcx
  have hmaxM : M ≤ max M 0 := le_max_left M 0
  linarith

end RightDerivProps

/-- Envelope Inada condition on `U^{**}`: `\lim_{x \to \infty} (U^{**})'_+(x) = 0`, and when
`dom U = (L, ∞)` is open, `\lim_{x \downarrow L} (U^{**})'_+(x) = \infty`. -/
structure HasEnvelopeInada (U : ℝ → EReal) (L : ℝ) : Prop where
  tendsto_atTop : Tendsto (concaveEnvRightDeriv U) atTop (𝓝 0)
  tendsto_nhdsGT_of_Ioi :
    effDom U = Set.Ioi L → Tendsto (concaveEnvRightDeriv U) (𝓝[>] L) atTop

theorem hasEnvelopeInada_def (U : ℝ → EReal) (L : ℝ) :
    HasEnvelopeInada U L ↔
      Tendsto (concaveEnvRightDeriv U) atTop (𝓝 0) ∧
      (effDom U = Set.Ioi L → Tendsto (concaveEnvRightDeriv U) (𝓝[>] L) atTop) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem HasEnvelopeInada.of_tendsto_atTop {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (htop : Tendsto (concaveEnvRightDeriv U) atTop (𝓝 0)) : HasEnvelopeInada U L :=
  ⟨htop, fun hIoi ↦ tendsto_concaveEnvRightDeriv_nhdsGT_of_Ioi hU hIoi⟩

section GapWithInada

variable {U : ℝ → EReal} {L : ℝ}

theorem concavificationGap_component_eq_Ioo (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {x : ℝ} (hx : x ∈ concavificationGap U) :
    ∃ a b, L ≤ a ∧ a < b ∧ connectedComponentIn (concavificationGap U) x = Set.Ioo a b ∧
      a ∉ concavificationGap U ∧ b ∉ concavificationGap U := by
  rcases concavificationGap_component_dichotomy hU hx with hIoo | ⟨a, hLa, hC, _⟩
  · exact hIoo
  · exfalso
    have hsub : Set.Ioi a ⊆ concavificationGap U := by
      rw [← hC]; exact connectedComponentIn_subset _ x
    have hIoo_sub : ∀ b : ℝ, a < b → Set.Ioo a b ⊆ concavificationGap U :=
      fun b _ _ hz ↦ hsub hz.1
    obtain ⟨m, c, haff⟩ := affine_on_Ioo_subset_concavificationGap hU (lt_add_one a)
      (hIoo_sub (a + 1) (lt_add_one a))
    have haff_all : ∀ z ∈ Set.Ioi a, concaveEnvReal U z = m * z + c := fun z hz ↦ by
      let b := max (a + 1) (z + 1)
      have h1b : a < b := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
      obtain ⟨m', c', haff'⟩ := affine_on_Ioo_subset_concavificationGap hU h1b (hIoo_sub b h1b)
      have h1 := haff (a + 1 / 3) ⟨by linarith, by linarith⟩
      have h2 := haff (a + 2 / 3) ⟨by linarith, by linarith⟩
      have h1' := haff' (a + 1 / 3) ⟨by linarith, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
      have h2' := haff' (a + 2 / 3) ⟨by linarith, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
      have hm : m = m' := by
        have hdiff : (m - m') * (1 / 3) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right (by norm_num))
      have hc : c = c' := by subst hm; linarith
      rw [haff' z ⟨hz, lt_of_lt_of_le (lt_add_one z) (le_max_right _ _)⟩, hm, hc]
    have hmpos : 0 < m := by
      have h1 := haff_all (a + 1) (by simp)
      have h2 := haff_all (a + 2) (by simp)
      have hlt := strictMonoOn_concaveEnvReal hU
        (hU.Ioi_subset_effDom (by linarith [hLa] : L < a + 1))
        (hU.Ioi_subset_effDom (by linarith [hLa] : L < a + 2))
        (by linarith : a + 1 < a + 2)
      rw [h1, h2] at hlt
      linarith
    have hderiv_const : ∀ z, max a L < z → concaveEnvRightDeriv U z = m := fun z hz ↦ by
      have hza := lt_of_le_of_lt (le_max_left _ _) hz
      have hev : (fun w ↦ concaveEnvReal U w) =ᶠ[𝓝[>] z] fun w ↦ m * w + c := by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_one z)] with w hw
        exact haff_all w (hza.trans hw.1)
      have hlin : HasDerivWithinAt (fun w ↦ m * w + c) m (Set.Ioi z) z := by
        simpa using (((hasDerivAt_id z).const_mul m).add_const c).hasDerivWithinAt
      exact (hlin.congr_of_eventuallyEq hev (haff_all z hza)).derivWithin (uniqueDiffWithinAt_Ioi z)
    have htend_m : Tendsto (concaveEnvRightDeriv U) atTop (𝓝 m) :=
      tendsto_nhds_of_eventually_eq
        ((eventually_gt_atTop (max a L)).mono fun z hz ↦ hderiv_const z hz)
    exact hmpos.ne' (tendsto_nhds_unique htend_m hInada.tendsto_atTop)

theorem exists_countable_disjoint_Ioo_concavificationGap (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) :
    ∃ a b : ℕ → ℝ, (∀ k, L ≤ a k ∧ a k ≤ b k) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      concavificationGap U = ⋃ k, Set.Ioo (a k) (b k) ∧
      (∀ k, a k < b k → ∃ m c : ℝ, ∀ z ∈ Set.Ioo (a k) (b k), concaveEnvReal U z = m * z + c) := by
  classical
  obtain ⟨𝒞, h𝒞c, h𝒞props, h𝒞disj, h𝒞union⟩ := concavificationGap_eq_countable_components hU
  by_cases hne : 𝒞.Nonempty
  · obtain ⟨f, hf⟩ := h𝒞c.exists_eq_range hne
    have hf_mem : ∀ n, f n ∈ 𝒞 := fun n ↦ by rw [hf]; exact Set.mem_range_self n
    have hcomp : ∀ n, ∃ a b : ℝ, L ≤ a ∧ a < b ∧ f n = Set.Ioo a b := fun n ↦ by
      obtain ⟨_, _, _, x, hxS, hxC⟩ := h𝒞props (f n) (hf_mem n)
      obtain ⟨a, b, hLa, hab, hC, _, _⟩ := concavificationGap_component_eq_Ioo hU hInada hxS
      exact ⟨a, b, hLa, hab, hxC.trans hC⟩
    let a : ℕ → ℝ := fun n ↦ if ∃ k < n, f k = f n then L else (hcomp n).choose
    let b : ℕ → ℝ := fun n ↦ if ∃ k < n, f k = f n then L else (hcomp n).choose_spec.choose
    have hIoo : ∀ n, Set.Ioo (a n) (b n) = if ∃ k < n, f k = f n then ∅ else f n := fun n ↦ by
      by_cases h : ∃ k < n, f k = f n
      · simp [a, b, h]
      · simp only [a, b, h, ↓reduceIte]; exact (hcomp n).choose_spec.choose_spec.2.2.symm
    refine ⟨a, b, fun k ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
    · by_cases h : ∃ j < k, f j = f k
      · simp [a, b, h]
      · simp only [a, b, h, ↓reduceIte]
        have hs := (hcomp k).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1.le⟩
    · intro i j hij
      wlog hij_lt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hij_lt) hij.symm)).symm
      rw [hIoo i, hIoo j]
      by_cases hi : ∃ k < i, f k = f i
      · simp [hi]
      · by_cases hj : ∃ k < j, f k = f j
        · simp [hj]
        · simp only [hi, hj, ↓reduceIte]
          exact h𝒞disj (hf_mem i) (hf_mem j) (fun heq ↦ hj ⟨i, hij_lt, heq⟩)
    · rw [h𝒞union]; ext z; simp only [Set.mem_sUnion, Set.mem_iUnion]; constructor
      · rintro ⟨C, hC, hzC⟩
        obtain ⟨n, hn⟩ := Set.mem_range.1 (hf ▸ hC : C ∈ Set.range f)
        let m := Nat.find (⟨n, hn⟩ : ∃ k, f k = C)
        have hm_eq := Nat.find_spec (⟨n, hn⟩ : ∃ k, f k = C)
        have hm_min : ¬ ∃ k < m, f k = f m := fun ⟨k, hk, hkf⟩ ↦
          Nat.find_min (⟨n, hn⟩ : ∃ k, f k = C) hk (hkf.trans hm_eq)
        refine ⟨m, ?_⟩
        rw [hIoo m]; simp only [hm_min, ↓reduceIte]; rwa [hm_eq]
      · rintro ⟨n, hzn⟩; rw [hIoo n] at hzn
        by_cases h : ∃ k < n, f k = f n
        · simp [h] at hzn
        · simp only [h, ↓reduceIte] at hzn; exact ⟨f n, hf_mem n, hzn⟩
    · have hnot : ¬ ∃ j < k, f j = f k := fun h ↦ by
        simp only [a, b, h, ↓reduceIte] at hk; exact lt_irrefl L hk
      have hsub : Set.Ioo (a k) (b k) ⊆ concavificationGap U := by
        rw [hIoo k]; simp only [hnot, ↓reduceIte, h𝒞union]
        exact Set.subset_sUnion_of_mem (hf_mem k)
      exact affine_on_Ioo_subset_concavificationGap hU hk hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ L, fun _ ↦ L, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ by simp, ?_,
      fun _ h ↦ absurd h (lt_irrefl L)⟩
    simp [h𝒞union, hne]

end GapWithInada

/-! #### Counterexample Violating the Envelope Inada Condition -/

/-- Piecewise linear utility on `[1, ∞)` with slope `1 / n` on `[n, n + 1)` (`n ≥ 1`), and `⊥`
on `(-∞, 1)`. -/
def piecewiseHarmonicSlopeUtility (x : ℝ) : EReal :=
  if 1 ≤ x then
    let n : ℕ := Nat.floor x
    (((n : ℝ) + (x - (n : ℝ)) / (n : ℝ) : ℝ) : EReal)
  else ⊥

theorem piecewiseHarmonicSlopeUtility_def (x : ℝ) :
    piecewiseHarmonicSlopeUtility x =
      if 1 ≤ x then
        let n : ℕ := Nat.floor x
        (((n : ℝ) + (x - (n : ℝ)) / (n : ℝ) : ℝ) : EReal)
      else ⊥ := by rfl

private lemma phsu_realVal {x : ℝ} (hx : 1 ≤ x) :
    realVal piecewiseHarmonicSlopeUtility x =
      (Nat.floor x : ℝ) + (x - (Nat.floor x : ℝ)) / (Nat.floor x : ℝ) := by
  simp only [realVal_def, piecewiseHarmonicSlopeUtility_def, hx, ↓reduceIte]
  norm_cast

private lemma effDom_phsu : effDom piecewiseHarmonicSlopeUtility = Set.Ici 1 := by
  ext x; simp only [mem_effDom_iff, Set.mem_Ici]
  dsimp only [piecewiseHarmonicSlopeUtility]
  split_ifs with hx
  · exact ⟨fun _ ↦ hx, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hx⟩

private lemma phsu_real_le_self {x : ℝ} (hx : 1 ≤ x) :
    realVal piecewiseHarmonicSlopeUtility x ≤ x := by
  rw [phsu_realVal hx]
  have h1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.floor_pos.2 hx
  linarith [div_le_self (sub_nonneg.2 (Nat.floor_le (by linarith))) h1]

private lemma phsu_real_nat {n : ℕ} (hn : 1 ≤ n) :
    realVal piecewiseHarmonicSlopeUtility n = n := by
  rw [phsu_realVal (by exact_mod_cast hn), Nat.floor_natCast]; simp

theorem isAdmissibleUtility_piecewiseHarmonicSlopeUtility :
    IsAdmissibleUtility piecewiseHarmonicSlopeUtility 1 := by
  have hdom : effDom piecewiseHarmonicSlopeUtility = Set.Ici 1 := effDom_phsu
  have hne : ∀ x : ℝ, piecewiseHarmonicSlopeUtility x ≠ ⊤ := fun x ↦ by
    rw [piecewiseHarmonicSlopeUtility_def]; dsimp only
    split_ifs <;> [exact EReal.coe_ne_top _; exact bot_ne_top]
  have hmono : MonotoneOn (realVal piecewiseHarmonicSlopeUtility)
      (effDom piecewiseHarmonicSlopeUtility) := by
    intro x hx y hy hxy
    rw [hdom] at hx hy; simp only [Set.mem_Ici] at hx hy
    rw [phsu_realVal hx, phsu_realVal hy]
    have hxlt : x - (Nat.floor x : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x]
    have hyn : 0 ≤ y - (Nat.floor y : ℝ) := sub_nonneg.2 (Nat.floor_le (by linarith))
    have hfx1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.floor_pos.2 hx
    have hfy1 : (1 : ℝ) ≤ Nat.floor y := by exact_mod_cast Nat.floor_pos.2 hy
    rcases eq_or_lt_of_le (Nat.floor_mono hxy) with hfeq | hflt
    · rw [hfeq]; gcongr
    · have h1 : (Nat.floor x : ℝ) + 1 ≤ Nat.floor y := by exact_mod_cast hflt
      have hfx0 : (0 : ℝ) < Nat.floor x := by linarith
      have hfy0 : (0 : ℝ) ≤ Nat.floor y := by linarith
      have hdiv1 : (x - (Nat.floor x : ℝ)) / (Nat.floor x : ℝ) < 1 :=
        (div_lt_one hfx0).2 (lt_of_lt_of_le hxlt hfx1)
      have hdiv2 : 0 ≤ (y - (Nat.floor y : ℝ)) / (Nat.floor y : ℝ) :=
        div_nonneg hyn hfy0
      linarith
  have hderiv_nhds : ∀ x : ℝ, 1 ≤ x → x ∉ Set.range ((↑) : ℕ → ℝ) →
      HasDerivAt (realVal piecewiseHarmonicSlopeUtility) (1 / (Nat.floor x : ℝ)) x :=
    fun x hx hxN ↦ by
      let n : ℕ := Nat.floor x
      have hne_n : (n : ℝ) < x := lt_of_le_of_ne (Nat.floor_le (by linarith)) (fun h ↦ hxN ⟨n, h⟩)
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.floor_pos.2 hx
      have hev : (fun z ↦ (n : ℝ) + (z - (n : ℝ)) / (n : ℝ)) =ᶠ[𝓝 x]
          realVal piecewiseHarmonicSlopeUtility := by
        filter_upwards [Ioo_mem_nhds hne_n (Nat.lt_floor_add_one x)] with z hz
        have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg n) hz.1.le
        have hzn : Nat.floor z = n := (Nat.floor_eq_iff hz0).2 ⟨hz.1.le, hz.2⟩
        rw [phsu_realVal (h1n.trans hz.1.le), hzn]
      have hlin : HasDerivAt (fun z : ℝ ↦ (n : ℝ) + (z - (n : ℝ)) / (n : ℝ)) (1 / (n : ℝ)) x := by
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id x).sub_const (n : ℝ)).div_const (n : ℝ)).const_add (n : ℝ)
      exact hlin.congr_of_eventuallyEq hev.symm
  refine ⟨Or.inl hdom, hne, ⟨Set.range ((↑) : ℕ → ℝ), Set.countable_range _, ?_, ?_⟩,
    hmono, ?_, ?_, ⟨1, 1, fun x hx ↦ ?_⟩⟩
  · intro x ⟨hx, hxN⟩
    exact (hderiv_nhds x (by rw [hdom] at hx; exact hx) hxN).differentiableAt
  · rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun x hx ↦ hx),
        (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left] with x ⟨hx, hxN⟩ hx1
      rw [hdom] at hx; rw [(hderiv_nhds x hx hxN).deriv]
      have hpos : (0 : ℝ) < Nat.floor x := by exact_mod_cast Nat.floor_pos.2 hx1
      exact ha.trans (by positivity)
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
      filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun x hx ↦ hx),
        (eventually_ge_atTop (max (N : ℝ) 1)).filter_mono inf_le_left] with x ⟨hx, hxN⟩ hxN1
      rw [hdom] at hx; rw [(hderiv_nhds x hx hxN).deriv]
      have hNb : 1 / b < Nat.floor x :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_floor ((le_max_left _ _).trans hxN1))
      exact (one_div_lt hb ((one_div_pos.2 hb).trans hNb)).1 hNb
  · rw [tendsto_atTop_atTop]; intro M; refine ⟨max M 0 + 2, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by linarith [le_max_right M 0]
    rw [phsu_realVal hx1]
    have hnn : 0 ≤ (x - (Nat.floor x : ℝ)) / (Nat.floor x : ℝ) :=
      div_nonneg (sub_nonneg.2 (Nat.floor_le (by linarith))) (by positivity)
    linarith [Nat.sub_one_lt_floor x, le_max_left M 0]
  · intro x y hy
    rcases lt_or_ge x 1 with hx1 | hx1
    · filter_upwards [Iio_mem_nhds hx1] with z hz
      have hzb : piecewiseHarmonicSlopeUtility z = ⊥ := by
        simp [piecewiseHarmonicSlopeUtility_def, not_le.2 hz]
      have hxb : piecewiseHarmonicSlopeUtility x = ⊥ := by
        simp [piecewiseHarmonicSlopeUtility_def, not_le.2 hx1]
      simpa [hzb, hxb] using hy
    · let n : ℕ := Nat.floor x
      have hcont : ContinuousAt (fun z : ℝ ↦ (((n : ℝ) + (z - (n : ℝ)) / (n : ℝ) : ℝ) : EReal)) x :=
        continuous_coe_real_ereal.continuousAt.comp
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).div_const _))
      have hy' : (((n : ℝ) + (x - (n : ℝ)) / (n : ℝ) : ℝ) : EReal) < y := by
        simpa [piecewiseHarmonicSlopeUtility_def, hx1] using hy
      filter_upwards [Iio_mem_nhds (Nat.lt_floor_add_one x),
        hcont.preimage_mem_nhds (Iio_mem_nhds hy')] with z hz hzy
      rcases lt_or_ge z 1 with hz1 | hz1
      · have hzb : piecewiseHarmonicSlopeUtility z = ⊥ := by
          simp [piecewiseHarmonicSlopeUtility_def, not_le.2 hz1]
        exact lt_of_le_of_lt (by rw [hzb]; exact bot_le) hy
      · rcases le_total z x with hzx | hxz
        · have hle : piecewiseHarmonicSlopeUtility z ≤ piecewiseHarmonicSlopeUtility x := by
            rw [← coe_realVal_eq (by rw [hdom]; exact hz1) (hne z),
              ← coe_realVal_eq (by rw [hdom]; exact hx1) (hne x), EReal.coe_le_coe_iff]
            exact hmono (by rw [hdom]; exact hz1) (by rw [hdom]; exact hx1) hzx
          exact lt_of_le_of_lt hle hy
        · have hfz : Nat.floor z = n :=
            le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (by linarith)).2
              (by simpa [Nat.cast_succ] using hz))) (Nat.floor_mono hxz)
          simpa [piecewiseHarmonicSlopeUtility_def, hz1, hfz] using hzy
  · rw [hdom] at hx; simp only [Set.mem_Ici] at hx; linarith [phsu_real_le_self hx]

theorem concaveEnvReal_piecewiseHarmonicSlopeUtility {x : ℝ} (hx : 1 ≤ x) :
    concaveEnvReal piecewiseHarmonicSlopeUtility x = x := by
  have hU := isAdmissibleUtility_piecewiseHarmonicSlopeUtility
  have hdom : effDom piecewiseHarmonicSlopeUtility = Set.Ici 1 := effDom_phsu
  have hxdom : x ∈ effDom piecewiseHarmonicSlopeUtility := by rw [hdom]; exact hx
  refine le_antisymm (concaveEnvReal_le_of_concaveOn hU (h := fun z ↦ z)
    ⟨hU.convex_effDom, fun u _ v _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩
    (fun z hz ↦ phsu_real_le_self (by rw [hdom] at hz; exact hz)) x hxdom) ?_
  have hle1 : (x : EReal) ≤ concaveEnv piecewiseHarmonicSlopeUtility x := by
    rw [concaveEnv_def]
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    rcases le_or_gt 1 y with hy1 | hy1
    · have hV1 : ((1 - y : ℝ) : EReal) ≤ utilityConj piecewiseHarmonicSlopeUtility y := by
        have h1dom : (1 : ℝ) ∈ effDom piecewiseHarmonicSlopeUtility := by rw [hdom]; exact le_rfl
        have h := sub_le_utilityConj h1dom y
        rw [← hU.coe_realVal_eq h1dom, ← EReal.coe_sub,
          show realVal piecewiseHarmonicSlopeUtility 1 = 1 from by
            simpa using phsu_real_nat le_rfl] at h
        simpa using h
      have hV_exact : utilityConj piecewiseHarmonicSlopeUtility y ≤ ((1 - y : ℝ) : EReal) := by
        rw [utilityConj_le_iff]; intro z hz
        have hz1 : 1 ≤ z := by rw [hdom] at hz; exact hz
        rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        nlinarith [phsu_real_le_self hz1]
      rw [le_antisymm hV_exact hV1, ← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
    · have htop : utilityConj piecewiseHarmonicSlopeUtility y = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; intro M
        obtain ⟨n, hn⟩ := exists_nat_gt (M / (1 - y))
        let N : ℕ := max n 1
        have hN1 : 1 ≤ N := le_max_right n 1
        have hNdom : (N : ℝ) ∈ effDom piecewiseHarmonicSlopeUtility := by
          rw [hdom]; change (1 : ℝ) ≤ N; exact_mod_cast hN1
        have hsub := sub_le_utilityConj hNdom y
        rw [← hU.coe_realVal_eq hNdom, ← EReal.coe_sub, phsu_real_nat hN1] at hsub
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n 1
        have hmul := (div_lt_iff₀ (sub_pos.2 hy1)).1 (lt_of_lt_of_le hn hnN)
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hsub
      rw [htop, EReal.top_add_coe]; exact le_top
  rw [← coe_concaveEnvReal_eq hU hxdom, EReal.coe_le_coe_iff] at hle1; exact hle1

theorem utilityConj_piecewiseHarmonicSlopeUtility_eq_top {y : ℝ} (hy1 : y < 1) :
    utilityConj piecewiseHarmonicSlopeUtility y = ⊤ := by
  have hU := isAdmissibleUtility_piecewiseHarmonicSlopeUtility
  rw [EReal.eq_top_iff_forall_lt]; intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (1 - y))
  let N : ℕ := max n 1
  have hN1 : 1 ≤ N := le_max_right n 1
  have hNdom : (N : ℝ) ∈ effDom piecewiseHarmonicSlopeUtility := by
    rw [effDom_phsu]; change (1 : ℝ) ≤ N; exact_mod_cast hN1
  have hsub := sub_le_utilityConj hNdom y
  rw [← hU.coe_realVal_eq hNdom, ← EReal.coe_sub, phsu_real_nat hN1] at hsub
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n 1
  have hmul := (div_lt_iff₀ (sub_pos.2 hy1)).1 (lt_of_lt_of_le hn hnN)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hsub

theorem not_hasEnvelopeInada_piecewiseHarmonicSlopeUtility :
    ¬ HasEnvelopeInada piecewiseHarmonicSlopeUtility 1 := by
  intro hInada
  have hderiv : ∀ x : ℝ, 1 < x → concaveEnvRightDeriv piecewiseHarmonicSlopeUtility x = 1 :=
    fun x hx ↦ by
      have hev : concaveEnvReal piecewiseHarmonicSlopeUtility =ᶠ[𝓝[>] x] fun z ↦ z := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact concaveEnvReal_piecewiseHarmonicSlopeUtility (hx.trans (Set.mem_Ioi.1 hz)).le
      exact ((hasDerivAt_id x).hasDerivWithinAt.congr_of_eventuallyEq hev
        (concaveEnvReal_piecewiseHarmonicSlopeUtility hx.le)).derivWithin (uniqueDiffWithinAt_Ioi x)
  exact one_ne_zero (tendsto_nhds_unique (tendsto_nhds_of_eventually_eq
    ((eventually_gt_atTop 1).mono fun x hx ↦ hderiv x hx)) hInada.tendsto_atTop)

end EnvelopeRightDeriv

/-! ### 6. Conjugate Point `I`, Conjugate Dual Point `Λ`, and Lemma `lem:form of I` -/

section ConjugatePoint

/-- Conjugate point `I(y) := inf { x ∈ dom U | (U^{**})'_+(x) ≤ y }` for `y > 0`. -/
def conjPoint (U : ℝ → EReal) (y : ℝ) : ℝ :=
  sInf {x ∈ effDom U | concaveEnvRightSlope U x ≤ (y : EReal)}

theorem conjPoint_def (U : ℝ → EReal) (y : ℝ) :
    conjPoint U y = sInf {x ∈ effDom U | concaveEnvRightSlope U x ≤ (y : EReal)} := by rfl

/-- Conjugate dual point `Λ(x) := inf { y > 0 | V(y) + x * y ≤ U^{**}(x) }`. -/
def conjDualPoint (U : ℝ → EReal) (x : ℝ) : ℝ :=
  sInf {y ∈ Set.Ioi (0 : ℝ) | utilityConj U y + ((x * y : ℝ) : EReal) ≤ concaveEnv U x}

theorem conjDualPoint_def (U : ℝ → EReal) (x : ℝ) :
    conjDualPoint U x =
      sInf {y ∈ Set.Ioi (0 : ℝ) | utilityConj U y + ((x * y : ℝ) : EReal) ≤ concaveEnv U x} :=
  by rfl

section ConjPointProps

variable {U : ℝ → EReal} {L : ℝ}

private lemma conjPoint_set_nonempty (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) :
    {x ∈ effDom U | concaveEnvRightSlope U x ≤ (y : EReal)}.Nonempty := by
  obtain ⟨M, hM⟩ := mem_atTop_sets.1 (hInada.tendsto_atTop (Metric.ball_mem_nhds 0 hy))
  let x : ℝ := max M (L + 1)
  have hxL : L < x := by dsimp only [x]; linarith [le_max_right M (L + 1)]
  refine ⟨x, hU.Ioi_subset_effDom hxL, ?_⟩
  rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff]
  have hxball : concaveEnvRightDeriv U x ∈ Metric.ball 0 y := hM x (le_max_left M (L + 1))
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hxball
  exact hxball.2.le

private lemma conjPoint_set_bddBelow (hU : IsAdmissibleUtility U L) (y : ℝ) :
    BddBelow {x ∈ effDom U | concaveEnvRightSlope U x ≤ (y : EReal)} :=
  ⟨L, fun _ hx ↦ hU.effDom_subset_Ici hx.1⟩

theorem L_le_conjPoint (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : L ≤ conjPoint U y :=
  le_csInf (conjPoint_set_nonempty hU hInada hy) fun _ hx ↦ hU.effDom_subset_Ici hx.1

theorem conjPoint_mem_effDom (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : conjPoint U y ∈ effDom U := by
  rcases hU.dom_cases with hIci | hIoi
  · rw [hIci]; exact L_le_conjPoint hU hInada hy
  · rw [hIoi, Set.mem_Ioi]
    obtain ⟨a, ha, hgt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hInada.tendsto_nhdsGT_of_Ioi hIoi) (Ioi_mem_atTop y))
    refine lt_of_lt_of_le ha ?_
    refine le_csInf (conjPoint_set_nonempty hU hInada hy) fun z ⟨hzdom, hzle⟩ ↦ ?_
    have hzL : L < z := by rw [hIoi] at hzdom; exact hzdom
    by_contra! hza
    have hzd : concaveEnvRightDeriv U z ≤ y := by
      rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hzL, EReal.coe_le_coe_iff] at hzle
    have hgtz : y < concaveEnvRightDeriv U z := hgt ⟨hzL, hza⟩
    linarith

theorem concaveEnvRightDeriv_le_of_conjPoint_lt (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y x : ℝ} (hy : 0 < y) (hx : conjPoint U y < x) :
    concaveEnvRightDeriv U x ≤ y := by
  obtain ⟨z, ⟨hzdom, hzle⟩, hzx⟩ :=
    (csInf_lt_iff (conjPoint_set_bddBelow hU y) (conjPoint_set_nonempty hU hInada hy)).1 hx
  have hxL : L < x := lt_of_le_of_lt (hU.effDom_subset_Ici hzdom) hzx
  rcases eq_or_lt_of_le (hU.effDom_subset_Ici hzdom) with rfl | hzL
  · have hmem : x ∈ Set.Ioi L := hxL
    have hle : (concaveEnvReal U x - concaveEnvReal U L) / (x - L) ≤ y := by
      have h1 := le_biSup (fun w ↦
        (((concaveEnvReal U w - concaveEnvReal U L) / (w - L) : ℝ) : EReal)) hmem
      rw [← concaveEnvRightSlope_def] at h1
      exact EReal.coe_le_coe_iff.1 (h1.trans hzle)
    have htan := concaveEnvReal_le_tangent_of_rightDeriv hU hxL hzdom
    have hdiv : concaveEnvRightDeriv U x ≤ (concaveEnvReal U x - concaveEnvReal U L) / (x - L) :=
      (le_div_iff₀ (sub_pos.2 hxL)).2 (by linarith)
    exact hdiv.trans hle
  · have hzd : concaveEnvRightDeriv U z ≤ y := by
      rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hzL, EReal.coe_le_coe_iff] at hzle
    exact (antitoneOn_concaveEnvRightDeriv hU hzL hxL hzx.le).trans hzd

theorem concaveEnvRightSlope_conjPoint_le (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    concaveEnvRightSlope U (conjPoint U y) ≤ (y : EReal) := by
  rw [concaveEnvRightSlope_def]
  refine iSup_le fun z ↦ iSup_le fun hz ↦ EReal.coe_le_coe_iff.2 ?_
  have hzI : conjPoint U y < z := Set.mem_Ioi.1 hz
  have hL_I : L ≤ conjPoint U y := L_le_conjPoint hU hInada hy
  have hzL : L < z := lt_of_le_of_lt hL_I hzI
  have hcont : ContinuousOn (concaveEnvReal U) (Set.Icc (conjPoint U y) z) :=
    (continuousOn_concaveEnvReal hU).mono fun w hw ↦ by
      rcases eq_or_lt_of_le hw.1 with rfl | hgt
      · exact conjPoint_mem_effDom hU hInada hy
      · exact hU.Ioi_subset_effDom (lt_of_le_of_lt hL_I hgt)
  rw [div_le_iff₀ (sub_pos.2 hzI)]
  have hmid : ∀ x ∈ Set.Ioo (conjPoint U y) z,
      concaveEnvReal U z - concaveEnvReal U x ≤ y * (z - x) := fun x hx ↦ by
    have hxL : L < x := lt_of_le_of_lt hL_I hx.1
    have htan := concaveEnvReal_le_tangent_of_rightDeriv hU hxL (hU.Ioi_subset_effDom hzL)
    have hdx := concaveEnvRightDeriv_le_of_conjPoint_lt hU hInada hy hx.1
    have hmul : concaveEnvRightDeriv U x * (z - x) ≤ y * (z - x) :=
      mul_le_mul_of_nonneg_right hdx (sub_pos.2 hx.2).le
    linarith
  have hle : concaveEnvReal U z - concaveEnvReal U (conjPoint U y) ≤
      y * (z - conjPoint U y) := by
    let g : ℝ → ℝ := fun x ↦ concaveEnvReal U z - concaveEnvReal U x - y * (z - x)
    have hgcont : ContinuousOn g (Set.Icc (conjPoint U y) z) :=
      (continuousOn_const.sub hcont).sub
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    have hg0 : g (conjPoint U y) ≤ 0 := by
      have htend : Tendsto g (𝓝[>] (conjPoint U y)) (𝓝 (g (conjPoint U y))) := by
        refine (hgcont (conjPoint U y) (left_mem_Icc.2 hzI.le)).tendsto.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT hzI] with w hw
        exact ⟨hw.1.le, hw.2.le⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hzI] with w hw
      dsimp only [g]; linarith [hmid w hw]
    dsimp only [g] at hg0; linarith
  linarith

theorem conjPoint_le_iff (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y x : ℝ} (hy : 0 < y) (hx : x ∈ effDom U) :
    conjPoint U y ≤ x ↔ concaveEnvRightSlope U x ≤ (y : EReal) := by
  refine ⟨fun hIx ↦ ?_, fun hle ↦ csInf_le (conjPoint_set_bddBelow hU y) ⟨hx, hle⟩⟩
  rcases eq_or_lt_of_le hIx with rfl | hlt
  · exact concaveEnvRightSlope_conjPoint_le hU hInada hy
  · have hxL : L < x := lt_of_le_of_lt (L_le_conjPoint hU hInada hy) hlt
    rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff]
    exact concaveEnvRightDeriv_le_of_conjPoint_lt hU hInada hy hlt

theorem conjPoint_notMem_concavificationGap (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    conjPoint U y ∉ concavificationGap U := by
  intro hmem
  obtain ⟨a, b, hLa, _, hC, _, _⟩ := concavificationGap_component_eq_Ioo hU hInada hmem
  have hmemC : conjPoint U y ∈ Set.Ioo a b := hC ▸ mem_connectedComponentIn hmem
  obtain ⟨m, c, haff⟩ := affine_on_Ioo_subset_concavificationGap hU (hmemC.1.trans hmemC.2)
    (fun z hz ↦ by
      have hsub : connectedComponentIn (concavificationGap U) (conjPoint U y) ⊆
          concavificationGap U := connectedComponentIn_subset _ _
      rw [hC] at hsub
      exact hsub hz)
  let z : ℝ := (a + conjPoint U y) / 2
  have hza : a < z := by dsimp only [z]; linarith [hmemC.1]
  have hzI : z < conjPoint U y := by dsimp only [z]; linarith [hmemC.1]
  have hzb : z < b := hzI.trans hmemC.2
  have hzL : L < z := lt_of_le_of_lt hLa hza
  have hIL : L < conjPoint U y := hzL.trans hzI
  have hderiv_at : ∀ w ∈ Set.Ioo a b, concaveEnvRightDeriv U w = m := fun w hw ↦ by
    have hev : concaveEnvReal U =ᶠ[𝓝[>] w] fun t ↦ m * t + c := by
      filter_upwards [Ioo_mem_nhdsGT hw.2] with t ht
      exact haff t ⟨hw.1.trans ht.1, ht.2⟩
    have hlin : HasDerivWithinAt (fun t ↦ m * t + c) m (Set.Ioi w) w := by
      simpa using (((hasDerivAt_id w).const_mul m).add_const c).hasDerivWithinAt
    exact (hlin.congr_of_eventuallyEq hev (haff w hw)).derivWithin (uniqueDiffWithinAt_Ioi w)
  have hslope_I : concaveEnvRightDeriv U (conjPoint U y) ≤ y := by
    have hs := concaveEnvRightSlope_conjPoint_le hU hInada hy
    rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hIL, EReal.coe_le_coe_iff] at hs
  have hz_le_y : concaveEnvRightSlope U z ≤ (y : EReal) := by
    rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hzL, EReal.coe_le_coe_iff,
      hderiv_at z ⟨hza, hzb⟩, ← hderiv_at (conjPoint U y) hmemC]
    exact hslope_I
  have hIz := csInf_le (conjPoint_set_bddBelow hU y) ⟨hU.Ioi_subset_effDom hzL, hz_le_y⟩
  change conjPoint U y ≤ z at hIz
  linarith

theorem concaveEnv_conjPoint_eq (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : concaveEnv U (conjPoint U y) = U (conjPoint U y) := by
  refine le_antisymm ?_ (le_concaveEnv U (conjPoint U y))
  by_contra! hlt
  exact conjPoint_notMem_concavificationGap hU hInada hy (mem_concavificationGap_iff.mpr hlt)

theorem concaveEnvReal_conjPoint_eq (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : concaveEnvReal U (conjPoint U y) = realVal U (conjPoint U y) := by
  simp only [concaveEnvReal_def, realVal_def, concaveEnv_conjPoint_eq hU hInada hy]

theorem concaveEnvReal_conjPoint_sub_mul_eq_conj (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    ((concaveEnvReal U (conjPoint U y) - y * conjPoint U y : ℝ) : EReal) = utilityConj U y := by
  have hIdom := conjPoint_mem_effDom hU hInada hy
  have hle_V : ((concaveEnvReal U (conjPoint U y) - y * conjPoint U y : ℝ) : EReal) ≤
      utilityConj U y := by
    have h1 := sub_le_utilityConj hIdom y
    rw [← hU.coe_realVal_eq hIdom, ← concaveEnvReal_conjPoint_eq hU hInada hy,
      ← EReal.coe_sub] at h1
    simpa [mul_comm] using h1
  refine le_antisymm hle_V ?_
  rw [utilityConj_le_iff]
  intro z hz
  rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hle_c : realVal U z ≤ concaveEnvReal U z := le_concaveEnvReal_of_mem hU hz
  have htan : concaveEnvReal U z ≤
      concaveEnvReal U (conjPoint U y) + y * (z - conjPoint U y) := by
    rcases eq_or_lt_of_le (L_le_conjPoint hU hInada hy) with hIL | hIL
    · rcases eq_or_lt_of_le (hIL ▸ hU.effDom_subset_Ici hz) with rfl | hzgt
      · simp
      · have hslope := concaveEnvRightSlope_conjPoint_le hU hInada hy
        have hmem : z ∈ Set.Ioi (conjPoint U y) := hzgt
        have h1 := (le_biSup (fun w ↦
          (((concaveEnvReal U w - concaveEnvReal U (conjPoint U y)) /
            (w - conjPoint U y) : ℝ) : EReal)) hmem)
        change _ ≤ concaveEnvRightSlope U (conjPoint U y) at h1
        have hle := EReal.coe_le_coe_iff.1 (h1.trans hslope)
        have hmul := (div_le_iff₀ (sub_pos.2 hzgt)).1 hle
        linarith
    · have htan0 := concaveEnvReal_le_tangent_of_rightDeriv hU hIL hz
      have hd : concaveEnvRightDeriv U (conjPoint U y) ≤ y := by
        have hs := concaveEnvRightSlope_conjPoint_le hU hInada hy
        rwa [concaveEnvRightSlope_eq_coe_rightDeriv hU hIL, EReal.coe_le_coe_iff] at hs
      rcases le_total (conjPoint U y) z with hIz | hzI
      · have hmul := mul_le_mul_of_nonneg_right hd (sub_nonneg.2 hIz)
        linarith
      · rcases eq_or_lt_of_le hzI with rfl | hzlt
        · simp
        · have hcont : ContinuousOn (fun w ↦ concaveEnvReal U w - y * (w - z))
              (Set.Icc z (conjPoint U y)) :=
            ((continuousOn_concaveEnvReal hU).mono fun w hw ↦ by
              rcases eq_or_lt_of_le hw.1 with rfl | hgt
              · exact hz
              · exact hU.Ioi_subset_effDom (lt_of_le_of_lt (hU.effDom_subset_Ici hz) hgt)).sub
              (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
          have htend : Tendsto (fun w ↦ concaveEnvReal U w - y * (w - z))
              (𝓝[<] (conjPoint U y))
              (𝓝 (concaveEnvReal U (conjPoint U y) - y * (conjPoint U y - z))) := by
            refine (hcont (conjPoint U y) (right_mem_Icc.2 hzlt.le)).tendsto.mono_left ?_
            rw [nhdsWithin_le_iff]
            filter_upwards [Ioo_mem_nhdsLT hzlt] with w hw
            exact ⟨hw.1.le, hw.2.le⟩
          have hge : concaveEnvReal U z ≤
              concaveEnvReal U (conjPoint U y) - y * (conjPoint U y - z) := by
            have hle_tend : 0 ≤ (concaveEnvReal U (conjPoint U y) - y * (conjPoint U y - z)) -
                concaveEnvReal U z := by
              have htend' : Tendsto
                  (fun w ↦ (concaveEnvReal U w - y * (w - z)) - concaveEnvReal U z)
                  (𝓝[<] (conjPoint U y))
                  (𝓝 ((concaveEnvReal U (conjPoint U y) - y * (conjPoint U y - z)) -
                    concaveEnvReal U z)) := htend.sub_const _
              refine ge_of_tendsto htend' ?_
              filter_upwards [Ioo_mem_nhdsLT hzlt] with w hw
              have hwL : L < w := lt_of_le_of_lt (hU.effDom_subset_Ici hz) hw.1
              have htanw := concaveEnvReal_le_tangent_of_rightDeriv hU hwL hz
              have hnot : ¬ (concaveEnvRightDeriv U w ≤ y) := by
                intro hle_w
                have hslope_w : concaveEnvRightSlope U w ≤ (y : EReal) := by
                  rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hwL, EReal.coe_le_coe_iff]
                  exact hle_w
                have hIw := (conjPoint_le_iff hU hInada hy (hU.Ioi_subset_effDom hwL)).2 hslope_w
                linarith [hw.2]
              have hdw : y < concaveEnvRightDeriv U w := lt_of_not_ge hnot
              have hmul : y * (w - z) < concaveEnvRightDeriv U w * (w - z) :=
                mul_lt_mul_of_pos_right hdw (sub_pos.2 hw.1)
              linarith
            linarith
          linarith
  linarith

theorem utility_conjPoint_sub_mul_eq_conj (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    U (conjPoint U y) - ((y * conjPoint U y : ℝ) : EReal) = utilityConj U y := by
  have hIdom := conjPoint_mem_effDom hU hInada hy
  rw [← concaveEnvReal_conjPoint_sub_mul_eq_conj hU hInada hy,
    ← concaveEnv_conjPoint_eq hU hInada hy, ← coe_concaveEnvReal_eq hU hIdom, ← EReal.coe_sub]

theorem utilityConj_lt_top (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : utilityConj U y < ⊤ := by
  rw [← concaveEnvReal_conjPoint_sub_mul_eq_conj hU hInada hy]
  exact EReal.coe_lt_top _

theorem utilityConj_ne_top (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : utilityConj U y ≠ ⊤ :=
  (utilityConj_lt_top hU hInada hy).ne

theorem coe_utilityConjReal_eq (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {y : ℝ} (hy : 0 < y) : (utilityConjReal U y : EReal) = utilityConj U y := by
  rw [utilityConjReal_def]
  exact EReal.coe_toReal (utilityConj_ne_top hU hInada hy) (utilityConj_ne_bot hU y)

theorem utilityConjReal_eq_realVal_conjPoint_sub (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    utilityConjReal U y = realVal U (conjPoint U y) - y * conjPoint U y := by
  rw [← EReal.coe_eq_coe_iff, coe_utilityConjReal_eq hU hInada hy,
    ← concaveEnvReal_conjPoint_sub_mul_eq_conj hU hInada hy,
    concaveEnvReal_conjPoint_eq hU hInada hy]

theorem antitoneOn_conjPoint (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    AntitoneOn (conjPoint U) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  refine csInf_le_csInf (conjPoint_set_bddBelow hU y₂)
    (conjPoint_set_nonempty hU hInada (Set.mem_Ioi.1 hy₁)) ?_
  intro x ⟨hxdom, hxslope⟩
  exact ⟨hxdom, hxslope.trans (EReal.coe_le_coe_iff.2 hy)⟩

theorem continuousWithinAt_Ici_conjPoint (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {y : ℝ} (hy : 0 < y) :
    ContinuousWithinAt (conjPoint U) (Set.Ici y) y := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le (L_le_conjPoint hU hInada hy) with hIL | hIL
  · refine ⟨1, zero_lt_one, fun y' hy' _ ↦ ?_⟩
    have hy'0 : 0 < y' := lt_of_lt_of_le hy hy'
    have hle := antitoneOn_conjPoint hU hInada hy hy'0 hy'
    have hge := L_le_conjPoint hU hInada hy'0
    have heq : conjPoint U y' = conjPoint U y := le_antisymm hle (hIL ▸ hge)
    simpa [heq, Real.dist_eq] using hε
  · let x : ℝ := max ((L + conjPoint U y) / 2) (conjPoint U y - ε / 2)
    have hxL : L < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hxI : x < conjPoint U y := max_lt (by linarith) (by linarith)
    have hdx_gt : y < concaveEnvRightDeriv U x := by
      by_contra! hle
      have hsl : concaveEnvRightSlope U x ≤ (y : EReal) := by
        rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff]; exact hle
      exact absurd ((conjPoint_le_iff hU hInada hy (hU.Ioi_subset_effDom hxL)).2 hsl)
        (not_le_of_gt hxI)
    refine ⟨concaveEnvRightDeriv U x - y, sub_pos.2 hdx_gt, fun y' hy' hdist ↦ ?_⟩
    have hy'0 : 0 < y' := lt_of_lt_of_le hy hy'
    have hle := antitoneOn_conjPoint hU hInada hy hy'0 hy'
    have hylt : y' < concaveEnvRightDeriv U x := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy')] at hdist
      linarith
    have hxlt : x < conjPoint U y' := by
      by_contra! hIx
      have hsl := (conjPoint_le_iff hU hInada hy'0 (hU.Ioi_subset_effDom hxL)).1 hIx
      rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff] at hsl
      linarith
    have hIeps : conjPoint U y - ε < conjPoint U y' := by
      have hxge : conjPoint U y - ε / 2 ≤ x := le_max_right _ _
      linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
    linarith

theorem tendsto_conjPoint_zero_atTop (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) :
    Tendsto (conjPoint U) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let x : ℝ := max M (L + 1)
  have hxL : L < x := by dsimp only [x]; linarith [le_max_right M (L + 1)]
  have hdx : 0 < concaveEnvRightDeriv U x := concaveEnvRightDeriv_pos hU hxL
  filter_upwards [Ioo_mem_nhdsGT hdx] with y hy
  have hxlt : x ≤ conjPoint U y := by
    by_contra! hIx
    have hsl := (conjPoint_le_iff hU hInada hy.1 (hU.Ioi_subset_effDom hxL)).1 hIx.le
    rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff] at hsl
    linarith [hy.2]
  exact le_trans (le_max_left M (L + 1)) hxlt

theorem tendsto_conjPoint_atTop_nhdsGT_of_Ioi (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hIoi : effDom U = Set.Ioi L) :
    Tendsto (conjPoint U) atTop (𝓝[>] L) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_atTop.2 fun ε hε ↦ ?_, (eventually_gt_atTop 0).mono fun y hy ↦ ?_⟩
  · let x : ℝ := L + ε / 2
    have hxL : L < x := by dsimp only [x]; linarith
    refine ⟨max (concaveEnvRightDeriv U x) 1, fun y hy ↦ ?_⟩
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hy)
    have hsl : concaveEnvRightSlope U x ≤ (y : EReal) := by
      rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff]
      exact (le_max_left _ _).trans hy
    have hIx := (conjPoint_le_iff hU hInada hy0 (hU.Ioi_subset_effDom hxL)).2 hsl
    have hLI := L_le_conjPoint hU hInada hy0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hLI)]
    dsimp only [x] at hIx; linarith
  · have hmem := conjPoint_mem_effDom hU hInada hy
    rwa [hIoi] at hmem

theorem tendsto_conjPoint_atTop_nhdsWithin_Ici (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (_hIci : effDom U = Set.Ici L) :
    Tendsto (conjPoint U) atTop (𝓝[≥] L) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_atTop.2 fun ε hε ↦ ?_,
    (eventually_gt_atTop 0).mono fun y hy ↦ L_le_conjPoint hU hInada hy⟩
  let x : ℝ := L + ε / 2
  have hxL : L < x := by dsimp only [x]; linarith
  refine ⟨max (concaveEnvRightDeriv U x) 1, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hy)
  have hsl : concaveEnvRightSlope U x ≤ (y : EReal) := by
    rw [concaveEnvRightSlope_eq_coe_rightDeriv hU hxL, EReal.coe_le_coe_iff]
    exact (le_max_left _ _).trans hy
  have hIx := (conjPoint_le_iff hU hInada hy0 (hU.Ioi_subset_effDom hxL)).2 hsl
  have hLI := L_le_conjPoint hU hInada hy0
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hLI)]
  dsimp only [x] at hIx; linarith

theorem tendsto_conjPoint_atTop (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) :
    Tendsto (conjPoint U) atTop (𝓝 L) := by
  rcases hU.dom_cases with hIci | hIoi
  · exact (tendsto_conjPoint_atTop_nhdsWithin_Ici hU hInada hIci).mono_right nhdsWithin_le_nhds
  · exact (tendsto_conjPoint_atTop_nhdsGT_of_Ioi hU hInada hIoi).mono_right nhdsWithin_le_nhds

theorem exists_conjPoint_lt_of_pos (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    ∃ y₁ y₂ : ℝ, 0 < y₁ ∧ 0 < y₂ ∧ conjPoint U y₂ < conjPoint U y₁ := by
  obtain ⟨y₂, hy₂⟩ := (((tendsto_conjPoint_atTop hU hInada).eventually
    (Iio_mem_nhds (lt_add_one L))).and (eventually_gt_atTop 0)).exists
  obtain ⟨y₁, hy₁⟩ := (((tendsto_conjPoint_zero_atTop hU hInada).eventually
    (Ioi_mem_atTop (L + 1))).and self_mem_nhdsWithin).exists
  exact ⟨y₁, y₂, hy₁.2, hy₂.2, hy₂.1.trans hy₁.1⟩

theorem conjPoint_not_const_Ioi (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    ¬ ∃ c : ℝ, ∀ y ∈ Set.Ioi (0 : ℝ), conjPoint U y = c := by
  rintro ⟨c, hc⟩
  obtain ⟨y₁, y₂, hy₁, hy₂, hlt⟩ := exists_conjPoint_lt_of_pos hU hInada
  rw [hc y₁ hy₁, hc y₂ hy₂] at hlt
  exact lt_irrefl c hlt

theorem concaveEnv_conjPoint_add_mul_le (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {x : ℝ} (hx : x ∈ effDom U) {y : ℝ} (hy : 0 < y) :
    concaveEnvReal U x ≤ utilityConjReal U y + x * y := by
  have h1 := biInf_le (fun z ↦ utilityConj U z + ((x * z : ℝ) : EReal)) (Set.mem_Ioi.2 hy)
  rw [← concaveEnv_def, ← coe_concaveEnvReal_eq hU hx,
    ← coe_utilityConjReal_eq hU hInada hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  exact h1

theorem conjDualPoint_eq_rightDeriv (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {x : ℝ} (hx : x ∈ Set.Ioi L) : conjDualPoint U x = concaveEnvRightDeriv U x := by
  let d := concaveEnvRightDeriv U x
  have hd_pos : 0 < d := concaveEnvRightDeriv_pos hU hx
  have hxdom := hU.Ioi_subset_effDom hx
  have hV_le : utilityConj U d ≤ ((concaveEnvReal U x - x * d : ℝ) : EReal) := by
    rw [utilityConj_le_iff]; intro z hz
    rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [le_concaveEnvReal_of_mem hU hz, concaveEnvReal_le_tangent_of_rightDeriv hU hx hz]
  set S_x := {y ∈ Set.Ioi (0 : ℝ) | utilityConj U y + ((x * y : ℝ) : EReal) ≤ concaveEnv U x}
  have hd_mem : d ∈ S_x := ⟨hd_pos, by
    rw [← coe_concaveEnvReal_eq hU hxdom]
    exact (add_le_add hV_le le_rfl).trans_eq (by norm_cast; ring)⟩
  have hd_le : ∀ y ∈ S_x, d ≤ y := fun y hy ↦ by
    have hy0 : 0 < y := hy.1
    have hxy : utilityConjReal U y + x * y ≤ concaveEnvReal U x := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_utilityConjReal_eq hU hInada hy0,
        coe_concaveEnvReal_eq hU hxdom]
      exact hy.2
    have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hasDerivWithinAt_concaveEnvReal_Ioi hU hx)
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hle_z := concaveEnv_conjPoint_add_mul_le hU hInada (hU.Ioi_subset_effDom (hx.trans hz)) hy0
    rw [slope_def_field]
    exact (div_le_iff₀ (sub_pos.2 hz)).2 (by linarith)
  rw [conjDualPoint_def]
  exact le_antisymm (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ hd_mem) (le_csInf ⟨d, hd_mem⟩ hd_le)

theorem conjDualPoint_mem_Ioi (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    {x : ℝ} (hx : x ∈ Set.Ioi L) :
    0 < conjDualPoint U x ∧
      utilityConj U (conjDualPoint U x) + ((x * conjDualPoint U x : ℝ) : EReal) =
        concaveEnv U x := by
  rw [conjDualPoint_eq_rightDeriv hU hInada hx]
  let d := concaveEnvRightDeriv U x
  have hd_pos : 0 < d := concaveEnvRightDeriv_pos hU hx
  have hxdom := hU.Ioi_subset_effDom hx
  have hV_le : utilityConj U d ≤ ((concaveEnvReal U x - x * d : ℝ) : EReal) := by
    rw [utilityConj_le_iff]; intro z hz
    rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [le_concaveEnvReal_of_mem hU hz, concaveEnvReal_le_tangent_of_rightDeriv hU hx hz]
  refine ⟨hd_pos, le_antisymm ?_ ?_⟩
  · rw [← coe_concaveEnvReal_eq hU hxdom]
    exact (add_le_add hV_le le_rfl).trans_eq (by norm_cast; ring)
  · exact concaveEnv_def U x ▸ biInf_le (fun z ↦ utilityConj U z + ((x * z : ℝ) : EReal))
      (Set.mem_Ioi.2 hd_pos)

end ConjPointProps

end ConjugatePoint

/-! ### 7. Polynomial Dual Growth Conditions and Global Bounds -/

section PolynomialDualGrowth

/-- Polynomial growth assumption for `I` near `0` and `U^{**}` near `L`. -/
def HasPolynomialDualGrowth (U : ℝ → EReal) (L : ℝ) : Prop :=
  ∃ (δ C₀ : ℝ) (M : ℕ), 0 < δ ∧ 0 < C₀ ∧ 0 < M ∧
    (∀ y ∈ Set.Ioo 0 δ, conjPoint U y ≤ C₀ * y ^ (-(M : ℤ))) ∧
    (∀ x ∈ Set.Ioo L (L + δ), |concaveEnvReal U x| ≤ C₀ * |x - L| ^ (-(M : ℤ)))

theorem hasPolynomialDualGrowth_def (U : ℝ → EReal) (L : ℝ) :
    HasPolynomialDualGrowth U L ↔
      ∃ (δ C₀ : ℝ) (M : ℕ), 0 < δ ∧ 0 < C₀ ∧ 0 < M ∧
        (∀ y ∈ Set.Ioo 0 δ, conjPoint U y ≤ C₀ * y ^ (-(M : ℤ))) ∧
        (∀ x ∈ Set.Ioo L (L + δ), |concaveEnvReal U x| ≤ C₀ * |x - L| ^ (-(M : ℤ))) :=
  Iff.rfl

section GlobalBounds

variable {U : ℝ → EReal} {L : ℝ}

theorem global_conjPoint_poly_bound (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {δ C₀ : ℝ} {M : ℕ}
    (hδ : 0 < δ) (_hC₀ : 0 < C₀) (_hM : 0 < M)
    (hb : ∀ y ∈ Set.Ioo 0 δ, conjPoint U y ≤ C₀ * y ^ (-(M : ℤ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      L ≤ conjPoint U y ∧ conjPoint U y ≤ C * (1 + y ^ (-(M : ℤ))) := by
  let y₀ : ℝ := δ / 2
  have hy₀_pos : 0 < y₀ := half_pos hδ
  let C : ℝ := max C₀ (max (|conjPoint U y₀|) 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun y hy ↦ ⟨L_le_conjPoint hU hInada hy, ?_⟩⟩
  by_cases hyδ : y < δ
  · have h1 := hb y ⟨hy, hyδ⟩
    have hpow_pos : 0 ≤ y ^ (-(M : ℤ)) := by positivity
    calc conjPoint U y ≤ C₀ * y ^ (-(M : ℤ)) := h1
      _ ≤ C * y ^ (-(M : ℤ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos
      _ ≤ C * (1 + y ^ (-(M : ℤ))) := mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
  · have hy0_le : y₀ ≤ y := by dsimp only [y₀]; linarith
    have hanti := antitoneOn_conjPoint hU hInada hy₀_pos hy hy0_le
    have hC1 : conjPoint U y₀ ≤ C :=
      (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hpow_nn : 0 ≤ y ^ (-(M : ℤ)) := by positivity
    calc conjPoint U y ≤ conjPoint U y₀ := hanti
      _ ≤ C := hC1
      _ ≤ C * (1 + y ^ (-(M : ℤ))) := le_mul_of_one_le_right hC_pos.le (by linarith)

private lemma global_concaveEnv_conjPoint_poly_bound_aux (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) {δ C₀ : ℝ} {M : ℕ}
    (hδ : 0 < δ) (hC₀ : 0 < C₀) (hM : 0 < M)
    (hbI : ∀ y ∈ Set.Ioo 0 δ, conjPoint U y ≤ C₀ * y ^ (-(M : ℤ)))
    (hbE : ∀ x ∈ Set.Ioo L (L + δ), |concaveEnvReal U x| ≤ C₀ * |x - L| ^ (-(M : ℤ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 0 < y →
      |concaveEnvReal U (conjPoint U y)| ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
  obtain ⟨C₂, hC₂, hI_bdd⟩ := global_conjPoint_poly_bound hU hInada hδ hC₀ hM hbI
  obtain ⟨A, B, hAB⟩ := hU.exists_linear_bound
  let C_low : ℝ := C₀ * (2 / δ) ^ (M : ℤ)
  let K_upper : ℝ := |A| * (|L| + C₂) + |B| + 1
  let K_lower : ℝ := C_low * (2 : ℝ) ^ M + δ / 2 + 1
  let K : ℝ := max K_upper K_lower
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun y hy ↦ ?_⟩
  have hIdom := conjPoint_mem_effDom hU hInada hy
  have hI_ge := (hI_bdd y hy).1
  have hI_le := (hI_bdd y hy).2
  have hpow_neg : 0 ≤ y ^ (-(M : ℤ)) := by positivity
  have hpow_pos : 0 ≤ y ^ (M : ℤ) := by positivity
  have hupper : concaveEnvReal U (conjPoint U y) ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
    have hlin := concaveEnvReal_le_linear_bound hU hAB hIdom
    have hIabs : |conjPoint U y| ≤ |L| + C₂ * (1 + y ^ (-(M : ℤ))) := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have hnegL : -|L| ≤ L := neg_abs_le L
        have hposC : 0 ≤ C₂ * (1 + y ^ (-(M : ℤ))) := by positivity
        linarith
      · have hposL : 0 ≤ |L| := abs_nonneg L
        linarith
    have h1 : A * conjPoint U y + B ≤ |A| * |conjPoint U y| + |B| := by
      have hle_a := le_abs_self (A * conjPoint U y + B)
      have habs_a := abs_add_le (A * conjPoint U y) B
      rw [abs_mul] at habs_a; linarith
    have h2 : |A| * |conjPoint U y| + |B| ≤ K_upper * (1 + y ^ (-(M : ℤ))) := by
      have hsub1 : |A| * (|L| + C₂ * (1 + y ^ (-(M : ℤ)))) + |B| ≤
          (|A| * (|L| + C₂) + |B|) * (1 + y ^ (-(M : ℤ))) := by
        have h_eq : (|A| * (|L| + C₂) + |B|) * (1 + y ^ (-(M : ℤ))) -
            (|A| * (|L| + C₂ * (1 + y ^ (-(M : ℤ)))) + |B|) =
            (|A| * |L| + |B|) * y ^ (-(M : ℤ)) := by ring
        have hnn : 0 ≤ (|A| * |L| + |B|) * y ^ (-(M : ℤ)) := by positivity
        linarith
      calc |A| * |conjPoint U y| + |B|
          ≤ |A| * (|L| + C₂ * (1 + y ^ (-(M : ℤ)))) + |B| := by gcongr
        _ ≤ (|A| * (|L| + C₂) + |B|) * (1 + y ^ (-(M : ℤ))) := hsub1
        _ ≤ K_upper * (1 + y ^ (-(M : ℤ))) := by
            gcongr; dsimp only [K_upper]; linarith
    have hK_up : K_upper ≤ K := le_max_left _ _
    calc concaveEnvReal U (conjPoint U y) ≤ A * conjPoint U y + B := hlin
      _ ≤ K_upper * (1 + y ^ (-(M : ℤ))) := h1.trans h2
      _ ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
          have hle1 : 1 + y ^ (-(M : ℤ)) ≤ 1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)) := by linarith
          exact (mul_le_mul_of_nonneg_right hK_up (by positivity)).trans
            (mul_le_mul_of_nonneg_left hle1 hK_pos.le)
  have hlower : -(K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)))) ≤
      concaveEnvReal U (conjPoint U y) := by
    let x_y : ℝ := L + δ / (2 * max y 1)
    have hmax1 : 1 ≤ max y 1 := le_max_right y 1
    have hmax_pos : 0 < max y 1 := lt_of_lt_of_le zero_lt_one hmax1
    have hx_gt : L < x_y := by
      dsimp only [x_y]; linarith [div_pos hδ (by positivity : 0 < 2 * max y 1)]
    have hx_lt : x_y < L + δ := by
      dsimp only [x_y]
      have hdiv : δ / (2 * max y 1) ≤ δ / 2 :=
        div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
      linarith
    have hx_dom := hU.Ioi_subset_effDom hx_gt
    have hV_real : concaveEnvReal U x_y - y * x_y ≤
        concaveEnvReal U (conjPoint U y) - y * conjPoint U y := by
      have h1 := concaveEnv_conjPoint_add_mul_le hU hInada hx_dom hy
      rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hy,
        ← concaveEnvReal_conjPoint_eq hU hInada hy] at h1
      linarith
    have hmul_diff : y * (x_y - L) ≤ δ / 2 := by
      dsimp only [x_y]
      have h2 : y * (δ / (2 * max y 1)) = (δ / 2) * (y / max y 1) := by ring
      have h3 : y / max y 1 ≤ 1 := (div_le_one hmax_pos).2 (le_max_left y 1)
      nlinarith
    have hbound_xy : -concaveEnvReal U x_y ≤ C_low * (max y 1) ^ (M : ℤ) := by
      have h1 := hbE x_y ⟨hx_gt, hx_lt⟩
      have h2 : |x_y - L| = δ / (2 * max y 1) := by
        dsimp only [x_y]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      have hpow_eq : (δ / (2 * max y 1)) ^ (-(M : ℤ)) =
          (2 / δ) ^ (M : ℤ) * (max y 1) ^ (M : ℤ) := by
        rw [zpow_neg, div_zpow, inv_div, div_zpow, mul_zpow, div_eq_mul_inv]
        ring
      have hneg := neg_abs_le (concaveEnvReal U x_y)
      have h1' : |concaveEnvReal U x_y| ≤ C_low * (max y 1) ^ (M : ℤ) := by
        calc |concaveEnvReal U x_y| ≤ C₀ * |x_y - L| ^ (-(M : ℤ)) := h1
          _ = C₀ * (δ / (2 * max y 1)) ^ (-(M : ℤ)) := by rw [h2]
          _ = C_low * (max y 1) ^ (M : ℤ) := by
              rw [hpow_eq]; dsimp only [C_low]; ring
      linarith
    have hmax_pow : (max y 1) ^ (M : ℤ) ≤ (2 : ℝ) ^ M * (1 + y ^ (M : ℤ)) := by
      have hm : max y 1 ≤ 1 + y := max_le (by linarith) (by linarith)
      have hmpow : (max y 1) ^ M ≤ (1 + y) ^ M := pow_le_pow_left₀ hmax_pos.le hm M
      have h1y : (1 + y) ^ M ≤ (2 : ℝ) ^ M * (1 + y ^ M) := by
        rcases le_total y 1 with hy1 | hy1
        · calc (1 + y) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (2 : ℝ) ^ M * (1 + y ^ M) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hy.le M])
        · calc (1 + y) ^ M ≤ (2 * y) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ = (2 : ℝ) ^ M * y ^ M := mul_pow 2 y M
            _ ≤ (2 : ℝ) ^ M * (1 + y ^ M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      simpa only [zpow_natCast] using hmpow.trans h1y
    have hC_low_nn : 0 ≤ C_low := by positivity
    have hK_low : K_lower ≤ K := le_max_right _ _
    have h_sum_le : C_low * (2 : ℝ) ^ M * (1 + y ^ (M : ℤ)) + δ / 2 ≤
        K_lower * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
      have h1_le : (1 : ℝ) ≤ 1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)) := by linarith
      have hpow_le : 1 + y ^ (M : ℤ) ≤ 1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)) := by linarith
      have hmul1 : C_low * (2 : ℝ) ^ M * (1 + y ^ (M : ℤ)) ≤
          C_low * (2 : ℝ) ^ M * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hmul2 : δ / 2 + 1 ≤ (δ / 2 + 1) * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) :=
        le_mul_of_one_le_right (by positivity) h1_le
      dsimp only [K_lower]
      linarith [show (C_low * (2 : ℝ) ^ M + δ / 2 + 1) *
          (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) =
          C_low * (2 : ℝ) ^ M * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) +
          (δ / 2 + 1) * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) by ring]
    have hy_diff : y * (conjPoint U y - x_y) ≥ -(δ / 2) := by
      have : conjPoint U y - x_y ≥ -(x_y - L) := by linarith
      nlinarith
    have hK_mul := mul_le_mul_of_nonneg_right hK_low
      (by positivity : 0 ≤ 1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)))
    have hcomb_low : C_low * (max y 1) ^ (M : ℤ) ≤ C_low * (2 : ℝ) ^ M * (1 + y ^ (M : ℤ)) := by
      have h1 : C_low * (max y 1) ^ (M : ℤ) ≤ C_low * ((2 : ℝ) ^ M * (1 + y ^ (M : ℤ))) :=
        mul_le_mul_of_nonneg_left hmax_pow hC_low_nn
      linarith
    have hneg_abs := neg_abs_le (concaveEnvReal U x_y)
    have hx_sub : x_y - L = δ / (2 * max y 1) := by dsimp only [x_y]; ring
    linarith
  exact abs_le.2 ⟨hlower, hupper⟩

theorem global_concaveEnv_conjPoint_poly_bound (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, 0 < M ∧ ∀ y : ℝ, 0 < y →
      |concaveEnvReal U (conjPoint U y)| ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
  obtain ⟨δ, C₀, M, hδ, hC₀, hM, hbI, hbE⟩ := hPoly
  obtain ⟨K, hK, hbdd⟩ := global_concaveEnv_conjPoint_poly_bound_aux hU hInada hδ hC₀ hM hbI hbE
  exact ⟨K, hK, M, hM, hbdd⟩

theorem global_realVal_conjPoint_poly_bound (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, 0 < M ∧ ∀ y : ℝ, 0 < y →
      |realVal U (conjPoint U y)| ≤ K * (1 + y ^ (M : ℤ) + y ^ (-(M : ℤ))) := by
  obtain ⟨K, hK, M, hM, hbdd⟩ := global_concaveEnv_conjPoint_poly_bound hU hInada hPoly
  refine ⟨K, hK, M, hM, fun y hy ↦ ?_⟩
  rw [← concaveEnvReal_conjPoint_eq hU hInada hy]
  exact hbdd y hy

theorem global_utilityConj_poly_bound (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ y : ℝ, 0 < y →
      |utilityConjReal U y| ≤ K * (1 + y ^ (N : ℤ) + y ^ (-(N : ℤ))) := by
  obtain ⟨δ, C₀, M, hδ, hC₀, hM, hbI, hbE⟩ := hPoly
  obtain ⟨K₁, hK₁, hE_bdd⟩ :=
    global_concaveEnv_conjPoint_poly_bound_aux hU hInada hδ hC₀ hM hbI hbE
  obtain ⟨C₂, hC₂, hI_bdd⟩ := global_conjPoint_poly_bound hU hInada hδ hC₀ hM hbI
  let K : ℝ := 3 * K₁ + |L| + 2 * C₂ + 1
  have hK : 0 < K := by positivity
  refine ⟨K, hK, M + 1, Nat.succ_pos M, fun y hy ↦ ?_⟩
  rw [utilityConjReal_eq_realVal_conjPoint_sub hU hInada hy,
    ← concaveEnvReal_conjPoint_eq hU hInada hy]
  have hIabs : |conjPoint U y| ≤ |L| + C₂ * (1 + y ^ (-(M : ℤ))) := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have hnegL : -|L| ≤ L := neg_abs_le L
      have hposC : 0 ≤ C₂ * (1 + y ^ (-(M : ℤ))) := by positivity
      linarith [(hI_bdd y hy).1]
    · have hposL : 0 ≤ |L| := abs_nonneg L
      linarith [(hI_bdd y hy).2]
  have h_yI : |y * conjPoint U y| ≤ (|L| + 2 * C₂) *
      (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) := by
    rw [abs_mul, abs_of_pos hy]
    have hy1 : y ≤ 1 + y ^ ((M + 1 : ℕ) : ℤ) := by
      rcases le_total y 1 with hy1 | hy1
      · linarith [show 0 ≤ y ^ ((M + 1 : ℕ) : ℤ) by positivity]
      · have hle : y ^ (1 : ℕ) ≤ y ^ (M + 1) := pow_le_pow_right₀ hy1 (Nat.le_add_left 1 M)
        simpa only [pow_one, zpow_natCast] using le_add_of_nonneg_of_le zero_le_one hle
    have hy_neg : y * y ^ (-(M : ℤ)) ≤ 1 + y ^ (-((M + 1 : ℕ) : ℤ)) := by
      have heq : y * y ^ (-(M : ℤ)) = y ^ ((1 : ℤ) - (M : ℤ)) := by
        rw [← zpow_one_add₀ hy.ne', sub_eq_add_neg]
      rcases le_total y 1 with hy1 | hy1
      · have h1 : y ^ ((1 : ℤ) - (M : ℤ)) ≤ y ^ (-((M + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hy hy1 (by omega)
        linarith [heq]
      · have h1 : y ^ ((1 : ℤ) - (M : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hy1 (by omega)
        linarith [heq, show 0 ≤ y ^ (-((M + 1 : ℕ) : ℤ)) by positivity]
    have hmul : y * (|L| + C₂ * (1 + y ^ (-(M : ℤ)))) ≤
        (|L| + 2 * C₂) * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) := by
      have hp1 : 0 ≤ y ^ ((M + 1 : ℕ) : ℤ) := by positivity
      have hp2 : 0 ≤ y ^ (-((M + 1 : ℕ) : ℤ)) := by positivity
      have hexp : y * (|L| + C₂ * (1 + y ^ (-(M : ℤ)))) =
          |L| * y + C₂ * y + C₂ * (y * y ^ (-(M : ℤ))) := by ring
      have h1 : |L| * y ≤ |L| * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg L)
      have h2 : C₂ * y + C₂ * (y * y ^ (-(M : ℤ))) ≤
          2 * C₂ * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) := by
        nlinarith [hC₂.le]
      linarith
    exact (mul_le_mul_of_nonneg_left hIabs hy.le).trans hmul
  have h_powM : 1 + y ^ (M : ℤ) + y ^ (-(M : ℤ)) ≤
      3 * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) := by
    have hpos_m : y ^ (M : ℤ) ≤ 1 + y ^ ((M + 1 : ℕ) : ℤ) := by
      rcases le_total y 1 with hy1 | hy1
      · have h1 : y ^ M ≤ 1 := pow_le_one₀ hy.le hy1
        rw [zpow_natCast]
        linarith [show 0 ≤ y ^ ((M + 1 : ℕ) : ℤ) by positivity]
      · have hle : y ^ M ≤ y ^ (M + 1) := pow_le_pow_right₀ hy1 (Nat.le_succ _)
        simpa only [zpow_natCast] using le_add_of_nonneg_of_le zero_le_one hle
    have hneg_m : y ^ (-(M : ℤ)) ≤ 1 + y ^ (-((M + 1 : ℕ) : ℤ)) := by
      rcases le_total y 1 with hy1 | hy1
      · exact (zpow_le_zpow_right_of_le_one₀ hy hy1 (by omega)).trans
          (le_add_of_nonneg_left zero_le_one)
      · have h1 := zpow_le_one_of_nonpos₀ hy1 (n := -(M : ℤ)) (by omega)
        linarith [show 0 ≤ y ^ (-((M + 1 : ℕ) : ℤ)) by positivity]
    have hp1 : 0 ≤ y ^ ((M + 1 : ℕ) : ℤ) := by positivity
    have hp2 : 0 ≤ y ^ (-((M + 1 : ℕ) : ℤ)) := by positivity
    linarith [hpos_m, hneg_m, hp1, hp2]
  have h_env := (hE_bdd y hy).trans (mul_le_mul_of_nonneg_left h_powM hK₁.le)
  have hK_le : 3 * K₁ + |L| + 2 * C₂ ≤ K := by dsimp only [K]; linarith
  calc |concaveEnvReal U (conjPoint U y) - y * conjPoint U y|
      ≤ |concaveEnvReal U (conjPoint U y)| + |y * conjPoint U y| := abs_sub _ _
    _ ≤ (3 * K₁ + |L| + 2 * C₂) *
          (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) := by
        linarith [show (3 * K₁ + |L| + 2 * C₂) *
            (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) =
            K₁ * (3 * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ)))) +
            (|L| + 2 * C₂) *
              (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) by ring]
    _ ≤ K * (1 + y ^ ((M + 1 : ℕ) : ℤ) + y ^ (-((M + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)

end GlobalBounds

end PolynomialDualGrowth

attribute [nolint defsWithUnderscore]
  concaveEnvRightDeriv concaveEnvRightSlope piecewiseHarmonicSlopeUtility conjPoint
  conjDualPoint HasPolynomialDualGrowth

end Papers.arxiv_2604_14924

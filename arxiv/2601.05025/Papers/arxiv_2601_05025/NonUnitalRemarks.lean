module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_05025.Counterexamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part 5): Non-Unital Sharpness Remarks 3.7(ii)–(iii)

This module formalizes Remarks 3.7(ii) and 3.7(iii) (`ams-sec3.tex:392-399`) of
`arXiv:2601.05025` by Ulrich Groh, examining positive $C_0$-semigroups on non-unital commutative
$C^*$-algebras:

* **Remark 3.7(ii)** (`nilpotentShiftSemigroup`, `remark_3_7_ii_nilpotent_positive_semigroup`,
  `remark_3_7_ii_not_exists_positive_bot_lt_growthBound`, `ams-sec3.tex:392-393`):
  - constructs the nilpotent translation positive $C_0$-semigroup on the non-unital commutative
    $C^*$-algebra $C_0([0, 1), \mathbb{C})$ satisfying $-\infty = \mathrm{s}(A) = \omega_0$
    (Nagel B-III Example 1.2(a));
  - refutes the compiled-source side-claim $-\infty = \mathrm{s}(A) < \omega_0$ for positive
    $C_0$-semigroups on $C^*$-algebras on the shared carriers (`Theorem 3.3(i)` forces
    $\mathrm{s}(A) = \omega_0$ unconditionally without assuming a unit; Nagel B-III Example 1.2(b)
    is on $L^p$, not a $C^*$-algebra).
* **Remark 3.7(iii)** (`c0DiagSemigroup`, `remark_3_7_iii_unit_necessary_for_adjoint_eigenvector`,
  `ams-sec3.tex:395-396`, Nagel B-III Example 1.7): constructs the diagonal positive contraction
  $C_0$-semigroup $(T(t) f)(n) = \mathrm{e}^{-t/(n + 1)} f(n)$ on the non-unital commutative
  $C^*$-algebra $C_0(\mathbb{N}, \mathbb{C})$ with $\sigma(A) \neq \emptyset$ and
  $\mathrm{s}(A) = \omega_0 = 0 \in \sigma(A)$, while $\ker(\mathrm{s}(A) I - A') = \{0\}$ in
  $\mathfrak{A}^*$, establishing that unitality is strictly necessary in Theorem 3.3(iii).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2601_05025

open TauCeti.Semigroups

/-! ### Remark 3.7(ii): Non-Unital Nilpotent Shift ($-\infty = \mathrm{s}(A) = \omega_0$) &
Refutation of $-\infty = \mathrm{s}(A) < \omega_0$ (`ams-sec3.tex:392-393`) -/

section Remark37ii

/-- Every $f \in C_0([0, 1), \mathbb{C})$ vanishes as $x \to 1^-$: for every $\varepsilon > 0$,
there exists $\delta > 0$ such that $1 - \delta < x.1 \implies \|f(x)\| < \varepsilon$. -/
theorem exists_delta_lt_of_zeroAtInfty_Ico (f : C₀(Set.Ico (0 : ℝ) 1, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Set.Ico (0 : ℝ) 1, 1 - δ < x.1 → ‖f x‖ < ε := by
  have hmem : {x : Set.Ico (0 : ℝ) 1 | ‖f x‖ < ε} ∈ cocompact (Set.Ico (0 : ℝ) 1) :=
    (NormedAddGroup.tendsto_nhds_zero.mp (zero_at_infty f)) ε hε
  rw [mem_cocompact] at hmem
  obtain ⟨K, hK_comp, hK_sub⟩ := hmem
  by_cases hKne : K.Nonempty
  · let Kr : Set ℝ := Subtype.val '' K
    have hKr_comp : IsCompact Kr := hK_comp.image continuous_subtype_val
    have hKr_ne : Kr.Nonempty := hKne.image Subtype.val
    have hsup_mem : sSup Kr ∈ Kr := hKr_comp.sSup_mem hKr_ne
    rcases hsup_mem with ⟨⟨m, hm0, hm1⟩, _, hm_eq⟩
    refine ⟨1 - m, sub_pos.mpr hm1, fun x hx ↦ ?_⟩
    have hx_not_K : x ∉ K := by
      intro hxK
      have hle : x.1 ≤ sSup Kr := le_csSup hKr_comp.bddAbove ⟨x, hxK, rfl⟩
      linarith
    exact hK_sub hx_not_K
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    apply hK_sub
    simp [hKne]

/-- Compactness criterion in `[0, 1)`: for any $r < 1$, $\{x \in [0, 1) \mid x.1 \le r\}$ is
compact in `Set.Ico (0 : ℝ) 1`. -/
lemma isCompact_Ico_le {r : ℝ} (hr1 : r < 1) :
    IsCompact {x : Set.Ico (0 : ℝ) 1 | x.1 ≤ r} := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · have hemp : {x : Set.Ico (0 : ℝ) 1 | x.1 ≤ r} = ∅ := by
      ext ⟨x, hx0, _⟩
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      linarith
    rw [hemp]
    exact isCompact_empty
  · let emb : Set.Icc (0 : ℝ) r → Set.Ico (0 : ℝ) 1 :=
      fun y ↦ ⟨y.1, y.2.1, y.2.2.trans_lt hr1⟩
    have hemb_cont : Continuous emb := continuous_subtype_val.subtype_mk _
    have heq : {x : Set.Ico (0 : ℝ) 1 | x.1 ≤ r} = Set.range emb := by
      ext ⟨x, hx0, hx1⟩
      simp only [Set.mem_ofPred, Set.mem_range]
      refine ⟨fun hxr ↦ ⟨⟨x, hx0, hxr⟩, rfl⟩, ?_⟩
      rintro ⟨⟨y, _, hyr⟩, hyeq⟩
      have hval : y = x := congrArg Subtype.val hyeq
      linarith
    rw [heq]
    exact isCompact_range hemb_cont

/-- The commutative $C^*$-algebra $C_0([0, 1), \mathbb{C})$ has no left (hence no two-sided)
multiplicative unit. -/
theorem not_exists_left_unit_zeroAtInfty_Ico :
    ¬ ∃ u : C₀(Set.Ico (0 : ℝ) 1, ℂ), ∀ g : C₀(Set.Ico (0 : ℝ) 1, ℂ), u * g = g := by
  rintro ⟨u, hu⟩
  obtain ⟨δ, hδ_pos, hδ_small⟩ := exists_delta_lt_of_zeroAtInfty_Ico u (ε := 1 / 2) (by norm_num)
  set r : ℝ := max 0 (1 - δ / 2)
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
  have hr_gt : 1 - δ < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set c : ℝ := (1 + r) / 2
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have hr_lt_c : r < c := by dsimp only [c]; linarith
  let g : C₀(Set.Ico (0 : ℝ) 1, ℂ) :=
    { toFun x := ((max (c - x.1) 0 : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_subtype_val).max continuous_const)
      zero_at_infty' := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        rw [Filter.Eventually, mem_cocompact]
        refine ⟨{x : Set.Ico (0 : ℝ) 1 | x.1 ≤ c}, isCompact_Ico_le hc_lt1, fun x hx ↦ ?_⟩
        have hxc : c < x.1 := not_le.mp hx
        have hmax : max (c - x.1) 0 = 0 := max_eq_right (by linarith)
        simp [hmax, hε] }
  let x₀ : Set.Ico (0 : ℝ) 1 := ⟨r, hr0, hr1⟩
  have hgx₀ : g x₀ ≠ 0 := by
    change (((max (c - r) 0 : ℝ) : ℂ) ≠ 0)
    rw [max_eq_left (by linarith)]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hmul : u x₀ * g x₀ = 1 * g x₀ := by
    have h1 := DFunLike.congr_fun (hu g) x₀
    simpa using h1
  have hux₀ : u x₀ = 1 := mul_right_cancel₀ hgx₀ hmul
  have hlt := hδ_small x₀ hr_gt
  rw [hux₀, norm_one] at hlt
  linarith

/-- Extension of $f \in C_0([0, 1), \mathbb{C})$ to $\mathbb{R}$ by zero outside $[0, 1)$. -/
def extIcoZero (f : C₀(Set.Ico (0 : ℝ) 1, ℂ)) (s : ℝ) : ℂ :=
  if hs : 0 ≤ s ∧ s < 1 then f ⟨s, hs⟩ else 0

lemma continuousOn_extIcoZero (f : C₀(Set.Ico (0 : ℝ) 1, ℂ)) :
    ContinuousOn (extIcoZero f) (Set.Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_small⟩ := exists_delta_lt_of_zeroAtInfty_Ico f hε
    refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
    have hex1 : extIcoZero f 1 = 0 := by simp [extIcoZero]
    rw [hex1, dist_zero_right]
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt1
    · simp [hex1, hε]
    · have hu_gt : 1 - δ < u := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt1), neg_sub] at hdist
        linarith
      simpa [extIcoZero, hu.1, hu_lt1] using hδ_small ⟨u, hu.1, hu_lt1⟩ hu_gt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hf_cont :=
      Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := ⟨s, hs.1, hs_lt1⟩)) ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hf_cont
    set δ : ℝ := min δ₀ (1 - s)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (sub_pos.mpr hs_lt1)
    refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
    have hu_lt1 : u < 1 := by
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp (hdist.trans_le (min_le_right _ _))]
    have hsub_dist : dist (⟨u, hu.1, hu_lt1⟩ : Set.Ico (0 : ℝ) 1) ⟨s, hs.1, hs_lt1⟩ < δ₀ :=
      hdist.trans_le (min_le_left _ _)
    simpa [extIcoZero, hu.1, hu_lt1, hs.1, hs_lt1] using hδ₀ hsub_dist

lemma tendsto_nilpotentShift_cocompact (t : ℝ≥0) (f : C₀(Set.Ico (0 : ℝ) 1, ℂ)) :
    Tendsto (fun x : Set.Ico (0 : ℝ) 1 ↦ extIcoZero f (min (x.1 + (t : ℝ)) 1))
      (cocompact (Set.Ico (0 : ℝ) 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_small⟩ := exists_delta_lt_of_zeroAtInfty_Ico f hε
  rw [Filter.Eventually, mem_cocompact]
  set r : ℝ := 1 - min δ (1 / 2)
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    have hm : 0 < min δ (1 / 2) := lt_min hδ_pos (by norm_num)
    linarith
  refine ⟨{x : Set.Ico (0 : ℝ) 1 | x.1 ≤ r}, isCompact_Ico_le hr_lt1, fun x hx ↦ ?_⟩
  have hxr : r < x.1 := not_le.mp hx
  have hgt_δ : 1 - δ < x.1 := by
    have hle : min δ (1 / 2) ≤ δ := min_le_left _ _
    dsimp only [r] at hxr
    linarith
  simp only [Set.mem_ofPred, dist_zero_right]
  set u : ℝ := min (x.1 + (t : ℝ)) 1
  have hu0 : 0 ≤ u := le_min (add_nonneg x.2.1 t.2) zero_le_one
  rcases lt_or_ge (x.1 + (t : ℝ)) 1 with hlt1 | hge1
  · have hu_eq : u = x.1 + (t : ℝ) := min_eq_left hlt1.le
    have hu_lt1 : u < 1 := hu_eq ▸ hlt1
    have hu_gt : 1 - δ < u := by linarith [NNReal.coe_nonneg t]
    simpa [u, extIcoZero, hu0, hu_lt1] using hδ_small ⟨u, hu0, hu_lt1⟩ hu_gt
  · have hu_eq : u = 1 := min_eq_right hge1
    simp [u, hu_eq, extIcoZero, hε]

/-- Bounded $\mathbb{C}$-linear left-shift operator $(T(t) f)(x) = f(x + t)$ (extended by $0$ for
$x + t \ge 1$) on the non-unital commutative $C^*$-algebra $C_0([0, 1), \mathbb{C})$. -/
def nilpotentShiftOp (t : ℝ≥0) : C₀(Set.Ico (0 : ℝ) 1, ℂ) →L[ℂ] C₀(Set.Ico (0 : ℝ) 1, ℂ) :=
  let L : C₀(Set.Ico (0 : ℝ) 1, ℂ) →ₗ[ℂ] C₀(Set.Ico (0 : ℝ) 1, ℂ) :=
    { toFun f :=
        { toFun x := extIcoZero f (min (x.1 + (t : ℝ)) 1)
          continuous_toFun :=
            (continuousOn_extIcoZero f).comp_continuous
              ((continuous_subtype_val.add continuous_const).min continuous_const)
              fun x ↦ ⟨le_min (add_nonneg x.2.1 t.2) zero_le_one, min_le_right _ _⟩
          zero_at_infty' := tendsto_nilpotentShift_cocompact t f }
      map_add' f g := by
        ext x
        change extIcoZero (f + g) _ = extIcoZero f _ + extIcoZero g _
        dsimp only [extIcoZero]
        split_ifs <;> simp
      map_smul' c f := by
        ext x
        change extIcoZero (c • f) _ = c • extIcoZero f _
        dsimp only [extIcoZero]
        split_ifs <;> simp }
  LinearMap.mkContinuous L 1 fun f ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le (f := L f) (by positivity)).mpr fun x ↦ ?_
    change ‖extIcoZero f (min (x.1 + (t : ℝ)) 1)‖ ≤ 1 * ‖f‖
    rw [one_mul]
    dsimp only [extIcoZero]
    split_ifs with hs
    · exact ZeroAtInftyContinuousMap.norm_coe_le_norm f ⟨_, hs⟩
    · simp

@[simp]
theorem nilpotentShiftOp_apply (t : ℝ≥0) (f : C₀(Set.Ico (0 : ℝ) 1, ℂ))
    (x : Set.Ico (0 : ℝ) 1) :
    nilpotentShiftOp t f x =
      if hx : x.1 + (t : ℝ) < 1 then f ⟨x.1 + (t : ℝ), add_nonneg x.2.1 t.2, hx⟩ else 0 := by
  change extIcoZero f (min (x.1 + (t : ℝ)) 1) = _
  rcases lt_or_ge (x.1 + (t : ℝ)) 1 with hlt | hge
  · have hmin : min (x.1 + (t : ℝ)) 1 = x.1 + (t : ℝ) := min_eq_left hlt.le
    have h0 : 0 ≤ x.1 + (t : ℝ) := add_nonneg x.2.1 t.2
    simp [hmin, extIcoZero, h0, hlt]
  · have hmin : min (x.1 + (t : ℝ)) 1 = 1 := min_eq_right hge
    have hnot : ¬ x.1 + (t : ℝ) < 1 := not_lt.mpr hge
    simp [hmin, extIcoZero, hnot]

/-- Nilpotent translation positive $C_0$-semigroup on $C_0([0, 1), \mathbb{C})$ (Nagel B-III
Example 1.2(a), `ams-sec3.tex:392-393`). -/
def nilpotentShiftSemigroup : StronglyContinuousSemigroup C₀(Set.Ico (0 : ℝ) 1, ℂ) where
  toFun t := (nilpotentShiftOp t).restrictScalars ℝ
  map_zero' := by
    ext f x
    change nilpotentShiftOp 0 f x = f x
    simp [nilpotentShiftOp_apply, x.2.2]
  map_add' s t := by
    ext f x
    change nilpotentShiftOp (s + t) f x = nilpotentShiftOp s (nilpotentShiftOp t f) x
    simp only [nilpotentShiftOp_apply, NNReal.coe_add]
    by_cases hxs : x.1 + (s : ℝ) < 1
    · simp only [hxs, ↓reduceDIte]
      by_cases hxst : x.1 + ((s : ℝ) + (t : ℝ)) < 1
      · have hxst' : (x.1 + (s : ℝ)) + (t : ℝ) < 1 := by linarith
        simp only [hxst, hxst', ↓reduceDIte]
        congr 1
        exact Subtype.ext (by ring)
      · have hxst' : ¬ (x.1 + (s : ℝ)) + (t : ℝ) < 1 := by linarith
        simp only [hxst, hxst', ↓reduceDIte]
    · have hxst : ¬ x.1 + ((s : ℝ) + (t : ℝ)) < 1 := by linarith [NNReal.coe_nonneg t]
      simp only [hxst, hxs, ↓reduceDIte]
  continuousAt_zero' f := by
    have hunif : UniformContinuousOn (extIcoZero f) (Set.Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_extIcoZero f)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have ht_lt : (t : ℝ) < δ := by
      rwa [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at ht
    have h0_eq : (nilpotentShiftOp 0).restrictScalars ℝ f = f := by
      ext x
      change nilpotentShiftOp 0 f x = f x
      simp [nilpotentShiftOp_apply, x.2.2]
    change dist (nilpotentShiftOp t f) ((nilpotentShiftOp 0).restrictScalars ℝ f) < ε
    rw [h0_eq, dist_eq_norm]
    refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_).trans_lt
      (half_lt_self hε)
    set u : ℝ := min (x.1 + (t : ℝ)) 1
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg x.2.1 t.2) zero_le_one, min_le_right _ _⟩
    have hx_mem : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨x.2.1, x.2.2.le⟩
    have hux_ge : x.1 ≤ u := le_min (le_add_of_nonneg_right t.2) x.2.2.le
    have hux_le : u - x.1 ≤ (t : ℝ) := by
      have h1 : u ≤ x.1 + (t : ℝ) := min_le_left _ _
      linarith
    have hdist_u : dist u x.1 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hux_ge)]
      exact hux_le.trans_lt ht_lt
    have hfx : extIcoZero f x.1 = f x := by simp [extIcoZero, x.2.1, x.2.2]
    have hlt_pt := hδ u hu_mem x.1 hx_mem hdist_u
    rw [hfx, dist_eq_norm] at hlt_pt
    exact hlt_pt.le

@[simp]
theorem nilpotentShiftSemigroup_apply (t : ℝ≥0) (f : C₀(Set.Ico (0 : ℝ) 1, ℂ)) :
    nilpotentShiftSemigroup t f = nilpotentShiftOp t f := by
  rfl

theorem isComplexLinear_nilpotentShiftSemigroup : nilpotentShiftSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z f
  ext x
  simp only [nilpotentShiftSemigroup_apply, nilpotentShiftOp_apply, smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem isPositiveSemigroup_nilpotentShiftSemigroup :
    IsPositiveSemigroup nilpotentShiftSemigroup := by
  intro t f hf x
  rw [nilpotentShiftSemigroup_apply, nilpotentShiftOp_apply]
  split_ifs with hx
  · exact hf ⟨x.1 + (t : ℝ), add_nonneg x.2.1 t.2, hx⟩
  · exact le_rfl

/-- **Remark 3.7(ii) (Valid $-\infty = \mathrm{s}(A) = \omega_0$ example, `ams-sec3.tex:392-393`,
Nagel B-III Example 1.2(a))**: on the non-unital commutative $C^*$-algebra
$C_0([0, 1), \mathbb{C})$, `nilpotentShiftSemigroup` is a positive complex-linear $C_0$-semigroup
satisfying $-\infty = \mathrm{s}(A) = \omega_0$ (in particular $\sigma(A) = \emptyset$). -/
theorem remark_3_7_ii_nilpotent_positive_semigroup :
    (¬ ∃ u : C₀(Set.Ico (0 : ℝ) 1, ℂ), ∀ g : C₀(Set.Ico (0 : ℝ) 1, ℂ), u * g = g) ∧
      IsPositiveSemigroup nilpotentShiftSemigroup ∧
      complexSpectralBound
        (nilpotentShiftSemigroup.complexGenerator isComplexLinear_nilpotentShiftSemigroup) = ⊥ ∧
      nilpotentShiftSemigroup.growthBound = ⊥ := by
  have hzero_one : nilpotentShiftSemigroup.realOperator 1 = 0 := by
    ext f x
    rw [nilpotentShiftSemigroup.realOperator_def, nilpotentShiftSemigroup_apply]
    have hnot : ¬ x.1 + 1 < 1 := by linarith [x.2.1]
    simp only [nilpotentShiftOp_apply, Real.coe_toNNReal 1 zero_le_one, hnot, ↓reduceDIte,
      zero_apply]
  have hgb_bot : nilpotentShiftSemigroup.growthBound = ⊥ :=
    nilpotentShiftSemigroup.growthBound_eq_bot_of_realOperator_eq_zero zero_lt_one hzero_one
  have hs_bot :
      complexSpectralBound
        (nilpotentShiftSemigroup.complexGenerator isComplexLinear_nilpotentShiftSemigroup) = ⊥ :=
    (theorem_3_3_spectralBound_eq_growthBound isComplexLinear_nilpotentShiftSemigroup
      isPositiveSemigroup_nilpotentShiftSemigroup).trans hgb_bot
  exact ⟨not_exists_left_unit_zeroAtInfty_Ico, isPositiveSemigroup_nilpotentShiftSemigroup,
    hs_bot, hgb_bot⟩

/-- **Remark 3.7(ii) (Shared-carrier refutation of $-\infty = \mathrm{s}(A) < \omega_0$,
`ams-sec3.tex:392-393`)**: no positive complex-linear $C_0$-semigroup on *any* (even non-unital
commutative) $C^*$-algebra can satisfy $-\infty = \mathrm{s}(A) < \omega_0$, because Theorem 3.3(i)
forces $\mathrm{s}(A) = \omega_0$ unconditionally without assuming a unit. -/
theorem remark_3_7_ii_not_exists_positive_bot_lt_growthBound
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ¬ ∃ (S : StronglyContinuousSemigroup A) (hS : S.IsComplexLinear),
      IsPositiveSemigroup S ∧
        complexSpectralBound (S.complexGenerator hS) = ⊥ ∧
        complexSpectralBound (S.complexGenerator hS) < S.growthBound := by
  rintro ⟨S, hS, hpos, _, hlt⟩
  exact hlt.ne (theorem_3_3_spectralBound_eq_growthBound hS hpos)

end Remark37ii

/-! ### Remark 3.7(iii): Necessity of Unit for Adjoint Eigenvector at $\mathrm{s}(A)$
(`ams-sec3.tex:395-396`, Nagel B-III Example 1.7) -/

section Remark37iii

/-- Diagonal contraction operator $(T(t) f)(n) = \mathrm{e}^{-t/(n + 1)} f(n)$ on the non-unital
commutative $C^*$-algebra $C_0(\mathbb{N}, \mathbb{C})$. -/
def c0DiagOp (t : ℝ≥0) : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  let L : C₀(ℕ, ℂ) →ₗ[ℂ] C₀(ℕ, ℂ) :=
    { toFun f :=
        { toFun n := (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * f n
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_eq_cofinite, NormedAddGroup.tendsto_nhds_zero]
            intro ε hε
            filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε] with n hn
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            have hexp_le : Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2)
                (by positivity))
            exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans_lt hn }
      map_add' f g := by
        ext n
        change (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * (f n + g n) =
          (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * f n +
            (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * g n
        ring
      map_smul' c f := by
        ext n
        change (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * (c * f n) =
          c * ((Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * f n)
        ring }
  LinearMap.mkContinuous L 1 fun f ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le (f := L f) (by positivity)).mpr fun n ↦ ?_
    change ‖(Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * f n‖ ≤ 1 * ‖f‖
    rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp_le : Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2)
        (by positivity))
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans
      (ZeroAtInftyContinuousMap.norm_coe_le_norm f n)

@[simp]
theorem c0DiagOp_apply (t : ℝ≥0) (f : C₀(ℕ, ℂ)) (n : ℕ) :
    c0DiagOp t f n = (Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) : ℂ) * f n := by
  rfl

private lemma norm_c0DiagOp_le (t : ℝ≥0) : ‖c0DiagOp t‖ ≤ 1 := by
  dsimp only [c0DiagOp]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Diagonal positive contraction $C_0$-semigroup on $C_0(\mathbb{N}, \mathbb{C})$ (Nagel B-III
Example 1.7, `ams-sec3.tex:395-396`). -/
def c0DiagSemigroup : StronglyContinuousSemigroup C₀(ℕ, ℂ) where
  toFun t := (c0DiagOp t).restrictScalars ℝ
  map_zero' := by
    ext f n
    simp [c0DiagOp_apply]
  map_add' s t := by
    ext f n
    change c0DiagOp (s + t) f n = c0DiagOp s (c0DiagOp t f) n
    simp only [c0DiagOp_apply, NNReal.coe_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  continuousAt_zero' f := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hfin_f : {n : ℕ | ¬ ‖f n‖ < ε / 4}.Finite :=
      eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite (ε / 4) (by positivity))
    have hev_head : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ n ∈ {n : ℕ | ¬ ‖f n‖ < ε / 4},
        ‖c0DiagOp t f n - f n‖ < ε / 2 := by
      refine hfin_f.eventually_all.mpr fun n _ ↦ ?_
      have hc : Continuous fun t : ℝ≥0 ↦ c0DiagOp t f n - f n := by
        simp only [c0DiagOp_apply]
        fun_prop
      have ht := hc.tendsto 0
      have h0_pt : c0DiagOp 0 f n - f n = 0 := by simp [c0DiagOp_apply]
      rw [h0_pt] at ht
      exact (NormedAddGroup.tendsto_nhds_zero.mp ht) (ε / 2) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_head
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hhead_t := hδ ht
    have h0_eq : (c0DiagOp 0).restrictScalars ℝ f = f := by
      ext n
      change c0DiagOp 0 f n = f n
      simp [c0DiagOp_apply]
    change dist (c0DiagOp t f) ((c0DiagOp 0).restrictScalars ℝ f) < ε
    rw [h0_eq, dist_eq_norm]
    refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun n ↦ ?_).trans_lt
      (half_lt_self hε)
    by_cases hmem : n ∈ {n : ℕ | ¬ ‖f n‖ < ε / 4}
    · exact (hhead_t n hmem).le
    · have hfn : ‖f n‖ < ε / 4 := not_not.mp hmem
      have hexp_le : Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2)
          (by positivity))
      change ‖c0DiagOp t f n - f n‖ ≤ ε / 2
      calc ‖c0DiagOp t f n - f n‖
          ≤ ‖c0DiagOp t f n‖ + ‖f n‖ := norm_sub_le _ _
        _ = Real.exp (-(t : ℝ) / ((n : ℝ) + 1)) * ‖f n‖ + ‖f n‖ := by
            rw [c0DiagOp_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ 1 * ‖f n‖ + ‖f n‖ := by gcongr
        _ ≤ ε / 2 := by linarith

@[simp]
theorem c0DiagSemigroup_apply (t : ℝ≥0) (f : C₀(ℕ, ℂ)) :
    c0DiagSemigroup t f = c0DiagOp t f := by
  rfl

theorem isComplexLinear_c0DiagSemigroup : c0DiagSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z f
  ext n
  simp only [c0DiagSemigroup_apply, c0DiagOp_apply, smul_apply, smul_eq_mul]
  ring

theorem isPositiveSemigroup_c0DiagSemigroup : IsPositiveSemigroup c0DiagSemigroup := by
  intro t f hf n
  rw [c0DiagSemigroup_apply, c0DiagOp_apply, ← Complex.real_smul]
  exact smul_nonneg (Real.exp_nonneg _) (hf n)

private lemma c0Diag_single_mem_domain_and_apply (n : ℕ) :
    ∃ hn : ZeroAtInftyContinuousMap.single n (1 : ℂ) ∈
        (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup).domain,
      (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)
          ⟨ZeroAtInftyContinuousMap.single n (1 : ℂ), hn⟩ =
        (-(((n : ℝ) + 1)⁻¹ : ℂ)) • ZeroAtInftyContinuousMap.single n (1 : ℂ) := by
  set e_n : C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.single n (1 : ℂ)
  set r : ℝ := -(((n : ℝ) + 1)⁻¹)
  have horb (s : ℝ) (hs : 0 ≤ s) :
      c0DiagSemigroup.realOperator s e_n = (Real.exp (r * s) : ℂ) • e_n := by
    ext k
    rw [c0DiagSemigroup.realOperator_def, c0DiagSemigroup_apply, c0DiagOp_apply,
      Real.coe_toNNReal s hs]
    simp only [smul_apply, smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn
      have harg : -s / ((k : ℝ) + 1) = r * s := by dsimp only [r]; ring
      rw [harg]
    · simp [e_n, ZeroAtInftyContinuousMap.single_eq_of_ne hkn]
  have hcast : (-(((n : ℝ) + 1)⁻¹ : ℂ)) = (r : ℂ) := by dsimp only [r]; push_cast; rfl
  rw [hcast]
  refine mem_complexGenerator_domain_and_apply_of_orbit_sub_eq_integral
    isComplexLinear_c0DiagSemigroup fun h hh ↦ ?_
  have hd : ∀ u ∈ Set.uIcc 0 h,
      HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * u)) u := by
    intro u _
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul r).exp
  have hint_r : IntervalIntegrable (fun u : ℝ ↦ r * Real.exp (r * u)) volume 0 h :=
    (by fun_prop : Continuous _).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_r
  have hsmul_int : ∫ s in (0 : ℝ)..h, c0DiagSemigroup.realOperator s ((r : ℂ) • e_n) =
      ((∫ s in (0 : ℝ)..h, r * Real.exp (r * s) : ℝ) : ℂ) • e_n := by
    have hcoe_smul (a : ℝ) : (a : ℂ) • e_n = a • e_n := by
      ext k
      simp [Complex.real_smul]
    have hclm := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e_n).intervalIntegral_comp_comm
      hint_r
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at hclm
    rw [hcoe_smul (∫ s in (0 : ℝ)..h, r * Real.exp (r * s)), ← hclm,
      intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [isComplexLinear_c0DiagSemigroup.realOperator_map_smul, horb s hs.1.le, smul_smul,
      ← Complex.ofReal_mul, hcoe_smul]
  rw [hsmul_int, hftc, horb h hh.le, mul_zero, Real.exp_zero, Complex.ofReal_sub,
    Complex.ofReal_one]
  ext k
  simp [sub_mul]

/-- **Remark 3.7(iii) (`ams-sec3.tex:395-396`, Nagel B-III Example 1.7)**: on the non-unital
commutative $C^*$-algebra $C_0(\mathbb{N}, \mathbb{C})$, `c0DiagSemigroup` is a positive
complex-linear $C_0$-semigroup with $\sigma(A) \neq \emptyset$ and $\mathrm{s}(A) = \omega_0 = 0
\in \sigma(A)$, yet every $\phi \in D(A')$ satisfying $A' \phi = \mathrm{s}(A) \phi$ vanishes
identically ($\phi = 0$). Consequently, the unitality hypothesis in Theorem 3.3(iii) is strictly
necessary for the existence of an eigenvector of $A'$ to the eigenvalue $\mathrm{s}(A)$. -/
theorem remark_3_7_iii_unit_necessary_for_adjoint_eigenvector :
    (¬ ∃ u : C₀(ℕ, ℂ), ∀ g : C₀(ℕ, ℂ), u * g = g) ∧
      IsPositiveSemigroup c0DiagSemigroup ∧
      (LinearPMap.spectrum
        (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)).Nonempty ∧
      complexSpectralBound
        (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup) = 0 ∧
      c0DiagSemigroup.growthBound = 0 ∧
      ((0 : ℂ) ∈ LinearPMap.spectrum
        (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)) ∧
      (∀ (φ : StrongDual ℂ C₀(ℕ, ℂ))
          (hdom : φ ∈
            (unboundedDualAdjoint
              (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)
              (dense_complexGenerator_domain isComplexLinear_c0DiagSemigroup)).domain),
        unboundedDualAdjoint
            (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)
            (dense_complexGenerator_domain isComplexLinear_c0DiagSemigroup) ⟨φ, hdom⟩ =
          ((complexSpectralBound
            (c0DiagSemigroup.complexGenerator isComplexLinear_c0DiagSemigroup)).toReal : ℂ) • φ →
          φ = 0) := by
  set S := c0DiagSemigroup
  set hS := isComplexLinear_c0DiagSemigroup
  set A := S.complexGenerator hS
  have heig_mem (n : ℕ) : (-(((n : ℝ) + 1)⁻¹ : ℂ)) ∈ A.spectrum := by
    obtain ⟨hn_dom, hAn⟩ := c0Diag_single_mem_domain_and_apply n
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    have heq0 := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨_, hn_dom⟩ hAn
    have he_zero : ZeroAtInftyContinuousMap.single n (1 : ℂ) = 0 := congrArg Subtype.val heq0
    exact one_ne_zero (ZeroAtInftyContinuousMap.single_eq_zero_iff.mp he_zero)
  have hspec_ne : A.spectrum.Nonempty := ⟨_, heig_mem 0⟩
  have hgb_le : S.growthBound ≤ 0 := by
    have hb : S.HasGrowthBound 0 1 := S.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [S.realOperator_def, zero_mul, Real.exp_zero, mul_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [c0DiagSemigroup_apply]
      exact ((c0DiagOp t.toNNReal).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (norm_c0DiagOp_le t.toNNReal) (norm_nonneg f))
    exact S.growthBound_le_of_hasGrowthBound hb
  have hs_ge_zero : (0 : EReal) ≤ complexSpectralBound A := by
    have hle_n (n : ℕ) : ((-(((n : ℝ) + 1)⁻¹) : ℝ) : EReal) ≤ complexSpectralBound A := by
      have hm := le_complexSpectralBound_of_mem_spectrum (heig_mem n)
      have hc : (-(((n : ℝ) + 1)⁻¹ : ℂ)) = -((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.neg_re, Complex.ofReal_re] at hm
      exact hm
    have htend :
        Tendsto (fun n : ℕ ↦ ((-(((n : ℝ) + 1)⁻¹) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))
      have hreal : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, neg_zero] using hinv.neg
      exact (continuous_coe_real_ereal.tendsto 0).comp hreal
    exact le_of_tendsto htend (Eventually.of_forall hle_n)
  have hs_eq_gb : complexSpectralBound A = S.growthBound :=
    theorem_3_3_spectralBound_eq_growthBound hS isPositiveSemigroup_c0DiagSemigroup
  have hs_zero : complexSpectralBound A = 0 :=
    le_antisymm (hs_eq_gb ▸ hgb_le) hs_ge_zero
  have hgb_zero : S.growthBound = 0 := hs_eq_gb.symm.trans hs_zero
  have h0_mem : (0 : ℂ) ∈ A.spectrum := by
    have hm :=
      theorem_3_3_spectralBound_mem_spectrum hS isPositiveSemigroup_c0DiagSemigroup hspec_ne
    rwa [hs_zero, EReal.toReal_zero, Complex.ofReal_zero] at hm
  refine ⟨not_exists_left_unit_zeroAtInfty_discrete, isPositiveSemigroup_c0DiagSemigroup,
    hspec_ne, hs_zero, hgb_zero, h0_mem, fun φ hdom heig ↦ ?_⟩
  rw [hs_zero, EReal.toReal_zero, Complex.ofReal_zero, zero_smul] at heig
  have hφ_single (n : ℕ) : φ (ZeroAtInftyContinuousMap.single n (1 : ℂ)) = 0 := by
    obtain ⟨hn_dom, hAn⟩ := c0Diag_single_mem_domain_and_apply n
    have hpair := unboundedDualAdjoint_apply (dense_complexGenerator_domain hS)
      ⟨φ, hdom⟩ ⟨ZeroAtInftyContinuousMap.single n (1 : ℂ), hn_dom⟩
    rw [heig, _root_.zero_apply] at hpair
    change 0 = φ (A ⟨ZeroAtInftyContinuousMap.single n (1 : ℂ), hn_dom⟩) at hpair
    rw [hAn, map_smul, smul_eq_mul] at hpair
    have hcoef_ne : (-(((n : ℝ) + 1)⁻¹ : ℂ)) ≠ 0 := by
      have hc : (-(((n : ℝ) + 1)⁻¹ : ℂ)) = -((((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) := by
        push_cast
        rfl
      rw [hc]
      exact neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    exact (mul_eq_zero.mp hpair.symm).resolve_left hcoef_ne
  ext f
  simp only [_root_.zero_apply]
  have htend_proj : Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ZeroAtInftyContinuousMap.single k (f k))
      atTop (𝓝 f) :=
    (ZeroAtInftyContinuousMap.hasSum_single f).tendsto_sum_nat
  have htend_φ : Tendsto
      (fun m : ℕ ↦ φ (∑ k ∈ Finset.range m, ZeroAtInftyContinuousMap.single k (f k)))
      atTop (𝓝 (φ f)) :=
    (φ.continuous.tendsto f).comp htend_proj
  have hzero_m (m : ℕ) :
      φ (∑ k ∈ Finset.range m, ZeroAtInftyContinuousMap.single k (f k)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← ZeroAtInftyContinuousMap.smul_single_one, map_smul, hφ_single k, smul_zero]
  exact tendsto_nhds_unique htend_φ (by simpa only [hzero_m] using tendsto_const_nhds)

end Remark37iii

end Papers.arxiv_2601_05025

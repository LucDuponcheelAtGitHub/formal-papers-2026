module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.IncreasingSubsequence.Asymptotics
public import Papers.arxiv_2610_30382.AppendixLemmas
public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.VariationalBridge
import all Papers.arxiv_2610_30382.Defs
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.UniformSpace.Compact

/-!
# Law of Large Numbers for Restricted Permuton Samples (Proposition 3.12)

This module formalizes **Proposition 3.12** (`prop: LLN for restricted permuton samples`,
`main.tex:1414-1517`) of Borga and Dubach, *The longest increasing subsequences of Luce
permutations and permutons* (`arXiv:2610.30382`):

1. **Restricted southwest index set** (`swRectSet`, `swRectSet_def`): the index subset
   $\{i \in \mathrm{Fin}\, n : i + 1 \le \alpha n \text{ and } \sigma(i) + 1 \le \beta n\}$
   defining $\sigma_n^{(\alpha, \beta)}$.
2. **Interior continuity of the restricted variational constants**
   (`continuousOn_variationalConstENN_toReal`): continuity of $(\alpha, \beta) \mapsto
   K_{\alpha,\beta}$ on $(0, 1)^2$ via curve rescaling and uniform continuity of $\rho$ on compact
   subsquares $[0, \gamma]^2$.
3. **Convergence in probability + bounded variance implies convergence in expectation**
   (`tendsto_integral_of_tendstoInProb_of_variance_bdd`): general $L^2$-to-$L^1$ upgrade used with
   Efron–Stein–Popoviciu variance bounds (`HasBoundedDifferences.variance_le`).
4. **Proposition 3.12 (`lln_restricted_permuton_samples`)**: for any permuton $\mu$ with density
   $\rho$ that is $C^1$ and bounded below on every $[0, \gamma]^2$ ($\gamma \in (0, 1)$), the
   rescaled LIS $n^{-1/2}\mathrm{LIS}(\sigma_n^{(\alpha,\beta)})$ converges in probability and in
   expectation to $2 K_{\alpha,\beta}$, and $K_{\alpha,\beta} \to K$ as $(\alpha,\beta) \to
   (1^-, 1^-)$.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

/-! ### Section 1: Restricted Southwest Index Set and Rectangular Planar LIS -/

/-- The southwest-rectangle index subset
$\{i \in \mathrm{Fin}\, n : i + 1 \le \alpha n \text{ and } \sigma(i) + 1 \le \beta n\}$
defining $\sigma_n^{(\alpha, \beta)}$ in Proposition 3.12 (`main.tex:1418`). -/
noncomputable def swRectSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (α β : ℝ) : Finset (Fin n) :=
  by classical
  exact Finset.univ.filter fun i : Fin n ↦
    ((i : ℕ) + 1 : ℝ) ≤ α * (n : ℝ) ∧ ((σ i : ℕ) + 1 : ℝ) ≤ β * (n : ℝ)

lemma swRectSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (α β : ℝ) :
    swRectSet σ α β = by classical
      exact Finset.univ.filter fun i : Fin n ↦
        ((i : ℕ) + 1 : ℝ) ≤ α * (n : ℝ) ∧ ((σ i : ℕ) + 1 : ℝ) ≤ β * (n : ℝ) := by rfl

lemma mem_swRectSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {α β : ℝ} {i : Fin n} :
    i ∈ swRectSet σ α β ↔
      ((i : ℕ) + 1 : ℝ) ≤ α * (n : ℝ) ∧ ((σ i : ℕ) + 1 : ℝ) ≤ β * (n : ℝ) := by
  classical simp [swRectSet_def]

/-- Planar LIS restricted to the points of `X` lying in $[0, \alpha] \times [0, \beta]$. -/
private noncomputable def rectPointLIS {n : ℕ} (X : Fin n → ℝ × ℝ) (α β : ℝ) : ℕ :=
  by classical
  exact (Finset.univ.filter fun s : Finset (Fin n) ↦
    IsPlanarIncreasingFinset X s ∧
      ∀ i ∈ s, X i ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β).sup Finset.card

private lemma card_le_rectPointLIS {n : ℕ} {X : Fin n → ℝ × ℝ} {α β : ℝ} {s : Finset (Fin n)}
    (hs : IsPlanarIncreasingFinset X s)
    (hmem : ∀ i ∈ s, X i ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) :
    s.card ≤ rectPointLIS X α β := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, hmem⟩)

private lemma exists_card_eq_rectPointLIS {n : ℕ} (X : Fin n → ℝ × ℝ) (α β : ℝ) :
    ∃ s : Finset (Fin n), IsPlanarIncreasingFinset X s ∧
      (∀ i ∈ s, X i ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) ∧ s.card = rectPointLIS X α β := by
  classical
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter fun s : Finset (Fin n) ↦
      IsPlanarIncreasingFinset X s ∧ ∀ i ∈ s, X i ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩ Finset.card
  exact ⟨s, (Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp hs).2.2, hcard.symm⟩

private lemma rectPointLIS_le_card {n : ℕ} (X : Fin n → ℝ × ℝ) (α β : ℝ) :
    rectPointLIS X α β ≤ n := by
  obtain ⟨s, -, -, hcard⟩ := exists_card_eq_rectPointLIS X α β
  exact hcard ▸ s.card_le_univ.trans (by simp)

private lemma measurableSet_le_rectPointLIS {n : ℕ} (α β : ℝ) (k : ℕ) :
    MeasurableSet {X : Fin n → ℝ × ℝ | k ≤ rectPointLIS X α β} := by
  classical
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rw [show {X : Fin n → ℝ × ℝ | k ≤ rectPointLIS X α β} =
      ⋃ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s ↦ k ≤ s.card),
        ({X : Fin n → ℝ × ℝ | IsPlanarIncreasingFinset X s} ∩
          ⋂ i ∈ s, {X : Fin n → ℝ × ℝ | X i ∈ R}) by
    ext X
    simp only [mem_ofPred, mem_iUnion, Finset.mem_filter, Finset.mem_powerset, mem_inter_iff,
      mem_iInter, exists_prop]
    exact ⟨fun hk ↦ let ⟨s, hs, hmem, hcard⟩ := exists_card_eq_rectPointLIS X α β
      ⟨s, ⟨Finset.subset_univ s, hcard.symm ▸ hk⟩, hs, hmem⟩,
      fun ⟨_, ⟨_, hcard⟩, hs, hmem⟩ ↦ hcard.trans (card_le_rectPointLIS hs hmem)⟩]
  refine Finset.measurableSet_biUnion _ fun s _ ↦ MeasurableSet.inter ?_
    (Finset.measurableSet_biInter s fun i _ ↦ (measurable_pi_apply i) hR)
  rw [show {X : Fin n → ℝ × ℝ | IsPlanarIncreasingFinset X s} =
      ⋂ i ∈ s, ⋂ j ∈ s, ({X : Fin n → ℝ × ℝ | i = j} ∪
        ({X : Fin n → ℝ × ℝ | (X i).1 < (X j).1} ∩ {X : Fin n → ℝ × ℝ | (X i).2 < (X j).2}) ∪
        ({X : Fin n → ℝ × ℝ | (X j).1 < (X i).1} ∩ {X : Fin n → ℝ × ℝ | (X j).2 < (X i).2})) by
    ext X; simp [isPlanarIncreasingFinset_iff, imp_iff_not_or, or_assoc]]
  refine Finset.measurableSet_biInter s fun i _ ↦ Finset.measurableSet_biInter s fun j _ ↦ ?_
  have hx : ∀ r, Measurable (fun X : Fin n → ℝ × ℝ ↦ (X r).1) :=
    fun r ↦ measurable_fst.comp (measurable_pi_apply r)
  have hy : ∀ r, Measurable (fun X : Fin n → ℝ × ℝ ↦ (X r).2) :=
    fun r ↦ measurable_snd.comp (measurable_pi_apply r)
  exact ((MeasurableSet.const (i = j)).union
    ((measurableSet_lt (hx i) (hx j)).inter (measurableSet_lt (hy i) (hy j)))).union
    ((measurableSet_lt (hx j) (hx i)).inter (measurableSet_lt (hy j) (hy i)))

private lemma measurable_rectPointLIS {n : ℕ} (α β : ℝ) :
    Measurable (fun X : Fin n → ℝ × ℝ ↦ rectPointLIS X α β) := by
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun k _ ↦ ?_
  rw [show (fun X : Fin n → ℝ × ℝ ↦ rectPointLIS X α β) ⁻¹' ({k} : Set ℕ) =
      {X : Fin n → ℝ × ℝ | k ≤ rectPointLIS X α β} \
        {X : Fin n → ℝ × ℝ | k + 1 ≤ rectPointLIS X α β} by
    ext X; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred]; omega]
  exact (measurableSet_le_rectPointLIS α β k).diff (measurableSet_le_rectPointLIS α β (k + 1))

private lemma hasBoundedDifferences_rectPointLIS {n : ℕ} (α β : ℝ) :
    HasBoundedDifferences (fun X : Fin n → ℝ × ℝ ↦ (rectPointLIS X α β : ℝ)) (fun _ ↦ 1) := by
  classical
  have hstep : ∀ (i : Fin n) (X Y : Fin n → ℝ × ℝ), (∀ j, j ≠ i → X j = Y j) →
      rectPointLIS X α β ≤ rectPointLIS Y α β + 1 := by
    intro i X Y hXY
    obtain ⟨s, hs, hmem, hcard⟩ := exists_card_eq_rectPointLIS X α β
    have hle : (s.erase i).card ≤ rectPointLIS Y α β :=
      card_le_rectPointLIS
        (fun a ha b hb hab ↦ by
          have ha' := Finset.mem_erase.mp ha; have hb' := Finset.mem_erase.mp hb
          rw [← hXY a ha'.1, ← hXY b hb'.1]; exact hs a ha'.2 b hb'.2 hab)
        (fun j hj ↦ by
          have hj' := Finset.mem_erase.mp hj; rw [← hXY j hj'.1]; exact hmem j hj'.2)
    have hce : s.card ≤ (s.erase i).card + 1 := by
      by_cases hi : i ∈ s
      · rw [Finset.card_erase_add_one hi]
      · rw [Finset.erase_eq_of_notMem hi]; omega
    omega
  rw [hasBoundedDifferences_iff]
  intro i X X' hXX'
  have h1 := hstep i X X' hXX'
  have h2 := hstep i X' X fun j hj ↦ (hXX' j hj).symm
  rw [abs_le]
  constructor <;> [have := Nat.cast_le (α := ℝ).mpr h2; have := Nat.cast_le (α := ℝ).mpr h1] <;>
    push_cast at this <;> linarith

/-! ### Section 2: Continuity of `(α, β) ↦ (variationalConstENN ρ α β).toReal` on `(0, 1)²` -/

private lemma deriv_comp_mul_const (f : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (u : ℝ) :
    deriv (fun t ↦ f (r * t)) (r⁻¹ * u) = r * deriv f u := by
  by_cases hd : DifferentiableAt ℝ f u
  · have h1 : HasDerivAt (fun t : ℝ ↦ r * t) r (r⁻¹ * u) := by
      simpa using (hasDerivAt_id (r⁻¹ * u)).const_mul r
    have h2 : HasDerivAt f (deriv f u) (r * (r⁻¹ * u)) := by
      simpa [mul_inv_cancel_left₀ hr] using hd.hasDerivAt
    simpa [Function.comp_def, mul_comm] using (h2.comp (r⁻¹ * u) h1).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ f (r * t)) (r⁻¹ * u) := fun hdiff ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ r⁻¹ * s) r⁻¹ u := by
        simpa using (hasDerivAt_id u).const_mul r⁻¹
      have hcomp := hdiff.comp u hmul.differentiableAt
      have heq : ((fun t ↦ f (r * t)) ∘ (fun s ↦ r⁻¹ * s)) = f := by
        funext s; simp [mul_inv_cancel_left₀ hr]
      exact hd (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private lemma variationalConstENN_ne_top_of_reg {ρ : ℝ × ℝ → ℝ}
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 ρ (Icc 0 γ ×ˢ Icc 0 γ) ∧ ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ ρ p)
    {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    variationalConstENN ρ α β ≠ ⊤ := by
  let γ : ℝ := max α β
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hα.1, max_lt hα.2 hβ.2⟩
  obtain ⟨hcd, m, hm, hle⟩ := hρ_reg γ hγ
  have hsub : Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β ⊆ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ :=
    prod_mono (Icc_subset_Icc_right (le_max_left α β)) (Icc_subset_Icc_right (le_max_right α β))
  obtain ⟨hc_pos, hcb1⟩ := isCb1PosSquareDensity_stretchedDensity hα hβ
    (hcd.mono hsub) ⟨m, hm, fun p hp ↦ hle p (hsub hp)⟩ rfl
  rw [← variationalConstENN_stretchedDensity hα.1 hβ.1 hc_pos]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (variationalConstENN_ne_top_of_isCb1Pos hcb1)

private lemma variationalConstENN_rescale_le {ρ : ℝ × ℝ → ℝ} {γ m η : ℝ} (hη : 0 ≤ η)
    (hρ_low : ∀ p ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ, m ≤ ρ p)
    {α β α' β' : ℝ} (hα : α ∈ Ioo (0 : ℝ) γ) (hβ : β ∈ Ioo (0 : ℝ) γ)
    (hα' : α' ∈ Ioo (0 : ℝ) γ) (hβ' : β' ∈ Ioo (0 : ℝ) γ)
    (hclose : ∀ p ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ, ∀ q ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ,
      dist p q ≤ max |α' - α| |β' - β| → |ρ p - ρ q| ≤ η * m) :
    variationalConstENN ρ α β ≤
      ENNReal.ofReal (Real.sqrt ((1 + η) * (α / α') * (β / β'))) *
        variationalConstENN ρ α' β' := by
  have hα0 := hα.1; have hβ0 := hβ.1; have hα'0 := hα'.1; have hβ'0 := hβ'.1
  let r : ℝ := α / α'; let s : ℝ := β' / β
  have hr0 : 0 < r := div_pos hα0 hα'0
  have hs0 : 0 < s := div_pos hβ'0 hβ0
  rw [variationalConstENN_def]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  have hφ' := (isRightContMonoCurve_iff α β φ).mp hφ
  let ψ : ℝ → ℝ := fun t ↦ s * φ (r * t)
  have hrt : ∀ {t}, t ∈ Ico (0 : ℝ) α' → r * t ∈ Ico (0 : ℝ) α := fun ht ↦
    ⟨mul_nonneg hr0.le ht.1, by
      dsimp only [r]; rw [div_mul_eq_mul_div, div_lt_iff₀ hα'0]; nlinarith [ht.2]⟩
  have hψ : IsRightContMonoCurve α' β' ψ := by
    rw [isRightContMonoCurve_iff]
    refine ⟨fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left
      (hφ'.1 (hrt ha) (hrt hb) (mul_le_mul_of_nonneg_left hab hr0.le)) hs0.le, fun t ht ↦ ?_,
      fun t ht ↦ continuousWithinAt_const.mul (ContinuousWithinAt.comp (g := φ)
        (f := fun x : ℝ ↦ r * x) (hφ'.2.2 (r * t) (hrt ht))
        (continuous_const.mul continuous_id).continuousWithinAt
        (fun _ hx ↦ mul_le_mul_of_nonneg_left hx hr0.le))⟩
    have hmφ := hφ'.2.1 (r * t) (hrt ht)
    exact ⟨mul_nonneg hs0.le hmφ.1, by
      dsimp only [ψ, s]; rw [div_mul_eq_mul_div, div_lt_iff₀ hβ0]; nlinarith [hmφ.2]⟩
  have himg : (fun u : ℝ ↦ r⁻¹ * u) '' Ioo (0 : ℝ) α = Ioo 0 α' := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ ⟨mul_pos (inv_pos.mpr hr0) hu.1, by
      dsimp only [r]; rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ hα0]; nlinarith [hu.2]⟩,
      fun ht ↦ ⟨r * t, ⟨mul_pos hr0 ht.1, (hrt (Ioo_subset_Ico_self ht)).2⟩,
        inv_mul_cancel_left₀ hr0.ne' t⟩⟩
  have hcov : ∫⁻ t in Ioo (0 : ℝ) α',
        ENNReal.ofReal (Real.sqrt (deriv ψ t * ρ (t, ψ t))) =
      ∫⁻ u in Ioo (0 : ℝ) α, ENNReal.ofReal
        (r⁻¹ * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u))) := by
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul r⁻¹).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hr0.ne') h)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [abs_of_pos (inv_pos.mpr hr0), ← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le)]
    congr 1
    have hd : deriv ψ (r⁻¹ * u) = s * r * deriv φ u := by
      dsimp only [ψ]; rw [deriv_const_mul_field, deriv_comp_mul_const φ hr0.ne' u, mul_assoc]
    rw [hd, show ψ (r⁻¹ * u) = s * φ u by simp [ψ, mul_inv_cancel_left₀ hr0.ne']]
  have hle_pt : ∀ u ∈ Ioo (0 : ℝ) α,
      ENNReal.ofReal (Real.sqrt (deriv φ u * ρ (u, φ u))) ≤
        ENNReal.ofReal (Real.sqrt ((1 + η) * (α / α') * (β / β'))) *
          ENNReal.ofReal (r⁻¹ * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u))) := by
    intro u hu
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdu : 0 ≤ deriv φ u := by
      rw [← derivWithin_of_mem_nhds (Ico_mem_nhds hu.1 hu.2)]; exact hφ'.1.derivWithin_nonneg
    have hφu : φ u ∈ Ico (0 : ℝ) β := hφ'.2.1 u (Ioo_subset_Ico_self hu)
    have hp_mem : (u, φ u) ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ :=
      ⟨⟨hu.1.le, hu.2.le.trans hα.2.le⟩, ⟨hφu.1, hφu.2.le.trans hβ.2.le⟩⟩
    have hq_mem : (r⁻¹ * u, s * φ u) ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ :=
      ⟨⟨mul_nonneg (inv_nonneg.mpr hr0.le) hu.1.le, (show r⁻¹ * u ≤ α' by
          dsimp only [r]; rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hα0]
          nlinarith [hu.2]).trans hα'.2.le⟩,
        ⟨mul_nonneg hs0.le hφu.1, (show s * φ u ≤ β' by
          dsimp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ hβ0]
          nlinarith [hφu.2]).trans hβ'.2.le⟩⟩
    have hdist : dist (u, φ u) (r⁻¹ * u, s * φ u) ≤ max |α' - α| |β' - β| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le_max ?_ ?_
      · rw [show u - r⁻¹ * u = (α - α') * (u / α) by
          dsimp only [r]; field_simp [hα0.ne', hα'0.ne'],
          abs_mul, abs_sub_comm, abs_of_nonneg (div_nonneg hu.1.le hα0.le)]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hα0).mpr hu.2.le)
      · rw [show φ u - s * φ u = (β - β') * (φ u / β) by
          dsimp only [s]; field_simp [hβ0.ne'],
          abs_mul, abs_sub_comm, abs_of_nonneg (div_nonneg hφu.1 hβ0.le)]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hβ0).mpr hφu.2.le)
    have hρ_le : ρ (u, φ u) ≤ (1 + η) * ρ (r⁻¹ * u, s * φ u) := by
      have hsub := (abs_le.mp (hclose _ hp_mem _ hq_mem hdist)).2
      nlinarith [hρ_low _ hq_mem]
    have hcomb :
        Real.sqrt ((1 + η) * (α / α') * (β / β')) *
          (r⁻¹ * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u))) =
        Real.sqrt ((1 + η) * deriv φ u * ρ (r⁻¹ * u, s * φ u)) := by
      calc Real.sqrt ((1 + η) * (α / α') * (β / β')) *
              (r⁻¹ * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u)))
          = Real.sqrt ((1 + η) * (α / α') * (β / β')) *
              (Real.sqrt ((r⁻¹) ^ 2) * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u))) := by
                rw [Real.sqrt_sq (inv_nonneg.mpr hr0.le)]
        _ = Real.sqrt ((1 + η) * (α / α') * (β / β') *
              ((r⁻¹) ^ 2 * (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u)))) := by
                rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt ((1 + η) * deriv φ u * ρ (r⁻¹ * u, s * φ u)) := by
              congr 1; dsimp only [r, s]; field_simp [hα0.ne', hα'0.ne', hβ0.ne', hβ'0.ne']
    rw [hcomb]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hρ_le hdu])
  calc ∫⁻ u in Ioo (0 : ℝ) α, ENNReal.ofReal (Real.sqrt (deriv φ u * ρ (u, φ u)))
      ≤ ∫⁻ u in Ioo (0 : ℝ) α,
          ENNReal.ofReal (Real.sqrt ((1 + η) * (α / α') * (β / β'))) *
            ENNReal.ofReal (r⁻¹ * Real.sqrt (s * r * deriv φ u * ρ (r⁻¹ * u, s * φ u))) :=
        setLIntegral_mono' measurableSet_Ioo hle_pt
    _ = ENNReal.ofReal (Real.sqrt ((1 + η) * (α / α') * (β / β'))) *
          ∫⁻ t in Ioo (0 : ℝ) α', ENNReal.ofReal (Real.sqrt (deriv ψ t * ρ (t, ψ t))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hcov]
    _ ≤ ENNReal.ofReal (Real.sqrt ((1 + η) * (α / α') * (β / β'))) *
          variationalConstENN ρ α' β' := by
        rw [variationalConstENN_def]
        exact mul_le_mul' le_rfl (le_iSup₂_of_le ψ hψ le_rfl)

/-- Interior continuity of the restricted variational constant $(\alpha, \beta) \mapsto
K_{\alpha,\beta} = (\mathrm{variationalConstENN}\,\rho\,\alpha\,\beta).\mathrm{toReal}$ on
$(0, 1)^2$ whenever $\rho$ is $C^1$ and bounded below on every compact subsquare $[0, \gamma]^2$.
-/
theorem continuousOn_variationalConstENN_toReal {ρ : ℝ × ℝ → ℝ}
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 ρ (Icc 0 γ ×ˢ Icc 0 γ) ∧ ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ ρ p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (variationalConstENN ρ p.1 p.2).toReal)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨α₀, β₀⟩ ⟨hα₀, hβ₀⟩
  dsimp only at hα₀ hβ₀
  let γ : ℝ := (max α₀ β₀ + 1) / 2
  have hmax_lt : max α₀ β₀ < 1 := max_lt hα₀.2 hβ₀.2
  have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [γ]; linarith [lt_of_lt_of_le hα₀.1 (le_max_left α₀ β₀)],
      by dsimp only [γ]; linarith⟩
  have hα₀γ : α₀ ∈ Ioo (0 : ℝ) γ := ⟨hα₀.1, by dsimp only [γ]; linarith [le_max_left α₀ β₀]⟩
  have hβ₀γ : β₀ ∈ Ioo (0 : ℝ) γ := ⟨hβ₀.1, by dsimp only [γ]; linarith [le_max_right α₀ β₀]⟩
  obtain ⟨hcd, m, hm, hρ_low⟩ := hρ_reg γ hγ_mem
  have huc : UniformContinuousOn ρ (Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcd.continuousOn
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K₀ : ℝ := (variationalConstENN ρ α₀ β₀).toReal
  have hK₀_nn : 0 ≤ K₀ := ENNReal.toReal_nonneg
  let η : ℝ := min 1 (ε / (3 * (K₀ + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bound : η * (1 + η) * K₀ < ε := by
    have hη_le : η ≤ ε / (3 * (K₀ + 1)) := min_le_right _ _
    have h1 : η * (1 + η) * K₀ ≤ η * 2 * K₀ := by nlinarith [mul_nonneg hη_pos.le hK₀_nn]
    have h2 : η * 2 * K₀ ≤ (ε / (3 * (K₀ + 1))) * (2 * K₀) := by nlinarith
    have h3 : (ε / (3 * (K₀ + 1))) * (2 * K₀) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (K₀ + 1))]; nlinarith
    linarith
  obtain ⟨δ₁, hδ₁, hclose_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η * m) (mul_pos hη_pos hm)
  have hrat_val : (α₀ / α₀) * (β₀ / β₀) = 1 := by field_simp [hα₀.1.ne', hβ₀.1.ne']
  have hcont1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 / α₀) * (p.2 / β₀)) (α₀, β₀) :=
    (continuousAt_fst.div_const α₀).mul (continuousAt_snd.div_const β₀)
  have hcont2 : ContinuousAt (fun p : ℝ × ℝ ↦ (α₀ / p.1) * (β₀ / p.2)) (α₀, β₀) :=
    (continuousAt_const.div continuousAt_fst hα₀.1.ne').mul
      (continuousAt_const.div continuousAt_snd hβ₀.1.ne')
  have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (α₀, β₀), (p.1 / α₀) * (p.2 / β₀) < 1 + η :=
    hcont1.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (α₀, β₀), (α₀ / p.1) * (β₀ / p.2) < 1 + η :=
    hcont2.eventually (gt_mem_nhds (by linarith))
  have hev_box : ∀ᶠ p : ℝ × ℝ in 𝓝 (α₀, β₀), p ∈ Ioo (0 : ℝ) γ ×ˢ Ioo (0 : ℝ) γ :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hα₀γ, hβ₀γ⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((hev1.and hev2).and (hev_box.and (Metric.ball_mem_nhds (α₀, β₀) (half_pos hδ₁))))
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  rcases hball hp with ⟨⟨hrat1, hrat2⟩, ⟨⟨hp1γ, hp2γ⟩, hpdist⟩⟩
  have hclose_sym : ∀ x ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ, ∀ y ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ,
      dist x y ≤ dist p (α₀, β₀) → |ρ x - ρ y| ≤ η * m := fun x hx y hy hxy ↦
    (Real.dist_eq _ _ ▸ hclose_uc x hx y hy (by linarith)).le
  have hclose1 : ∀ x ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ, ∀ y ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ,
      dist x y ≤ max |α₀ - p.1| |β₀ - p.2| → |ρ x - ρ y| ≤ η * m := fun x hx y hy hxy ↦
    hclose_sym x hx y hy (hxy.trans_eq (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm p.1 α₀, abs_sub_comm p.2 β₀]))
  have hclose2 : ∀ x ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ, ∀ y ∈ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ,
      dist x y ≤ max |p.1 - α₀| |p.2 - β₀| → |ρ x - ρ y| ≤ η * m := fun x hx y hy hxy ↦
    hclose_sym x hx y hy (hxy.trans_eq (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]))
  have hfin_p := variationalConstENN_ne_top_of_reg hρ_reg
    ⟨hp1γ.1, hp1γ.2.trans hγ_mem.2⟩ ⟨hp2γ.1, hp2γ.2.trans hγ_mem.2⟩
  have hfin_0 := variationalConstENN_ne_top_of_reg hρ_reg hα₀ hβ₀
  have hsq1 : Real.sqrt ((1 + η) * (p.1 / α₀) * (p.2 / β₀)) ≤ 1 + η :=
    (Real.sqrt_le_sqrt (by rw [mul_assoc]; nlinarith)).trans (Real.sqrt_sq (by linarith)).le
  have hsq2 : Real.sqrt ((1 + η) * (α₀ / p.1) * (β₀ / p.2)) ≤ 1 + η :=
    (Real.sqrt_le_sqrt (by rw [mul_assoc]; nlinarith)).trans (Real.sqrt_sq (by linarith)).le
  have hreal1 : (variationalConstENN ρ p.1 p.2).toReal ≤ (1 + η) * K₀ := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_0)
      (variationalConstENN_rescale_le hη_pos.le hρ_low hp1γ hp2γ hα₀γ hβ₀γ hclose1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsq1 hK₀_nn)
  have hreal2 : K₀ ≤ (1 + η) * (variationalConstENN ρ p.1 p.2).toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_p)
      (variationalConstENN_rescale_le hη_pos.le hρ_low hα₀γ hβ₀γ hp1γ hp2γ hclose2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hsq2 ENNReal.toReal_nonneg)
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-! ### Section 3: Convergence in Probability + Bounded Variance Implies Mean Convergence -/

private lemma tendsto_integral_of_tendstoInProb_of_variance_bdd_meas
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} {L V : ℝ} (hV0 : 0 ≤ V)
    (hprob : TendstoInProbConst P Z L)
    (hmeas : ∀ n, Measurable (Z n))
    (hLp : ∀ n, MemLp (Z n) 2 (P n))
    (hvar : ∀ n, Var[Z n; P n] ≤ V) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Z n ω ∂(P n)) atTop (𝓝 L) := by
  let μ : ℕ → ℝ := fun n ↦ ∫ ω, Z n ω ∂(P n)
  let M : ℝ := 1 + Real.sqrt (2 * V)
  have hM_bdd : ∀ n, (P n).real {ω | 1 ≤ |Z n ω - L|} < 1 / 2 → |μ n - L| ≤ M := by
    intro n hlt
    by_contra hgt
    push Not at hgt
    set r : ℝ := |μ n - L| - 1
    have hr_gt : Real.sqrt (2 * V) < r := by dsimp only [M, r] at hgt ⊢; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hr_gt
    have hr2_gt : 2 * V < r ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * V)]) hr_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    let G : Set (Ω n) := {ω | |Z n ω - L| < 1}
    have hG_meas : MeasurableSet G :=
      measurableSet_lt (continuous_abs.measurable.comp ((hmeas n).sub measurable_const))
        measurable_const
    have hG_prob : 1 / 2 < (P n).real G := by
      have hcompl := probReal_compl_eq_one_sub (μ := P n) hG_meas
      rw [show Gᶜ = {ω | 1 ≤ |Z n ω - L|} by ext ω; simp [G]] at hcompl; linarith
    have hsq_int : Integrable (fun ω ↦ (Z n ω - μ n) ^ 2) (P n) :=
      ((hLp n).sub (memLp_const (μ n))).integrable_sq
    have hpt : ∀ ω ∈ G, r ^ 2 ≤ (Z n ω - μ n) ^ 2 := fun ω hω ↦ by
      have hω' : |Z n ω - L| < 1 := hω
      have h1 : r ≤ |Z n ω - μ n| := by
        have htri : |μ n - L| ≤ |Z n ω - L| + |Z n ω - μ n| := by
          calc |μ n - L| = |(Z n ω - L) - (Z n ω - μ n)| := by ring_nf
            _ ≤ |Z n ω - L| + |Z n ω - μ n| := abs_sub _ _
        dsimp only [r]; linarith
      calc r ^ 2 ≤ |Z n ω - μ n| ^ 2 := pow_le_pow_left₀ hr_pos.le h1 2
        _ = (Z n ω - μ n) ^ 2 := sq_abs _
    have hint_le : r ^ 2 * (P n).real G ≤ V := by
      calc r ^ 2 * (P n).real G
          = ∫ _ in G, r ^ 2 ∂(P n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in G, (Z n ω - μ n) ^ 2 ∂(P n) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top (P n) G))
              hsq_int.integrableOn hG_meas hpt
        _ ≤ ∫ ω, (Z n ω - μ n) ^ 2 ∂(P n) :=
            setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = Var[Z n; P n] := (variance_eq_integral (hmeas n).aemeasurable).symm
        _ ≤ V := hvar n
    nlinarith
  let C : ℝ := 2 * V + 2 * M ^ 2
  have hC_nn : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  let R : ℝ := 4 * (C + 1) / ε
  have hR_pos : 0 < R := by positivity
  have hCR : C / R < ε / 4 := by
    rw [show C / R = C * ε / (4 * (C + 1)) by dsimp only [R]; field_simp [hε.ne'],
      div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hev1 := (hprob 1 zero_lt_one).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev2 := (hprob δ hδ_pos).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * R)))
  refine (hev1.and hev2).mono fun n ⟨h1, h2⟩ ↦ ?_
  have hμM : |μ n - L| ≤ M := hM_bdd n h1
  have hZ_int : Integrable (Z n) (P n) := (hLp n).integrable one_le_two
  have hZL_int : Integrable (fun ω ↦ Z n ω - L) (P n) := hZ_int.sub (integrable_const L)
  have hZL_sq_int : Integrable (fun ω ↦ (Z n ω - L) ^ 2) (P n) :=
    ((hLp n).sub (memLp_const L)).integrable_sq
  have hsq_int : Integrable (fun ω ↦ (Z n ω - μ n) ^ 2) (P n) :=
    ((hLp n).sub (memLp_const (μ n))).integrable_sq
  have hL2_le : ∫ ω, (Z n ω - L) ^ 2 ∂(P n) ≤ C := by
    calc ∫ ω, (Z n ω - L) ^ 2 ∂(P n)
        ≤ ∫ ω, (2 * (Z n ω - μ n) ^ 2 + 2 * (μ n - L) ^ 2) ∂(P n) :=
          integral_mono hZL_sq_int ((hsq_int.const_mul 2).add (integrable_const _))
            fun ω ↦ by nlinarith [sq_nonneg ((Z n ω - μ n) - (μ n - L))]
      _ = 2 * Var[Z n; P n] + 2 * (μ n - L) ^ 2 := by
          rw [integral_add (hsq_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul,
            variance_eq_integral (hmeas n).aemeasurable]
      _ ≤ 2 * V + 2 * M ^ 2 := by
          have hsqM : (μ n - L) ^ 2 ≤ M ^ 2 :=
            sq_abs (μ n - L) ▸ pow_le_pow_left₀ (abs_nonneg _) hμM 2
          linarith [hvar n]
  let B : Set (Ω n) := {ω | δ ≤ |Z n ω - L|}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hmeas n).sub measurable_const))
  have hsub_eq : μ n - L = ∫ ω, (Z n ω - L) ∂(P n) := by
    rw [integral_sub hZ_int (integrable_const L), integral_const, probReal_univ, one_smul]
  have hsplit : ∫ ω, |Z n ω - L| ∂(P n) =
      (∫ ω in Bᶜ, |Z n ω - L| ∂(P n)) + ∫ ω in B, |Z n ω - L| ∂(P n) := by
    rw [← integral_add_compl hB_meas hZL_int.abs, add_comm]
  have hgood : ∫ ω in Bᶜ, |Z n ω - L| ∂(P n) ≤ ε / 2 := by
    calc ∫ ω in Bᶜ, |Z n ω - L| ∂(P n)
        ≤ ∫ _ in Bᶜ, δ ∂(P n) :=
          setIntegral_mono_on hZL_int.abs.integrableOn
            (integrableOn_const (measure_ne_top (P n) Bᶜ)) hB_meas.compl
            fun ω hω ↦ (not_le.mp hω).le
      _ = δ * (P n).real Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
            (probReal_univ (μ := P n) ▸ measureReal_mono (subset_univ _)) hδ_pos.le
      _ = ε / 2 := mul_one δ
  have hbad : ∫ ω in B, |Z n ω - L| ∂(P n) ≤ R * (P n).real B + C / R := by
    have hpt : ∀ ω, |Z n ω - L| ≤ R + (Z n ω - L) ^ 2 / R := fun ω ↦ by
      have h1 : 2 * R * |Z n ω - L| ≤ R ^ 2 + (Z n ω - L) ^ 2 := by
        rw [← sq_abs (Z n ω - L)]; nlinarith [sq_nonneg (|Z n ω - L| - R)]
      have h2 : |Z n ω - L| ≤ (R ^ 2 + (Z n ω - L) ^ 2) / (2 * R) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (R ^ 2 + (Z n ω - L) ^ 2) / (2 * R) ≤ R + (Z n ω - L) ^ 2 / R := by
        rw [div_le_iff₀ (by positivity),
          show (R + (Z n ω - L) ^ 2 / R) * (2 * R) = 2 * R ^ 2 + 2 * (Z n ω - L) ^ 2 by
            field_simp [hR_pos.ne']]
        nlinarith [sq_nonneg (Z n ω - L), sq_nonneg R]
      exact h2.trans h3
    calc ∫ ω in B, |Z n ω - L| ∂(P n)
        ≤ ∫ ω in B, (R + (Z n ω - L) ^ 2 / R) ∂(P n) :=
          setIntegral_mono_on hZL_int.abs.integrableOn
            ((integrableOn_const (measure_ne_top (P n) B)).add
              (hZL_sq_int.div_const R).integrableOn) hB_meas fun ω _ ↦ hpt ω
      _ = (∫ _ in B, R ∂(P n)) + (∫ ω in B, (Z n ω - L) ^ 2 ∂(P n)) / R := by
          rw [integral_add (integrableOn_const (measure_ne_top (P n) B))
            (hZL_sq_int.div_const R).integrableOn, integral_div R]
      _ = R * (P n).real B + (∫ ω in B, (Z n ω - L) ^ 2 ∂(P n)) / R := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ R * (P n).real B + (∫ ω, (Z n ω - L) ^ 2 ∂(P n)) / R :=
          add_le_add le_rfl (div_le_div_of_nonneg_right
            (setIntegral_le_integral hZL_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)) hR_pos.le)
      _ ≤ R * (P n).real B + C / R :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hL2_le hR_pos.le)
  have hRB : R * (P n).real B < ε / 4 :=
    calc R * (P n).real B < R * (ε / (4 * R)) := mul_lt_mul_of_pos_left h2 hR_pos
      _ = ε / 4 := by field_simp [hR_pos.ne']
  rw [Real.dist_eq, hsub_eq]
  linarith [abs_integral_le_integral_abs (f := fun ω ↦ Z n ω - L) (μ := P n)]

/-- Convergence in probability combined with a uniform variance bound implies convergence in
expectation (`L¹` / mean convergence). -/
theorem tendsto_integral_of_tendstoInProb_of_variance_bdd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} {L : ℝ}
    (hprob : TendstoInProbConst P Z L)
    (hLp : ∀ n, MemLp (Z n) 2 (P n))
    (hvar : ∃ V : ℝ, ∀ n, Var[Z n; P n] ≤ V) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Z n ω ∂(P n)) atTop (𝓝 L) := by
  obtain ⟨V, hV⟩ := hvar
  let Z' : ∀ n, Ω n → ℝ := fun n ↦ (hLp n).aestronglyMeasurable.mk (Z n)
  have hae : ∀ n, Z n =ᵐ[P n] Z' n := fun n ↦ (hLp n).aestronglyMeasurable.ae_eq_mk
  have hmeas : ∀ n, Measurable (Z' n) := fun n ↦
    (hLp n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hLp' : ∀ n, MemLp (Z' n) 2 (P n) := fun n ↦ (hLp n).ae_eq (hae n)
  have hvar' : ∀ n, Var[Z' n; P n] ≤ max V 0 := fun n ↦ by
    rw [variance_congr (hae n).symm]; exact (hV n).trans (le_max_left _ _)
  have hprob' : TendstoInProbConst P Z' L := fun δ hδ ↦
    (hprob δ hδ).congr fun n ↦ measureReal_congr (by
      filter_upwards [hae n] with ω hω; simp [hω])
  simp_rw [fun n ↦ integral_congr_ae (hae n)]
  exact tendsto_integral_of_tendstoInProb_of_variance_bdd_meas (le_max_right V 0) hprob' hmeas
    hLp' hvar'

/-! ### Section 4: Conditioning and LLN for `rectPointLIS` -/

private lemma measure_pi_restrict_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (T : ∀ i, Set (α i)) :
    (Measure.pi μ).restrict (Set.univ.pi T) = Measure.pi (fun i ↦ (μ i).restrict (T i)) := by
  symm
  refine Measure.pi_eq (μ := fun i ↦ (μ i).restrict (T i)) fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs),
    show Set.univ.pi s ∩ Set.univ.pi T = Set.univ.pi (fun i ↦ s i ∩ T i) by
      ext x; simp [forall_and], Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply (hs i)]

private lemma measure_pi_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤)
    (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  have _ : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hc i)) (measure_lt_top _ _)⟩
  refine Measure.pi_eq (μ := fun i ↦ c i • μ i) fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  rfl

private lemma map_withDensity_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (e : X ≃ᵐ Y) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (ν.withDensity f).map e = (ν.map e).withDensity (f ∘ e.symm) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, setLIntegral_map hA (hf.comp e.symm.measurable) e.measurable]
  exact setLIntegral_congr_fun (e.measurable hA) fun x _ ↦ by simp

private lemma rect_conditional_stretched_law {μ : Permuton} {ρ : ℝ × ℝ → ℝ}
    (hμ_dens : μ.toMeasure =
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).withDensity
        (fun p ↦ ENNReal.ofReal (ρ p)))
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 ρ (Icc 0 γ ×ˢ Icc 0 γ) ∧ ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ ρ p)
    {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    let R : Set (ℝ × ℝ) := Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β
    let c : ℝ := ∫ p in R, ρ p
    0 < c ∧ c < 1 ∧ μ.toMeasure R = ENNReal.ofReal c ∧
      IsCb1PosSquareDensity (stretchedDensity ρ α β c) ∧
      ((ENNReal.ofReal c)⁻¹ • μ.toMeasure.restrict R).map
        (fun p : ℝ × ℝ ↦ (p.1 / α, p.2 / β)) =
        unitSquareDensityMeasure (stretchedDensity ρ α β c) := by
  intro R c
  let γ : ℝ := max α β
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left hα.1, max_lt hα.2 hβ.2⟩
  obtain ⟨hcd, m, hm, hle⟩ := hρ_reg γ hγ
  have hR_sub_γ : R ⊆ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ :=
    prod_mono (Icc_subset_Icc_right (le_max_left α β)) (Icc_subset_Icc_right (le_max_right α β))
  have hR_sub_1 : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc_right hα.2.le) (Icc_subset_Icc_right hβ.2.le)
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨hc_pos', hcb1⟩ := isCb1PosSquareDensity_stretchedDensity hα hβ
    (hcd.mono hR_sub_γ) ⟨m, hm, fun p hp ↦ hle p (hR_sub_γ hp)⟩ rfl
  have hc_pos : 0 < c := hc_pos'
  have hρ_int : IntegrableOn ρ R volume :=
    (hcd.continuousOn.mono hR_sub_γ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hμR : μ.toMeasure R = ENNReal.ofReal c := by
    rw [hμ_dens, withDensity_apply _ hR_meas, Measure.restrict_restrict_of_subset hR_sub_1]
    exact (ofReal_integral_eq_lintegral_ofReal hρ_int
      ((ae_restrict_mem hR_meas).mono fun p hp ↦ hm.le.trans (hle p (hR_sub_γ hp)))).symm
  have hc_lt1 : c < 1 := by
    have hstrip : (μ.toMeasure).real (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) 1) = α := by
      simpa using μ.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl hα.1.le hα.2.le
    have hle_α : c ≤ α := by
      rw [← hstrip, ← ENNReal.toReal_ofReal hc_pos.le, ← hμR, ← measureReal_def]
      exact measureReal_mono (prod_mono Subset.rfl (Icc_subset_Icc_right hβ.2.le))
    exact hle_α.trans_lt hα.2
  have hmap_eq : ((ENNReal.ofReal c)⁻¹ • μ.toMeasure.restrict R).map
      (fun p : ℝ × ℝ ↦ (p.1 / α, p.2 / β)) =
      unitSquareDensityMeasure (stretchedDensity ρ α β c) := by
    let e₁ : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ α⁻¹ (inv_ne_zero hα.1.ne')
    let e₂ : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ β⁻¹ (inv_ne_zero hβ.1.ne')
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := e₁.prodCongr e₂
    have he_apply : (e : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1 / α, p.2 / β) := by
      funext p; ext
      · change α⁻¹ * p.1 = p.1 / α; ring
      · change β⁻¹ * p.2 = p.2 / β; ring
    have he_symm : ∀ q : ℝ × ℝ, e.symm q = (α * q.1, β * q.2) := fun q ↦ by
      ext
      · change α⁻¹⁻¹ * q.1 = α * q.1; rw [inv_inv]
      · change β⁻¹⁻¹ * q.2 = β * q.2; rw [inv_inv]
    have hvol1 : (volume : Measure ℝ).map e₁ = ENNReal.ofReal α • volume := by
      have h := Real.map_volume_mul_left (inv_ne_zero hα.1.ne')
      change (volume : Measure ℝ).map (fun x ↦ α⁻¹ * x) = ENNReal.ofReal α • volume
      rw [h, inv_inv, abs_of_pos hα.1]
    have hvol2 : (volume : Measure ℝ).map e₂ = ENNReal.ofReal β • volume := by
      have h := Real.map_volume_mul_left (inv_ne_zero hβ.1.ne')
      change (volume : Measure ℝ).map (fun x ↦ β⁻¹ * x) = ENNReal.ofReal β • volume
      rw [h, inv_inv, abs_of_pos hβ.1]
    have hvol_e : (volume : Measure (ℝ × ℝ)).map e = ENNReal.ofReal (α * β) • volume := by
      rw [Measure.volume_eq_prod, show (e : ℝ × ℝ → ℝ × ℝ) = Prod.map e₁ e₂ from rfl,
        ← Measure.map_prod_map _ _ e₁.measurable e₂.measurable, hvol1, hvol2,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul hα.1.le]
    have hf_meas : Measurable (R.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (ρ p)) := by
      have hpw := (ENNReal.continuous_ofReal.comp_continuousOn
        (hcd.continuousOn.mono hR_sub_γ)).measurable_piecewise continuous_zero.continuousOn hR_meas
      exact (show R.indicator (fun p ↦ ENNReal.ofReal (ρ p)) =
        R.piecewise (fun p ↦ ENNReal.ofReal (ρ p)) (fun _ ↦ 0) by
          funext p; by_cases hp : p ∈ R <;> simp [Set.piecewise, hp]) ▸ hpw
    have hres : μ.toMeasure.restrict R =
        volume.withDensity (R.indicator fun p ↦ ENNReal.ofReal (ρ p)) := by
      rw [hμ_dens, restrict_withDensity hR_meas, Measure.restrict_restrict_of_subset hR_sub_1,
        ← withDensity_indicator hR_meas]
    rw [← he_apply, Measure.map_smul (hf := e.measurable.aemeasurable), hres,
      map_withDensity_measurableEquiv volume e _ hf_meas, hvol_e, withDensity_smul_measure,
      smul_smul, ← ENNReal.ofReal_inv_of_pos hc_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
      unitSquareDensityMeasure_def, ← withDensity_indicator measurableSet_closedUnitSquare]
    ext A hA
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_const_mul _ (hf_meas.comp e.symm.measurable)]
    refine setLIntegral_congr_fun hA fun q _ ↦ ?_
    have hiff : (α * q.1, β * q.2) ∈ R ↔ q ∈ closedUnitSquare := by
      simp only [R, closedUnitSquare_def, mem_prod, mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
        ⟨⟨nonneg_of_mul_nonneg_right h1 hα.1, by nlinarith [hα.1]⟩,
          ⟨nonneg_of_mul_nonneg_right h3 hβ.1, by nlinarith [hβ.1]⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
          ⟨⟨mul_nonneg hα.1.le h1, by nlinarith [hα.1]⟩,
            ⟨mul_nonneg hβ.1.le h3, by nlinarith [hβ.1]⟩⟩⟩
    simp only [Function.comp_def, he_symm]
    by_cases hq : q ∈ closedUnitSquare
    · rw [Set.indicator_of_mem (hiff.mpr hq), Set.indicator_of_mem hq,
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc_pos.le) (mul_nonneg hα.1.le hβ.1.le)),
        stretchedDensity_apply]
      congr 1; ring
    · rw [Set.indicator_of_notMem (mt hiff.mp hq), Set.indicator_of_notMem hq, mul_zero]
  exact ⟨hc_pos, hc_lt1, hμR, hcb1, hmap_eq⟩

private lemma rectPointLIS_eq_finPointLIS_stretched {n : ℕ} {X : Fin n → ℝ × ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {S : Finset (Fin n)}
    (hS : ∀ i : Fin n, X i ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β ↔ i ∈ S) :
    rectPointLIS X α β =
      finPointLIS (fun k : Fin S.card ↦
        ((X (S.orderEmbOfFin rfl k)).1 / α, (X (S.orderEmbOfFin rfl k)).2 / β)) := by
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let Y : Fin S.card → ℝ × ℝ := fun k ↦ ((X (e k)).1 / α, (X (e k)).2 / β)
  apply le_antisymm
  · obtain ⟨s, hs, hmem, hcard⟩ := exists_card_eq_rectPointLIS X α β
    have hsS : s ⊆ S := fun i hi ↦ (hS i).mp (hmem i hi)
    let g : {i // i ∈ s} → Fin S.card := fun i ↦
      (S.orderIsoOfFin rfl).symm ⟨i.1, hsS i.2⟩
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (congrArg (fun x : {x // x ∈ S} ↦ (x : Fin n))
        ((S.orderIsoOfFin rfl).symm.injective hab))
    have heg : ∀ a : {i // i ∈ s}, e (g a) = a.1 := fun a ↦ by
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨a.1, hsS a.2⟩) : Fin n) = a.1
      rw [OrderIso.apply_symm_apply]
    rw [← hcard, ← Finset.card_attach (s := s), ← Finset.card_image_of_injective _ hg_inj]
    refine card_le_finPointLIS fun x hx z hz hxz ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨b, -, rfl⟩
    have hab : a.1 ≠ b.1 := fun h ↦ hxz (congrArg g (Subtype.ext h))
    rcases hs a.1 a.2 b.1 b.2 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by dsimp only [Y]; rw [heg a, heg b]; exact div_lt_div_of_pos_right h1 hα,
        by dsimp only [Y]; rw [heg a, heg b]; exact div_lt_div_of_pos_right h2 hβ⟩
    · exact Or.inr ⟨by dsimp only [Y]; rw [heg a, heg b]; exact div_lt_div_of_pos_right h1 hα,
        by dsimp only [Y]; rw [heg a, heg b]; exact div_lt_div_of_pos_right h2 hβ⟩
  · obtain ⟨t, ht, hcard⟩ := exists_planarIncreasingFinset_card_eq Y
    rw [← hcard, ← Finset.card_image_of_injective t e.injective]
    refine card_le_rectPointLIS (fun a ha b hb hab ↦ ?_) (fun a ha ↦ ?_)
    · rcases Finset.mem_image.mp ha with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
      rcases ht k₁ hk₁ k₂ hk₂ (fun h ↦ hab (congrArg e h)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(div_lt_div_iff_of_pos_right hα).mp h1,
          (div_lt_div_iff_of_pos_right hβ).mp h2⟩
      · exact Or.inr ⟨(div_lt_div_iff_of_pos_right hα).mp h1,
          (div_lt_div_iff_of_pos_right hβ).mp h2⟩
    · rcases Finset.mem_image.mp ha with ⟨k, -, rfl⟩
      exact (hS (e k)).mpr (Finset.orderEmbOfFin_mem S rfl k)

private lemma rectPointLIS_tendstoInProb_and_expectation {μ : Permuton} {ρ : ℝ × ℝ → ℝ}
    (hμ_dens : μ.toMeasure =
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).withDensity
        (fun p ↦ ENNReal.ofReal (ρ p)))
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 ρ (Icc 0 γ ×ˢ Icc 0 γ) ∧ ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ ρ p)
    {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    let P : ∀ n, Measure (Fin n → ℝ × ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ μ.toMeasure
    let L : ℝ := 2 * (variationalConstENN ρ α β).toReal
    TendstoInProbConst P (fun n X ↦ (rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ)) L ∧
      Tendsto (fun n : ℕ ↦ ∫ X, (rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ) ∂(P n))
        atTop (𝓝 L) := by
  intro P L
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  let c : ℝ := ∫ p in R, ρ p
  obtain ⟨hc_pos, hc_lt1, hμR, hcb1, hmap_st⟩ :
      0 < c ∧ c < 1 ∧ μ.toMeasure R = ENNReal.ofReal c ∧
      IsCb1PosSquareDensity (stretchedDensity ρ α β c) ∧
      ((ENNReal.ofReal c)⁻¹ • μ.toMeasure.restrict R).map (fun p : ℝ × ℝ ↦ (p.1 / α, p.2 / β)) =
        unitSquareDensityMeasure (stretchedDensity ρ α β c) :=
    rect_conditional_stretched_law hμ_dens hρ_reg hα hβ
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hμRc : μ.toMeasure Rᶜ = ENNReal.ofReal (1 - c) := by
    rw [prob_compl_eq_one_sub hR_meas, hμR, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hc_pos.le]
  let ρtilde := stretchedDensity ρ α β c
  let Ktilde : ℝ := variationalSquareLISConst ρtilde
  have hL_eq : L = Real.sqrt c * Ktilde := by
    have h := variationalSquareLISConst_stretchedDensity_toReal hα.1 hβ.1 hc_pos hcb1
    dsimp only [L, Ktilde, ρtilde]; linarith
  let μ_in : Measure (ℝ × ℝ) := (ENNReal.ofReal c)⁻¹ • μ.toMeasure.restrict R
  let μ_out : Measure (ℝ × ℝ) := (ENNReal.ofReal (1 - c))⁻¹ • μ.toMeasure.restrict Rᶜ
  have hprob_in : IsProbabilityMeasure μ_in := ⟨by
    simp only [μ_in, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hμR]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top⟩
  have hprob_out : IsProbabilityMeasure μ_out := ⟨by
    simp only [μ_out, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hμRc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1mc_pos).ne' ENNReal.ofReal_ne_top⟩
  have hprob_st : IsProbabilityMeasure (unitSquareDensityMeasure ρtilde) :=
    hcb1.isProbabilityMeasure_unitSquareDensityMeasure
  have hprob_rect : TendstoInProbConst P
      (fun n X ↦ (rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ)) L := by
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
      ((Real.continuous_sqrt.continuousAt).mul continuousAt_const :
        ContinuousAt (fun u : ℝ ↦ Real.sqrt u * Ktilde) c) (ε / 2) (half_pos hε)
    let δ : ℝ := min (c / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (half_pos hδ₀_pos)
    have hdz := deuschelZeitouni_planar_lis_tendstoInProb (ρ := ρtilde) hcb1
      (fun k ↦ Fin k → ℝ × ℝ)
      (fun k ↦ Measure.pi fun _ : Fin k ↦ unitSquareDensityMeasure ρtilde)
      (fun k i ω ↦ ω i) (fun k ↦ iIndepFun_pi (fun _ ↦ aemeasurable_id))
      (fun _ i ↦ (measurePreserving_eval (fun _ ↦ unitSquareDensityMeasure ρtilde) i).hasLaw)
      (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hdz.eventually (gt_mem_nhds (half_pos hη)))
    have hexp_tend : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-2 * δ ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have hlin := Tendsto.const_mul_atTop_of_neg
        (show -2 * δ ^ 2 < 0 by nlinarith [sq_pos_of_pos hδ_pos]) tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hlin)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hexp_tend.eventually (gt_mem_nhds (half_pos hη)))
    let N₂ : ℕ := Nat.ceil (((K₀ : ℝ) + 1) / (c / 2))
    refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans (le_of_max_le_left hn)
    have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans (le_of_max_le_left hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let B : Set (Fin n → ℝ × ℝ) :=
      {X | ε ≤ |(rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ) - L|}
    have hB_meas : MeasurableSet B := measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (((Measurable.of_discrete.comp (measurable_rectPointLIS α β)).div_const _).sub
          measurable_const))
    let E : Finset (Fin n) → Set (Fin n → ℝ × ℝ) := fun S ↦
      Set.univ.pi fun i ↦ if i ∈ S then R else Rᶜ
    have hE_meas : ∀ S, MeasurableSet (E S) := fun S ↦
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hR_meas; exact hR_meas.compl]
    have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Finset (Fin n))) E := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro X h1 h2; apply hne; ext i
      have hi1 := h1 i trivial; have hi2 := h2 i trivial
      by_cases h₁ : i ∈ S₁ <;> by_cases h₂ : i ∈ S₂ <;> simp_all
    let Good : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S ↦ |(S.card : ℝ) - (n : ℝ) * c| < δ * (n : ℝ)
    let Bad : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S ↦ δ * (n : ℝ) ≤ |(S.card : ℝ) - (n : ℝ) * c|
    have hpart_sum : (P n).real B =
        (∑ S ∈ Good, (P n).real (B ∩ E S)) + ∑ S ∈ Bad, (P n).real (B ∩ E S) := by
      classical
      have hBun : B = ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), (B ∩ E S) := by
        ext X; simp only [mem_iUnion₂, Finset.mem_univ, exists_const, mem_inter_iff]
        refine ⟨fun hX ↦ ⟨Finset.univ.filter fun i ↦ X i ∈ R, hX, fun i _ ↦ ?_⟩,
          fun ⟨_, hX, _⟩ ↦ hX⟩
        by_cases h : X i ∈ R <;> simp [h]
      have hsum_all : (P n).real B = ∑ S ∈ Finset.univ, (P n).real (B ∩ E S) := by
        conv_lhs => rw [hBun]
        exact measureReal_biUnion_finset
          (fun S₁ h₁ S₂ h₂ hne ↦ (hE_disj h₁ h₂ hne).mono inter_subset_right inter_subset_right)
          (fun S _ ↦ hB_meas.inter (hE_meas S))
      rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
        (fun S ↦ |(S.card : ℝ) - (n : ℝ) * c| < δ * (n : ℝ))]
      congr 1
      exact Finset.sum_congr (by ext S; simp only [Bad, Finset.mem_filter, not_lt]) fun _ _ ↦ rfl
    have hE_iff : ∀ {S : Finset (Fin n)} {X : Fin n → ℝ × ℝ}, X ∈ E S → ∀ i, X i ∈ R ↔ i ∈ S := by
      intro S X hXE i; have hi := hXE i trivial
      by_cases h : i ∈ S <;> simp only [h, ↓reduceIte] at hi
      · exact iff_of_true hi h
      · exact iff_of_false hi h
    have hgood_bound : ∑ S ∈ Good, (P n).real (B ∩ E S) ≤ η / 2 := by
      have hS_le : ∀ S ∈ Good, (P n).real (B ∩ E S) ≤ (η / 2) * (P n).real (E S) := by
        intro S hS
        have hScard_diff : |(S.card : ℝ) - (n : ℝ) * c| < δ * (n : ℝ) :=
          (Finset.mem_filter.mp hS).2
        have hScard_low : (c / 2) * (n : ℝ) < (S.card : ℝ) := by
          nlinarith [min_le_left (c / 2) (δ₀ / 2), (abs_lt.mp hScard_diff).1]
        have hScard_ge : K₀ ≤ S.card := by
          have h2 : ((K₀ : ℝ) + 1) ≤ (n : ℝ) * (c / 2) :=
            (div_le_iff₀ (half_pos hc_pos)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hnN₂))
          exact_mod_cast (by linarith : (K₀ : ℝ) ≤ (S.card : ℝ))
        have hScard_pos : 0 < S.card := by
          exact_mod_cast (lt_trans (mul_pos (half_pos hc_pos) hn_pos) hScard_low)
        let Q : Measure (Fin n → ℝ × ℝ) := Measure.pi fun i ↦ if i ∈ S then μ_in else μ_out
        have _ : ∀ i : Fin n, IsProbabilityMeasure (if i ∈ S then μ_in else μ_out) :=
          fun i ↦ by split_ifs <;> assumption
        have hres_eq : (P n).restrict (E S) = (P n (E S)) • Q := by
          have h2 : (fun i : Fin n ↦ (μ.toMeasure).restrict (if i ∈ S then R else Rᶜ)) =
              fun i : Fin n ↦
                (if i ∈ S then ENNReal.ofReal c else ENNReal.ofReal (1 - c)) •
                  (if i ∈ S then μ_in else μ_out) := by
            funext i; split_ifs
            · dsimp only [μ_in]; rw [smul_smul,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
                one_smul]
            · dsimp only [μ_out]; rw [smul_smul,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1mc_pos).ne'
                  ENNReal.ofReal_ne_top, one_smul]
          have hprod : (∏ i : Fin n,
              if i ∈ S then ENNReal.ofReal c else ENNReal.ofReal (1 - c)) = P n (E S) := by
            rw [Measure.pi_pi]
            exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> [exact hμR.symm; exact hμRc.symm]
          rw [measure_pi_restrict_univ_pi, h2,
            measure_pi_smul _ (fun i ↦ by split_ifs <;> exact ENNReal.ofReal_ne_top), hprod]
        let Φ : (Fin n → ℝ × ℝ) → (Fin S.card → ℝ × ℝ) := fun X k ↦
          ((X (S.orderEmbOfFin rfl k)).1 / α, (X (S.orderEmbOfFin rfl k)).2 / β)
        have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun k ↦
          ((measurable_fst.comp (measurable_pi_apply _)).div_const α).prodMk
            ((measurable_snd.comp (measurable_pi_apply _)).div_const β)
        have hΦ_law : Q.map Φ =
            Measure.pi fun _ : Fin S.card ↦ unitSquareDensityMeasure ρtilde := by
          have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 / α, p.2 / β)) :=
            (measurable_fst.div_const α).prodMk (measurable_snd.div_const β)
          have hind := ((iIndepFun_pi (μ := fun i : Fin n ↦ if i ∈ S then μ_in else μ_out)
            (fun _ ↦ aemeasurable_id)).precomp (S.orderEmbOfFin rfl).injective).comp
            (fun _ p ↦ (p.1 / α, p.2 / β)) (fun _ ↦ hm)
          have hcoord : ∀ k : Fin S.card,
              HasLaw (fun X : Fin n → ℝ × ℝ ↦
                ((X (S.orderEmbOfFin rfl k)).1 / α, (X (S.orderEmbOfFin rfl k)).2 / β))
                (unitSquareDensityMeasure ρtilde) Q := fun k ↦
            ⟨(hm.comp (measurable_pi_apply _)).aemeasurable, by
              change (Q.map ((fun p : ℝ × ℝ ↦ (p.1 / α, p.2 / β)) ∘
                Function.eval (S.orderEmbOfFin rfl k))) = _
              rw [← Measure.map_map hm (measurable_pi_apply _),
                (measurePreserving_eval _ _).map_eq]
              simp only [Finset.orderEmbOfFin_mem S rfl k, ↓reduceIte]; exact hmap_st⟩
          exact (hind.hasLaw_pi hcoord).map_eq
        let B' : Set (Fin S.card → ℝ × ℝ) :=
          {Y | ε / 2 ≤ |(finPointLIS Y : ℝ) / Real.sqrt (S.card : ℝ) - Ktilde|}
        have hB'_meas : MeasurableSet B' := measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            ((measurable_real_finPointLIS.div_const _).sub measurable_const))
        have hB_sub : B ∩ E S ⊆ Φ ⁻¹' B' ∩ E S := by
          intro X ⟨hXB, hXE⟩
          refine ⟨?_, hXE⟩
          have hlis := rectPointLIS_eq_finPointLIS_stretched (X := X) (S := S) hα.1 hβ.1
            (hE_iff hXE)
          have hsq_diff : |Real.sqrt ((S.card : ℝ) / (n : ℝ)) * Ktilde - Real.sqrt c * Ktilde| <
              ε / 2 := by
            refine (Real.dist_eq _ _ ▸ hδ₀ (by
              rw [Real.dist_eq, show (S.card : ℝ) / (n : ℝ) - c =
                ((S.card : ℝ) - (n : ℝ) * c) / (n : ℝ) by field_simp [hn_pos.ne'],
                abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
              nlinarith [min_le_right (c / 2) (δ₀ / 2), hScard_diff]))
          have hratio_le : Real.sqrt ((S.card : ℝ) / (n : ℝ)) ≤ 1 :=
            Real.sqrt_le_one.mpr ((div_le_one hn_pos).mpr
              (Nat.cast_le.mpr (S.card_le_univ.trans (by simp))))
          have hdecomp : (rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ) - L =
              Real.sqrt ((S.card : ℝ) / (n : ℝ)) *
                ((finPointLIS (Φ X) : ℝ) / Real.sqrt (S.card : ℝ) - Ktilde) +
                (Real.sqrt ((S.card : ℝ) / (n : ℝ)) * Ktilde - Real.sqrt c * Ktilde) := by
            rw [hlis, hL_eq, Real.sqrt_div (Nat.cast_nonneg _)]
            field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hScard_pos)).ne',
              (Real.sqrt_pos.mpr hn_pos).ne']
            dsimp only [Φ]; ring
          have htri : |(rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ) - L| ≤
              |(finPointLIS (Φ X) : ℝ) / Real.sqrt (S.card : ℝ) - Ktilde| +
                |Real.sqrt ((S.card : ℝ) / (n : ℝ)) * Ktilde - Real.sqrt c * Ktilde| := by
            rw [hdecomp]
            calc _ ≤ |Real.sqrt ((S.card : ℝ) / (n : ℝ)) *
                    ((finPointLIS (Φ X) : ℝ) / Real.sqrt (S.card : ℝ) - Ktilde)| + _ :=
                  abs_add_le _ _
              _ = Real.sqrt ((S.card : ℝ) / (n : ℝ)) *
                    |(finPointLIS (Φ X) : ℝ) / Real.sqrt (S.card : ℝ) - Ktilde| + _ := by
                  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              _ ≤ 1 * _ + _ := by gcongr
              _ = _ := by rw [one_mul]
          have hεX : ε ≤ |(rectPointLIS X α β : ℝ) / Real.sqrt (n : ℝ) - L| := hXB
          change ε / 2 ≤ _; linarith
        calc (P n).real (B ∩ E S)
            ≤ (P n).real (Φ ⁻¹' B' ∩ E S) := measureReal_mono hB_sub
          _ = ((P n).restrict (E S)).real (Φ ⁻¹' B') := by
              rw [measureReal_def, measureReal_def, Measure.restrict_apply (hΦ_meas hB'_meas)]
          _ = (P n).real (E S) *
                (Measure.pi fun _ : Fin S.card ↦ unitSquareDensityMeasure ρtilde).real B' := by
              rw [hres_eq, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
                ← measureReal_def, ← measureReal_def, ← hΦ_law,
                map_measureReal_apply hΦ_meas hB'_meas]
          _ ≤ (P n).real (E S) * (η / 2) :=
              mul_le_mul_of_nonneg_left (hK₀ S.card hScard_ge).le measureReal_nonneg
          _ = (η / 2) * (P n).real (E S) := mul_comm _ _
      calc ∑ S ∈ Good, (P n).real (B ∩ E S)
          ≤ (η / 2) * ∑ S ∈ Good, (P n).real (E S) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hS_le
        _ = (η / 2) * (P n).real (⋃ S ∈ Good, E S) := by
            rw [measureReal_biUnion_finset (hE_disj.subset (Finset.subset_univ _))
              (fun S _ ↦ hE_meas S)]
        _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left
            (probReal_univ (μ := P n) ▸ measureReal_mono (subset_univ _)) (half_pos hη).le
        _ = η / 2 := mul_one _
    have hbad_bound : ∑ S ∈ Bad, (P n).real (B ∩ E S) < η / 2 := by
      classical
      let cnt : (Fin n → ℝ × ℝ) → ℝ := fun X ↦ ∑ i : Fin n, if X i ∈ R then (1 : ℝ) else 0
      have hcnt_meas : Measurable cnt := Finset.measurable_sum _ fun i _ ↦
        Measurable.ite ((measurable_pi_apply i) hR_meas) measurable_const measurable_const
      have hcnt_bd : HasBoundedDifferences cnt (fun _ : Fin n ↦ 1) :=
        hasBoundedDifferences_sum_coord (g := fun _ p ↦ if p ∈ R then (1 : ℝ) else 0)
          fun _ _ _ ↦ by split_ifs <;> norm_num
      have hcnt_int : ∫ X, cnt X ∂(P n) = (n : ℝ) * c := by
        dsimp only [cnt]
        rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).mono'
          (Measurable.ite ((measurable_pi_apply i) hR_meas) measurable_const
            measurable_const).aestronglyMeasurable (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)]
        have hterm : ∀ i : Fin n, ∫ X, (if X i ∈ R then (1 : ℝ) else 0) ∂(P n) = c := fun i ↦ by
          rw [show (fun X : Fin n → ℝ × ℝ ↦ if X i ∈ R then (1 : ℝ) else 0) =
              Set.indicator (Function.eval i ⁻¹' R) (fun _ ↦ (1 : ℝ)) by
                funext X; by_cases h : X i ∈ R <;> simp [h],
            integral_indicator_const (1 : ℝ) ((measurable_pi_apply i) hR_meas), smul_eq_mul,
            mul_one, ← map_measureReal_apply (measurable_pi_apply i) hR_meas,
            (measurePreserving_eval _ i).map_eq, measureReal_def, hμR,
            ENNReal.toReal_ofReal hc_pos.le]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsub_cnt : (⋃ S ∈ Bad, E S) ⊆ {X | δ * (n : ℝ) ≤ |cnt X - ∫ Y, cnt Y ∂(P n)|} := by
        intro X hX; rcases mem_iUnion₂.mp hX with ⟨S, hS, hXE⟩
        have hcnt_eq : cnt X = (S.card : ℝ) := by
          dsimp only [cnt]
          simp_rw [hE_iff hXE, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [mem_ofPred, hcnt_eq, hcnt_int]
        exact (Finset.mem_filter.mp hS).2
      have hmcd := hcnt_bd.measureReal_abs_sub_integral_ge_le (fun _ ↦ μ.toMeasure) hcnt_meas
        (mul_nonneg hδ_pos.le hn_pos.le)
      rw [show (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) by simp,
        show -2 * (δ * (n : ℝ)) ^ 2 / (n : ℝ) = -2 * δ ^ 2 * (n : ℝ) by
          field_simp [hn_pos.ne']] at hmcd
      calc ∑ S ∈ Bad, (P n).real (B ∩ E S)
          ≤ (P n).real (⋃ S ∈ Bad, E S) := by
            rw [measureReal_biUnion_finset (hE_disj.subset (Finset.subset_univ _))
              (fun S _ ↦ hE_meas S)]
            exact Finset.sum_le_sum fun S _ ↦ measureReal_mono inter_subset_right
        _ ≤ 2 * Real.exp (-2 * δ ^ 2 * (n : ℝ)) := (measureReal_mono hsub_cnt).trans hmcd
        _ < η / 2 := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, hpart_sum]
    linarith
  refine ⟨hprob_rect, tendsto_integral_of_tendstoInProb_of_variance_bdd hprob_rect ?_ ⟨1 / 4, ?_⟩⟩
  · intro n
    have hbd := (hasBoundedDifferences_rectPointLIS (n := n) α β).const_mul (Real.sqrt (n : ℝ))⁻¹
    have hmeas : Measurable (fun X : Fin n → ℝ × ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ * (rectPointLIS X α β : ℝ)) :=
      measurable_const.mul (Measurable.of_discrete.comp (measurable_rectPointLIS α β))
    simpa only [div_eq_inv_mul] using hbd.memLp (fun _ : Fin n ↦ μ.toMeasure) hmeas 2
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hzero : (fun X : Fin 0 → ℝ × ℝ ↦ (rectPointLIS X α β : ℝ) / Real.sqrt (0 : ℕ)) =
          fun _ ↦ 0 := funext fun _ ↦ by simp
      rw [hzero, variance_eq_integral aemeasurable_const]; simp
    · have hbd := (hasBoundedDifferences_rectPointLIS (n := n) α β).const_mul
        (Real.sqrt (n : ℝ))⁻¹
      have hmeas : Measurable (fun X : Fin n → ℝ × ℝ ↦
          (Real.sqrt (n : ℝ))⁻¹ * (rectPointLIS X α β : ℝ)) :=
        measurable_const.mul (Measurable.of_discrete.comp (measurable_rectPointLIS α β))
      have hv := hbd.variance_le (fun _ : Fin n ↦ μ.toMeasure) hmeas
      have hsum : ∑ _i : Fin n, (|(Real.sqrt (n : ℝ))⁻¹| * 1) ^ 2 = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg n), mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne']
      rw [hsum, mul_one] at hv
      simpa only [div_eq_inv_mul] using hv

/-! ### Section 5: DKW Sandwich and Main Proposition 3.12 -/

private lemma ae_mem_closedUnitSquare_pi (μ : Permuton) (n : ℕ) :
    ∀ᵐ X : Fin n → ℝ × ℝ ∂(Measure.pi fun _ : Fin n ↦ μ.toMeasure),
      ∀ i : Fin n, X i ∈ closedUnitSquare := by
  rw [ae_all_iff]; intro i
  exact (measurePreserving_eval (fun _ : Fin n ↦ μ.toMeasure) i).quasiMeasurePreserving.ae
    (μ.ae_mem_Icc.mono fun p hp ↦ by rw [mem_closedUnitSquare]; exact hp)

private lemma restrictedLIS_finPointPerm_le_rectPointLIS {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hX : IsDistinctCoords X) {A : Finset (Fin n)} {α β : ℝ}
    (hsub : ∀ r ∈ A, X (Tuple.sort (fun i ↦ (X i).1) r) ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) :
    restrictedLIS (finPointPerm X) A ≤ rectPointLIS X α β := by
  let τx := Tuple.sort (fun i ↦ (X i).1)
  let τy := Tuple.sort (fun i ↦ (X i).2)
  have hx : StrictMono ((fun i ↦ (X i).1) ∘ τx) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.fst.comp τx.injective)
  have hy : StrictMono ((fun i ↦ (X i).2) ∘ τy) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.snd.comp τy.injective)
  have hrel : ∀ r₁ r₂ : Fin n, r₁ < r₂ → finPointPerm X r₁ < finPointPerm X r₂ →
      (X (τx r₁)).1 < (X (τx r₂)).1 ∧ (X (τx r₁)).2 < (X (τx r₂)).2 := fun r₁ r₂ h1 h2 ↦
    ⟨hx h1, by simpa [finPointPerm_apply, τx, τy] using hy h2⟩
  rw [restrictedLIS_eq_restrictedTupleLIS, restrictedTupleLIS_def]
  obtain ⟨t, ht, hcard⟩ := exists_card_eq_seqLIS (restrictTuple (fun i ↦ (finPointPerm X i : ℝ)) A)
  let e : Fin A.card ↪o Fin n := A.orderEmbOfFin rfl
  rw [← hcard, ← Finset.card_image_of_injective t (τx.injective.comp e.injective)]
  refine card_le_rectPointLIS (fun a ha b hb hab ↦ ?_) (fun a ha ↦ ?_)
  · rcases Finset.mem_image.mp ha with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
    rcases lt_or_gt_of_ne (fun h ↦ hab (congrArg (fun k ↦ τx (e k)) h)) with hlt | hlt
    · exact Or.inl (hrel (e k₁) (e k₂) (e.strictMono hlt)
        (by simpa [restrictTuple_apply, e] using ht hk₁ hk₂ hlt))
    · exact Or.inr (hrel (e k₂) (e k₁) (e.strictMono hlt)
        (by simpa [restrictTuple_apply, e] using ht hk₂ hk₁ hlt))
  · rcases Finset.mem_image.mp ha with ⟨k, -, rfl⟩
    exact hsub (e k) (Finset.orderEmbOfFin_mem A rfl k)

private lemma rectPointLIS_le_restrictedLIS_finPointPerm {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hX : IsDistinctCoords X) {A : Finset (Fin n)} {α β : ℝ}
    (hsub : ∀ r : Fin n,
      X (Tuple.sort (fun i ↦ (X i).1) r) ∈ Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β → r ∈ A) :
    rectPointLIS X α β ≤ restrictedLIS (finPointPerm X) A := by
  let τx := Tuple.sort (fun i ↦ (X i).1)
  let τy := Tuple.sort (fun i ↦ (X i).2)
  have hx : StrictMono ((fun i ↦ (X i).1) ∘ τx) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.fst.comp τx.injective)
  have hy : StrictMono ((fun i ↦ (X i).2) ∘ τy) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hX.snd.comp τy.injective)
  obtain ⟨s, hs, hmem, hcard⟩ := exists_card_eq_rectPointLIS X α β
  have hsA : ∀ i ∈ s, τx.symm i ∈ A := fun i hi ↦
    hsub (τx.symm i) (by simpa [τx] using hmem i hi)
  let g : {i // i ∈ s} → Fin A.card := fun i ↦
    (A.orderIsoOfFin rfl).symm ⟨τx.symm i.1, hsA i.1 i.2⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (τx.symm.injective (congrArg (fun x : {x // x ∈ A} ↦ (x : Fin n))
      ((A.orderIsoOfFin rfl).symm.injective hab)))
  have heg : ∀ a : {i // i ∈ s}, A.orderEmbOfFin rfl (g a) = τx.symm a.1 := fun a ↦ by
    change ((A.orderIsoOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨τx.symm a.1, hsA a.1 a.2⟩) : Fin n)
      = τx.symm a.1
    rw [OrderIso.apply_symm_apply]
  rw [← hcard, ← Finset.card_attach (s := s), ← Finset.card_image_of_injective _ hg_inj,
    restrictedLIS_eq_restrictedTupleLIS, restrictedTupleLIS_def]
  refine card_le_seqLIS fun x hx' z hz' hxz ↦ ?_
  rcases Finset.mem_image.mp hx' with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp hz' with ⟨b, -, rfl⟩
  have hrlt : τx.symm a.1 < τx.symm b.1 := by
    rw [← heg a, ← heg b]; exact (A.orderEmbOfFin rfl).strictMono hxz
  have hxlt : (X a.1).1 < (X b.1).1 := by simpa [Function.comp_def] using hx hrlt
  have hylt : (X a.1).2 < (X b.1).2 := by
    rcases hs a.1 a.2 b.1 b.2 (fun h ↦ hrlt.ne (congrArg τx.symm h)) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (not_lt_of_gt hxlt)
  have hσlt : finPointPerm X (τx.symm a.1) < finPointPerm X (τx.symm b.1) := by
    rw [← hy.lt_iff_lt]; simpa [finPointPerm_apply, τx, τy] using hylt
  simp only [restrictTuple_apply, heg, Nat.cast_lt]
  exact hσlt

private lemma dkw_swRectSet_sandwich {n : ℕ} {X : Fin n → ℝ × ℝ} {α β δ : ℝ}
    (hn : 0 < n) (hinv : 1 / (n : ℝ) ≤ δ / 2)
    (hX : IsDistinctCoords X) (hsq : ∀ i : Fin n, X i ∈ closedUnitSquare)
    (hdx : ∀ r : Fin n, |(X (Tuple.sort (fun i ↦ (X i).1) r)).1 - (r : ℝ) / (n : ℝ)| ≤ δ / 2)
    (hdy : ∀ s : Fin n, |(X (Tuple.sort (fun i ↦ (X i).2) s)).2 - (s : ℝ) / (n : ℝ)| ≤ δ / 2) :
    rectPointLIS X (α - δ) (β - δ) ≤
        restrictedLIS (finPointPerm X) (swRectSet (finPointPerm X) α β) ∧
      restrictedLIS (finPointPerm X) (swRectSet (finPointPerm X) α β) ≤
        rectPointLIS X (α + δ) (β + δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := by linarith [div_pos zero_lt_one hn_pos]
  let τx := Tuple.sort (fun i ↦ (X i).1)
  let τy := Tuple.sort (fun i ↦ (X i).2)
  have hy_eq : ∀ r : Fin n, (X (τx r)).2 = (X (τy (finPointPerm X r))).2 := fun r ↦ by
    simp [finPointPerm_apply, τx, τy]
  constructor
  · refine rectPointLIS_le_restrictedLIS_finPointPerm hX fun r hr ↦ ?_
    rw [mem_swRectSet_iff]
    have h1 := (abs_le.mp (hdx r)).1
    have h2 := (abs_le.mp (hdy (finPointPerm X r))).1
    rw [← hy_eq r] at h2
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right
        (by linarith [hr.1.2] : (r : ℝ) / (n : ℝ) + 1 / (n : ℝ) ≤ α) hn_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at this
    · have := mul_le_mul_of_nonneg_right
        (by linarith [hr.2.2] : ((finPointPerm X r : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) ≤ β) hn_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at this
  · refine restrictedLIS_finPointPerm_le_rectPointLIS hX fun r hr ↦ ?_
    rw [mem_swRectSet_iff] at hr
    have hsq_r := mem_closedUnitSquare.mp (hsq (τx r))
    have h1 := (abs_le.mp (hdx r)).2
    have h2 := (abs_le.mp (hdy (finPointPerm X r))).2
    rw [← hy_eq r] at h2
    have hr1 : (r : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr (by linarith [hr.1])
    have hr2 : ((finPointPerm X r : ℕ) : ℝ) / (n : ℝ) ≤ β :=
      (div_le_iff₀ hn_pos).mpr (by linarith [hr.2])
    exact ⟨⟨hsq_r.1.1, by linarith⟩, ⟨hsq_r.2.1, by linarith⟩⟩

private lemma measurableSet_dkw_coord_bad {n : ℕ} (π : ℝ × ℝ → ℝ) (hπ : Measurable π) (t : ℝ) :
    MeasurableSet {X : Fin n → ℝ × ℝ | ∃ r : Fin n,
      t < |π (X (Tuple.sort (fun i ↦ π (X i)) r)) - (r : ℝ) / (n : ℝ)|} := by
  have hsort : ∀ τ : Equiv.Perm (Fin n),
      MeasurableSet {X : Fin n → ℝ × ℝ | Tuple.sort (fun i ↦ π (X i)) = τ} := fun τ ↦ by
    rw [show {X : Fin n → ℝ × ℝ | Tuple.sort (fun i ↦ π (X i)) = τ} =
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
          {X : Fin n → ℝ × ℝ | π (X (τ i)) ≤ π (X (τ j))}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
          ({X : Fin n → ℝ × ℝ | π (X (τ i)) = π (X (τ j))}ᶜ ∪
            {X : Fin n → ℝ × ℝ | τ i ≤ τ j})) by
      ext X
      simp [eq_comm (a := Tuple.sort (fun i ↦ π (X i))), Tuple.eq_sort_iff, Monotone, IsStable,
        imp_iff_not_or]]
    exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hπ.comp (measurable_pi_apply (τ i)))
        (hπ.comp (measurable_pi_apply (τ j)))).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (hπ.comp (measurable_pi_apply (τ i)))
          (hπ.comp (measurable_pi_apply (τ j)))).compl.union (MeasurableSet.const _))
  rw [show {X : Fin n → ℝ × ℝ | ∃ r : Fin n,
        t < |π (X (Tuple.sort (fun i ↦ π (X i)) r)) - (r : ℝ) / (n : ℝ)|} =
      ⋃ τ : Equiv.Perm (Fin n), ({X | Tuple.sort (fun i ↦ π (X i)) = τ} ∩
        ⋃ r : Fin n, {X | t < |π (X (τ r)) - (r : ℝ) / (n : ℝ)|}) by
    ext X; simp]
  exact MeasurableSet.iUnion fun τ ↦ (hsort τ).inter
    (MeasurableSet.iUnion fun r ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hπ.comp (measurable_pi_apply (τ r))).sub measurable_const)))

private lemma dkw_bad_prob_le (μ : Permuton) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
      ({X | ∃ r : Fin n, t < |(X (Tuple.sort (fun i ↦ (X i).1) r)).1 - (r : ℝ) / (n : ℝ)|} ∪
       {X | ∃ s : Fin n, t < |(X (Tuple.sort (fun i ↦ (X i).2) s)).2 - (s : ℝ) / (n : ℝ)|}) ≤
      4 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hx := dkw_uniform_order_statistics hn
    (fun i ↦ ⟨(measurable_fst.comp (measurable_pi_apply i)).aemeasurable, by
      change ((Measure.pi fun _ : Fin n ↦ μ.toMeasure).map (Prod.fst ∘ Function.eval i)) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
        (measurePreserving_eval _ i).map_eq]; exact μ.fst_toMeasure⟩)
    (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    ((iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ (p : ℝ × ℝ) ↦ p.1)
      (fun _ ↦ measurable_fst)) ht
  have hy := dkw_uniform_order_statistics hn
    (fun i ↦ ⟨(measurable_snd.comp (measurable_pi_apply i)).aemeasurable, by
      change ((Measure.pi fun _ : Fin n ↦ μ.toMeasure).map (Prod.snd ∘ Function.eval i)) = _
      rw [← Measure.map_map measurable_snd (measurable_pi_apply i),
        (measurePreserving_eval _ i).map_eq]; exact μ.snd_toMeasure⟩)
    (fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    ((iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ (p : ℝ × ℝ) ↦ p.2)
      (fun _ ↦ measurable_snd)) ht
  exact (measureReal_union_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

private lemma exists_sandwich_delta {K : ℝ → ℝ → ℝ}
    (hcontK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    {α β ε : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ > 0, α - δ ∈ Ioo (0 : ℝ) 1 ∧ α + δ ∈ Ioo (0 : ℝ) 1 ∧
      β - δ ∈ Ioo (0 : ℝ) 1 ∧ β + δ ∈ Ioo (0 : ℝ) 1 ∧
      |K (α - δ) (β - δ) - K α β| < ε / 4 ∧ |K (α + δ) (β + δ) - K α β| < ε / 4 := by
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ ↦ K p.1 p.2) (α, β) :=
    hcontK.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hα, hβ⟩)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcontAt (ε / 4) (by positivity)
  let m : ℝ := min (min α (1 - α)) (min β (1 - β))
  have hm_pos : 0 < m := lt_min (lt_min hα.1 (sub_pos.mpr hα.2)) (lt_min hβ.1 (sub_pos.mpr hβ.2))
  let δ : ℝ := min (m / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (half_pos hδ₀_pos)
  have hδ_m : δ < m := (min_le_left _ _).trans_lt (half_lt_self hm_pos)
  have hδ_0 : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ, hδ_pos,
    ⟨by linarith [hδ_m.trans_le ((min_le_left _ _).trans (min_le_left _ _))], by linarith [hα.2]⟩,
    ⟨by linarith [hα.1], by linarith [hδ_m.trans_le ((min_le_left _ _).trans (min_le_right _ _))]⟩,
    ⟨by linarith [hδ_m.trans_le ((min_le_right _ _).trans (min_le_left _ _))], by linarith [hβ.2]⟩,
    ⟨by linarith [hβ.1], by linarith [hδ_m.trans_le ((min_le_right _ _).trans (min_le_right _ _))]⟩,
    ?_, ?_⟩
  · exact Real.dist_eq _ _ ▸ hδ₀ (x := (α - δ, β - δ)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_0)
  · exact Real.dist_eq _ _ ▸ hδ₀ (x := (α + δ, β + δ)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simpa [abs_of_pos hδ_pos] using hδ_0)

private lemma tendsto_sqrt_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ 4 * Real.sqrt (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ 4 / (c * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hdom
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hexp_le : Real.exp (-c * (n : ℝ)) ≤ (c * (n : ℝ))⁻¹ := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (mul_pos hc hn_pos) (by linarith [Real.add_one_le_exp (c * (n : ℝ))])
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  calc 4 * Real.sqrt (n : ℝ) * Real.exp (-c * (n : ℝ))
      ≤ 4 * Real.sqrt (n : ℝ) * (c * (n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 4 * Real.sqrt (n : ℝ) / (c * Real.sqrt (n : ℝ) ^ 2) := by rw [← div_eq_mul_inv, hsq]
    _ = 4 / (c * Real.sqrt (n : ℝ)) := by field_simp [hc.ne', hsq_pos.ne']

/-- **Proposition 3.12 (`prop: LLN for restricted permuton samples`, `main.tex:1414-1517`)**:
Let $\mu$ be a permuton with density $\rho$ that is $C^1$ and bounded below on every compact
subsquare $[0, \gamma]^2$ ($\gamma \in (0, 1)$). Writing
$K_{\alpha,\beta} = (\mathrm{variationalConstENN}\,\rho\,\alpha\,\beta).\mathrm{toReal}$:
1. For every $\alpha, \beta \in (0, 1)$, $K_{\alpha,\beta}$ is finite and the rescaled restricted
   LIS $n^{-1/2}\mathrm{LIS}(\sigma_n^{(\alpha,\beta)})$ converges to $2 K_{\alpha,\beta}$ both
   in probability and in expectation under $\sigma_n \sim \mathrm{Sample}_n(\mu)$.
2. As $(\alpha, \beta) \to (1^-, 1^-)$, `ENNReal.ofReal (K α β) → variationalConstENN ρ 1 1`, and
   whenever `variationalConstENN ρ 1 1 ≠ ⊤`, `K α β → (variationalConstENN ρ 1 1).toReal`. -/
theorem lln_restricted_permuton_samples (μ : Permuton) (ρ : ℝ × ℝ → ℝ)
    (hμ_dens : μ.toMeasure =
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).withDensity
        (fun p ↦ ENNReal.ofReal (ρ p)))
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 ρ (Icc 0 γ ×ˢ Icc 0 γ) ∧ ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ ρ p) :
    let K : ℝ → ℝ → ℝ := fun α β ↦ (variationalConstENN ρ α β).toReal
    (∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1,
      variationalConstENN ρ α β ≠ ⊤ ∧
      @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
        (fun n ↦ @unitSquareSamplePerm n μ.toMeasure ⊤)
        (fun n σ ↦ (restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ))
        (2 * K α β) ∧
      Tendsto (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
           ∂(@unitSquareSamplePerm n μ.toMeasure ⊤)))
        atTop (𝓝 (2 * K α β))) ∧
    Tendsto (fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConstENN ρ 1 1)) ∧
    (variationalConstENN ρ 1 1 ≠ ⊤ →
      Tendsto (fun p : ℝ × ℝ ↦ K p.1 p.2)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConstENN ρ 1 1).toReal)) := by
  intro K
  have hcontK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    continuousOn_variationalConstENN_toReal hρ_reg
  refine ⟨fun α hα β hβ ↦ ⟨variationalConstENN_ne_top_of_reg hρ_reg hα hβ, ?_, ?_⟩, ?_, ?_⟩
  · -- Part (a1): convergence in probability
    intro ε hε
    obtain ⟨δ, hδ_pos, hαm, hαp, hβm, hβp, hKm, hKp⟩ :=
      exists_sandwich_delta hcontK hα hβ hε
    have hlow_prob := (rectPointLIS_tendstoInProb_and_expectation hμ_dens hρ_reg hαm hβm).1
      (ε / 2) (half_pos hε)
    have hup_prob := (rectPointLIS_tendstoInProb_and_expectation hμ_dens hρ_reg hαp hβp).1
      (ε / 2) (half_pos hε)
    have hdkw_tend : Tendsto (fun n : ℕ ↦
        4 * Real.exp (-2 * (n : ℝ) * (δ / 2) ^ 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ -2 * (n : ℝ) * (δ / 2) ^ 2) atTop atBot := by
        rw [show (fun n : ℕ ↦ -2 * (n : ℝ) * (δ / 2) ^ 2) =
          fun n : ℕ ↦ (-2 * (δ / 2) ^ 2) * (n : ℝ) by funext n; ring]
        exact Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos (half_pos hδ_pos)])
          tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (Real.tendsto_exp_atBot.comp hlin)
    have hsum_tend : Tendsto (fun n : ℕ ↦
        4 * Real.exp (-2 * (n : ℝ) * (δ / 2) ^ 2) +
          (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
            {X | ε / 2 ≤ |(rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ) -
              2 * K (α + δ) (β + δ)|} +
          (Measure.pi fun _ : Fin n ↦ μ.toMeasure).real
            {X | ε / 2 ≤ |(rectPointLIS X (α - δ) (β - δ) : ℝ) / Real.sqrt (n : ℝ) -
              2 * K (α - δ) (β - δ)|}) atTop (𝓝 0) := by
      simpa using (hdkw_tend.add hup_prob).add hlow_prob
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ @measureReal_nonneg _ ⊤ _ _) ?_ hsum_tend
    refine Filter.eventually_atTop.mpr ⟨max (Nat.ceil (2 / δ)) 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hinv : 1 / (n : ℝ) ≤ δ / 2 := by
      have h1 : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_left hn))
      rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hδ_pos).mp h1]
    let P := Measure.pi fun _ : Fin n ↦ μ.toMeasure
    let Bxy : Set (Fin n → ℝ × ℝ) :=
      {X | ∃ r : Fin n, δ / 2 < |(X (Tuple.sort (fun i ↦ (X i).1) r)).1 - (r : ℝ) / (n : ℝ)|} ∪
      {X | ∃ s : Fin n, δ / 2 < |(X (Tuple.sort (fun i ↦ (X i).2) s)).2 - (s : ℝ) / (n : ℝ)|}
    have hmap : @Measure.real (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n μ.toMeasure ⊤)
        {σ | ε ≤ |(restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ) - 2 * K α β|} =
        P.real {X | ε ≤ |(restrictedLIS (finPointPerm X) (swRectSet (finPointPerm X) α β) : ℝ) /
          Real.sqrt (n : ℝ) - 2 * K α β|} := by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have hms : MeasurableSet
          {σ : Equiv.Perm (Fin n) | ε ≤ |(restrictedLIS σ (swRectSet σ α β) : ℝ) /
            Real.sqrt (n : ℝ) - 2 * K α β|} := trivial
      rw [unitSquareSamplePerm_def, map_measureReal_apply measurable_finPointPerm hms]; rfl
    rw [hmap]
    have hae_sub : ∀ᵐ X ∂P, X ∈ {X | ε ≤ |(restrictedLIS (finPointPerm X)
          (swRectSet (finPointPerm X) α β) : ℝ) / Real.sqrt (n : ℝ) - 2 * K α β|} →
        X ∈ Bxy ∪ {X | ε / 2 ≤ |(rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ) -
            2 * K (α + δ) (β + δ)|} ∪
          {X | ε / 2 ≤ |(rectPointLIS X (α - δ) (β - δ) : ℝ) / Real.sqrt (n : ℝ) -
            2 * K (α - δ) (β - δ)|} := by
      filter_upwards [ae_isDistinctCoords μ n, ae_mem_closedUnitSquare_pi μ n] with X hX hsq hmem
      by_cases hbad : X ∈ Bxy
      · exact Or.inl (Or.inl hbad)
      · obtain ⟨hlo, hhi⟩ := dkw_swRectSet_sandwich (α := α) (β := β) hn1 hinv hX hsq
          (fun r ↦ not_lt.mp fun h ↦ hbad (Or.inl ⟨r, h⟩))
          (fun s ↦ not_lt.mp fun h ↦ hbad (Or.inr ⟨s, h⟩))
        have hlo' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hlo) (Real.sqrt_nonneg n)
        have hhi' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hhi) (Real.sqrt_nonneg n)
        rcases le_abs.mp hmem with hpos | hneg
        · refine Or.inl (Or.inr (mem_ofPred.mpr (le_trans ?_ (le_abs_self _))))
          linarith [(abs_lt.mp hKp).2]
        · refine Or.inr (mem_ofPred.mpr (le_trans ?_ (neg_le_abs _)))
          linarith [(abs_lt.mp hKm).1]
    have hmono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    rw [← measureReal_def, ← measureReal_def] at hmono
    have hdkw := dkw_bad_prob_le μ hn1 (half_pos hδ_pos).le
    have hu1 := measureReal_union_le (μ := P)
      (Bxy ∪ {X | ε / 2 ≤ |(rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ) -
        2 * K (α + δ) (β + δ)|})
      {X | ε / 2 ≤ |(rectPointLIS X (α - δ) (β - δ) : ℝ) / Real.sqrt (n : ℝ) -
        2 * K (α - δ) (β - δ)|}
    have hu2 := measureReal_union_le (μ := P) Bxy
      {X | ε / 2 ≤ |(rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ) -
        2 * K (α + δ) (β + δ)|}
    linarith
  · -- Part (a2): convergence in expectation
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hαm, hαp, hβm, hβp, hKm, hKp⟩ := exists_sandwich_delta hcontK hα hβ hε
    have hev1 : ∀ᶠ n : ℕ in atTop,
        |∫ X, (rectPointLIS X (α - δ) (β - δ) : ℝ) / Real.sqrt (n : ℝ)
            ∂(Measure.pi fun _ : Fin n ↦ μ.toMeasure) - 2 * K (α - δ) (β - δ)| < ε / 4 :=
      (Metric.tendsto_nhds.mp (rectPointLIS_tendstoInProb_and_expectation hμ_dens hρ_reg hαm hβm).2
        (ε / 4) (by positivity)).mono fun _ h ↦ by simpa [Real.dist_eq] using h
    have hev2 : ∀ᶠ n : ℕ in atTop,
        |∫ X, (rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ)
            ∂(Measure.pi fun _ : Fin n ↦ μ.toMeasure) - 2 * K (α + δ) (β + δ)| < ε / 4 :=
      (Metric.tendsto_nhds.mp (rectPointLIS_tendstoInProb_and_expectation hμ_dens hρ_reg hαp hβp).2
        (ε / 4) (by positivity)).mono fun _ h ↦ by simpa [Real.dist_eq] using h
    have hev3 : ∀ᶠ n : ℕ in atTop,
        4 * Real.sqrt (n : ℝ) * Real.exp (-(2 * (δ / 2) ^ 2) * (n : ℝ)) < ε / 4 :=
      (tendsto_sqrt_mul_exp_neg (c := 2 * (δ / 2) ^ 2) (by positivity)).eventually
        (gt_mem_nhds (by positivity))
    refine ((hev1.and hev2).and
      (hev3.and (Filter.eventually_atTop.mpr ⟨max (Nat.ceil (2 / δ)) 1, fun _ h ↦ h⟩))).mono
      fun n ⟨⟨h1, h2⟩, ⟨h3, hn⟩⟩ ↦ ?_
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hinv : 1 / (n : ℝ) ≤ δ / 2 := by
      have h1' : 2 / δ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_left hn))
      rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hδ_pos).mp h1']
    let P := Measure.pi fun _ : Fin n ↦ μ.toMeasure
    let Y : (Fin n → ℝ × ℝ) → ℝ := fun X ↦
      (restrictedLIS (finPointPerm X) (swRectSet (finPointPerm X) α β) : ℝ) / Real.sqrt (n : ℝ)
    let Lm : (Fin n → ℝ × ℝ) → ℝ := fun X ↦ (rectPointLIS X (α - δ) (β - δ) : ℝ) / Real.sqrt (n : ℝ)
    let Lp : (Fin n → ℝ × ℝ) → ℝ := fun X ↦ (rectPointLIS X (α + δ) (β + δ) : ℝ) / Real.sqrt (n : ℝ)
    have hint_map : (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
          ∂(@unitSquareSamplePerm n μ.toMeasure ⊤)) = ∫ X, Y X ∂P := by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      rw [unitSquareSamplePerm_def, integral_map measurable_finPointPerm.aemeasurable
        measurable_from_top.aestronglyMeasurable]
    rw [hint_map]
    have hY_le : ∀ X, Y X ≤ Real.sqrt (n : ℝ) := fun X ↦ by
      dsimp only [Y]; rw [div_le_iff₀ hsq_pos, Real.mul_self_sqrt hn_pos.le]
      exact Nat.cast_le.mpr (by
        rw [restrictedLIS_def]
        exact ((subPerm (finPointPerm X) _).lis_le_card).trans
          ((swRectSet (finPointPerm X) α β).card_le_univ.trans (by simp)))
    have hR_le : ∀ a b X, (rectPointLIS X a b : ℝ) / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      fun a b X ↦ by
        rw [div_le_iff₀ hsq_pos, Real.mul_self_sqrt hn_pos.le]
        exact Nat.cast_le.mpr (rectPointLIS_le_card X a b)
    have hY_meas : Measurable Y := by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      exact (measurable_from_top (f := fun σ : Equiv.Perm (Fin n) ↦
        (restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ))).comp measurable_finPointPerm
    have hY_int : Integrable Y P := (integrable_const (Real.sqrt (n : ℝ))).mono'
      hY_meas.aestronglyMeasurable (ae_of_all _ fun X ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hsq_pos.le)]; exact hY_le X)
    have hR_int : ∀ a b, Integrable (fun X ↦ (rectPointLIS X a b : ℝ) / Real.sqrt (n : ℝ)) P :=
      fun a b ↦ (integrable_const (Real.sqrt (n : ℝ))).mono'
        ((Measurable.of_discrete.comp (measurable_rectPointLIS a b)).div_const
          _).aestronglyMeasurable
        (ae_of_all _ fun X ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hsq_pos.le)]; exact hR_le a b X)
    let Bxy : Set (Fin n → ℝ × ℝ) :=
      {X | ∃ r : Fin n, δ / 2 < |(X (Tuple.sort (fun i ↦ (X i).1) r)).1 - (r : ℝ) / (n : ℝ)|} ∪
      {X | ∃ s : Fin n, δ / 2 < |(X (Tuple.sort (fun i ↦ (X i).2) s)).2 - (s : ℝ) / (n : ℝ)|}
    have hBxy_meas : MeasurableSet Bxy :=
      (measurableSet_dkw_coord_bad Prod.fst measurable_fst (δ / 2)).union
        (measurableSet_dkw_coord_bad Prod.snd measurable_snd (δ / 2))
    have hBxy_prob : P.real Bxy ≤ 4 * Real.exp (-(2 * (δ / 2) ^ 2) * (n : ℝ)) := by
      have h := dkw_bad_prob_le μ hn1 (half_pos hδ_pos).le
      rwa [show -2 * (n : ℝ) * (δ / 2) ^ 2 = -(2 * (δ / 2) ^ 2) * (n : ℝ) by ring] at h
    have hae_hi : ∀ᵐ X ∂P, Y X ≤ Lp X + Bxy.indicator (fun _ ↦ Real.sqrt (n : ℝ)) X := by
      filter_upwards [ae_isDistinctCoords μ n, ae_mem_closedUnitSquare_pi μ n] with X hX hsq
      by_cases hbad : X ∈ Bxy
      · rw [Set.indicator_of_mem hbad]
        linarith [hY_le X, div_nonneg (Nat.cast_nonneg (rectPointLIS X (α + δ) (β + δ))) hsq_pos.le]
      · rw [Set.indicator_of_notMem hbad, add_zero]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (dkw_swRectSet_sandwich (α := α) (β := β)
          hn1 hinv hX hsq (fun r ↦ not_lt.mp fun h ↦ hbad (Or.inl ⟨r, h⟩))
          (fun s ↦ not_lt.mp fun h ↦ hbad (Or.inr ⟨s, h⟩))).2) hsq_pos.le
    have hae_lo : ∀ᵐ X ∂P, Lm X ≤ Y X + Bxy.indicator (fun _ ↦ Real.sqrt (n : ℝ)) X := by
      filter_upwards [ae_isDistinctCoords μ n, ae_mem_closedUnitSquare_pi μ n] with X hX hsq
      by_cases hbad : X ∈ Bxy
      · rw [Set.indicator_of_mem hbad]
        linarith [hR_le (α - δ) (β - δ) X, div_nonneg (Nat.cast_nonneg
          (restrictedLIS (finPointPerm X) (swRectSet (finPointPerm X) α β))) hsq_pos.le]
      · rw [Set.indicator_of_notMem hbad, add_zero]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (dkw_swRectSet_sandwich (α := α) (β := β)
          hn1 hinv hX hsq (fun r ↦ not_lt.mp fun h ↦ hbad (Or.inl ⟨r, h⟩))
          (fun s ↦ not_lt.mp fun h ↦ hbad (Or.inr ⟨s, h⟩))).1) hsq_pos.le
    have hind_int : Integrable (Bxy.indicator fun _ ↦ Real.sqrt (n : ℝ)) P :=
      (integrable_const (Real.sqrt (n : ℝ))).indicator hBxy_meas
    have hind_val : ∫ X, Bxy.indicator (fun _ ↦ Real.sqrt (n : ℝ)) X ∂P =
        Real.sqrt (n : ℝ) * P.real Bxy := by
      rw [integral_indicator_const _ hBxy_meas, smul_eq_mul, mul_comm]
    have hint_hi : ∫ X, Y X ∂P ≤ (∫ X, Lp X ∂P) + Real.sqrt (n : ℝ) * P.real Bxy := by
      rw [← hind_val, ← integral_add (hR_int _ _) hind_int]
      exact integral_mono_ae hY_int ((hR_int _ _).add hind_int) hae_hi
    have hint_lo : ∫ X, Lm X ∂P ≤ (∫ X, Y X ∂P) + Real.sqrt (n : ℝ) * P.real Bxy := by
      rw [← hind_val, ← integral_add hY_int hind_int]
      exact integral_mono_ae (hR_int _ _) (hY_int.add hind_int) hae_lo
    have hrem_lt : Real.sqrt (n : ℝ) * P.real Bxy < ε / 4 :=
      calc Real.sqrt (n : ℝ) * P.real Bxy
          ≤ Real.sqrt (n : ℝ) * (4 * Real.exp (-(2 * (δ / 2) ^ 2) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hBxy_prob hsq_pos.le
        _ = 4 * Real.sqrt (n : ℝ) * Real.exp (-(2 * (δ / 2) ^ 2) * (n : ℝ)) := by ring
        _ < ε / 4 := h3
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp h1).1, (abs_lt.mp hKm).1],
      by linarith [(abs_lt.mp h2).2, (abs_lt.mp hKp).2]⟩
  · -- Part (b1): convergence in ℝ≥0∞
    exact (tendsto_variationalConstENN ρ).congr' (Filter.eventually_of_mem
      (prod_mem_prod (Ioo_mem_nhdsLT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one)) fun p hp ↦
      (ENNReal.ofReal_toReal (variationalConstENN_ne_top_of_reg hρ_reg hp.1 hp.2)).symm)
  · -- Part (b2): convergence in ℝ when finite
    intro hfin
    exact (ENNReal.continuousAt_toReal hfin).tendsto.comp (tendsto_variationalConstENN ρ)

end Papers.arxiv_2610_30382

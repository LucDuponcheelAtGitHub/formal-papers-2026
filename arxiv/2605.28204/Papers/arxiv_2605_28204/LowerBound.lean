module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MmEntropy
public import Papers.arxiv_2605_28204.Defs

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import PaperLib.Probability.LevyProcess.FiniteVariationJumps
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# Section 2 Lower Bound for $mm$-Entropy of Finite-Variation $\alpha$-Stable Lévy Processes

Formalization of the asymptotic lower bound for the measure-metric $(\varepsilon, \delta)$-entropy
of a finite-variation two-sided $\alpha$-stable Lévy process ($0 < \alpha < 1$, $d_1 + d_2 > 0$)
on $\mathcal{D}[0, 1]$ with the Skorokhod $J_1$-metric, derived under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_28204.remark_jumpCount_sandwich`:
  two-sided jump-count sandwich $N_\varepsilon(y) \ge K_\varepsilon(x) \ge M_\varepsilon(y)$ for
  $J_1$-close paths $d_{J_1}(x, y) \le \varepsilon$.
- `Papers.arxiv_2605_28204.lemma_ball_inter_jumpCount_le`,
  `Papers.arxiv_2605_28204.lemma_ball_inter_jumpCount_real_le`:
  volume bound on the intersection of a closed $J_1$-ball $B_x(\varepsilon)$ with the fixed
  jump-count event $\{z : N_\varepsilon(z) = n\}$.
- `Papers.arxiv_2605_28204.lower_bound_mmEntropy`:
  asymptotic lower bound $B_- \varepsilon^{-\alpha} |\ln \varepsilon| \le H^{mm}(\varepsilon,
  \delta)$ as $\varepsilon \to 0^+$ for all $0 < \delta < 1$.

## Source correspondence

In `mm_stable_J0C_260626.tex`, Section 2:
- Remark 2.1, Eq. (3) (`mm_stable_J0C_260626.tex:227-232`): `remark_jumpCount_sandwich`.
- Lemma 2.2 (`mm_stable_J0C_260626.tex:240-248`): `lemma_ball_inter_jumpCount_le`,
  `lemma_ball_inter_jumpCount_real_le`.
- Section 2 (`mm_stable_J0C_260626.tex:413-418`): `lower_bound_mmEntropy`.

## Formalization Notes

In `mm_stable_J0C_260626.tex`, Section 2 sets $\mathbb{P}(T_\varepsilon^c) \le \delta / 2$,
covering mass $1 - 3\delta / 2$ (implicitly assuming $\delta < 2/3$). Using Chebyshev thresholds
with tolerance $\eta = (1 - \delta)/6$ gives $\mathbb{P}(T_\varepsilon^c) \le (1 - \delta)/2$
and remaining mass $\mathbb{P}(T_\varepsilon) - \delta \ge (1 - \delta)/2 > 0$ for all
$0 < \delta < 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_28204

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (finitePoissonLaw finitePoissonLaw_apply
  integral_of_hasLaw_map_cast_poissonMeasure memLp_id_map_cast_poissonMeasure
  poissonMeasure_zero variance_of_hasLaw_map_cast_poissonMeasure)
open scoped ENNReal NNReal Topology unitInterval

section JumpCountAndBallVolume

/-- Two-sided jump-count sandwich for $J_1$-close paths: if `dist x y ≤ ε` (`0 < ε`), then
`y.jumpCountGt (5 * ε) ≤ x.jumpCountGt (3 * ε) ≤ y.jumpCountGt ε`. -/
theorem remark_jumpCount_sandwich {x y : SkorokhodD01} {ε : ℝ} (hε : 0 < ε)
    (hdist : dist x y ≤ ε) :
    y.jumpCountGt (5 * ε) ≤ x.jumpCountGt (3 * ε) ∧
      x.jumpCountGt (3 * ε) ≤ y.jumpCountGt ε := by
  rw [SkorokhodD01.dist_eq] at hdist
  exact jumpCountGt_sandwich_of_skorokhodJ1Dist_le x y hε.le hε (by linarith) (by linarith) hdist

private def jumpMatchEvent (F : Finset I) (ε : ℝ) (n : ℕ) : Set (Measure (ℝ × ℝ)) :=
  {ξ | ξ Set.univ = (n : ℝ≥0∞) ∧
    ∀ J ∈ F.powerset,
      (J.card : ℝ≥0∞) ≤ ξ ((⋃ t ∈ J, Set.Icc ((t : ℝ) - ε) ((t : ℝ) + ε)) ×ˢ Set.univ)}

private lemma measurableSet_jumpMatchEvent (F : Finset I) (ε : ℝ) (n : ℕ) :
    MeasurableSet (jumpMatchEvent F ε n) := by
  have heq : jumpMatchEvent F ε n =
      {ξ : Measure (ℝ × ℝ) | ξ Set.univ = (n : ℝ≥0∞)} ∩
        ⋂ J ∈ F.powerset,
          {ξ : Measure (ℝ × ℝ) |
            (J.card : ℝ≥0∞) ≤
              ξ ((⋃ t ∈ J, Set.Icc ((t : ℝ) - ε) ((t : ℝ) + ε)) ×ˢ Set.univ)} := by
    ext ξ
    simp [jumpMatchEvent]
  rw [heq]
  refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter F.powerset fun J _ ↦ ?_)
  · exact (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton (n : ℝ≥0∞))
  · have hSJ : MeasurableSet ((⋃ t ∈ J, Set.Icc ((t : ℝ) - ε) ((t : ℝ) + ε)) ×ˢ
        (Set.univ : Set ℝ)) :=
      (Finset.measurableSet_biUnion J fun _ _ ↦ measurableSet_Icc).prod MeasurableSet.univ
    exact (Measure.measurable_coe hSJ) measurableSet_Ici

private lemma infinitePi_sum_dirac_mem_jumpMatchEvent_le
    {Q : Measure (ℝ × ℝ)} {Q_space : Measure ℝ}
    (hQ_eq : Q = (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod Q_space)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q_space]
    (F : Finset I) (ε : ℝ) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ Q)
        {p : ℕ → ℝ × ℝ | (∑ i ∈ Finset.range n, Measure.dirac (p i)) ∈ jumpMatchEvent F ε n} ≤
      (n : ℝ≥0∞) ^ F.card * (ENNReal.ofReal (2 * ε)) ^ F.card := by
  classical
  let E : Set (ℕ → ℝ × ℝ) :=
    {p : ℕ → ℝ × ℝ | (∑ i ∈ Finset.range n, Measure.dirac (p i)) ∈ jumpMatchEvent F ε n}
  let G := {g : F → Fin n // Function.Injective g}
  let C : G → Set (ℕ → ℝ × ℝ) := fun g ↦
    {p : ℕ → ℝ × ℝ | ∀ a : F, (p (g.1 a).1).1 ∈ Set.Icc ((a.1 : ℝ) - ε) ((a.1 : ℝ) + ε)}
  have hsub : E ⊆ ⋃ g : G, C g := by
    intro p hp
    let t : F → Finset (Fin n) := fun a ↦
      Finset.univ.filter fun i : Fin n ↦
        (p i.1).1 ∈ Set.Icc ((a.1 : ℝ) - ε) ((a.1 : ℝ) + ε)
    have hHall : ∀ J : Finset F, J.card ≤ (J.biUnion t).card := by
      intro J
      let J₀ : Finset I := J.image Subtype.val
      have hJ₀_mem : J₀ ∈ F.powerset := Finset.mem_powerset.mpr fun u hu ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        exact a.2
      let S : Set (ℝ × ℝ) := (⋃ u ∈ J₀, Set.Icc ((u : ℝ) - ε) ((u : ℝ) + ε)) ×ˢ Set.univ
      have hS_meas : MeasurableSet S :=
        (Finset.measurableSet_biUnion J₀ fun _ _ ↦ measurableSet_Icc).prod MeasurableSet.univ
      have hsum_dirac : (∑ i ∈ Finset.range n, Measure.dirac (p i)) S =
          ∑ i : Fin n, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p i.1) := by
        rw [FunLike.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' (p i.1) hS_meas
      have h_ind_le : ∑ i : Fin n, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p i.1) ≤
          ((J.biUnion t).card : ℝ≥0∞) := by
        calc
          ∑ i : Fin n, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p i.1)
              ≤ ∑ i : Fin n, if i ∈ J.biUnion t then (1 : ℝ≥0∞) else 0 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                by_cases hi : p i.1 ∈ S
                · obtain ⟨u, huJ₀, hu_mem⟩ := Set.mem_iUnion₂.mp hi.1
                  obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp huJ₀
                  have hi_mem : i ∈ J.biUnion t := Finset.mem_biUnion.mpr
                    ⟨a, haJ, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_mem⟩⟩
                  simp [Set.indicator_of_mem hi, hi_mem]
                · simp [Set.indicator_of_notMem hi]
          _ = ((J.biUnion t).card : ℝ≥0∞) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle_enn : (J.card : ℝ≥0∞) ≤ ((J.biUnion t).card : ℝ≥0∞) := by
        rw [← Finset.card_image_of_injective J Subtype.val_injective]
        exact (hp.2 J₀ hJ₀_mem).trans (hsum_dirac ▸ h_ind_le)
      exact Nat.cast_le.mp hle_enn
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    exact Set.mem_iUnion.mpr ⟨⟨g, hg_inj⟩, fun a ↦ (Finset.mem_filter.mp (hg_mem a)).2⟩
  have hCg_le : ∀ g : G,
      Measure.infinitePi (fun _ : ℕ ↦ Q) (C g) ≤ (ENNReal.ofReal (2 * ε)) ^ F.card := by
    intro g
    let φ : F → ℕ := fun a ↦ (g.1 a).1
    have hφ_inj : Function.Injective φ := Fin.val_injective.comp g.2
    let s : Finset ℕ := Finset.univ.image φ
    have hs_card : s.card = F.card := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
    let T : ℕ → Set (ℝ × ℝ) := fun m ↦
      ⋂ a : F, ⋂ (_ : φ a = m), Set.Icc ((a.1 : ℝ) - ε) ((a.1 : ℝ) + ε) ×ˢ Set.univ
    have hCg_eq : C g = Set.pi (s : Set ℕ) T := by
      ext p; constructor
      · intro hp m _; simp only [T, Set.mem_iInter]; intro a ha; exact ⟨ha ▸ hp a, trivial⟩
      · intro hp a
        have hpm := hp (φ a) (Finset.mem_image_of_mem φ (Finset.mem_univ a))
        simp only [T, Set.mem_iInter] at hpm
        exact (hpm a rfl).1
    have hT_meas : ∀ m ∈ s, MeasurableSet (T m) := fun _ _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_Icc.prod MeasurableSet.univ
    have hQ_le : ∀ m ∈ s, Q (T m) ≤ ENNReal.ofReal (2 * ε) := fun m hm ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      refine (measure_mono (Set.iInter_subset_of_subset a (Set.iInter_subset _ ha))).trans ?_
      rw [hQ_eq, Measure.prod_prod, measure_univ, mul_one]
      refine (Measure.restrict_le_self _).trans_eq ?_
      rw [Real.volume_Icc]; congr 1; ring
    rw [hCg_eq, Measure.infinitePi_pi (fun _ : ℕ ↦ Q) hT_meas]
    calc
      ∏ m ∈ s, Q (T m) ≤ ∏ _m ∈ s, ENNReal.ofReal (2 * ε) :=
          Finset.prod_le_prod fun m hm ↦ hQ_le m hm
      _ = (ENNReal.ofReal (2 * ε)) ^ F.card := by rw [Finset.prod_const, hs_card]
  have hG_card : Fintype.card G ≤ n ^ F.card := by
    calc
      Fintype.card G ≤ Fintype.card (F → Fin n) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = n ^ F.card := by simp
  calc
    Measure.infinitePi (fun _ : ℕ ↦ Q) E
        ≤ Measure.infinitePi (fun _ : ℕ ↦ Q) (⋃ g : G, C g) := measure_mono hsub
    _ ≤ ∑ g : G, Measure.infinitePi (fun _ : ℕ ↦ Q) (C g) := measure_iUnion_fintype_le _ C
    _ ≤ ∑ _g : G, (ENNReal.ofReal (2 * ε)) ^ F.card := Finset.sum_le_sum fun g _ ↦ hCg_le g
    _ = (Fintype.card G : ℝ≥0∞) * (ENNReal.ofReal (2 * ε)) ^ F.card := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (n : ℝ≥0∞) ^ F.card * (ENNReal.ofReal (2 * ε)) ^ F.card :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hG_card) zero_le

private lemma finitePoissonLaw_jumpMatchEvent_le
    (r : ℝ≥0) {Q : Measure (ℝ × ℝ)} {Q_space : Measure ℝ}
    (hQ_eq : Q = (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod Q_space)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q_space]
    (F : Finset I) (ε : ℝ) (n : ℕ) :
    finitePoissonLaw r Q (jumpMatchEvent F ε n) ≤
      poissonMeasure r {n} * ((n : ℝ≥0∞) ^ F.card * (ENNReal.ofReal (2 * ε)) ^ F.card) := by
  rw [finitePoissonLaw_apply r Q (measurableSet_jumpMatchEvent F ε n)]
  let f : ℕ → ℝ≥0∞ := fun m ↦
    Measure.infinitePi (fun _ : ℕ ↦ Q)
      {p : ℕ → ℝ × ℝ | (∑ i ∈ Finset.range m, Measure.dirac (p i)) ∈ jumpMatchEvent F ε n}
  have hf_zero : ∀ m : ℕ, m ≠ n → f m = 0 := fun m hm ↦ by
    have hemp : {p : ℕ → ℝ × ℝ |
        (∑ i ∈ Finset.range m, Measure.dirac (p i)) ∈ jumpMatchEvent F ε n} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      have huniv := hp.1
      rw [FunLike.coe_sum, Finset.sum_apply] at huniv
      simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at huniv
      exact hm (Nat.cast_injective huniv)
    simp [f, hemp]
  have hcongr : f = ({n} : Set ℕ).indicator (fun _ ↦ f n) := by
    ext m
    by_cases hm : m = n
    · subst hm; rw [Set.indicator_of_mem (Set.mem_singleton _)]
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hm), hf_zero m hm]
  calc
    ∫⁻ m, f m ∂poissonMeasure r
        = ∫⁻ m, ({n} : Set ℕ).indicator (fun _ ↦ f n) m ∂poissonMeasure r :=
          lintegral_congr (congrFun hcongr)
    _ = f n * poissonMeasure r {n} := lintegral_indicator_const (measurableSet_singleton n) (f n)
    _ = poissonMeasure r {n} * f n := mul_comm _ _
    _ ≤ poissonMeasure r {n} * ((n : ℝ≥0∞) ^ F.card * (ENNReal.ofReal (2 * ε)) ^ F.card) :=
        mul_le_mul_of_nonneg_left
          (infinitePi_sum_dirac_mem_jumpMatchEvent_le hQ_eq F ε n) zero_le

/-- Volume bound for a closed $J_1$-ball intersected with a fixed jump-count level set under
`stableLevyLaw α d₁ d₂ a`. -/
theorem lemma_ball_inter_jumpCount_le {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (x : SkorokhodD01) :
    stableLevyLaw α d₁ d₂ a
        (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤
      stableLevyLaw α d₁ d₂ a {z : SkorokhodD01 | z.jumpCountGt ε = n} *
        ((n : ℝ≥0∞) ^ (x.jumpCountGt (3 * ε)) *
          (ENNReal.ofReal (2 * ε)) ^ (x.jumpCountGt (3 * ε))) := by
  by_cases hsum : 0 < d₁ + d₂
  · let B : Set ℝ := {u : ℝ | ε < |u|}
    let ν : Measure ℝ := twoSidedStableLevyMeasure α d₁ d₂
    have hB_meas : MeasurableSet B :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hB_pos : 0 < ν B :=
      twoSidedStableLevyMeasure_abs_gt_pos hα0 (by linarith) hd₁ hd₂ hsum hε
    have hB_lt_top : ν B < ∞ :=
      (twoSidedStableLevyMeasure_abs_gt_ne_top hα0 (by linarith) hd₁ hd₂ hε).lt_top
    let F : Finset I := x.jumpFinsetGt (3 * ε)
    let U : Set (Measure (ℝ × ℝ)) := jumpMatchEvent F ε n
    let res : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) :=
      fun ω ↦ ω.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ B)
    have hfv : IsFiniteVariationLevyMeasure ν :=
      isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
    have hsub_ae : stableLevyD01 a ⁻¹' (Metric.closedBall x ε ∩
          {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤ᵐ[fvStableLaw α d₁ d₂]
        {ω : Measure (ℝ × ℝ) | res ω ∈ U} := by
      rw [fvStableLaw_def]
      filter_upwards [ae_fvPrmGood hfv, ae_fvPrmTimeSimple hfv.1] with ω hgood hsimple hmem
      rcases hmem with ⟨hball, hcount⟩
      let z := stableLevyD01 a ω
      have hdist_xz : skorokhodJ1Dist x z ≤ ε := by
        rw [← SkorokhodD01.dist_eq, dist_comm]
        exact Metric.mem_closedBall.mp hball
      have hz_res : res ω =
          ∑ s ∈ z.jumpFinsetGt ε, Measure.dirac ((s : ℝ), z.jump s) := by
        simpa [res, z, B, stableLevyD01_def] using
          restrict_Ioc_one_eq_sum_dirac_jumpFinsetGt a MeasurableSet.univ hε hgood hsimple
      refine ⟨?_, ?_⟩
      · have huniv_count : (z.jumpCountGt ε : ℝ≥0∞) =
            ω (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ ∩ B)) := by
          simpa [z, B, stableLevyD01_def] using
            jumpCountGt_fvPrmD01_eq a MeasurableSet.univ hε hgood hsimple
        have hcount_val : z.jumpCountGt ε = n := hcount
        rw [Set.univ_inter] at huniv_count
        rw [← hcount_val, huniv_count]
        simp [res]
      · intro J hJ
        obtain ⟨φ, hφ_dist⟩ := exists_inj_jumpFinsetGt_of_skorokhodJ1Dist_le x z hε.le
          (c₁ := ε) (c₂ := 3 * ε) hε (by linarith) hdist_xz
        have hJ_sub : J ⊆ F := Finset.mem_powerset.mp hJ
        let J_att : Finset F := F.attach.filter fun t ↦ t.1 ∈ J
        let K : Finset I := J_att.image fun t ↦ (φ t).1
        have hK_sub : K ⊆ z.jumpFinsetGt ε := fun s hs ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs; exact (φ t).2
        have hφ_inj : Function.Injective (fun t : F ↦ (φ t).1) :=
          Subtype.val_injective.comp φ.injective
        have hJ_att_card : J_att.card = J.card := by
          refine Finset.card_bij (fun t _ ↦ t.1) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
            ⟨⟨u, hJ_sub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩, rfl⟩
        have hK_card : K.card = J.card := by
          rw [Finset.card_image_of_injective _ hφ_inj, hJ_att_card]
        let S : Set (ℝ × ℝ) := (⋃ t ∈ J, Set.Icc ((t : ℝ) - ε) ((t : ℝ) + ε)) ×ˢ Set.univ
        have hS_mem : ∀ s ∈ K, ((s : ℝ), z.jump s) ∈ S := fun s hs ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          refine ⟨Set.mem_iUnion₂.mpr ⟨t.1, (Finset.mem_filter.mp ht).2, ?_⟩, trivial⟩
          dsimp only; rw [Set.mem_Icc]
          have habs := abs_le.mp (hφ_dist t); constructor <;> linarith
        have hS_meas : MeasurableSet S :=
          (Finset.measurableSet_biUnion J fun _ _ ↦ measurableSet_Icc).prod MeasurableSet.univ
        rw [hz_res, FunLike.coe_sum, Finset.sum_apply]
        calc
          (J.card : ℝ≥0∞) = ∑ _s ∈ K, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
          _ = ∑ s ∈ K, Measure.dirac ((s : ℝ), z.jump s) S := Finset.sum_congr rfl fun s hs ↦ by
              rw [Measure.dirac_apply' _ hS_meas, Set.indicator_of_mem (hS_mem s hs)]; rfl
          _ ≤ ∑ s ∈ z.jumpFinsetGt ε, Measure.dirac ((s : ℝ), z.jump s) S :=
              Finset.sum_le_sum_of_subset hK_sub
    have hset_meas : MeasurableSet
        (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) :=
      Metric.isClosed_closedBall.measurableSet.inter
        ((SkorokhodD01.measurable_jumpCountGt hε) (measurableSet_singleton n))
    have hle_fv : stableLevyLaw α d₁ d₂ a
          (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤
        fvStableLaw α d₁ d₂ {ω : Measure (ℝ × ℝ) | res ω ∈ U} := by
      rw [stableLevyLaw_apply α d₁ d₂ a hset_meas]; exact measure_mono_ae hsub_ae
    let r : ℝ≥0 := (ν B).toNNReal
    let Q : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cond ν B)
    have hprob_time : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    have hprob_space : IsProbabilityMeasure (cond ν B) :=
      cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt_top.ne
    have hprob_Q : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
    have hident := identDistrib_restrict_Ioc_one_finitePoissonLaw hB_meas hB_pos hB_lt_top
    have hfv_eq : fvStableLaw α d₁ d₂ {ω : Measure (ℝ × ℝ) | res ω ∈ U} =
        finitePoissonLaw r Q U := by
      rw [fvStableLaw_def]
      have hmap := hident.map_eq
      rw [Measure.map_id] at hmap
      rw [← hmap, Measure.map_apply_of_aemeasurable hident.aemeasurable_fst
        (measurableSet_jumpMatchEvent F ε n)]
      rfl
    have hr_eq : r = Real.toNNReal (tailIntensity α d₁ d₂ ε) := by
      dsimp only [r, ν, B]
      rw [twoSidedStableLevyMeasure_abs_gt_eq_tailIntensity hα0 (by linarith) hd₁ hd₂ hε]
      rfl
    have hlaw_eq : poissonMeasure r {n} =
        stableLevyLaw α d₁ d₂ a {z : SkorokhodD01 | z.jumpCountGt ε = n} := by
      have hlaw := hasLaw_jumpCountGt_stableLevyLaw hα0 hα1 hd₁ hd₂ a hε
      rw [← hr_eq] at hlaw
      rw [← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton n)]
      rfl
    have hfin_le := finitePoissonLaw_jumpMatchEvent_le r (Q_space := cond ν B) rfl F ε n
    rw [← hfv_eq, hlaw_eq] at hfin_le
    exact hle_fv.trans hfin_le
  · have hsum0 : d₁ + d₂ = 0 := le_antisymm (not_lt.mp hsum) (add_nonneg hd₁ hd₂)
    have htail0 : Real.toNNReal (tailIntensity α d₁ d₂ ε) = 0 := by
      simp [tailIntensity_def, hsum0]
    have hlaw := hasLaw_jumpCountGt_stableLevyLaw hα0 hα1 hd₁ hd₂ a hε
    have hcount_eq : stableLevyLaw α d₁ d₂ a {z : SkorokhodD01 | z.jumpCountGt ε = n} =
        (Measure.dirac (0 : ℕ)) {n} := by
      rw [← poissonMeasure_zero, ← htail0, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton n)]
      rfl
    rcases eq_or_ne n 0 with rfl | hn0
    · by_cases hx0 : x.jumpCountGt (3 * ε) = 0
      · rw [hx0, pow_zero, pow_zero, mul_one, mul_one]
        exact measure_mono Set.inter_subset_right
      · have hemp : Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = 0} = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hball hcount
          have hle := (remark_jumpCount_sandwich hε (by rwa [dist_comm])).2
          rw [hcount] at hle
          exact hx0 (Nat.le_zero.mp hle)
        rw [hemp, measure_empty]; exact zero_le
    · have hzero : stableLevyLaw α d₁ d₂ a {z : SkorokhodD01 | z.jumpCountGt ε = n} = 0 := by
        rw [hcount_eq, Measure.dirac_apply' _ (measurableSet_singleton n),
          Set.indicator_of_notMem (by simpa [eq_comm] using hn0)]
      have hle : stableLevyLaw α d₁ d₂ a
          (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤ 0 :=
        (measure_mono Set.inter_subset_right).trans_eq hzero
      rw [le_zero_iff.mp hle]; exact zero_le

/-- Real-valued version of `lemma_ball_inter_jumpCount_le`. -/
theorem lemma_ball_inter_jumpCount_real_le {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (x : SkorokhodD01) :
    (stableLevyLaw α d₁ d₂ a).real
        (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤
      (stableLevyLaw α d₁ d₂ a).real {z : SkorokhodD01 | z.jumpCountGt ε = n} *
        (2 * (n : ℝ) * ε) ^ (x.jumpCountGt (3 * ε)) := by
  have hle := lemma_ball_inter_jumpCount_le hα0 hα1 hd₁ hd₂ a hε n x
  have hne : stableLevyLaw α d₁ d₂ a {z : SkorokhodD01 | z.jumpCountGt ε = n} *
      ((n : ℝ≥0∞) ^ (x.jumpCountGt (3 * ε)) *
        (ENNReal.ofReal (2 * ε)) ^ (x.jumpCountGt (3 * ε))) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hreal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa only [Measure.real, mul_pow, mul_left_comm, mul_assoc] using hreal

end JumpCountAndBallVolume

section LowerBound

private lemma stableLevyLaw_abs_jumpCountGt_sub_ge_le {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) :
    stableLevyLaw α d₁ d₂ a
        {z : SkorokhodD01 |
          Real.sqrt (tailIntensity α d₁ d₂ r / η) ≤
            |(z.jumpCountGt r : ℝ) - tailIntensity α d₁ d₂ r|} ≤
      ENNReal.ofReal η := by
  let P := stableLevyLaw α d₁ d₂ a
  let μ := tailIntensity α d₁ d₂ r
  let X : SkorokhodD01 → ℝ := fun z ↦ (z.jumpCountGt r : ℝ)
  have hμ : 0 < μ := tailIntensity_pos hα0 hsum hr
  have hX := hasLaw_natCast_jumpCountGt_stableLevyLaw hα0 hα1 hd₁ hd₂ a hr
  have hmem : MemLp X 2 P :=
    hX.memLp (by simpa using memLp_id_map_cast_poissonMeasure (Real.toNNReal μ) 2)
  have hint : P[X] = μ := by
    change ∫ z, X z ∂P = μ
    rw [integral_of_hasLaw_map_cast_poissonMeasure hX, Real.coe_toNNReal _ hμ.le]
  have hvar : variance X P = μ := by
    rw [variance_of_hasLaw_map_cast_poissonMeasure hX, Real.coe_toNNReal _ hμ.le]
  have hc : 0 < Real.sqrt (μ / η) := Real.sqrt_pos.mpr (div_pos hμ hη)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hint, hvar, Real.sq_sqrt (div_pos hμ hη).le, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hμ.ne'] at hcheb
  exact hcheb

private def typicalBand (α d₁ d₂ r η : ℝ) : Set SkorokhodD01 :=
  {z : SkorokhodD01 |
    |(z.jumpCountGt r : ℝ) - tailIntensity α d₁ d₂ r| < Real.sqrt (tailIntensity α d₁ d₂ r / η)}

private lemma measurableSet_typicalBand (α d₁ d₂ : ℝ) {r : ℝ} (hr : 0 < r) (η : ℝ) :
    MeasurableSet (typicalBand α d₁ d₂ r η) := by
  have hm : Measurable (fun z : SkorokhodD01 ↦
      |(z.jumpCountGt r : ℝ) - tailIntensity α d₁ d₂ r|) :=
    continuous_abs.measurable.comp
      ((measurable_from_top.comp (SkorokhodD01.measurable_jumpCountGt hr)).sub measurable_const)
  exact measurableSet_lt hm measurable_const

private lemma typicalSet_measureReal_sub_ge {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ1 : δ < 1) :
    let η := (1 - δ) / 6
    let T := typicalBand α d₁ d₂ (5 * ε) η ∩ typicalBand α d₁ d₂ (3 * ε) η ∩
      typicalBand α d₁ d₂ ε η
    MeasurableSet T ∧ (1 - δ) / 2 ≤ (stableLevyLaw α d₁ d₂ a).real T - δ := by
  intro η T
  have hη : 0 < η := by dsimp only [η]; linarith
  let P := stableLevyLaw α d₁ d₂ a
  have hTM : MeasurableSet (typicalBand α d₁ d₂ (5 * ε) η) :=
    measurableSet_typicalBand α d₁ d₂ (by positivity) η
  have hTK : MeasurableSet (typicalBand α d₁ d₂ (3 * ε) η) :=
    measurableSet_typicalBand α d₁ d₂ (by positivity) η
  have hTN : MeasurableSet (typicalBand α d₁ d₂ ε η) :=
    measurableSet_typicalBand α d₁ d₂ hε η
  have hT_meas : MeasurableSet T := (hTM.inter hTK).inter hTN
  have hcompl_eq : ∀ r : ℝ, (typicalBand α d₁ d₂ r η)ᶜ =
      {z : SkorokhodD01 |
        Real.sqrt (tailIntensity α d₁ d₂ r / η) ≤
          |(z.jumpCountGt r : ℝ) - tailIntensity α d₁ d₂ r|} := fun r ↦ by
    ext z; simp [typicalBand, not_lt]
  have hcompl_le : P Tᶜ ≤ ENNReal.ofReal (3 * η) := by
    have hdecomp : Tᶜ = (typicalBand α d₁ d₂ (5 * ε) η)ᶜ ∪ (typicalBand α d₁ d₂ (3 * ε) η)ᶜ ∪
        (typicalBand α d₁ d₂ ε η)ᶜ := by
      dsimp only [T]
      simp only [Set.compl_inter]
    rw [hdecomp]
    calc
      P ((typicalBand α d₁ d₂ (5 * ε) η)ᶜ ∪ (typicalBand α d₁ d₂ (3 * ε) η)ᶜ ∪
            (typicalBand α d₁ d₂ ε η)ᶜ)
          ≤ P ((typicalBand α d₁ d₂ (5 * ε) η)ᶜ ∪ (typicalBand α d₁ d₂ (3 * ε) η)ᶜ) +
              P (typicalBand α d₁ d₂ ε η)ᶜ := measure_union_le _ _
      _ ≤ (P (typicalBand α d₁ d₂ (5 * ε) η)ᶜ + P (typicalBand α d₁ d₂ (3 * ε) η)ᶜ) +
            P (typicalBand α d₁ d₂ ε η)ᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [hcompl_eq]
            exact stableLevyLaw_abs_jumpCountGt_sub_ge_le hα0 hα1 hd₁ hd₂ hsum a
              (by positivity) hη
          · rw [hcompl_eq]
            exact stableLevyLaw_abs_jumpCountGt_sub_ge_le hα0 hα1 hd₁ hd₂ hsum a
              (by positivity) hη
          · rw [hcompl_eq]
            exact stableLevyLaw_abs_jumpCountGt_sub_ge_le hα0 hα1 hd₁ hd₂ hsum a hε hη
      _ = ENNReal.ofReal (3 * η) := by
          rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) hη.le]
          congr 1; ring
  have hreal_compl : P.real Tᶜ ≤ 3 * η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hadd : P.real T + P.real Tᶜ = 1 := by
    have hsum_enn : P T + P Tᶜ = 1 := by
      rw [measure_add_measure_compl hT_meas, measure_univ]
    have hsum_real := congrArg ENNReal.toReal hsum_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
      at hsum_real
    exact hsum_real
  refine ⟨hT_meas, ?_⟩
  change (1 - δ) / 2 ≤ P.real T - δ
  dsimp only [η] at hreal_compl
  linarith

private lemma typicalSet_inter_closedBall_measureReal_le {α d₁ d₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ) {ε η : ℝ}
    (hε : 0 < ε) (hM_large : 4 / η ≤ tailIntensity α d₁ d₂ (5 * ε))
    (hN_large : 1 / η ≤ tailIntensity α d₁ d₂ ε)
    (hc_small : 4 * tailIntensity α d₁ d₂ 1 * ε ^ (1 - α) ≤ 1)
    {x : SkorokhodD01}
    (hne : ((typicalBand α d₁ d₂ (5 * ε) η ∩ typicalBand α d₁ d₂ (3 * ε) η ∩
      typicalBand α d₁ d₂ ε η) ∩ Metric.closedBall x ε).Nonempty) :
    (stableLevyLaw α d₁ d₂ a).real
        ((typicalBand α d₁ d₂ (5 * ε) η ∩ typicalBand α d₁ d₂ (3 * ε) η ∩
          typicalBand α d₁ d₂ ε η) ∩ Metric.closedBall x ε) ≤
      (4 * tailIntensity α d₁ d₂ 1 * ε ^ (1 - α)) ^
        ((1 / 2) * tailIntensity α d₁ d₂ (5 * ε)) := by
  let P := stableLevyLaw α d₁ d₂ a
  let T := typicalBand α d₁ d₂ (5 * ε) η ∩ typicalBand α d₁ d₂ (3 * ε) η ∩
    typicalBand α d₁ d₂ ε η
  let μM := tailIntensity α d₁ d₂ (5 * ε)
  let μN := tailIntensity α d₁ d₂ ε
  let mε := (1 / 2) * μM
  let ctilde := 4 * tailIntensity α d₁ d₂ 1
  have hμM : 0 < μM := tailIntensity_pos hα0 hsum (by positivity)
  have hμN : 0 < μN := tailIntensity_pos hα0 hsum hε
  have hctilde : 0 < ctilde := mul_pos (by norm_num) (tailIntensity_pos hα0 hsum zero_lt_one)
  have hbase_pos : 0 < ctilde * ε ^ (1 - α) := mul_pos hctilde (Real.rpow_pos_of_pos hε _)
  have hsqrtM : Real.sqrt (μM / η) ≤ (1 / 2) * μM := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul : 4 / η * μM ≤ μM * μM := mul_le_mul_of_nonneg_right hM_large hμM.le
    linarith [show 4 / η * μM = 4 * (μM / η) by ring,
      show μM * μM = 4 * ((1 / 2 * μM) ^ 2) by ring]
  have hsqrtN : Real.sqrt (μN / η) ≤ μN := by
    rw [Real.sqrt_le_iff]
    refine ⟨hμN.le, ?_⟩
    have hmul : 1 / η * μN ≤ μN * μN := mul_le_mul_of_nonneg_right hN_large hμN.le
    linarith [show 1 / η * μN = μN / η by ring, show μN * μN = μN ^ 2 by ring]
  obtain ⟨y, hyT, hyball⟩ := hne
  have hyM : mε ≤ (y.jumpCountGt (5 * ε) : ℝ) := by
    have hy_band : |(y.jumpCountGt (5 * ε) : ℝ) - μM| < Real.sqrt (μM / η) := hyT.1.1
    dsimp only [mε]
    linarith [(abs_lt.mp hy_band).1]
  have hdist_xy : dist x y ≤ ε := by rw [dist_comm]; exact Metric.mem_closedBall.mp hyball
  have hy_le_x : y.jumpCountGt (5 * ε) ≤ x.jumpCountGt (3 * ε) :=
    (remark_jumpCount_sandwich hε hdist_xy).1
  have hmε_le_K : mε ≤ (x.jumpCountGt (3 * ε) : ℝ) :=
    hyM.trans (Nat.cast_le.mpr hy_le_x)
  let M_cap : ℕ := ⌊2 * μN⌋₊ + 1
  have hsub_union : T ∩ Metric.closedBall x ε ⊆
      ⋃ n ∈ Finset.range M_cap,
        (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) := by
    intro z hz
    have hz_band : |(z.jumpCountGt ε : ℝ) - μN| < Real.sqrt (μN / η) := hz.1.2
    have hz_le : (z.jumpCountGt ε : ℝ) ≤ 2 * μN := by linarith [(abs_lt.mp hz_band).2]
    have hz_nat : z.jumpCountGt ε ≤ ⌊2 * μN⌋₊ := Nat.le_floor hz_le
    refine Set.mem_iUnion₂.mpr ⟨z.jumpCountGt ε, Finset.mem_range.mpr (Nat.lt_succ_of_le hz_nat),
      hz.2, rfl⟩
  have hterm_le : ∀ n ∈ Finset.range M_cap,
      P.real (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) ≤
        P.real {z : SkorokhodD01 | z.jumpCountGt ε = n} * (ctilde * ε ^ (1 - α)) ^ mε := by
    intro n hn
    have hn_le : (n : ℝ) ≤ 2 * μN :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
        (Nat.floor_le (by positivity))
    have h2nε_le : 2 * (n : ℝ) * ε ≤ ctilde * ε ^ (1 - α) := by
      calc
        2 * (n : ℝ) * ε ≤ 2 * (2 * μN) * ε := by gcongr
        _ = 4 * (tailIntensity α d₁ d₂ 1 * ε ^ (-α)) * ε := by
            dsimp only [μN]
            rw [tailIntensity_eq_one_mul α d₁ d₂ ε]; ring
        _ = ctilde * (ε ^ (-α) * ε) := by dsimp only [ctilde]; ring
        _ = ctilde * ε ^ (1 - α) := by
            congr 1
            conv_lhs => rhs; rw [← Real.rpow_one ε]
            rw [← Real.rpow_add hε]
            congr 1; ring
    have hpow_le : (2 * (n : ℝ) * ε) ^ (x.jumpCountGt (3 * ε)) ≤
        (ctilde * ε ^ (1 - α)) ^ mε := by
      calc
        (2 * (n : ℝ) * ε) ^ (x.jumpCountGt (3 * ε))
            ≤ (ctilde * ε ^ (1 - α)) ^ (x.jumpCountGt (3 * ε)) :=
              pow_le_pow_left₀ (by positivity) h2nε_le _
        _ = (ctilde * ε ^ (1 - α)) ^ ((x.jumpCountGt (3 * ε) : ℝ)) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (ctilde * ε ^ (1 - α)) ^ mε :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hc_small hmε_le_K
    have hball := lemma_ball_inter_jumpCount_real_le hα0 hα1 hd₁ hd₂ a hε n x
    exact hball.trans (mul_le_mul_of_nonneg_left hpow_le ENNReal.toReal_nonneg)
  have hsum_prob : ∑ n ∈ Finset.range M_cap,
      P.real {z : SkorokhodD01 | z.jumpCountGt ε = n} ≤ 1 := by
    let S : ℕ → Set SkorokhodD01 := fun n ↦ {z : SkorokhodD01 | z.jumpCountGt ε = n}
    have hS_meas : ∀ n ∈ Finset.range M_cap, MeasurableSet (S n) := fun n _ ↦
      (SkorokhodD01.measurable_jumpCountGt hε) (measurableSet_singleton n)
    have hS_disj : (Finset.range M_cap : Set ℕ).PairwiseDisjoint S := by
      intro m _ k _ hmk
      rw [Function.onFun, Set.disjoint_left]
      intro z hzm hzk
      exact hmk (hzm.symm.trans hzk)
    have hsum_enn : ∑ n ∈ Finset.range M_cap, P (S n) ≤ 1 := by
      rw [← measure_biUnion_finset hS_disj hS_meas]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hsum_toReal := ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn
    rwa [ENNReal.toReal_sum (fun n _ ↦ measure_ne_top P (S n)), ENNReal.toReal_one] at hsum_toReal
  calc
    P.real (T ∩ Metric.closedBall x ε)
        ≤ P.real (⋃ n ∈ Finset.range M_cap,
            (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n})) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ (∑ n ∈ Finset.range M_cap,
          P (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n})).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ = ∑ n ∈ Finset.range M_cap,
          P.real (Metric.closedBall x ε ∩ {z : SkorokhodD01 | z.jumpCountGt ε = n}) :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ n ∈ Finset.range M_cap,
          P.real {z : SkorokhodD01 | z.jumpCountGt ε = n} * (ctilde * ε ^ (1 - α)) ^ mε :=
        Finset.sum_le_sum hterm_le
    _ = (∑ n ∈ Finset.range M_cap, P.real {z : SkorokhodD01 | z.jumpCountGt ε = n}) *
          (ctilde * ε ^ (1 - α)) ^ mε := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (ctilde * ε ^ (1 - α)) ^ mε :=
        mul_le_mul_of_nonneg_right hsum_prob (Real.rpow_nonneg hbase_pos.le _)
    _ = (ctilde * ε ^ (1 - α)) ^ mε := one_mul _

/-- Asymptotic lower bound for the $(\varepsilon, \delta)$-entropy of a finite-variation
two-sided $\alpha$-stable Lévy process ($0 < \alpha < 1$, $d_1 + d_2 > 0$, $0 < \delta < 1$). -/
theorem lower_bound_mmEntropy {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ B_minus > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      B_minus * ε ^ (-α) * |Real.log ε| ≤
        InformationTheory.mmEntropy (stableLevyLaw α d₁ d₂ a) ε δ := by
  let P := stableLevyLaw α d₁ d₂ a
  let η := (1 - δ) / 6
  have hη : 0 < η := by dsimp only [η]; linarith
  let G5 := tailIntensity α d₁ d₂ 5
  have hG5 : 0 < G5 := tailIntensity_pos hα0 hsum (by norm_num)
  let ctilde := 4 * tailIntensity α d₁ d₂ 1
  have hctilde : 0 < ctilde := mul_pos (by norm_num) (tailIntensity_pos hα0 hsum zero_lt_one)
  let B_minus := (1 / 4) * G5 * (1 - α)
  have hB_pos : 0 < B_minus := mul_pos (mul_pos (by norm_num) hG5) (sub_pos.mpr hα1)
  have hneg_log : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hG_scale : Tendsto (fun ε : ℝ ↦ tailIntensity α d₁ d₂ (5 * ε)) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun ε : ℝ ↦ (5 : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_const_mul (5 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hε ↦ mul_pos (by norm_num) hε⟩
    exact (tendsto_tailIntensity_nhdsGT_zero hα0 hsum).comp hmul
  have h_rpow_zero : Tendsto (fun ε : ℝ ↦ ctilde * ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (sub_pos.mpr hα1).le).tendsto 0
      rw [Real.zero_rpow (sub_pos.mpr hα1).ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul ctilde
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε < 1 ∧
      4 / η ≤ tailIntensity α d₁ d₂ (5 * ε) ∧
      1 / η ≤ tailIntensity α d₁ d₂ ε ∧
      ctilde * ε ^ (1 - α) ≤ 1 ∧
      Real.log ctilde ≤ (1 / 4) * (1 - α) * (-Real.log ε) ∧
      -Real.log ((1 - δ) / 2) ≤ (1 / 2) * B_minus * (-Real.log ε) := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 / η ≤ tailIntensity α d₁ d₂ (5 * ε) :=
      hG_scale (Ici_mem_atTop (4 / η))
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 / η ≤ tailIntensity α d₁ d₂ ε :=
      (tendsto_tailIntensity_nhdsGT_zero hα0 hsum) (Ici_mem_atTop (1 / η))
    have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ctilde * ε ^ (1 - α) ≤ 1 :=
      h_rpow_zero (Iic_mem_nhds zero_lt_one)
    have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.log ctilde ≤ (1 / 4) * (1 - α) * (-Real.log ε) := by
      have hdiv := hneg_log (Ici_mem_atTop (Real.log ctilde / ((1 / 4) * (1 - α))))
      filter_upwards [hdiv] with ε hε
      exact (div_le_iff₀' (by positivity : 0 < (1 / 4) * (1 - α))).mp hε
    have h6 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        -Real.log ((1 - δ) / 2) ≤ (1 / 2) * B_minus * (-Real.log ε) := by
      have hdiv := hneg_log (Ici_mem_atTop (-Real.log ((1 - δ) / 2) / ((1 / 2) * B_minus)))
      filter_upwards [hdiv] with ε hε
      exact (div_le_iff₀' (by positivity : 0 < (1 / 2) * B_minus)).mp hε
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨B_minus, hB_pos, r₀ / 2, half_pos hr₀_pos, fun ε hε_pos hε_le ↦ ?_⟩
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) r₀ ∩ Set.Ioi 0 := by
    refine ⟨?_, hε_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith
  obtain ⟨hε1, hM_large, hN_large, hc_small, hlog_c, hlog_delta⟩ := hr₀_sub hε_mem
  obtain ⟨_, hT_mass⟩ := typicalSet_measureReal_sub_ge hα0 hα1 hd₁ hd₂ hsum a hε_pos hδ1
  let T := typicalBand α d₁ d₂ (5 * ε) η ∩ typicalBand α d₁ d₂ (3 * ε) η ∩
    typicalBand α d₁ d₂ ε η
  let mε := (1 / 2) * tailIntensity α d₁ d₂ (5 * ε)
  let Mε := (ctilde * ε ^ (1 - α)) ^ mε
  have hbase_pos : 0 < ctilde * ε ^ (1 - α) := mul_pos hctilde (Real.rpow_pos_of_pos hε_pos _)
  have hMε_pos : 0 < Mε := Real.rpow_pos_of_pos hbase_pos _
  have hT_pos : 0 < P.real T - δ := lt_of_lt_of_le (by linarith) hT_mass
  have hcov_ball : ∀ x : SkorokhodD01, (T ∩ Metric.closedBall x ε).Nonempty →
      P.real (T ∩ Metric.closedBall x ε) ≤ Mε := fun x hx ↦
    typicalSet_inter_closedBall_measureReal_le hα0 hα1 hd₁ hd₂ hsum a hε_pos hM_large
      hN_large hc_small hx
  have hent_le : Real.log ((P.real T - δ) / Mε) ≤ InformationTheory.mmEntropy P ε δ :=
    InformationTheory.log_div_le_mmEntropy_of_separable hε_pos hδ0 hT_pos hMε_pos hcov_ball
  have hlog_delta_mono : Real.log (((1 - δ) / 2) / Mε) ≤ Real.log ((P.real T - δ) / Mε) :=
    Real.log_le_log (div_pos (by linarith) hMε_pos) (div_le_div_of_nonneg_right hT_mass hMε_pos.le)
  have hmε_eq : mε = (1 / 2) * G5 * ε ^ (-α) := by
    dsimp only [mε, G5]
    rw [tailIntensity_def, tailIntensity_def, Real.mul_rpow (by norm_num) hε_pos.le]
    ring
  have hmε_pos : 0 < mε := mul_pos (by norm_num) (tailIntensity_pos hα0 hsum (by positivity))
  have hlog_eval : Real.log (((1 - δ) / 2) / Mε) =
      Real.log ((1 - δ) / 2) - mε * (Real.log ctilde + (1 - α) * Real.log ε) := by
    rw [Real.log_div (by linarith) hMε_pos.ne', Real.log_rpow hbase_pos,
      Real.log_mul hctilde.ne' (Real.rpow_pos_of_pos hε_pos _).ne',
      Real.log_rpow hε_pos]
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε_pos hε1
  have habs_log : |Real.log ε| = -Real.log ε := abs_of_neg hlog_neg
  have hrpow_ge_one : 1 ≤ ε ^ (-α) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hε_pos hε1.le (by linarith : -α ≤ 0)
    simpa using h1
  have hbound1 : mε * Real.log ctilde ≤ (1 / 2) * B_minus * ε ^ (-α) * |Real.log ε| := by
    calc
      mε * Real.log ctilde ≤ mε * ((1 / 4) * (1 - α) * (-Real.log ε)) :=
          mul_le_mul_of_nonneg_left hlog_c hmε_pos.le
      _ = (1 / 2) * B_minus * ε ^ (-α) * |Real.log ε| := by
          rw [hmε_eq, habs_log]; dsimp only [B_minus]; ring
  have hbound2 : -Real.log ((1 - δ) / 2) ≤ (1 / 2) * B_minus * ε ^ (-α) * |Real.log ε| := by
    calc
      -Real.log ((1 - δ) / 2) ≤ (1 / 2) * B_minus * (-Real.log ε) := hlog_delta
      _ = (1 / 2) * B_minus * 1 * (-Real.log ε) := by ring
      _ ≤ (1 / 2) * B_minus * ε ^ (-α) * (-Real.log ε) := by
          gcongr
          linarith
      _ = (1 / 2) * B_minus * ε ^ (-α) * |Real.log ε| := by rw [habs_log]
  have hlead : mε * (1 - α) * (-Real.log ε) = 2 * B_minus * ε ^ (-α) * |Real.log ε| := by
    rw [hmε_eq, habs_log]; dsimp only [B_minus]; ring
  have hfinal_log : B_minus * ε ^ (-α) * |Real.log ε| ≤ Real.log (((1 - δ) / 2) / Mε) := by
    rw [hlog_eval]
    linarith
  exact hfinal_log.trans (hlog_delta_mono.trans hent_le)

end LowerBound

end Papers.arxiv_2605_28204

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.IncoherenceArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incoherence Area Minimization and Slice Topology

Gradient non-vanishing, boundary minimization of $\mathcal{A}(q_*^-, q_*^+)$ at $(0, q_*)$,
strict inclusions between the incoherence slices and the $v > a \kappa$ super-sonic wedge, and
equal-threshold topological comparison between $\mathsf{CH}_{\ell, 0}^\complement(q_*)$ and
$\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».hasDerivAt_totalIncoherenceArea_left`,
  `hasDerivAt_totalIncoherenceArea_right`, `areaConst2_mul_deriv_areaShapeA_mul_lt`,
  `totalIncoherenceArea_grad_ne_zero`, `strictMonoOn_totalIncoherenceArea_left`,
  `totalIncoherenceArea_left_unique_min`, `strictMonoOn_totalIncoherenceArea_right`,
  `totalIncoherenceArea_right_unique_min`, `totalIncoherenceArea_global_unique_min`: partial
  derivatives, non-vanishing gradient, and unique global boundary minimizer $(0, q_*)$.
* `Papers.«arxiv-2610.18242».incoherenceLeftOne_ssubset_incoherenceLeftZero`,
  `incoherenceLeftZero_ssubset_superKappa`, `incoherenceLeftZero_eq_union_top`,
  `incoherenceLeftZero_sdiff_incoherenceLeftOne_witness`,
  `volume_incoherenceLeftZero_sdiff_incoherenceLeftOne`,
  `closure_incoherenceLeftOne_eq_closure_incoherenceLeftZero`,
  `interior_incoherenceLeftZero_eq_incoherenceLeftOne`: strict inclusions and equal-threshold
  top-boundary analysis.

## Source correspondence

* `arXiv:2610.18242v1`, Section 5 (`\label{s:main}`): Remark 5.5 (L1748–1766) and Remark 5.6
  (L1767–1773).

## Formalization notes

* At equal thresholds $q_*^- = q_*^+ = q_* > 0$, $\mathsf{CH}_{\ell, 0}^\complement(q_*)$ and
  $\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$ share the same closure, interior, and
  two-dimensional Lebesgue measure, while differing on the measure-zero upper horizontal segment
  $\{(\rho, q_*) : 0 < \rho < \rho_{*a0}^+\}$, witnessed by
  `incoherenceLeftZero_sdiff_incoherenceLeftOne_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

/-! ### Gradient and boundary minimization of $\mathcal{A}(q_*^-, q_*^+)$ -/

/-- Partial derivative of the total incoherence area $\mathcal{A}(q_*^-, q_*^+)$ with respect to
$q_*^-$. -/
theorem hasDerivAt_totalIncoherenceArea_left {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : qStarMinus ∈ Icc 0 qStarPlus) (hqp : 0 < qStarPlus) :
    HasDerivAt (fun q ↦ totalIncoherenceArea a q qStarPlus)
      ((areaConst2 / a) * deriv areaShapeA (qStarMinus / qStarPlus) * qStarPlus) qStarMinus := by
  have hz : qStarMinus / qStarPlus ∈ Icc 0 1 :=
    ⟨div_nonneg hqm.1 hqp.le, (div_le_one hqp).mpr hqm.2⟩
  have hA := (hasDerivAt_areaShapeA hz).comp qStarMinus
    ((hasDerivAt_id qStarMinus).div_const qStarPlus)
  have htot := (hasDerivAt_const qStarMinus ((areaConst1 / a) * qStarPlus ^ 2)).add
    ((hA.const_mul (areaConst2 / a)).mul_const (qStarPlus ^ 2))
  have hEq : (fun q ↦ totalIncoherenceArea a q qStarPlus) =
      fun q ↦ (areaConst1 / a) * qStarPlus ^ 2 +
        (areaConst2 / a) * areaShapeA (q / qStarPlus) * qStarPlus ^ 2 := by
    ext q; exact totalIncoherenceArea_def a q qStarPlus
  rw [hEq]; refine htot.congr_deriv ?_
  rw [deriv_areaShapeA hz]; field_simp [hqp.ne', ha.ne']; ring

/-- Partial derivative of the total incoherence area $\mathcal{A}(q_*^-, q_*^+)$ with respect to
$q_*^+$. -/
theorem hasDerivAt_totalIncoherenceArea_right {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 ≤ qStarMinus) (hle : qStarMinus ≤ qStarPlus) (hqp : 0 < qStarPlus) :
    HasDerivAt (fun q ↦ totalIncoherenceArea a qStarMinus q)
      ((2 * areaConst1 * qStarPlus -
        areaConst2 * deriv areaShapeA (qStarMinus / qStarPlus) * qStarMinus +
        2 * areaConst2 * areaShapeA (qStarMinus / qStarPlus) * qStarPlus) / a) qStarPlus := by
  have hz : qStarMinus / qStarPlus ∈ Icc 0 1 :=
    ⟨div_nonneg hqm hqp.le, (div_le_one hqp).mpr hle⟩
  have hdiv : HasDerivAt (fun q : ℝ ↦ qStarMinus / q) (-qStarMinus / qStarPlus ^ 2) qStarPlus := by
    convert (hasDerivAt_inv hqp.ne').const_mul qStarMinus using 1
    · ext q; ring
    · ring
  have h1 := ((hasDerivAt_id qStarPlus).pow 2).const_mul (areaConst1 / a)
  have h2 := (((hasDerivAt_areaShapeA hz).comp qStarPlus hdiv).const_mul (areaConst2 / a)).mul
    ((hasDerivAt_id qStarPlus).pow 2)
  have hEq : (fun q ↦ totalIncoherenceArea a qStarMinus q) =
      fun q ↦ (areaConst1 / a) * q ^ 2 +
        (areaConst2 / a) * areaShapeA (qStarMinus / q) * q ^ 2 := by
    ext q; exact totalIncoherenceArea_def a qStarMinus q
  rw [hEq]; refine (h1.add h2).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, mul_one]
  rw [deriv_areaShapeA hz]; field_simp [hqp.ne', ha.ne']; ring

/-- Key slope inequality $C_2 A'(z) z < 2 C_1 + 2 C_2 A(z)$ for all $z \in [0, 1]$. -/
theorem areaConst2_mul_deriv_areaShapeA_mul_lt {z : ℝ} (hz : z ∈ Icc 0 1) :
    areaConst2 * deriv areaShapeA z * z < 2 * areaConst1 + 2 * areaConst2 * areaShapeA z := by
  set s := areaAuxS z
  set s₁ := areaAuxS 1
  have hs_nn : 0 ≤ s := (areaAuxS_mem_Ico hz).1
  have hs₁_pos : 0 < s₁ := areaAuxS_pos ⟨zero_lt_one, le_rfl⟩
  have hs_le : s ≤ s₁ := by
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · exact le_rfl
    · exact (areaAuxS_strictMonoOn hz ⟨zero_le_one, le_rfl⟩ hlt).le
  have h28 : 28 * s₁ ^ 2 < 5 := by
    set r₁ := (4 / 3 : ℝ) * s₁ ^ 2
    have hr₁_lt3 : r₁ < 1 / 3 := by
      have hs₁_lt := (areaAuxS_mem_Ico ⟨zero_le_one, le_rfl⟩).2
      have : s₁ ^ 2 < 1 / 4 := by have := sq_lt_sq' (by linarith [hs₁_pos]) hs₁_lt; linarith
      dsimp only [r₁]; linarith
    have hsr₁ : shockReduced r₁ < shockReduced (5 / 21) := by
      rw [shockReduced_root_eq ⟨zero_le_one, le_rfl⟩, shockReduced_def]
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : (1 / Real.exp 1) ^ 2 < (Real.sqrt (5 / 21) * (1 - 5 / 21)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (5 / 21)]
    have hr₁_lt : r₁ < 5 / 21 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at hsr₁; exact lt_irrefl _ hsr₁
      · exact lt_irrefl _ (lt_trans hsr₁ (shockReduced_strictMonoOn
          ⟨by norm_num, by norm_num⟩ ⟨by positivity, hr₁_lt3.le⟩ hgt))
    dsimp only [r₁] at hr₁_lt; linarith
  have hdiff_z : deriv areaShapeA z * z - 2 * areaShapeA z =
      (2 / Real.sqrt 3) * s ^ 3 * (5 + 4 * s ^ 2) := by
    rw [deriv_areaShapeA hz, areaShapeA_eq_poly hz]
    have hcub := areaAuxS_cubic_identity hz
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [(Real.exp_pos 1).ne'] at hcub ⊢; nlinarith [hsq3]
  have hmono : (2 / Real.sqrt 3) * s ^ 3 * (5 + 4 * s ^ 2) ≤
      (2 / Real.sqrt 3) * s₁ ^ 3 * (5 + 4 * s₁ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hs_le 3) (by positivity))
      (by linarith [pow_le_pow_left₀ hs_nn hs_le 2]) (by positivity) (by positivity)
  have hgap : (2 / Real.sqrt 3) * s₁ ^ 3 * (5 + 4 * s₁ ^ 2) < 2 * areaShapeA 1 := by
    rw [areaShapeA_eq_poly ⟨zero_le_one, le_rfl⟩]
    have hpos : 0 < (2 / Real.sqrt 3) * s₁ ^ 3 := by positivity
    nlinarith
  rw [areaConst1_eq]; have hc2 : 0 < areaConst2 := areaConst2_pos; nlinarith

/-- The gradient of $\mathcal{A}$ never vanishes in $(0, q_*) \times (q_*, +\infty)$. -/
theorem totalIncoherenceArea_grad_ne_zero {a qStar qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hm : qStarMinus ∈ Ioo 0 qStar) (hp : qStarPlus ∈ Ioi qStar) :
    deriv (fun q ↦ totalIncoherenceArea a q qStarPlus) qStarMinus ≠ 0 ∧
      deriv (fun q ↦ totalIncoherenceArea a qStarMinus q) qStarPlus ≠ 0 := by
  have hqp : 0 < qStarPlus := lt_trans hq hp
  have hlt : qStarMinus < qStarPlus := lt_trans hm.2 hp
  have hz : qStarMinus / qStarPlus ∈ Ioc 0 1 := ⟨div_pos hm.1 hqp, (div_le_one hqp).mpr hlt.le⟩
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_totalIncoherenceArea_left ha ⟨hm.1.le, hlt.le⟩ hqp).deriv,
      deriv_areaShapeA ⟨hz.1.le, hz.2⟩]
    have hs := areaAuxS_pos hz; have hc2 := areaConst2_pos; positivity
  · rw [(hasDerivAt_totalIncoherenceArea_right ha hm.1.le hlt.le hqp).deriv]
    have hmul :=
      mul_lt_mul_of_pos_right (areaConst2_mul_deriv_areaShapeA_mul_lt ⟨hz.1.le, hz.2⟩) hqp
    have hqm_eq : areaConst2 * deriv areaShapeA (qStarMinus / qStarPlus) * qStarMinus =
        areaConst2 * deriv areaShapeA (qStarMinus / qStarPlus) *
          (qStarMinus / qStarPlus) * qStarPlus := by
      rw [mul_assoc (areaConst2 * deriv areaShapeA (qStarMinus / qStarPlus)),
        div_mul_cancel₀ qStarMinus hqp.ne']
    exact (div_pos (by linarith) ha).ne'

/-- For fixed $q_*^+ \ge q_* > 0$, $q \mapsto \mathcal{A}(q, q_*^+)$ is strictly increasing on
$[0, q_*]$. -/
theorem strictMonoOn_totalIncoherenceArea_left {a qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hle : qStar ≤ qStarPlus) :
    StrictMonoOn (fun q ↦ totalIncoherenceArea a q qStarPlus) (Icc 0 qStar) := by
  have hqp : 0 < qStarPlus := lt_of_lt_of_le hq hle
  intro x hx y hy hxy
  change totalIncoherenceArea a x qStarPlus < totalIncoherenceArea a y qStarPlus
  rw [totalIncoherenceArea_def, totalIncoherenceArea_def]
  have hlt := areaShapeA_strictMonoOn
    ⟨div_nonneg hx.1 hqp.le, (div_le_one hqp).mpr (le_trans hx.2 hle)⟩
    ⟨div_nonneg hy.1 hqp.le, (div_le_one hqp).mpr (le_trans hy.2 hle)⟩
    (div_lt_div_of_pos_right hxy hqp)
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hlt (div_pos areaConst2_pos ha)) (sq_pos_of_pos hqp)) _

/-- For fixed $q_*^+ \ge q_* > 0$, $q \mapsto \mathcal{A}(q, q_*^+)$ on $[0, q_*]$ is uniquely
minimized at $q = 0$. -/
theorem totalIncoherenceArea_left_unique_min {a qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hle : qStar ≤ qStarPlus) {q : ℝ} (hq_mem : q ∈ Icc 0 qStar) :
    totalIncoherenceArea a 0 qStarPlus ≤ totalIncoherenceArea a q qStarPlus ∧
      (totalIncoherenceArea a q qStarPlus = totalIncoherenceArea a 0 qStarPlus ↔ q = 0) := by
  have hmono := strictMonoOn_totalIncoherenceArea_left ha hq hle
  rcases eq_or_lt_of_le hq_mem.1 with rfl | hpos
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · exact ⟨(hmono ⟨le_rfl, hq.le⟩ hq_mem hpos).le,
      ⟨fun heq ↦ by linarith [hmono ⟨le_rfl, hq.le⟩ hq_mem hpos], fun h ↦ by rw [h]⟩⟩

/-- For fixed $q_*^- \in [0, q_*]$ with $q_* > 0$, $q \mapsto \mathcal{A}(q_*^-, q)$ is strictly
increasing on $[q_*, +\infty)$. -/
theorem strictMonoOn_totalIncoherenceArea_right {a qStar qStarMinus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hm : qStarMinus ∈ Icc 0 qStar) :
    StrictMonoOn (fun q ↦ totalIncoherenceArea a qStarMinus q) (Ici qStar) := by
  have hcont : ContinuousOn (fun q ↦ totalIncoherenceArea a qStarMinus q) (Ici qStar) := by
    refine ContinuousOn.congr ?_ fun q _ ↦ totalIncoherenceArea_def a qStarMinus q
    have hcontA : ContinuousOn (fun q ↦ areaShapeA (qStarMinus / q)) (Ici qStar) :=
      contDiffOn_areaShapeA.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun q hq_mem ↦ (lt_of_lt_of_le hq hq_mem).ne')
        fun q hq_mem ↦ ⟨div_nonneg hm.1 (lt_of_lt_of_le hq hq_mem).le,
          (div_le_one (lt_of_lt_of_le hq hq_mem)).mpr (le_trans hm.2 hq_mem)⟩
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).add
      ((continuousOn_const.mul hcontA).mul (continuousOn_id.pow 2))
  apply strictMonoOn_of_deriv_pos (convex_Ici qStar) hcont
  intro q hq_int; rw [interior_Ici] at hq_int
  have hq_pos : 0 < q := lt_trans hq hq_int
  have hle : qStarMinus ≤ q := le_trans hm.2 hq_int.le
  rw [(hasDerivAt_totalIncoherenceArea_right ha hm.1 hle hq_pos).deriv]
  have hmul := mul_lt_mul_of_pos_right (areaConst2_mul_deriv_areaShapeA_mul_lt
    ⟨div_nonneg hm.1 hq_pos.le, (div_le_one hq_pos).mpr hle⟩) hq_pos
  have hqm_eq : areaConst2 * deriv areaShapeA (qStarMinus / q) * qStarMinus =
      areaConst2 * deriv areaShapeA (qStarMinus / q) * (qStarMinus / q) * q := by
    rw [mul_assoc (areaConst2 * deriv areaShapeA (qStarMinus / q)),
      div_mul_cancel₀ qStarMinus hq_pos.ne']
  exact div_pos (by linarith) ha

/-- For fixed $q_*^- \in [0, q_*]$ with $q_* > 0$, $q \mapsto \mathcal{A}(q_*^-, q)$ on
$[q_*, +\infty)$ is uniquely minimized at $q = q_*$. -/
theorem totalIncoherenceArea_right_unique_min {a qStar qStarMinus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hm : qStarMinus ∈ Icc 0 qStar) {q : ℝ} (hq_mem : q ∈ Ici qStar) :
    totalIncoherenceArea a qStarMinus qStar ≤ totalIncoherenceArea a qStarMinus q ∧
      (totalIncoherenceArea a qStarMinus q = totalIncoherenceArea a qStarMinus qStar ↔
        q = qStar) := by
  have hmono := strictMonoOn_totalIncoherenceArea_right ha hq hm
  rcases eq_or_lt_of_le hq_mem with rfl | hgt
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · exact ⟨(hmono le_rfl hq_mem hgt).le,
      ⟨fun heq ↦ by linarith [hmono le_rfl hq_mem hgt], fun h ↦ by rw [h]⟩⟩

/-- Over all $(q_*^-, q_*^+) \in [0, q_*] \times [q_*, +\infty)$, the pair $(0, q_*)$ is the
unique global minimizer of $\mathcal{A}$. -/
theorem totalIncoherenceArea_global_unique_min {a qStar : ℝ} (ha : 0 < a) (hq : 0 < qStar)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 qStar ×ˢ Ici qStar) :
    totalIncoherenceArea a 0 qStar ≤ totalIncoherenceArea a p.1 p.2 ∧
      (totalIncoherenceArea a p.1 p.2 = totalIncoherenceArea a 0 qStar ↔ p = (0, qStar)) := by
  have h1 := totalIncoherenceArea_left_unique_min ha hq hp.2 hp.1
  have h2 := totalIncoherenceArea_right_unique_min ha hq ⟨le_rfl, hq.le⟩ hp.2
  refine ⟨le_trans h2.1 h1.1, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  exact Prod.ext (h1.2.mp (le_antisymm (by linarith [h2.1]) h1.1))
    (h2.2.mp (le_antisymm (by linarith [h1.1]) h2.1))

/-! ### Set inclusions and equal-threshold degeneracy -/

private lemma uStarA0PlusRho_eq_mul_rhoZero {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarA0PlusRho a qStarPlus = (Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS 1 ^ 2) := by
  rw [uStarA0PlusRho_eq ha hq, kappaConst_def]
  have hs1 : areaAuxS 1 ≠ 0 := (areaAuxS_pos ⟨zero_lt_one, le_rfl⟩).ne'
  field_simp [(Real.exp_pos 1).ne', ha.ne']

private lemma backwardLaxCurve_uStarZeroPlus_lt_qStarPlus {a qStarPlus ρ : ℝ}
    (ha : 0 < a) (hq : 0 < qStarPlus) (hρ : 0 < ρ) (hlt : ρ < uStarA0PlusRho a qStarPlus) :
    backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ < qStarPlus := by
  set ρ₀ := Real.exp 1 * qStarPlus / a
  have hρ₀ : 0 < ρ₀ := by positivity
  have hu0 : uStarZeroPlus a qStarPlus = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hq]) (by rw [uStarZeroPlus_snd])
  have hs := areaAuxS_mem_Ico ⟨zero_le_one, le_rfl⟩
  have hr₁_lt3 : (4 / 3 : ℝ) * areaAuxS 1 ^ 2 < 1 / 3 := by
    have := sq_lt_sq' (by linarith [hs.1]) hs.2; linarith
  have hR_eq := uStarA0PlusRho_eq_mul_rhoZero ha hq
  have hρ_lt : ρ < ρ₀ := by rw [hR_eq] at hlt; nlinarith
  rw [hu0, backwardLaxCurve_uStarZeroPlus_eq_reduced hρ₀ hρ hρ_lt]
  have hr_lt : ρ / ρ₀ < (4 / 3) * areaAuxS 1 ^ 2 :=
    (div_lt_iff₀ hρ₀).mpr (by rw [hR_eq] at hlt; linarith)
  have hmono := shockReduced_strictMonoOn ⟨(div_pos hρ hρ₀).le, by linarith⟩
    ⟨by positivity, hr₁_lt3.le⟩ hr_lt
  rw [shockReduced_root_eq ⟨zero_le_one, le_rfl⟩] at hmono
  have hmul := mul_lt_mul_of_pos_left hmono (by positivity : 0 < a * ρ₀)
  have hrhs : a * ρ₀ * (1 / Real.exp 1) = qStarPlus := by
    dsimp [ρ₀]; field_simp [ha.ne', (Real.exp_pos 1).ne']
  linarith

/-- Strict inclusion $\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+) \subset
\mathsf{CH}_{\ell, 0}^\complement(q_*^+)$ for $0 < q_*^- < q_*^+$. -/
theorem incoherenceLeftOne_ssubset_incoherenceLeftZero {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hlt : qStarMinus < qStarPlus) :
    incoherenceLeftOne a qStarMinus qStarPlus ⊂ incoherenceLeftZero a qStarPlus := by
  have hqp : 0 < qStarPlus := lt_trans hqm hlt
  have hρ_lt := uStarA0MinusRho_lt_uStarA0PlusRho ha hqm hlt
  refine ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_incoherenceLeftOne_iff] at hu; rw [mem_incoherenceLeftZero_iff]
    exact ⟨hu.1, lt_trans hu.2.1 hρ_lt, hu.2.2.1, (lt_trans hu.2.2.2 hlt).le⟩
  · have hR_pos : 0 < uStarA0PlusRho a qStarPlus := by
      rw [uStarA0PlusRho_eq ha hqp]
      exact div_pos hqp (mul_pos ha (lt_trans zero_lt_one kappaConst_gt_one))
    have hw0 : (uStarA0PlusRho a qStarPlus / 2, qStarPlus) ∈ incoherenceLeftZero a qStarPlus :=
      (mem_incoherenceLeftZero_iff _ _ _).mpr ⟨by linarith, by linarith,
        backwardLaxCurve_uStarZeroPlus_lt_qStarPlus ha hqp (by linarith) (by linarith), le_rfl⟩
    rw [← heq, mem_incoherenceLeftOne_iff] at hw0; linarith [hw0.2.2.2]

/-- Strict inclusion $\mathsf{CH}_{\ell, 0}^\complement(q_*^+) \subset
\{(\rho, q) \in \Omega : v(\rho, q) > a \kappa,\ q \le q_*^+\}$. -/
theorem incoherenceLeftZero_ssubset_superKappa {a qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStarPlus) :
    incoherenceLeftZero a qStarPlus ⊂
      {u ∈ stateDomain | a * kappaConst < velocity u ∧ u.2 ≤ qStarPlus} := by
  set ρ₀ := Real.exp 1 * qStarPlus / a
  have hρ₀ : 0 < ρ₀ := by positivity
  have hu0 : uStarZeroPlus a qStarPlus = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hq]) (by rw [uStarZeroPlus_snd])
  have hR_pos : 0 < uStarA0PlusRho a qStarPlus := by
    rw [uStarA0PlusRho_eq ha hq]
    exact div_pos hq (mul_pos ha (lt_trans zero_lt_one kappaConst_gt_one))
  have hR_lt : uStarA0PlusRho a qStarPlus < ρ₀ := by
    rw [uStarA0PlusRho_eq_mul_rhoZero ha hq]
    have hs := areaAuxS_mem_Ico ⟨zero_le_one, le_rfl⟩
    exact (mul_lt_iff_lt_one_right hρ₀).mpr
      (by have := sq_lt_sq' (by linarith [hs.1]) hs.2; linarith)
  have hvel_gt : ∀ ρ : ℝ, 0 < ρ → ρ < uStarA0PlusRho a qStarPlus →
      a * kappaConst < backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ / ρ := fun ρ hρ hρ_lt ↦ by
    have hak : a * kappaConst =
        backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) (uStarA0PlusRho a qStarPlus) /
          uStarA0PlusRho a qStarPlus := by
      rw [(uStarA0PlusRho_isLeast ha hq).1.2, ← velocity_uStarA0Plus ha hq, velocity_def,
        uStarA0Plus_fst, uStarA0Plus_snd]
    rw [hak, hu0, backwardLaxCurve_one, backwardLaxCurve_one,
      ite_eq_left hR_lt, ite_eq_left (lt_trans hρ_lt hR_lt), shockCurve_def, shockCurve_def]
    simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul]
    rw [neg_div, mul_div_cancel_right₀ _ hR_pos.ne', neg_div, mul_div_cancel_right₀ _ hρ.ne']
    nlinarith [Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hρ_lt hρ₀),
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hρ₀ hρ hρ_lt)]
  refine ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_incoherenceLeftZero_iff] at hu
    exact ⟨mem_stateDomain_iff.mpr hu.1, velocity_def u ▸
      lt_trans (hvel_gt u.1 hu.1 hu.2.1) (div_lt_div_of_pos_right hu.2.2.1 hu.1), hu.2.2.2⟩
  · set ρ := uStarA0PlusRho a qStarPlus / 2
    set q := backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ
    have hw : (ρ, q) ∈ {u ∈ stateDomain | a * kappaConst < velocity u ∧ u.2 ≤ qStarPlus} :=
      ⟨mem_stateDomain_iff.mpr (half_pos hR_pos), velocity_mk ρ q ▸
        hvel_gt ρ (half_pos hR_pos) (half_lt_self hR_pos),
        (backwardLaxCurve_uStarZeroPlus_lt_qStarPlus ha hq (half_pos hR_pos)
          (half_lt_self hR_pos)).le⟩
    rw [← heq, mem_incoherenceLeftZero_iff] at hw; exact lt_irrefl q hw.2.2.1

/-- At equal thresholds $q_*^- = q_*^+ = q_* > 0$, $\mathsf{CH}_{\ell, 0}^\complement(q_*)$ is the
union of $\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$ and $(0, \rho_{*a0}^+) \times \{q_*\}$. -/
theorem incoherenceLeftZero_eq_union_top {a qStar : ℝ} (ha : 0 < a) (hq : 0 < qStar) :
    incoherenceLeftZero a qStar = incoherenceLeftOne a qStar qStar ∪
      {u : ℝ × ℝ | u.1 ∈ Ioo 0 (uStarA0PlusRho a qStar) ∧ u.2 = qStar} := by
  have hrho_eq : uStarA0MinusRho a qStar qStar = uStarA0PlusRho a qStar := by
    rw [uStarA0MinusRho_def, uStarA0PlusRho_def]
  ext u
  simp only [mem_incoherenceLeftZero_iff, mem_union, mem_incoherenceLeftOne_iff, mem_ofPred_eq,
    mem_Ioo, hrho_eq]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le h4 with rfl | hlt
    · exact Or.inr ⟨⟨h1, h2⟩, rfl⟩
    · exact Or.inl ⟨h1, h2, h3, hlt⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2⟩, rfl⟩)
    · exact ⟨h1, h2, h3, h4.le⟩
    · exact ⟨h1, h2, backwardLaxCurve_uStarZeroPlus_lt_qStarPlus ha hq h1 h2, le_rfl⟩

/-- Explicit witness that $(\rho_{*a0}^+ / 2, q_*)$ belongs to
$\mathsf{CH}_{\ell, 0}^\complement(q_*) \setminus \mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$. -/
theorem incoherenceLeftZero_sdiff_incoherenceLeftOne_witness {a qStar : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) :
    (uStarA0PlusRho a qStar / 2, qStar) ∈
      incoherenceLeftZero a qStar \ incoherenceLeftOne a qStar qStar := by
  have hR_pos : 0 < uStarA0PlusRho a qStar :=
    (uStarA0PlusRho_eq ha hq).symm ▸
      div_pos hq (mul_pos ha (lt_trans zero_lt_one kappaConst_gt_one))
  refine ⟨?_, fun h ↦ lt_irrefl _ ((mem_incoherenceLeftOne_iff _ _ _ _).mp h).2.2.2⟩
  rw [incoherenceLeftZero_eq_union_top ha hq]; exact Or.inr ⟨⟨by linarith, by linarith⟩, rfl⟩

/-- The set difference $\mathsf{CH}_{\ell, 0}^\complement(q_*) \setminus
\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$ has two-dimensional Lebesgue measure zero. -/
theorem volume_incoherenceLeftZero_sdiff_incoherenceLeftOne {a qStar : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) :
    volume (incoherenceLeftZero a qStar \ incoherenceLeftOne a qStar qStar) = 0 := by
  refine measure_mono_null (s := incoherenceLeftZero a qStar \ incoherenceLeftOne a qStar qStar)
    (t := Ioo 0 (uStarA0PlusRho a qStar) ×ˢ ({qStar} : Set ℝ)) (fun u ⟨hu0, hu1⟩ ↦ ?_) ?_
  · rw [incoherenceLeftZero_eq_union_top ha hq] at hu0
    exact hu0.elim (fun h ↦ (hu1 h).elim) fun h ↦ ⟨h.1, mem_singleton_iff.mpr h.2⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- At equal thresholds $q_*^- = q_*^+ = q_* > 0$, $\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$
and $\mathsf{CH}_{\ell, 0}^\complement(q_*)$ have the same topological closure. -/
theorem closure_incoherenceLeftOne_eq_closure_incoherenceLeftZero {a qStar : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) :
    closure (incoherenceLeftOne a qStar qStar) = closure (incoherenceLeftZero a qStar) := by
  have hsub : incoherenceLeftOne a qStar qStar ⊆ incoherenceLeftZero a qStar := by
    rw [incoherenceLeftZero_eq_union_top ha hq]; exact subset_union_left
  refine subset_antisymm (closure_mono hsub) (closure_minimal (fun u hu ↦ ?_) isClosed_closure)
  rw [incoherenceLeftZero_eq_union_top ha hq] at hu
  rcases hu with h1 | ⟨⟨hρ1, hρ2⟩, hq_eq⟩
  · exact subset_closure h1
  · have hbl := backwardLaxCurve_uStarZeroPlus_lt_qStarPlus ha hq hρ1 hρ2
    let f : ℕ → ℝ × ℝ := fun n ↦
      (u.1, qStar - (qStar - backwardLaxCurve a 1 (uStarZeroPlus a qStar) u.1) / ((n : ℝ) + 2))
    have hmem : ∀ n : ℕ, f n ∈ incoherenceLeftOne a qStar qStar := fun n ↦ by
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hden1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfrac_pos := div_pos (sub_pos.mpr hbl) hden
      have hfrac_lt := (div_lt_iff₀ hden).mpr
        (by nlinarith : qStar - backwardLaxCurve a 1 (uStarZeroPlus a qStar) u.1 <
          (qStar - backwardLaxCurve a 1 (uStarZeroPlus a qStar) u.1) * ((n : ℝ) + 2))
      rw [mem_incoherenceLeftOne_iff, show uStarA0MinusRho a qStar qStar =
        uStarA0PlusRho a qStar by rw [uStarA0MinusRho_def, uStarA0PlusRho_def]]
      exact ⟨hρ1, hρ2, by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩
    have htend : Tendsto f atTop (𝓝 u) := by
      rw [show u = (u.1, qStar) from Prod.ext rfl hq_eq]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u.1) atTop (𝓝 u.1)).prodMk_nhds (by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- At equal thresholds $q_*^- = q_*^+ = q_* > 0$, the topological interior of
$\mathsf{CH}_{\ell, 0}^\complement(q_*)$ equals $\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$. -/
theorem interior_incoherenceLeftZero_eq_incoherenceLeftOne {a qStar : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) :
    interior (incoherenceLeftZero a qStar) = incoherenceLeftOne a qStar qStar := by
  set ρ₀ := Real.exp 1 * qStar / a
  have hρ₀ : 0 < ρ₀ := by positivity
  have hu0 : uStarZeroPlus a qStar = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hq]) (by rw [uStarZeroPlus_snd])
  have hR_lt : uStarA0PlusRho a qStar < ρ₀ := by
    rw [uStarA0PlusRho_eq_mul_rhoZero ha hq]
    have hs := areaAuxS_mem_Ico ⟨zero_le_one, le_rfl⟩
    exact (mul_lt_iff_lt_one_right hρ₀).mpr
      (by have := sq_lt_sq' (by linarith [hs.1]) hs.2; linarith)
  have hopen : IsOpen (incoherenceLeftOne a qStar qStar) := by
    have hEq : incoherenceLeftOne a qStar qStar =
        {u : ℝ × ℝ | 0 < u.1} ∩ {u : ℝ × ℝ | u.1 < uStarA0PlusRho a qStar} ∩
          {u : ℝ × ℝ | shockCurveZero a ρ₀ u.1 < u.2} ∩ {u : ℝ × ℝ | u.2 < qStar} := by
      ext u
      simp only [mem_incoherenceLeftOne_iff, mem_inter_iff, mem_ofPred_eq,
        show uStarA0MinusRho a qStar qStar = uStarA0PlusRho a qStar by
          rw [uStarA0MinusRho_def, uStarA0PlusRho_def]]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
      · rwa [hu0, backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero hρ₀ h1 (lt_trans h2 hR_lt)] at h3
      · rwa [hu0, backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero hρ₀ h1 (lt_trans h2 hR_lt)]
    rw [hEq]
    exact (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt ((continuous_shockCurveZero a ρ₀).comp continuous_fst) continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)
  have hsub : incoherenceLeftOne a qStar qStar ⊆ incoherenceLeftZero a qStar := by
    rw [incoherenceLeftZero_eq_union_top ha hq]; exact subset_union_left
  refine subset_antisymm (fun u hu ↦ ?_) (interior_maximal hsub hopen)
  rcases (incoherenceLeftZero_eq_union_top ha hq ▸ interior_subset hu) with h1 | ⟨_, hq_eq⟩
  · exact h1
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    have hpt : (u.1, u.2 + ε / 2) ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have hmem := (mem_incoherenceLeftZero_iff _ _ _).mp (hball hpt); linarith [hmem.2.2.2]

end Papers.arxiv_2610_18242

end

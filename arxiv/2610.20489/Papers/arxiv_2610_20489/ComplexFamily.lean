module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.Basic
public import Papers.arxiv_2610_20489.ConeGeometry

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Complex Deformations of Lipschitz Graphs and $L^2$ Bounds for $r_\lambda$

This module formalizes Section 4 (and the setup in Section 1, lines 460–509) of Hernández, Mateu,
and Prat (`arXiv:2610.20489v3`):

* The distance $d_\lambda = \mathrm{dist}(\lambda, [-1, 1])$ for
  $\lambda \in \mathbb{C} \setminus [-1, 1]$, its positivity, lower bounds
  $d_\lambda \ge \|\lambda\| - 1$ and $d_\lambda \ge |\mathrm{Im}\,\lambda|$, and
  symmetries $d_{\bar\lambda} = d_{-\bar\lambda} = d_\lambda$.
* The complex deformed curve $\gamma_\lambda(x) = \lambda x - A(x)$, the Cauchy kernel
  $K_\lambda(x, y) = (\gamma_\lambda(x) - \gamma_\lambda(y))^{-1}$, the pointwise kernel estimate
  $\|K_\lambda(x, y)\| \le (d_\lambda |x - y|)^{-1}$ (Eq. 4.1, `eq:boundK`), and the bilinear form
  $r_\lambda(f, g)$.
* **Proposition 7** (`prop:rlambda`): for every $\lambda \in \mathbb{C} \setminus [-1, 1]$ and
  $f, g \in C_c^\infty(\mathbb{R})$,
  $$\|r_\lambda(f, g)\| \le \frac{C_{M(\lambda)}}{d_\lambda} \|f\|_2 \|g\|_2,
  \qquad M(\lambda) = \tan\frac{\omega(\lambda)}{2}.$$
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_20489

/-! ### 1. Distance to $[-1, 1]$ and Slope Bound $M(\lambda)$ -/

/-- Distance $d_\lambda = \mathrm{dist}(\lambda, [-1, 1])$ (Section 1, line 508;
Section 4, line 626). -/
@[expose] noncomputable def unitSegmentDist (lam : ℂ) : ℝ :=
  Metric.infDist lam realUnitSegment

theorem unitSegmentDist_def (lam : ℂ) :
    unitSegmentDist lam = Metric.infDist lam realUnitSegment := rfl

/-- Rotated Lipschitz slope bound $M(\lambda) = \tan(\omega(\lambda) / 2)$ (Section 1, line 497). -/
@[expose] noncomputable def graphLipBound (lam : ℂ) : ℝ :=
  Real.tan (visualAngle lam / 2)

theorem graphLipBound_def (lam : ℂ) :
    graphLipBound lam = Real.tan (visualAngle lam / 2) := rfl

theorem graphLipBound_nonneg {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    0 ≤ graphLipBound lam :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (by linarith [visualAngle_nonneg lam]) (by linarith [visualAngle_lt_pi hlam])

/-- Compactness and nonemptiness of `realUnitSegment`. -/
theorem isCompact_realUnitSegment : IsCompact realUnitSegment :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem nonempty_realUnitSegment : realUnitSegment.Nonempty :=
  ⟨0, 0, ⟨by norm_num, zero_le_one⟩, Complex.ofReal_zero⟩

/-- For $\lambda \in \mathbb{C} \setminus [-1, 1]$, $d_\lambda > 0$. -/
theorem unitSegmentDist_pos {lam : ℂ} (hlam : lam ∉ realUnitSegment) :
    0 < unitSegmentDist lam := by
  rw [unitSegmentDist, ← isCompact_realUnitSegment.isClosed.notMem_iff_infDist_pos
    nonempty_realUnitSegment]
  exact hlam

/-- For every $a \in [-1, 1]$, $d_\lambda \le \|\lambda - a\|$. -/
theorem unitSegmentDist_le_norm_sub {lam : ℂ} {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    unitSegmentDist lam ≤ ‖lam - (a : ℂ)‖ := by
  rw [unitSegmentDist, ← Complex.dist_eq]
  exact Metric.infDist_le_dist_of_mem ⟨a, ha, rfl⟩

/-- Lower bound $d_\lambda \ge \|\lambda\| - 1$ (Section 5, line 818). -/
theorem norm_sub_one_le_unitSegmentDist (lam : ℂ) :
    ‖lam‖ - 1 ≤ unitSegmentDist lam := by
  have : Nonempty realUnitSegment := nonempty_realUnitSegment.to_subtype
  rw [unitSegmentDist, Metric.infDist_eq_iInf]
  refine le_ciInf fun z ↦ ?_
  rcases z with ⟨_, a, ha, rfl⟩
  rw [Complex.dist_eq]
  have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ha
  linarith [norm_sub_norm_le lam (a : ℂ)]

/-- Lower bound $d_\lambda \ge |\mathrm{Im}\,\lambda|$ (Section 5, line 823). -/
theorem abs_im_le_unitSegmentDist (lam : ℂ) :
    |lam.im| ≤ unitSegmentDist lam := by
  have : Nonempty realUnitSegment := nonempty_realUnitSegment.to_subtype
  rw [unitSegmentDist, Metric.infDist_eq_iInf]
  refine le_ciInf fun z ↦ ?_
  rcases z with ⟨_, a, _, rfl⟩
  rw [Complex.dist_eq]
  have him : |lam.im| = |(lam - (a : ℂ)).im| := by simp
  rw [him]
  exact Complex.abs_im_le_norm _

/-- Symmetry $d_{\bar\lambda} = d_\lambda$. -/
theorem unitSegmentDist_conj (lam : ℂ) :
    unitSegmentDist (starRingEnd ℂ lam) = unitSegmentDist lam := by
  have : Nonempty realUnitSegment := nonempty_realUnitSegment.to_subtype
  simp only [unitSegmentDist, Metric.infDist_eq_iInf]
  congr 1; ext z
  rcases z with ⟨_, a, ha, rfl⟩
  simp only [Complex.dist_eq]
  have h1 : starRingEnd ℂ lam - (a : ℂ) = starRingEnd ℂ (lam - (a : ℂ)) := by simp
  rw [h1, Complex.norm_conj]

/-- Symmetry $d_{-\bar\lambda} = d_\lambda$ (Section 6, line 1034). -/
theorem unitSegmentDist_neg_conj (lam : ℂ) :
    unitSegmentDist (-starRingEnd ℂ lam) = unitSegmentDist lam := by
  have : Nonempty realUnitSegment := nonempty_realUnitSegment.to_subtype
  simp only [unitSegmentDist, Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun z ↦ ?_
    rcases z with ⟨_, a, ha, rfl⟩
    have hmem : ((-a : ℝ) : ℂ) ∈ realUnitSegment :=
      ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, rfl⟩
    have hle := ciInf_le (f := fun z : realUnitSegment ↦ dist (-starRingEnd ℂ lam) (z : ℂ))
      ⟨(0 : ℝ), Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
      (⟨((-a : ℝ) : ℂ), hmem⟩ : realUnitSegment)
    refine hle.trans_eq ?_
    simp only [Complex.dist_eq, Complex.ofReal_neg]
    have h1 : -starRingEnd ℂ lam - -(a : ℂ) = -(starRingEnd ℂ (lam - (a : ℂ))) := by simp; ring
    rw [h1, norm_neg, Complex.norm_conj]
  · refine le_ciInf fun z ↦ ?_
    rcases z with ⟨_, a, ha, rfl⟩
    have hmem : ((-a : ℝ) : ℂ) ∈ realUnitSegment :=
      ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, rfl⟩
    have hle := ciInf_le (f := fun z : realUnitSegment ↦ dist lam (z : ℂ))
      ⟨(0 : ℝ), Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
      (⟨((-a : ℝ) : ℂ), hmem⟩ : realUnitSegment)
    refine hle.trans_eq ?_
    simp only [Complex.dist_eq, Complex.ofReal_neg]
    have h1 : -starRingEnd ℂ lam - (a : ℂ) = -(starRingEnd ℂ (lam - (-a : ℝ))) := by
      push_cast; simp; ring
    rw [h1, norm_neg, Complex.norm_conj]
    simp only [Complex.ofReal_neg]

/-! ### 2. Complex Deformed Curve $\gamma_\lambda$, Kernel $K_\lambda$, and Form $r_\lambda$ -/

/-- Complex deformed curve $\gamma_\lambda(x) = \lambda x - A(x)$ (Section 1, line 461). -/
@[expose] noncomputable def deformedCurve (A : ℝ → ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  lam * (x : ℂ) - (A x : ℂ)

theorem deformedCurve_def (A : ℝ → ℝ) (lam : ℂ) (x : ℝ) :
    deformedCurve A lam x = lam * (x : ℂ) - (A x : ℂ) := rfl

/-- Associated Cauchy kernel $K_\lambda(x, y) = \frac{1}{\gamma_\lambda(x) - \gamma_\lambda(y)}$
(totalized to $0$ on $x = y$, Section 1, line 464). -/
@[expose] noncomputable def deformedCauchyKernel (A : ℝ → ℝ) (lam : ℂ) (x y : ℝ) : ℂ :=
  if x = y then 0 else 1 / (deformedCurve A lam x - deformedCurve A lam y)

theorem deformedCauchyKernel_def (A : ℝ → ℝ) (lam : ℂ) (x y : ℝ) :
    deformedCauchyKernel A lam x y =
      if x = y then 0 else 1 / (deformedCurve A lam x - deformedCurve A lam y) := rfl

/-- Bilinear form $r_\lambda(f, g)$ (Section 1, line 479):
$r_\lambda(f, g) = \frac{1}{2} \iint_{\mathbb{R}^2}
K_\lambda(x, y) (f(y) g(x) - f(x) g(y))\,dx\,dy$. -/
@[expose] noncomputable def deformedBilinearForm (A : ℝ → ℝ) (lam : ℂ) (f g : ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ p : ℝ × ℝ,
    deformedCauchyKernel A lam p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume)

theorem deformedBilinearForm_def (A : ℝ → ℝ) (lam : ℂ) (f g : ℝ → ℂ) :
    deformedBilinearForm A lam f g =
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ,
        deformedCauchyKernel A lam p.1 p.2 * (f p.2 * g p.1 - f p.1 * g p.2)
          ∂(volume.prod volume) := rfl

/-- Factorization $\gamma_\lambda(x) - \gamma_\lambda(y) = (x - y)(\lambda - q(x, y))$ for
$x \ne y$ (Section 1, line 466). -/
theorem deformedCurve_sub_eq (A : ℝ → ℝ) (lam : ℂ) {x y : ℝ} (hxy : x ≠ y) :
    deformedCurve A lam x - deformedCurve A lam y =
      ((x - y : ℝ) : ℂ) * (lam - (secantSlope A x y : ℂ)) := by
  have hxyn : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hxy)
  simp only [deformedCurve, secantSlope, Complex.ofReal_div, Complex.ofReal_sub]
  field_simp [hxyn]
  ring

/-- Antisymmetry of $K_\lambda$: $K_\lambda(y, x) = -K_\lambda(x, y)$. -/
theorem deformedCauchyKernel_antisymm (A : ℝ → ℝ) (lam : ℂ) (x y : ℝ) :
    deformedCauchyKernel A lam y x = -deformedCauchyKernel A lam x y := by
  by_cases hxy : x = y
  · subst hxy; simp [deformedCauchyKernel]
  · simp only [deformedCauchyKernel, hxy, Ne.symm hxy, ↓reduceIte]
    have hsub : deformedCurve A lam y - deformedCurve A lam x =
        -(deformedCurve A lam x - deformedCurve A lam y) := by ring
    rw [hsub, div_neg]

/-- **Equation (4.1) (`eq:boundK`)**: For `LipschitzWith 1 A` and
$\lambda \in \mathbb{C} \setminus [-1, 1]$,
$\|K_\lambda(x, y)\| \le \frac{1}{d_\lambda |x - y|}$ for all $x \ne y$. -/
theorem norm_deformedCauchyKernel_le {A : ℝ → ℝ} (hA : LipschitzWith 1 A) {lam : ℂ}
    (hlam : lam ∉ realUnitSegment) {x y : ℝ} (hxy : x ≠ y) :
    ‖deformedCauchyKernel A lam x y‖ ≤ 1 / (unitSegmentDist lam * |x - y|) := by
  simp only [deformedCauchyKernel, hxy, ↓reduceIte, deformedCurve_sub_eq A lam hxy,
    norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hd_pos : 0 < unitSegmentDist lam := unitSegmentDist_pos hlam
  have habs_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hq_mem : secantSlope A x y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by simpa using abs_secantSlope_le hA x y)
  have hd_le : unitSegmentDist lam ≤ ‖lam - (secantSlope A x y : ℂ)‖ :=
    unitSegmentDist_le_norm_sub hq_mem
  rw [mul_comm |x - y|]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hd_pos habs_pos)
    (mul_le_mul_of_nonneg_right hd_le habs_pos.le)

/-- `WeakKernelData` for $K_\lambda$ and
$\rho_\lambda(x, y) = \|\gamma_\lambda(x) - \gamma_\lambda(y)\|$
when $\gamma_\lambda$ is injective (Proposition 7, lines 686–696). -/
noncomputable def deformedWeakKernelData {A : ℝ → ℝ} (hA : LipschitzWith 1 A) {lam : ℂ}
    (hlam : lam ∉ realUnitSegment) (hinj : Function.Injective (deformedCurve A lam)) :
    WeakKernelData (deformedCauchyKernel A lam)
      (fun x y : ℝ ↦ ‖deformedCurve A lam x - deformedCurve A lam y‖) where
  B := 1 / unitSegmentDist lam
  L := ‖lam‖ + 1
  hB := div_nonneg zero_le_one (unitSegmentDist_pos hlam).le
  hL := by linarith [norm_nonneg lam]
  K_meas := by
    have hγ_cont : Continuous (deformedCurve A lam) :=
      (continuous_const.mul Complex.continuous_ofReal).sub
        (Complex.continuous_ofReal.comp hA.continuous)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    refine Measurable.ite hdiag measurable_const ?_
    exact measurable_const.div
      ((hγ_cont.comp continuous_fst).sub (hγ_cont.comp continuous_snd)).measurable
  K_antisymm := fun x y _ ↦ deformedCauchyKernel_antisymm A lam x y
  K_bound := fun x y hxy ↦ by
    have h := norm_deformedCauchyKernel_le hA hlam hxy
    rwa [div_div]
  ρ_meas := by
    have hγ_cont : Continuous (deformedCurve A lam) :=
      (continuous_const.mul Complex.continuous_ofReal).sub
        (Complex.continuous_ofReal.comp hA.continuous)
    exact (continuous_norm.comp
      ((hγ_cont.comp continuous_fst).sub (hγ_cont.comp continuous_snd))).measurable
  ρ_symm := fun x y ↦ norm_sub_rev _ _
  ρ_diag := fun x ↦ by simp
  ρ_pos := fun x y hxy ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hxy))
  ρ_le := fun x y hxy ↦ by
    rw [deformedCurve_sub_eq A lam hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hq_norm : ‖(secantSlope A x y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simpa using abs_secantSlope_le hA x y
    calc ‖lam - (secantSlope A x y : ℂ)‖
        ≤ ‖lam‖ + ‖(secantSlope A x y : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖lam‖ + 1 := by linarith

/-! ### 3. Cone Geometry of $\gamma_\lambda$ and Proposition 7 (`prop:rlambda`) -/

private lemma deformedCurve_coneData {A : ℝ → ℝ} (hA : LipschitzWith 1 A) {lam : ℂ}
    (hlam : lam ∉ realUnitSegment) :
    ∃ θ : ℝ, Nonempty
      (ConeCurveData (deformedCurve A lam) θ (visualAngle lam) (unitSegmentDist lam)) := by
  obtain ⟨θ, hsec⟩ := exists_bisector_segment_subset_closedSector hlam
  refine ⟨θ, ⟨?_⟩⟩
  let Lγ : ℝ≥0 := Real.toNNReal (‖lam‖ + 1)
  have hLγ : LipschitzWith Lγ (deformedCurve A lam) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by linarith [norm_nonneg lam]), Complex.dist_eq, Real.dist_eq]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [deformedCurve_sub_eq A lam hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hq : ‖(secantSlope A x y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        simpa using abs_secantSlope_le hA x y
      linarith [norm_sub_le lam (secantSlope A x y : ℂ)]
  refine
    { L := Lγ
      lip := hLγ
      hΘ0 := visualAngle_nonneg lam
      hΘπ := visualAngle_lt_pi hlam
      hm := unitSegmentDist_pos hlam
      ae_deriv_mem := ?_
      ae_deriv_norm := ?_ }
  · filter_upwards [hA.ae_differentiableAt] with x hdiff
    have hdγ : HasDerivAt (deformedCurve A lam) (lam - ((deriv A x : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul lam
      have h2 : HasDerivAt (fun t : ℝ ↦ (A t : ℂ)) ((deriv A x : ℝ) : ℂ) x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
      exact h1.sub h2
    rw [hdγ.deriv]
    have ha_mem : deriv A x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le]
      have h := norm_deriv_le_of_lipschitz (x₀ := x) hA
      simpa [Real.norm_eq_abs] using h
    exact hsec (deriv A x) ha_mem
  · filter_upwards [hA.ae_differentiableAt] with x hdiff
    have hdγ : HasDerivAt (deformedCurve A lam) (lam - ((deriv A x : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul lam
      have h2 : HasDerivAt (fun t : ℝ ↦ (A t : ℂ)) ((deriv A x : ℝ) : ℂ) x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
      exact h1.sub h2
    rw [hdγ.deriv]
    have ha_mem : deriv A x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le]
      have h := norm_deriv_le_of_lipschitz (x₀ := x) hA
      simpa [Real.norm_eq_abs] using h
    exact unitSegmentDist_le_norm_sub ha_mem

private lemma deformedCurve_pushforward_arcLength {γ : ℝ → ℂ} {θ Θ m : ℝ}
    (hcone : ConeCurveData γ θ Θ m) :
    Measure.map γ (volume.withDensity (fun x : ℝ ↦ ‖deriv γ x‖ₑ)) =
      Complex.curveArcLengthMeasure (Set.range γ) := by
  let Γ := Set.range γ
  let σ := Complex.curveArcLengthMeasure Γ
  have hrange_meas : MeasurableSet Γ := by
    have heq : Γ = ⋃ N : ℕ, γ '' Set.Icc (-(N : ℝ)) N := by
      ext z; simp only [Γ, Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨N, hN⟩ := exists_nat_ge |x|
        exact ⟨N, x, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩, rfl⟩
      · rintro ⟨_, x, _, rfl⟩; exact ⟨x, rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦
      (isCompact_Icc.image hcone.lip.continuous).isClosed.measurableSet
  ext E hE
  rw [Measure.map_apply hcone.lip.continuous.measurable hE,
    withDensity_apply _ (hcone.lip.continuous.measurable hE)]
  have h1 := hcone.lintegral_arcLength (E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)))
  have hleft : (∫⁻ z in Γ, E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) z ∂σ) = σ E := by
    rw [setLIntegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]
    change ((μH[1] : Measure ℂ).restrict Γ) (E ∩ Γ) = ((μH[1] : Measure ℂ).restrict Γ) E
    rw [Measure.restrict_apply (hE.inter hrange_meas), Measure.restrict_apply hE,
      Set.inter_assoc, Set.inter_self]
  have hright : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * E.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (γ x)) =
      ∫⁻ x in γ ⁻¹' E, ‖deriv γ x‖ₑ := by
    rw [← lintegral_indicator (hcone.lip.continuous.measurable hE)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ γ ⁻¹' E
    · have hx' : γ x ∈ E := hx
      simp [hx, hx']
    · have hx' : γ x ∉ E := hx
      simp [hx, hx']
  rw [hleft, hright] at h1
  exact h1.symm

private lemma deformedCurve_truncated_bound {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {lam : ℂ} (hlam : lam ∉ realUnitSegment) {ε : ℝ} (hε : 0 < ε)
    {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    ‖∫ p : ℝ × ℝ,
      {p : ℝ × ℝ | ε < ‖deformedCurve A lam p.1 - deformedCurve A lam p.2‖}.indicator
        (fun p : ℝ × ℝ ↦ deformedCauchyKernel A lam p.1 p.2 * f p.2 * g p.1) p
      ∂(volume.prod volume)‖ ≤
    (cmmConstant (graphLipBound lam) / unitSegmentDist lam) *
      ‖hf.toLp‖ * ‖hg.toLp‖ := by
  classical
  obtain ⟨θ, ⟨hcone⟩⟩ := deformedCurve_coneData hA hlam
  obtain ⟨Rf, hRf0, hRf⟩ := hf.exists_support_radius
  obtain ⟨Rg, hRg0, hRg⟩ := hg.exists_support_radius
  let γ := deformedCurve A lam
  let J : ℝ → ℝ := fun x ↦ ‖deriv γ x‖
  let invγ : ℂ → ℝ := Function.invFun γ
  have hinv_left : ∀ x : ℝ, invγ (γ x) = x := Function.leftInverse_invFun hcone.injective
  let Kf : Set ℂ := γ '' Set.Icc (-Rf) Rf
  let Kg : Set ℂ := γ '' Set.Icc (-Rg) Rg
  have hKf_meas : MeasurableSet Kf :=
    (isCompact_Icc.image hcone.lip.continuous).isClosed.measurableSet
  have hKg_meas : MeasurableSet Kg :=
    (isCompact_Icc.image hcone.lip.continuous).isClosed.measurableSet
  let F : ℂ → ℂ := Kf.indicator fun w ↦ f (invγ w) / (J (invγ w) : ℂ)
  let G : ℂ → ℂ := Kg.indicator fun z ↦ g (invγ z) / (J (invγ z) : ℂ)
  let Γ := Set.range γ
  have hrange_meas : MeasurableSet Γ := by
    have heq : Γ = ⋃ N : ℕ, γ '' Set.Icc (-(N : ℝ)) N := by
      ext z; simp only [Γ, Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨N, hN⟩ := exists_nat_ge |x|
        exact ⟨N, x, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩, rfl⟩
      · rintro ⟨_, x, _, rfl⟩; exact ⟨x, rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦
      (isCompact_Icc.image hcone.lip.continuous).isClosed.measurableSet
  let σ := Complex.curveArcLengthMeasure Γ
  have hmap := deformedCurve_pushforward_arcLength hcone
  have hd_pos : 0 < unitSegmentDist lam := unitSegmentDist_pos hlam
  have hJ_pos : ∀ᵐ x : ℝ, unitSegmentDist lam ≤ J x := hcone.ae_deriv_norm
  have hF_comp : ∀ x : ℝ, F (γ x) = f x / (J x : ℂ) := by
    intro x
    by_cases hx : x ∈ Set.Icc (-Rf) Rf
    · have hxK : γ x ∈ Kf := ⟨x, hx, rfl⟩
      simp [F, hxK, hinv_left]
    · have hxK : γ x ∉ Kf := by
        rintro ⟨y, hy, hyx⟩
        exact hx (hcone.injective hyx ▸ hy)
      have hgt : Rf < |x| := by
        simp only [Set.mem_Icc] at hx
        by_contra hle; push Not at hle
        exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      simp [F, hxK, hRf x hgt]
  have hG_comp : ∀ x : ℝ, G (γ x) = g x / (J x : ℂ) := by
    intro x
    by_cases hx : x ∈ Set.Icc (-Rg) Rg
    · have hxK : γ x ∈ Kg := ⟨x, hx, rfl⟩
      simp [G, hxK, hinv_left]
    · have hxK : γ x ∉ Kg := by
        rintro ⟨y, hy, hyx⟩
        exact hx (hcone.injective hyx ▸ hy)
      have hgt : Rg < |x| := by
        simp only [Set.mem_Icc] at hx
        by_contra hle; push Not at hle
        exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      simp [G, hxK, hRg x hgt]
  have hγ_emb : MeasurableEmbedding γ := by
    have hcos : 0 < Real.cos (visualAngle lam / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hcone.hΘ0, Real.pi_pos], by linarith [hcone.hΘπ]⟩
    have hc : 0 < unitSegmentDist lam * Real.cos (visualAngle lam / 2) := mul_pos hd_pos hcos
    have hanti :
        AntilipschitzWith (Real.toNNReal (unitSegmentDist lam * Real.cos (visualAngle lam / 2))⁻¹)
          γ := by
      refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
      rw [Real.dist_eq, Complex.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le),
        ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hcone.bilipschitz x y
    exact (hanti.isClosedEmbedding hcone.lip.uniformContinuous).measurableEmbedding
  have hF_meas : AEStronglyMeasurable F σ := by
    change AEStronglyMeasurable F (Complex.curveArcLengthMeasure (Set.range (deformedCurve A lam)))
    rw [← hmap, hγ_emb.aestronglyMeasurable_map_iff]
    have hcomp : F ∘ γ = fun x : ℝ ↦ f x / (J x : ℂ) := funext hF_comp
    rw [hcomp]
    simp_rw [div_eq_mul_inv]
    exact hf.1.continuous.aestronglyMeasurable.mul
      (measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
        (measurable_deriv γ).norm)).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G σ := by
    change AEStronglyMeasurable G (Complex.curveArcLengthMeasure (Set.range (deformedCurve A lam)))
    rw [← hmap, hγ_emb.aestronglyMeasurable_map_iff]
    have hcomp : G ∘ γ = fun x : ℝ ↦ g x / (J x : ℂ) := funext hG_comp
    rw [hcomp]
    simp_rw [div_eq_mul_inv]
    exact hg.1.continuous.aestronglyMeasurable.mul
      (measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
        (measurable_deriv γ).norm)).aestronglyMeasurable
  have hF_int : Integrable F σ := by
    refine ⟨hF_meas, ?_⟩
    dsimp only [HasFiniteIntegral]
    have h1 := hcone.lintegral_arcLength (fun w : ℂ ↦ ‖F w‖ₑ)
    have hset : (∫⁻ w, ‖F w‖ₑ ∂σ) = ∫⁻ w in Γ, ‖F w‖ₑ ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [h1]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖F (γ x)‖ₑ) ≤ ∫⁻ x : ℝ, ‖f x‖ₑ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [← ofReal_norm (deriv γ x), hF_comp x, ← ofReal_norm (f x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
        ofReal_norm]
    exact hdom.trans_lt hf.integrable.2
  have hG_int : Integrable G σ := by
    refine ⟨hG_meas, ?_⟩
    dsimp only [HasFiniteIntegral]
    have h1 := hcone.lintegral_arcLength (fun w : ℂ ↦ ‖G w‖ₑ)
    have hset : (∫⁻ w, ‖G w‖ₑ ∂σ) = ∫⁻ w in Γ, ‖G w‖ₑ ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [h1]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖G (γ x)‖ₑ) ≤ ∫⁻ x : ℝ, ‖g x‖ₑ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [← ofReal_norm (deriv γ x), hG_comp x, ← ofReal_norm (g x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
        ofReal_norm]
    exact hdom.trans_lt hg.integrable.2
  have hF2 : MemLp F 2 σ := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF_meas,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have h1 := hcone.lintegral_arcLength (fun w : ℂ ↦ ‖F w‖ₑ ^ (2 : ℝ))
    have hset : (∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂σ) = ∫⁻ w in Γ, ‖F w‖ₑ ^ (2 : ℝ) ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [h1]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖F (γ x)‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖f x‖ₑ ^ (2 : ℝ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [hF_comp x, ← ofReal_norm (f x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_norm]
      simp only [← ofReal_norm (deriv γ x)]
      have hJx_pos : 0 < J x := lt_of_lt_of_le hd_pos hJx
      have hJx_ne : ENNReal.ofReal (J x) ≠ 0 := (ENNReal.ofReal_pos.mpr hJx_pos).ne'
      change ENNReal.ofReal (J x) * (‖f x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ)) ≤ _
      calc ENNReal.ofReal (J x) * (‖f x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ))
          = (ENNReal.ofReal (J x))⁻¹ * ‖f x‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two (ENNReal.ofReal (J x)), sq (ENNReal.ofReal (J x)), div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hJx_ne) (Or.inl ENNReal.ofReal_ne_top),
              ← mul_assoc, ← mul_assoc,
              mul_comm (ENNReal.ofReal (J x)), mul_assoc _ (ENNReal.ofReal (J x)),
              ENNReal.mul_inv_cancel hJx_ne ENNReal.ofReal_ne_top, mul_one, mul_comm]
        _ ≤ ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖f x‖ₑ ^ (2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_inv_of_pos hJx_pos]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hd_pos hJx)
    have hf2_fin : (∫⁻ x : ℝ, ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖f x‖ₑ ^ (2 : ℝ)) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h2 := hf.memLp_two.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.memLp_two.aestronglyMeasurable, ENNReal.toReal_ofNat] at h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h2
    exact (hdom.trans_lt hf2_fin).ne
  have hG2 : MemLp G 2 σ := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG_meas,
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have h1 := hcone.lintegral_arcLength (fun w : ℂ ↦ ‖G w‖ₑ ^ (2 : ℝ))
    have hset : (∫⁻ w, ‖G w‖ₑ ^ (2 : ℝ) ∂σ) = ∫⁻ w in Γ, ‖G w‖ₑ ^ (2 : ℝ) ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [h1]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖G (γ x)‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖g x‖ₑ ^ (2 : ℝ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [hG_comp x, ← ofReal_norm (g x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_norm]
      simp only [← ofReal_norm (deriv γ x)]
      have hJx_pos : 0 < J x := lt_of_lt_of_le hd_pos hJx
      have hJx_ne : ENNReal.ofReal (J x) ≠ 0 := (ENNReal.ofReal_pos.mpr hJx_pos).ne'
      change ENNReal.ofReal (J x) * (‖g x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ)) ≤ _
      calc ENNReal.ofReal (J x) * (‖g x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ))
          = (ENNReal.ofReal (J x))⁻¹ * ‖g x‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two (ENNReal.ofReal (J x)), sq (ENNReal.ofReal (J x)), div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hJx_ne) (Or.inl ENNReal.ofReal_ne_top),
              ← mul_assoc, ← mul_assoc,
              mul_comm (ENNReal.ofReal (J x)), mul_assoc _ (ENNReal.ofReal (J x)),
              ENNReal.mul_inv_cancel hJx_ne ENNReal.ofReal_ne_top, mul_one, mul_comm]
        _ ≤ ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖g x‖ₑ ^ (2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_inv_of_pos hJx_pos]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hd_pos hJx)
    have hg2_fin : (∫⁻ x : ℝ, ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖g x‖ₑ ^ (2 : ℝ)) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have h2 := hg.memLp_two.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg.memLp_two.aestronglyMeasurable, ENNReal.toReal_ofNat] at h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h2
    exact (hdom.trans_lt hg2_fin).ne
  -- Norm bounds `‖F‖_{L²(σ)} ≤ ‖f‖₂ / √d_λ` and `‖G‖_{L²(σ)} ≤ ‖g‖₂ / √d_λ`
  have hF_norm_le : eLpNorm F 2 σ ≤
      ENNReal.ofReal (Real.sqrt (unitSegmentDist lam)⁻¹) * eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.memLp_two.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hset : (∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂σ) = ∫⁻ w in Γ, ‖F w‖ₑ ^ (2 : ℝ) ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [hcone.lintegral_arcLength (fun w : ℂ ↦ ‖F w‖ₑ ^ (2 : ℝ))]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖F (γ x)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [hF_comp x, ← ofReal_norm (f x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_norm]
      simp only [← ofReal_norm (deriv γ x)]
      have hJx_pos : 0 < J x := lt_of_lt_of_le hd_pos hJx
      have hJx_ne : ENNReal.ofReal (J x) ≠ 0 := (ENNReal.ofReal_pos.mpr hJx_pos).ne'
      change ENNReal.ofReal (J x) * (‖f x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ)) ≤ _
      calc ENNReal.ofReal (J x) * (‖f x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ))
          = (ENNReal.ofReal (J x))⁻¹ * ‖f x‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two (ENNReal.ofReal (J x)), sq (ENNReal.ofReal (J x)), div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hJx_ne) (Or.inl ENNReal.ofReal_ne_top),
              ← mul_assoc, ← mul_assoc,
              mul_comm (ENNReal.ofReal (J x)), mul_assoc _ (ENNReal.ofReal (J x)),
              ENNReal.mul_inv_cancel hJx_ne ENNReal.ofReal_ne_top, mul_one, mul_comm]
        _ ≤ ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖f x‖ₑ ^ (2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_inv_of_pos hJx_pos]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hd_pos hJx)
    calc (∫⁻ x : ℝ, ‖deriv (deformedCurve A lam) x‖ₑ *
          ‖F (deformedCurve A lam x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hdom (by norm_num)
      _ = ENNReal.ofReal ((unitSegmentDist lam)⁻¹) ^ (1 / (2 : ℝ)) *
            (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (unitSegmentDist lam)⁻¹) *
            (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hd_pos.le) (by norm_num)]
  have hG_norm_le : eLpNorm G 2 σ ≤
      ENNReal.ofReal (Real.sqrt (unitSegmentDist lam)⁻¹) * eLpNorm g 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg.memLp_two.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hset : (∫⁻ w, ‖G w‖ₑ ^ (2 : ℝ) ∂σ) = ∫⁻ w in Γ, ‖G w‖ₑ ^ (2 : ℝ) ∂σ := by
      dsimp only [σ]
      rw [Complex.curveArcLengthMeasure_def, Measure.restrict_restrict hrange_meas, Set.inter_self]
    rw [hset]
    dsimp only [Γ, σ]
    rw [hcone.lintegral_arcLength (fun w : ℂ ↦ ‖G w‖ₑ ^ (2 : ℝ))]
    have hdom : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * ‖G (γ x)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_pos] with x hJx
      rw [hG_comp x, ← ofReal_norm (g x / ↑(J x)), norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ofReal_norm]
      simp only [← ofReal_norm (deriv γ x)]
      have hJx_pos : 0 < J x := lt_of_lt_of_le hd_pos hJx
      have hJx_ne : ENNReal.ofReal (J x) ≠ 0 := (ENNReal.ofReal_pos.mpr hJx_pos).ne'
      change ENNReal.ofReal (J x) * (‖g x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ)) ≤ _
      calc ENNReal.ofReal (J x) * (‖g x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J x) ^ (2 : ℝ))
          = (ENNReal.ofReal (J x))⁻¹ * ‖g x‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two (ENNReal.ofReal (J x)), sq (ENNReal.ofReal (J x)), div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl hJx_ne) (Or.inl ENNReal.ofReal_ne_top),
              ← mul_assoc, ← mul_assoc,
              mul_comm (ENNReal.ofReal (J x)), mul_assoc _ (ENNReal.ofReal (J x)),
              ENNReal.mul_inv_cancel hJx_ne ENNReal.ofReal_ne_top, mul_one, mul_comm]
        _ ≤ ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ‖g x‖ₑ ^ (2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_inv_of_pos hJx_pos]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hd_pos hJx)
    calc (∫⁻ x : ℝ, ‖deriv (deformedCurve A lam) x‖ₑ *
          ‖G (deformedCurve A lam x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((unitSegmentDist lam)⁻¹) * ∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hdom (by norm_num)
      _ = ENNReal.ofReal ((unitSegmentDist lam)⁻¹) ^ (1 / (2 : ℝ)) *
            (∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (unitSegmentDist lam)⁻¹) *
            (∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hd_pos.le) (by norm_num)]
  -- Apply `cmmConstant_spec` on `Γ`
  have hCMM := cmmConstant_spec (graphLipBound_nonneg hlam) hcone.isRotatedLipschitzGraph hε hF2
  -- Rewrite LHS as `∫ z, G z * cauchyGraphTrunc Γ ε F z ∂σ` and bound via Hölder in `L²(σ)`
  have hw := deformedWeakKernelData hA hlam hcone.injective
  have hLHS_int := hw.integrable_truncated hε hf hg
  have hset_meas : ∀ z : ℂ, MeasurableSet {w : ℂ | ε < dist z w} := fun z ↦
    isOpen_lt continuous_const (continuous_const.dist continuous_id) |>.measurableSet
  have hslice_int : ∀ z : ℂ, Integrable ({w : ℂ | ε < dist z w}.indicator
      (fun w : ℂ ↦ F w / (z - w))) σ := fun z ↦ by
    have hdiv_meas : AEStronglyMeasurable (fun w : ℂ ↦ F w / (z - w)) σ := by
      simp_rw [div_eq_mul_inv]
      exact hF_meas.mul
        (measurable_inv.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    refine (hF_int.norm.const_mul ε⁻¹).mono' (hdiv_meas.indicator (hset_meas z))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw_mem : w ∈ {w : ℂ | ε < dist z w}
    · rw [indicator_of_mem hw_mem, norm_div]
      simp only [Set.mem_ofPred_eq, Complex.dist_eq] at hw_mem
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hw_mem.le) (norm_nonneg _)
    · rw [indicator_of_notMem hw_mem, norm_zero]
      positivity
  -- Establish measurability of `cauchyGraphTrunc Γ ε F` via finite-measure restriction to `Kf`
  let μK : Measure ℂ := σ.restrict Kf
  have hμK_fin : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    have h1 := hcone.lintegral_arcLength (Kf.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)))
    have hleft : (∫⁻ z in Γ, Kf.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) z ∂σ) = μK Set.univ := by
      rw [setLIntegral_indicator hKf_meas, lintegral_one,
        Set.inter_eq_left.mpr (Set.image_subset_range _ _), Measure.restrict_apply_univ]
    have hright : (∫⁻ x : ℝ, ‖deriv γ x‖ₑ * Kf.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (γ x)) ≤
        ∫⁻ _ in Set.Icc (-Rf) Rf, ENNReal.ofReal (hcone.L : ℝ) := by
      have hrew : (fun x : ℝ ↦ ‖deriv γ x‖ₑ * Kf.indicator (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (γ x)) =
          (Set.Icc (-Rf) Rf).indicator (fun x : ℝ ↦ ‖deriv γ x‖ₑ) := by
        ext x
        by_cases hx : x ∈ Set.Icc (-Rf) Rf
        · have hxK : γ x ∈ Kf := ⟨x, hx, rfl⟩
          simp [hx, hxK]
        · have hxK : γ x ∉ Kf := by rintro ⟨y, hy, hyx⟩; exact hx (hcone.injective hyx ▸ hy)
          simp [hx, hxK]
      rw [hrew, lintegral_indicator measurableSet_Icc]
      refine setLIntegral_mono' measurableSet_Icc fun _ _ ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using norm_deriv_le_of_lipschitz hcone.lip)
    rw [← hleft]
    dsimp only [Γ, σ]
    rw [h1]
    refine hright.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hT_meas : AEStronglyMeasurable (cauchyGraphTrunc Γ ε F) σ := by
    let Sprod : Set (ℂ × ℂ) := {p : ℂ × ℂ | ε < dist p.1 p.2}
    have hSprod_meas : MeasurableSet Sprod :=
      (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).measurableSet
    let Kprod : ℂ × ℂ → ℂ := Sprod.indicator fun p ↦ F p.2 / (p.1 - p.2)
    have hKprod_meas : AEStronglyMeasurable Kprod (σ.prod μK) := by
      have hF_μK : AEStronglyMeasurable F μK := hF_meas.mono_measure Measure.restrict_le_self
      have hdiv_m : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ F p.2 / (p.1 - p.2)) (σ.prod μK) := by
        simp_rw [div_eq_mul_inv]
        exact (hF_μK.comp_snd).mul
          (measurable_inv.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      exact hdiv_m.indicator hSprod_meas
    have hsm := hKprod_meas.integral_prod_right'
    have heq : cauchyGraphTrunc Γ ε F = fun z : ℂ ↦ ∫ w : ℂ, Kprod (z, w) ∂μK := by
      ext z
      rw [cauchyGraphTrunc_def, ← integral_indicator (hset_meas z)]
      have hind_K : (fun w : ℂ ↦ {w : ℂ | ε < dist z w}.indicator
          (fun w : ℂ ↦ F w / (z - w)) w) =
          Kf.indicator (fun w : ℂ ↦ Kprod (z, w)) := by
        ext w
        by_cases hwK : w ∈ Kf
        · by_cases hdist : ε < dist z w <;> simp [Kprod, Sprod, hwK, hdist]
        · have hF0 : F w = 0 := indicator_of_notMem hwK _
          by_cases hdist : ε < dist z w <;> simp [Kprod, Sprod, hwK, hdist, hF0]
      rw [hind_K, integral_indicator hKf_meas]
    rwa [heq]
  have hT_mem : MemLp (cauchyGraphTrunc Γ ε F) 2 σ :=
    hCMM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF2.eLpNorm_lt_top)
  have houter_int : Integrable (fun z : ℂ ↦ G z * cauchyGraphTrunc Γ ε F z) σ :=
    hG2.integrable_mul hT_mem
  have hLHS_eq : (∫ p : ℝ × ℝ,
      {p : ℝ × ℝ | ε < ‖γ p.1 - γ p.2‖}.indicator
        (fun p : ℝ × ℝ ↦ deformedCauchyKernel A lam p.1 p.2 * f p.2 * g p.1) p
      ∂(volume.prod volume)) =
      ∫ z : ℂ, G z * cauchyGraphTrunc Γ ε F z ∂σ := by
    rw [integral_prod _ hLHS_int]
    have hinner_eq : ∀ᵐ x : ℝ,
        (∫ y : ℝ, {p : ℝ × ℝ | ε < ‖γ p.1 - γ p.2‖}.indicator
          (fun p : ℝ × ℝ ↦ deformedCauchyKernel A lam p.1 p.2 * f p.2 * g p.1) (x, y)) =
        (J x : ℂ) * (G (γ x) * cauchyGraphTrunc Γ ε F (γ x)) := by
      filter_upwards [hJ_pos] with x hJx
      have hGx : (J x : ℂ) * G (γ x) = g x := by
        rw [hG_comp x]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))
      have hinner_fn : ∀ᵐ y : ℝ,
          ({p : ℝ × ℝ | ε < ‖γ p.1 - γ p.2‖}.indicator
            (fun p : ℝ × ℝ ↦ deformedCauchyKernel A lam p.1 p.2 * f p.2 * g p.1) (x, y)) =
          g x * ({w : ℂ | ε < dist (γ x) w}.indicator (fun w : ℂ ↦ F w / (γ x - w)) (γ y) *
            (J y : ℂ)) := by
        filter_upwards [hJ_pos] with y hJy
        by_cases hy : ε < ‖γ x - γ y‖
        · have hxy : x ≠ y := by
            intro hEq; subst hEq; simp at hy; linarith
          have hy_dist : γ y ∈ {w : ℂ | ε < dist (γ x) w} := by
            simpa [Complex.dist_eq] using hy
          have hJy_ne : (J y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          rw [indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | ε < ‖γ p.1 - γ p.2‖} from hy),
            indicator_of_mem hy_dist, hF_comp y]
          simp only [deformedCauchyKernel, hxy, ↓reduceIte, γ]
          field_simp [hJy_ne]
        · have hy_dist : γ y ∉ {w : ℂ | ε < dist (γ x) w} := by
            simpa [Complex.dist_eq] using hy
          simp [hy, hy_dist]
      rw [integral_congr_ae hinner_fn, integral_const_mul]
      have harc_y := hcone.integral_arcLength (hslice_int (γ x)).aestronglyMeasurable
        (hslice_int (γ x))
      have hslice_eq : (∫ z : ℂ, {w : ℂ | ε < dist (γ x) w}.indicator
          (fun w : ℂ ↦ F w / (γ x - w)) z ∂σ) = cauchyGraphTrunc Γ ε F (γ x) :=
        integral_indicator (hset_meas (γ x))
      rw [hslice_eq] at harc_y
      rw [← mul_assoc, hGx, harc_y]
      refine congrArg (fun z : ℂ ↦ g x * z)
        (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [J, γ, mul_comm]))
    rw [integral_congr_ae hinner_eq,
      hcone.integral_arcLength houter_int.aestronglyMeasurable houter_int]
  rw [hLHS_eq]
  have hcs : ‖∫ z : ℂ, G z * cauchyGraphTrunc Γ ε F z ∂σ‖ ≤
      ∫ z : ℂ, ‖G z‖ * ‖cauchyGraphTrunc Γ ε F z‖ ∂σ := by
    calc ‖∫ z : ℂ, G z * cauchyGraphTrunc Γ ε F z ∂σ‖
        ≤ ∫ z : ℂ, ‖G z * cauchyGraphTrunc Γ ε F z‖ ∂σ := norm_integral_le_integral_norm _
      _ = ∫ z : ℂ, ‖G z‖ * ‖cauchyGraphTrunc Γ ε F z‖ ∂σ := by
          simp_rw [norm_mul]
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa [ENNReal.ofReal_ofNat] using hG2.norm)
    (by simpa [ENNReal.ofReal_ofNat] using hT_mem.norm)
  have hsq_cont : Continuous fun x : ℝ ↦ x ^ (2 : ℝ) := by fun_prop
  have hG_sq_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖G z‖ ^ (2 : ℝ)) σ :=
    hsq_cont.comp_aestronglyMeasurable hG2.norm.aestronglyMeasurable
  have hT_sq_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖cauchyGraphTrunc Γ ε F z‖ ^ (2 : ℝ)) σ :=
    hsq_cont.comp_aestronglyMeasurable hT_mem.norm.aestronglyMeasurable
  have hG_norm_eq : (∫ z : ℂ, ‖G z‖ ^ (2 : ℝ) ∂σ) ^ (1 / (2 : ℝ)) = (eLpNorm G 2 σ).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG_meas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hG_sq_meas]
    congr 2
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G z)) (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_norm]
  have hT_norm_eq : (∫ z : ℂ, ‖cauchyGraphTrunc Γ ε F z‖ ^ (2 : ℝ) ∂σ) ^ (1 / (2 : ℝ)) =
      (eLpNorm (cauchyGraphTrunc Γ ε F) 2 σ).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hT_meas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hT_sq_meas]
    congr 2
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (cauchyGraphTrunc Γ ε F z))
      (by norm_num : (0 : ℝ) ≤ 2), ofReal_norm]
  have hf_lp : (eLpNorm f 2 volume).toReal = ‖hf.toLp‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hg_lp : (eLpNorm g 2 volume).toReal = ‖hg.toLp‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  have hF_toReal : (eLpNorm F 2 σ).toReal ≤
      Real.sqrt (unitSegmentDist lam)⁻¹ * ‖hf.toLp‖ := by
    rw [← hf_lp, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.memLp_two.eLpNorm_lt_top.ne) hF_norm_le
  have hG_toReal : (eLpNorm G 2 σ).toReal ≤
      Real.sqrt (unitSegmentDist lam)⁻¹ * ‖hg.toLp‖ := by
    rw [← hg_lp, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.memLp_two.eLpNorm_lt_top.ne) hG_norm_le
  have hCMM_toReal : (eLpNorm (cauchyGraphTrunc Γ ε F) 2 σ).toReal ≤
      cmmConstant (graphLipBound lam) * (eLpNorm F 2 σ).toReal := by
    rw [← ENNReal.toReal_ofReal (cmmConstant_nonneg _), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF2.eLpNorm_lt_top.ne) hCMM
  calc ‖∫ z : ℂ, G z * cauchyGraphTrunc Γ ε F z ∂σ‖
      ≤ ∫ z : ℂ, ‖G z‖ * ‖cauchyGraphTrunc Γ ε F z‖ ∂σ := hcs
    _ ≤ (∫ z : ℂ, ‖G z‖ ^ (2 : ℝ) ∂σ) ^ (1 / (2 : ℝ)) *
          (∫ z : ℂ, ‖cauchyGraphTrunc Γ ε F z‖ ^ (2 : ℝ) ∂σ) ^ (1 / (2 : ℝ)) := hholder
    _ = (eLpNorm G 2 σ).toReal * (eLpNorm (cauchyGraphTrunc Γ ε F) 2 σ).toReal := by
          rw [hG_norm_eq, hT_norm_eq]
    _ ≤ (Real.sqrt (unitSegmentDist lam)⁻¹ * ‖hg.toLp‖) *
          (cmmConstant (graphLipBound lam) * (Real.sqrt (unitSegmentDist lam)⁻¹ * ‖hf.toLp‖)) := by
          refine mul_le_mul hG_toReal (hCMM_toReal.trans
            (mul_le_mul_of_nonneg_left hF_toReal (cmmConstant_nonneg _)))
            ENNReal.toReal_nonneg (by positivity)
    _ = (cmmConstant (graphLipBound lam) *
          (Real.sqrt (unitSegmentDist lam)⁻¹ * Real.sqrt (unitSegmentDist lam)⁻¹)) *
          ‖hf.toLp‖ * ‖hg.toLp‖ := by ring
    _ = (cmmConstant (graphLipBound lam) / unitSegmentDist lam) *
          ‖hf.toLp‖ * ‖hg.toLp‖ := by
          rw [Real.mul_self_sqrt (inv_nonneg.mpr hd_pos.le), div_eq_mul_inv]

/-- **Proposition 7 (`prop:rlambda`)**: For every $\lambda \in \mathbb{C} \setminus [-1, 1]$,
every $1$-Lipschitz function $A : \mathbb{R} \to \mathbb{R}$, and every
$f, g \in C_c^\infty(\mathbb{R})$,
$$
\|r_\lambda(f, g)\| \le \frac{C_{M(\lambda)}}{d_\lambda} \|f\|_2 \|g\|_2.
$$ -/
theorem norm_deformedBilinearForm_le {A : ℝ → ℝ} (hA : LipschitzWith 1 A) {lam : ℂ}
    (hlam : lam ∉ realUnitSegment) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    ‖deformedBilinearForm A lam f g‖ ≤
      (cmmConstant (graphLipBound lam) / unitSegmentDist lam) *
        ‖hf.toLp‖ * ‖hg.toLp‖ := by
  obtain ⟨_, ⟨hcone⟩⟩ := deformedCurve_coneData hA hlam
  have hw := deformedWeakKernelData hA hlam hcone.injective
  have htend : Tendsto
      (fun ε : ℝ ↦ ‖∫ p : ℝ × ℝ,
        {p : ℝ × ℝ | ε < ‖deformedCurve A lam p.1 - deformedCurve A lam p.2‖}.indicator
          (fun p : ℝ × ℝ ↦ deformedCauchyKernel A lam p.1 p.2 * f p.2 * g p.1) p
        ∂(volume.prod volume)‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖deformedBilinearForm A lam f g‖) :=
    (hw.tendsto_truncated_bilinear hf hg).norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact deformedCurve_truncated_bound hA hlam hε hf hg

end Papers.arxiv_2610_20489

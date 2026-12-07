module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform
public import Papers.arxiv_2610_23428.NonRadialCorrection
public import Papers.arxiv_2610_23428.OneDimScattering
public import Papers.arxiv_2610_23428.PreconditionerMinimax
public import Papers.arxiv_2610_23428.WkbModes

/-!
# Analytical Instantiation of Section 4 Scattering Media, Sources, and Spectral Bounds

This module formalizes the explicit 1D and 2D test media, smooth compactly supported bump sources,
and analytical spectral properties studied in Section 4 of Karamehmedović
and Triki (`arXiv:2610.23428`), proved under standard Lean axioms.

## Main declarations

- **Smooth compactly supported bump profile**: `bumpBeta`, `bumpBeta_zero`, `bumpBeta_nonneg`,
  `bumpBeta_le_one`, `continuous_bumpBeta`.
- **One-dimensional Section 4 media and source ($L = 1$, $k = 20\pi$)**:
  `benchmarkWavenumber1D`, `benchmarkSource1D`, `support_benchmarkSource1D`,
  `sineMedium1D`, `squareMedium1D`, `stepsMedium1D`, `isAdmissibleMedium1D_sineMedium1D`,
  `isAdmissibleMedium1D_squareMedium1D`, `isAdmissibleMedium1D_stepsMedium1D`,
  `exists_mbs_convergence_sineMedium1D`, `exists_mbs_convergence_squareMedium1D`,
  `wkbAction1D_const`.
- **Two-dimensional Section 4 weakly non-radial medium and source ($R = 1$, $k = 12$,
  $\eta = 0.12$)**:
  `benchmarkRadial2D`, `benchmarkPerturb2D`, `benchmarkPerturb2D_polarPoint`,
  `radialPart2D_benchmarkPerturb2D`, `eLpNorm_benchmarkPerturb2D_eq_one`, `benchmarkMedium2D`,
  `isWeaklyNonRadialMedium2D_benchmarkMedium2D`, `benchmarkWavenumber2D`, `benchmarkSource2D`,
  `support_benchmarkSource2D_subset_domainBall`.
- **Nonzero $m = 1$ spectral correction and minimax preconditioner contractivity**:
  `integral_benchmarkPerturb2D_mul_cos_sq`, `firstOrder_spectral_correction_2D_ne_zero_of_mode1`,
  `exists_strict_minimax_contraction_section4_2D`.

## Source correspondence

- `main.tex` (Section 4, "Numerical examples",
  lines 432–498): 1D media $q(x) = 5 + 5\sin(2\pi x)$, $q(x) = 1 + x^2$, and
  $q(x) = \mathbf{1}_{[0, 1/3]} + 2\,\mathbf{1}_{[2/3, 1]}$ with $k = 20\pi$; 2D weakly non-radial
  medium with $\eta = 0.12$, $\|Q\|_\infty = 1$, and $k = 12$; nonzero non-radial spectral
  correction $\mu \ne 0$ for angular mode $m = 1$; and minimax preconditioner existence with
  tail radius $\delta = 0.25$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2610_23428

/-! ### Section 1: Smooth Compactly Supported Bump Profile $\beta$ -/

/-- Smooth compactly supported radial bump profile $\beta(s) = \exp(1 - (1 - s^2)^{-1})$ for
$|s| < 1$ and $\beta(s) = 0$ for $|s| \ge 1$ (Section 4, lines 441–445). -/
def bumpBeta (s : ℝ) : ℝ :=
  if |s| < 1 then Real.exp (1 - (1 - s ^ 2)⁻¹) else 0

/-- Definitional unfolding of `bumpBeta`. -/
theorem bumpBeta_def (s : ℝ) :
    bumpBeta s = if |s| < 1 then Real.exp (1 - (1 - s ^ 2)⁻¹) else 0 := by rw [bumpBeta]

@[simp, grind =]
theorem bumpBeta_zero : bumpBeta 0 = 1 := by
  simp [bumpBeta_def]

theorem bumpBeta_of_one_le {s : ℝ} (hs : 1 ≤ s) : bumpBeta s = 0 := by
  simp [bumpBeta_def, not_lt.mpr (hs.trans (le_abs_self s))]

theorem bumpBeta_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : bumpBeta s = 0 := by
  simp [bumpBeta_def, not_lt.mpr hs]

theorem bumpBeta_nonneg (s : ℝ) : 0 ≤ bumpBeta s := by
  rw [bumpBeta_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem bumpBeta_le_one (s : ℝ) : bumpBeta s ≤ 1 := by
  rw [bumpBeta_def]
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    rw [abs_lt] at h
    have h1 : 0 < 1 - s ^ 2 := by nlinarith [h.1, h.2]
    have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hinv : 1 ≤ (1 - s ^ 2)⁻¹ := one_le_inv₀ h1 |>.mpr h2
    linarith
  · exact zero_le_one

theorem bumpBeta_pos_of_mem_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 < bumpBeta s := by
  have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  simp [bumpBeta_def, habs, Real.exp_pos]

private lemma continuousAt_bump_boundary {s₀ : ℝ} (hs₀ : |s₀| = 1) :
    ContinuousAt bumpBeta s₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 1 - Real.log (min ε 1)
  have hM_pos : 0 < M := by
    have hle : Real.log (min ε 1) ≤ 0 := Real.log_nonpos (by positivity) (min_le_right _ _)
    dsimp only [M]; linarith
  let δ : ℝ := min (1 / 2) (1 / (2 * M))
  refine ⟨δ, by positivity, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq] at hx
  rw [bumpBeta_of_one_le_abs (le_of_eq hs₀.symm), Real.dist_eq, sub_zero,
    abs_of_nonneg (bumpBeta_nonneg x)]
  by_cases hx1 : 1 ≤ |x|
  · rwa [bumpBeta_of_one_le_abs hx1]
  · push Not at hx1
    have h1x_abs : 1 - |x| < 1 / (2 * M) := by
      have htri : |s₀| - |x| ≤ |x - s₀| := by
        rw [abs_sub_comm x s₀]
        exact abs_sub_abs_le_abs_sub s₀ x
      have hδ2 : δ ≤ 1 / (2 * M) := min_le_right _ _
      linarith
    have h1px : 1 + |x| < 2 := by linarith [abs_nonneg x]
    have hdiff : 1 - x ^ 2 < 1 / M := by
      have hfac : 1 - x ^ 2 = (1 - |x|) * (1 + |x|) := by
        rw [← sq_abs x]; ring
      rw [hfac]
      have h1x_pos : 0 < 1 - |x| := by linarith
      have : (1 - |x|) * (1 + |x|) < (1 / (2 * M)) * 2 := by nlinarith
      linarith [show (1 / (2 * M)) * 2 = 1 / M by field_simp]
    have h1x2_pos : 0 < 1 - x ^ 2 := by
      rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hinv_gt : M < (1 - x ^ 2)⁻¹ := by
      have hlt := one_div_lt_one_div_of_lt h1x2_pos hdiff
      rw [one_div_one_div, one_div] at hlt
      exact hlt
    simp only [bumpBeta_def, hx1, ↓reduceIte]
    have hexp_lt : Real.exp (1 - (1 - x ^ 2)⁻¹) < Real.exp (Real.log (min ε 1)) := by
      apply Real.exp_lt_exp.mpr
      dsimp only [M] at hinv_gt
      linarith
    rw [Real.exp_log (by positivity)] at hexp_lt
    exact lt_of_lt_of_le hexp_lt (min_le_left _ _)

/-- Continuity of `bumpBeta` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_bumpBeta : Continuous bumpBeta := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy |s| 1 with hs1 | hs1 | hs1
  · have hbounds := abs_lt.mp hs1
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (1 - (1 - x ^ 2)⁻¹)) s := by
      refine (Real.continuous_exp.continuousAt).comp ?_
      refine continuousAt_const.sub (ContinuousAt.inv₀ (by fun_prop) ?_)
      nlinarith [hbounds.1, hbounds.2]
    refine hcont.congr ?_
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hs1] with x hx
    simp only [bumpBeta_def, hx, ↓reduceIte]
  · exact continuousAt_bump_boundary hs1
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.Eventually.mono (isOpen_lt continuous_const continuous_abs |>.mem_nhds hs1)
        fun x hx ↦ (bumpBeta_of_one_le_abs hx.le).symm)

/-! ### Section 2: One-Dimensional Section 4 Benchmark Media, Source, and Convergence -/

/-- Wavenumber $k = 20\pi$ used for the 1D benchmarks on $(0, 1)$ (Section 4,
line 437). -/
def benchmarkWavenumber1D : ℝ := 20 * Real.pi

theorem benchmarkWavenumber1D_pos : 0 < benchmarkWavenumber1D := by
  rw [benchmarkWavenumber1D]; positivity

/-- Compactly supported 1D benchmark source
$f(x) = k^2 \beta(|x - 0.28| / 0.18) e^{0.3 i k x}$ with $k = 20\pi$ (Section 4,
line 436). -/
def benchmarkSource1D (x : ℝ) : ℂ :=
  ((benchmarkWavenumber1D ^ 2 * bumpBeta (|x - 0.28| / 0.18) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((0.3 * benchmarkWavenumber1D * x : ℝ) : ℂ))

/-- Support localization of `benchmarkSource1D`: $\mathrm{supp}(f) \subseteq (0.1, 0.46)
\subset (0, 1)$. -/
theorem support_benchmarkSource1D :
    Function.support benchmarkSource1D ⊆ Set.Ioo (0.1 : ℝ) 0.46 := by
  intro x hx
  rw [Function.mem_support, benchmarkSource1D] at hx
  have hbeta_ne : bumpBeta (|x - 0.28| / 0.18) ≠ 0 := by
    intro h0
    apply hx
    simp [h0]
  have hlt1 : |x - 0.28| / 0.18 < 1 := by
    by_contra hge
    push Not at hge
    exact hbeta_ne (bumpBeta_of_one_le hge)
  have habs : |x - 0.28| < 0.18 := (div_lt_one (by norm_num)).mp hlt1
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- Boundedness (`MemLp _ ⊤`) of `benchmarkSource1D` on `measure1D 1`. -/
theorem memLp_benchmarkSource1D : MemLp benchmarkSource1D ⊤ (measure1D 1) := by
  have hcont : Continuous benchmarkSource1D := by
    unfold benchmarkSource1D
    fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable (benchmarkWavenumber1D ^ 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [benchmarkSource1D, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (bumpBeta_nonneg _)),
    show Complex.I * ((0.3 * benchmarkWavenumber1D * x : ℝ) : ℂ) =
      ((0.3 * benchmarkWavenumber1D * x : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_of_le_one_right (sq_nonneg _) (bumpBeta_le_one _)

/-- First 1D benchmark medium $q(x) = 5 + 5\sin(2\pi x)$ on $[0, 1]$ (Section 4,
line 433). -/
def sineMedium1D (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 5 + 5 * Real.sin (2 * Real.pi * x) else 0

theorem continuousOn_sineMedium1D : ContinuousOn sineMedium1D (Set.Icc 0 1) := by
  have hcont : Continuous fun x : ℝ ↦ 5 + 5 * Real.sin (2 * Real.pi * x) := by fun_prop
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  simp [sineMedium1D, hx]

theorem memLp_sineMedium1D : MemLp sineMedium1D ⊤ volume := by
  have hm : Measurable sineMedium1D :=
    Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  refine memLp_top_of_bound hm.aestronglyMeasurable 10 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [sineMedium1D, Real.norm_eq_abs]
  split_ifs
  · have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
    have h2 := Real.sin_le_one (2 * Real.pi * x)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · norm_num

theorem isAdmissibleMedium1D_sineMedium1D : IsAdmissibleMedium1D 1 sineMedium1D := by
  rw [isAdmissibleMedium1D_def]
  refine ⟨zero_lt_one, memLp_sineMedium1D, fun x hx ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · simp [sineMedium1D, hx]
  · rw [sineMedium1D]
    split_ifs
    · linarith [Real.neg_one_le_sin (2 * Real.pi * x)]
    · exact le_rfl
  · refine ⟨5, by norm_num, ?_⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ 5 + 5 * Real.sin (2 * Real.pi * x)) 0 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 5 + 5 * Real.sin (2 * Real.pi * x)).continuousAt
    have hval : 5 + 5 * Real.sin (2 * Real.pi * (0 : ℝ)) = 5 := by simp
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp [sineMedium1D, hx.1.le, hx.2.le]
  · refine ⟨5, by norm_num, ?_⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ 5 + 5 * Real.sin (2 * Real.pi * x)) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 5 + 5 * Real.sin (2 * Real.pi * x)).continuousAt
    have hval : 5 + 5 * Real.sin (2 * Real.pi * (1 : ℝ)) = 5 := by simp [Real.sin_two_pi]
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    simp [sineMedium1D, hx.1.le, hx.2.le]

/-- Unconditional modified Born series convergence for `sineMedium1D` at $k = 20\pi$ with source
`benchmarkSource1D` (Section 4, lines 433–447). -/
theorem exists_mbs_convergence_sineMedium1D :
    let k := benchmarkWavenumber1D
    let hk := benchmarkWavenumber1D_pos
    let hq := isAdmissibleMedium1D_sineMedium1D.memLp_measure1D
    let hf := memLp_benchmarkSource1D.mono_exponent (p := 2) le_top
    let T := (k : ℂ) ^ 2 • volumePotential1D k 1 hk zero_lt_one
      (fun x ↦ (sineMedium1D x : ℂ)) hq.ofReal
    let ψ := volumePotential1D k 1 hk zero_lt_one (fun _ ↦ 1) (memLp_top_const 1)
      (hf.toLp benchmarkSource1D)
    (∃! u : Lp ℂ 2 (measure1D 1),
        LippmannSchwinger1D k 1 hk zero_lt_one sineMedium1D hq benchmarkSource1D hf u) ∧
      ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧ spectralRadius ℂ (mbsOperator γ T) < 1 ∧
        ∀ u : Lp ℂ 2 (measure1D 1),
          LippmannSchwinger1D k 1 hk zero_lt_one sineMedium1D hq benchmarkSource1D hf u →
          mbsSeries γ T ψ = u :=
  exists_mbs_convergence_1D benchmarkWavenumber1D_pos zero_lt_one
    isAdmissibleMedium1D_sineMedium1D isAdmissibleMedium1D_sineMedium1D.memLp_measure1D
    (memLp_benchmarkSource1D.mono_exponent le_top)

/-- Second 1D benchmark medium $q(x) = 1 + x^2$ on $[0, 1]$ (Section 4,
line 433). -/
def squareMedium1D (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 1 + x ^ 2 else 0

theorem continuousOn_squareMedium1D : ContinuousOn squareMedium1D (Set.Icc 0 1) := by
  refine (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn.congr fun x hx ↦ ?_
  simp [squareMedium1D, hx]

theorem memLp_squareMedium1D : MemLp squareMedium1D ⊤ volume := by
  have hm : Measurable squareMedium1D :=
    Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  refine memLp_top_of_bound hm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [squareMedium1D, Real.norm_eq_abs]
  split_ifs with hx
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [hx.1, hx.2]
  · norm_num

theorem isAdmissibleMedium1D_squareMedium1D : IsAdmissibleMedium1D 1 squareMedium1D := by
  rw [isAdmissibleMedium1D_def]
  refine ⟨zero_lt_one, memLp_squareMedium1D, fun x hx ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · simp [squareMedium1D, hx]
  · rw [squareMedium1D]
    split_ifs
    · positivity
    · exact le_rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 + x ^ 2) 0 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousAt
    have hval : 1 + (0 : ℝ) ^ 2 = 1 := by norm_num
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp [squareMedium1D, hx.1.le, hx.2.le]
  · refine ⟨2, by norm_num, ?_⟩
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 + x ^ 2) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousAt
    have hval : 1 + (1 : ℝ) ^ 2 = 2 := by norm_num
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    simp [squareMedium1D, hx.1.le, hx.2.le]

/-- Unconditional modified Born series convergence for `squareMedium1D` at $k = 20\pi$ with source
`benchmarkSource1D` (Section 4, lines 433–447). -/
theorem exists_mbs_convergence_squareMedium1D :
    let k := benchmarkWavenumber1D
    let hk := benchmarkWavenumber1D_pos
    let hq := isAdmissibleMedium1D_squareMedium1D.memLp_measure1D
    let hf := memLp_benchmarkSource1D.mono_exponent (p := 2) le_top
    let T := (k : ℂ) ^ 2 • volumePotential1D k 1 hk zero_lt_one
      (fun x ↦ (squareMedium1D x : ℂ)) hq.ofReal
    let ψ := volumePotential1D k 1 hk zero_lt_one (fun _ ↦ 1) (memLp_top_const 1)
      (hf.toLp benchmarkSource1D)
    (∃! u : Lp ℂ 2 (measure1D 1),
        LippmannSchwinger1D k 1 hk zero_lt_one squareMedium1D hq benchmarkSource1D hf u) ∧
      ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧ spectralRadius ℂ (mbsOperator γ T) < 1 ∧
        ∀ u : Lp ℂ 2 (measure1D 1),
          LippmannSchwinger1D k 1 hk zero_lt_one squareMedium1D hq benchmarkSource1D hf u →
          mbsSeries γ T ψ = u :=
  exists_mbs_convergence_1D benchmarkWavenumber1D_pos zero_lt_one
    isAdmissibleMedium1D_squareMedium1D isAdmissibleMedium1D_squareMedium1D.memLp_measure1D
    (memLp_benchmarkSource1D.mono_exponent le_top)

/-- Third 1D benchmark medium $q(x) = \mathbf{1}_{[0, 1/3]} + 2\,\mathbf{1}_{[2/3, 1]}$ on $[0, 1]$
(Section 4, line 433). -/
def stepsMedium1D (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) (1 / 3) then 1 else if x ∈ Set.Icc (2 / 3 : ℝ) 1 then 2 else 0

theorem isAdmissibleMedium1D_stepsMedium1D : IsAdmissibleMedium1D 1 stepsMedium1D := by
  rw [isAdmissibleMedium1D_def]
  have hm : Measurable stepsMedium1D :=
    Measurable.ite measurableSet_Icc measurable_const
      (Measurable.ite measurableSet_Icc measurable_const measurable_const)
  refine ⟨zero_lt_one, ?_, fun x hx ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · refine memLp_top_of_bound hm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [stepsMedium1D, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · rw [stepsMedium1D]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, by linarith [h1.2]⟩ hx
    · exact absurd ⟨by linarith [h2.1], h2.2⟩ hx
    · rfl
  · rw [stepsMedium1D]; split_ifs <;> norm_num
  · refine ⟨1, one_ne_zero, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with x hx
    rw [stepsMedium1D]
    split_ifs with h1 h2
    · rfl
    · exact absurd ⟨hx.1.le, hx.2.le⟩ h1
    · exact absurd ⟨hx.1.le, hx.2.le⟩ h1
  · refine ⟨2, by norm_num, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1)] with x hx
    rw [stepsMedium1D]
    split_ifs with h1 h2
    · linarith [hx.1, h1.2]
    · rfl
    · exact absurd ⟨hx.1.le, hx.2.le⟩ h2

/-- Unconditional modified Born series convergence for the discontinuous piecewise-constant medium
`stepsMedium1D` at $k = 20\pi$ with source `benchmarkSource1D` (Section 4,
lines 433–447). -/
theorem exists_mbs_convergence_stepsMedium1D :
    let k := benchmarkWavenumber1D
    let hk := benchmarkWavenumber1D_pos
    let hq := isAdmissibleMedium1D_stepsMedium1D.memLp_measure1D
    let hf := memLp_benchmarkSource1D.mono_exponent (p := 2) le_top
    let T := (k : ℂ) ^ 2 • volumePotential1D k 1 hk zero_lt_one
      (fun x ↦ (stepsMedium1D x : ℂ)) hq.ofReal
    let ψ := volumePotential1D k 1 hk zero_lt_one (fun _ ↦ 1) (memLp_top_const 1)
      (hf.toLp benchmarkSource1D)
    (∃! u : Lp ℂ 2 (measure1D 1),
        LippmannSchwinger1D k 1 hk zero_lt_one stepsMedium1D hq benchmarkSource1D hf u) ∧
      ∃ γ : ℂ, 0 < γ.re ∧ 0 < γ.im ∧ spectralRadius ℂ (mbsOperator γ T) < 1 ∧
        ∀ u : Lp ℂ 2 (measure1D 1),
          LippmannSchwinger1D k 1 hk zero_lt_one stepsMedium1D hq benchmarkSource1D hf u →
          mbsSeries γ T ψ = u :=
  exists_mbs_convergence_1D benchmarkWavenumber1D_pos zero_lt_one
    isAdmissibleMedium1D_stepsMedium1D isAdmissibleMedium1D_stepsMedium1D.memLp_measure1D
    (memLp_benchmarkSource1D.mono_exponent le_top)

/-- Closed-form evaluation of the 1D WKB spectral action `wkbAction1D` on a constant contrast
layer $q_{\mathrm{rad}} \equiv c$ over $(0, L)$:
$\int_0^L (1 + q_t(0)/z)^{1/2}\,dx = L(1 + q_t(0)/z)^{1/2}$. -/
theorem wkbAction1D_const (L q₀ c t : ℝ) (z : ℂ) :
    wkbAction1D L q₀ (fun _ ↦ c) t z =
      (L : ℂ) * wkbMomentum1D q₀ (fun _ ↦ c) t 0 z := by
  have hconst : ∀ x, wkbMomentum1D q₀ (fun _ ↦ c) t x z =
      wkbMomentum1D q₀ (fun _ ↦ c) t 0 z := fun x ↦ by
    simp [wkbMomentum1D_def, homotopyProfile_def]
  rw [wkbAction1D_def]
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]

/-! ### Section 3: Two-Dimensional Section 4 Weakly Non-Radial Medium and Source -/

/-- Radial base profile $q_{\mathrm{rad}}(r) = 1.1 + 0.1(1 - r^2)^2$ for the 2D benchmark
(Section 4, line 453). -/
def benchmarkRadial2D (r : ℝ) : ℝ :=
  1.1 + 0.1 * (1 - r ^ 2) ^ 2

/-- Normalized non-radial angular perturbation
$Q(x_1, x_2) = \frac{1}{1.35}[x_1^2 - x_2^2 + 0.35(x_1^4 - 6 x_1^2 x_2^2 + x_2^4)]$
(Section 4, lines 454–461). -/
def benchmarkPerturb2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 1.35) * ((x 0) ^ 2 - (x 1) ^ 2 +
    0.35 * ((x 0) ^ 4 - 6 * (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4))

/-- Polar-coordinate identity $Q(r\cos\theta, r\sin\theta) =
\frac{1}{1.35}(r^2 \cos(2\theta) + 0.35\,r^4 \cos(4\theta))$. -/
theorem benchmarkPerturb2D_polarPoint (r θ : ℝ) :
    benchmarkPerturb2D (polarPoint r θ) =
      (1 / 1.35) * (r ^ 2 * Real.cos (2 * θ) + 0.35 * r ^ 4 * Real.cos (4 * θ)) := by
  rw [benchmarkPerturb2D, polarPoint_apply_zero, polarPoint_apply_one]
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hcos4 : Real.cos (4 * θ) =
      Real.cos θ ^ 4 - 6 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.sin θ ^ 4 := by
    have h4 : 4 * θ = 2 * (2 * θ) := by ring
    rw [h4, Real.cos_two_mul, hcos2]
    linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ
  rw [hcos2, hcos4]
  ring

private theorem sin_nat_mul_two_pi_zero (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add_two_pi]
    exact ih

private theorem integral_cos_nat_mul_zero_two_pi (n : ℕ) (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ))
        (Real.cos ((n : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t))
        (Real.cos ((n : ℝ) * θ) * (n : ℝ)) θ :=
      ((Real.hasDerivAt_sin ((n : ℝ) * θ)).scomp θ
        ((hasDerivAt_id θ).const_mul (n : ℝ))).congr_deriv (by simp [smul_eq_mul, mul_comm])
    simpa [mul_div_cancel_right₀ _ hn_real] using h1.div_const (n : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp [sin_nat_mul_two_pi_zero n]

private theorem integral_cos_two_mul_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) = 0 := by
  simpa using integral_cos_nat_mul_zero_two_pi 2 (by norm_num)

private theorem integral_cos_four_mul_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * θ) = 0 := by
  simpa using integral_cos_nat_mul_zero_two_pi 4 (by norm_num)

/-- Exact zero circular average of `benchmarkPerturb2D` on every circle of radius $r$. -/
theorem radialPart2D_benchmarkPerturb2D (r : ℝ) :
    radialPart2D benchmarkPerturb2D r = 0 := by
  rw [radialPart2D_def]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkPerturb2D (polarPoint r θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / 1.35) * (r ^ 2 * Real.cos (2 * θ) + 0.35 * r ^ 4 * Real.cos (4 * θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ benchmarkPerturb2D_polarPoint r θ
  have h1 : IntervalIntegrable (fun θ ↦ r ^ 2 * Real.cos (2 * θ)) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have h2 : IntervalIntegrable (fun θ ↦ 0.35 * r ^ 4 * Real.cos (4 * θ)) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_mul_zero_two_pi, integral_cos_four_mul_zero_two_pi]
  ring

private theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pointwise bound $|Q(x)| \le 1$ on the closed unit disk $\|x\| \le 1$. -/
theorem abs_benchmarkPerturb2D_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    |benchmarkPerturb2D x| ≤ 1 := by
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
    rw [← norm_sq_fin2]
    nlinarith [norm_nonneg x]
  have h1 : |(x 0) ^ 2 - (x 1) ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h2 : |(x 0) ^ 4 - 6 * (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4| ≤ 1 := by
    have hid : ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 -
        ((x 0) ^ 4 - 6 * (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4) =
        8 * (x 0) ^ 2 * (x 1) ^ 2 := by ring
    have hsum : ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 +
        ((x 0) ^ 4 - 6 * (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4) =
        2 * ((x 0) ^ 2 - (x 1) ^ 2) ^ 2 := by ring
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg ((x 0) ^ 2 + (x 1) ^ 2), sq_nonneg ((x 0) ^ 2 - (x 1) ^ 2)]
  rw [benchmarkPerturb2D, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1.35)]
  have htri := abs_add_le ((x 0) ^ 2 - (x 1) ^ 2)
    (0.35 * ((x 0) ^ 4 - 6 * (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 4))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.35)] at htri
  linarith

theorem memLp_benchmarkPerturb2D : MemLp benchmarkPerturb2D ⊤ (measureBall 2 1) := by
  have hcont : Continuous benchmarkPerturb2D := by unfold benchmarkPerturb2D; fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  have hdom : ∀ᵐ x ∂measureBall 2 1, x ∈ domainBall 2 1 := by
    rw [measureBall_def]; exact ae_restrict_mem (measurableSet_domainBall 2 1)
  filter_upwards [hdom] with x hx
  rw [Real.norm_eq_abs]
  exact abs_benchmarkPerturb2D_le_one (mem_domainBall_iff.mp hx).le

/-- Exact $L^\infty(B_1(0))$ normalization $\|Q\|_\infty = 1$ for `benchmarkPerturb2D`
(Section 4, line 461). -/
theorem eLpNorm_benchmarkPerturb2D_eq_one :
    eLpNorm benchmarkPerturb2D ⊤ (measureBall 2 1) = 1 := by
  have hcont : Continuous benchmarkPerturb2D := by
    unfold benchmarkPerturb2D
    fun_prop
  apply le_antisymm
  · rw [eLpNorm_exponent_top hcont.aestronglyMeasurable, ← ENNReal.ofReal_one]
    refine eLpNormEssSup_le_of_ae_bound (f := benchmarkPerturb2D) (C := (1 : ℝ)) ?_
    have hdom : ∀ᵐ x ∂measureBall 2 1, x ∈ domainBall 2 1 := by
      rw [measureBall_def]
      exact ae_restrict_mem (measurableSet_domainBall 2 1)
    filter_upwards [hdom] with x hx
    rw [Real.norm_eq_abs]
    exact abs_benchmarkPerturb2D_le_one (mem_domainBall_iff.mp hx).le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hx₀_val : benchmarkPerturb2D x₀ = 1 := by
      simp [benchmarkPerturb2D, x₀]; norm_num
    have hca : ContinuousAt benchmarkPerturb2D x₀ := hcont.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca (ε : ℝ) hε
    have hopen : IsOpen (Metric.ball x₀ δ) := Metric.isOpen_ball
    have hne : (Metric.ball x₀ δ ∩ domainBall 2 1).Nonempty := by
      let r : ℝ := 1 - min (δ / 2) (1 / 2)
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
      have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
      have hmin_le1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      have hmin_le2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      refine ⟨v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖v - x₀‖ ^ 2 < δ ^ 2 := by
          rw [norm_sq_fin2]
          have hv0 : (v - x₀) 0 = -min (δ / 2) (1 / 2) := by
            simp [v, x₀, r]
          have hv1 : (v - x₀) 1 = 0 := by simp [v, x₀]
          rw [hv0, hv1]
          nlinarith
        nlinarith [norm_nonneg (v - x₀)]
      · rw [mem_domainBall_iff]
        have hsq : ‖v‖ ^ 2 < 1 ^ 2 := by
          rw [norm_sq_fin2]
          have hv0 : v 0 = 1 - min (δ / 2) (1 / 2) := by simp [v, r]
          have hv1 : v 1 = 0 := by simp [v]
          rw [hv0, hv1]
          nlinarith
        nlinarith [norm_nonneg v]
    have hpos : 0 < measureBall 2 1 (Metric.ball x₀ δ) := measureBall_pos_of_isOpen hopen hne
    have hsub_set : Metric.ball x₀ δ ⊆ {x | (1 : ℝ≥0∞) ≤ ‖benchmarkPerturb2D x‖ₑ + ε} := by
      intro x hx
      have hdist := hball hx
      rw [hx₀_val, Real.dist_eq, abs_lt] at hdist
      have h1 : 1 - (ε : ℝ) ≤ ‖benchmarkPerturb2D x‖ := by
        rw [Real.norm_eq_abs]
        linarith [le_abs_self (benchmarkPerturb2D x), hdist.1]
      have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖benchmarkPerturb2D x‖ + ε := by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (‖benchmarkPerturb2D x‖ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal ‖benchmarkPerturb2D x‖ + ENNReal.ofReal (ε : ℝ) :=
              ENNReal.ofReal_add (norm_nonneg (benchmarkPerturb2D x)) (NNReal.coe_nonneg ε)
          _ = ENNReal.ofReal ‖benchmarkPerturb2D x‖ + ε := by rw [ENNReal.ofReal_coe_nnreal]
      simpa [Real.eNorm_eq_ofReal_abs] using h2
    have hle : (1 : ℝ≥0∞) ≤ eLpNormEssSup benchmarkPerturb2D (measureBall 2 1) + ε := by
      by_contra hlt
      push Not at hlt
      have h0 : measureBall 2 1 {x | eLpNormEssSup benchmarkPerturb2D (measureBall 2 1) <
          ‖benchmarkPerturb2D x‖ₑ} = 0 := meas_eLpNormEssSup_lt
      have hsub2 : Metric.ball x₀ δ ⊆
          {x | eLpNormEssSup benchmarkPerturb2D (measureBall 2 1) < ‖benchmarkPerturb2D x‖ₑ} := by
        intro x hx
        have h1 := hsub_set hx
        by_contra hle2
        rw [Set.mem_ofPred_eq, not_lt] at hle2
        have : (1 : ℝ≥0∞) ≤ eLpNormEssSup benchmarkPerturb2D (measureBall 2 1) + ε := by
          calc (1 : ℝ≥0∞) ≤ ‖benchmarkPerturb2D x‖ₑ + ε := h1
            _ ≤ eLpNormEssSup benchmarkPerturb2D (measureBall 2 1) + ε := by gcongr
        exact not_le_of_gt hlt this
      exact hpos.ne' (le_antisymm ((measure_mono hsub2).trans (le_of_eq h0)) bot_le)
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact hle

/-- Full 2D weakly non-radial medium on $B_1(0) \subset \mathbb{R}^2$ (Section 4,
lines 450–460). -/
def benchmarkMedium2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x‖ ≤ 1 then benchmarkRadial2D ‖x‖ + 0.12 * benchmarkPerturb2D x else 0

theorem memLp_benchmarkMedium2D : MemLp benchmarkMedium2D ⊤ volume := by
  have hcont_pert : Continuous benchmarkPerturb2D := by unfold benchmarkPerturb2D; fun_prop
  have hcont_rad : Continuous benchmarkRadial2D := by unfold benchmarkRadial2D; fun_prop
  have hcont_in : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      benchmarkRadial2D ‖x‖ + 0.12 * benchmarkPerturb2D x) :=
    (hcont_rad.comp continuous_norm).add (continuous_const.mul hcont_pert)
  have hm : Measurable benchmarkMedium2D :=
    Measurable.ite (measurableSet_Iic.preimage continuous_norm.measurable)
      hcont_in.measurable measurable_const
  refine memLp_top_of_bound hm.aestronglyMeasurable 1.5 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [benchmarkMedium2D, Real.norm_eq_abs]
  split_ifs with hx
  · have hq := abs_le.mp (abs_benchmarkPerturb2D_le_one hx)
    have hn : 0 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := ⟨norm_nonneg x, hx⟩
    have h1 : 0 ≤ 1 - ‖x‖ ^ 2 ∧ 1 - ‖x‖ ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hsq : 0 ≤ (1 - ‖x‖ ^ 2) ^ 2 ∧ (1 - ‖x‖ ^ 2) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
    have hr : 1.1 ≤ benchmarkRadial2D ‖x‖ ∧ benchmarkRadial2D ‖x‖ ≤ 1.2 := by
      rw [benchmarkRadial2D]; constructor <;> linarith
    rw [abs_of_nonneg (by linarith [hq.1, hr.1])]
    linarith [hq.2, hr.2]
  · norm_num

/-- Verification that `benchmarkMedium2D` satisfies all hypotheses of `IsWeaklyNonRadialMedium2D`
with $R = 1$ and $\eta = 0.12$. -/
theorem isWeaklyNonRadialMedium2D_benchmarkMedium2D :
    IsWeaklyNonRadialMedium2D 1 benchmarkMedium2D benchmarkRadial2D 0.12 benchmarkPerturb2D := by
  rw [isWeaklyNonRadialMedium2D_def]
  have hcont_pert : Continuous benchmarkPerturb2D := by unfold benchmarkPerturb2D; fun_prop
  have hcont_rad : Continuous benchmarkRadial2D := by unfold benchmarkRadial2D; fun_prop
  refine ⟨zero_lt_one, memLp_benchmarkMedium2D, memLp_benchmarkPerturb2D,
    fun x hx ↦ ?_, fun x ↦ ?_, fun u hu ↦ ?_, fun r hr ↦ ?_,
    fun x hx ↦ ?_, eLpNorm_benchmarkPerturb2D_eq_one⟩
  · simp [benchmarkMedium2D, show ¬ ‖x‖ ≤ 1 by simpa using hx]
  · rw [benchmarkMedium2D]
    split_ifs with hx
    · have hq := (abs_le.mp (abs_benchmarkPerturb2D_le_one hx)).1
      have hr : 1.1 ≤ benchmarkRadial2D ‖x‖ := by
        rw [benchmarkRadial2D]; nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]
      linarith
    · exact le_rfl
  · rw [mem_sphere_zero_iff_norm] at hu
    refine ⟨1.1 + 0.12 * benchmarkPerturb2D u, ?_, ?_⟩
    · have hq := (abs_le.mp (abs_benchmarkPerturb2D_le_one hu.le)).1
      linarith
    · have hlim :
          Tendsto (fun r : ℝ ↦ benchmarkRadial2D ‖r • u‖ + 0.12 * benchmarkPerturb2D (r • u))
          (𝓝[<] 1) (𝓝 (1.1 + 0.12 * benchmarkPerturb2D u)) := by
        have h1 : Tendsto (fun r : ℝ ↦ benchmarkRadial2D ‖r • u‖) (𝓝[<] 1) (𝓝 1.1) := by
          have hval : benchmarkRadial2D ‖(1 : ℝ) • u‖ = 1.1 := by
            simp [benchmarkRadial2D, hu]
          rw [← hval]
          exact ((hcont_rad.comp continuous_norm).continuousAt.comp
            ((continuous_id.smul continuous_const).continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
        have h2 : Tendsto (fun r : ℝ ↦ 0.12 * benchmarkPerturb2D (r • u)) (𝓝[<] 1)
            (𝓝 (0.12 * benchmarkPerturb2D u)) := by
          have hval : 0.12 * benchmarkPerturb2D ((1 : ℝ) • u) = 0.12 * benchmarkPerturb2D u := by
            simp
          rw [← hval]
          exact ((continuous_const.mul hcont_pert).continuousAt.comp
            ((continuous_id.smul continuous_const).continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
        exact h1.add h2
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      simp [benchmarkMedium2D, norm_smul, hu, abs_of_pos hr.1, hr.2.le]
  · have hcongr : radialPart2D benchmarkMedium2D r =
        radialPart2D (fun x ↦ benchmarkRadial2D ‖x‖ + 0.12 * benchmarkPerturb2D x) r := by
      rw [radialPart2D_def, radialPart2D_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hnorm_le : ‖polarPoint r θ‖ ≤ 1 := by
        rw [norm_polarPoint_of_nonneg hr.1]; exact hr.2
      rw [benchmarkMedium2D]
      simp only [hnorm_le, ↓reduceIte]
    rw [hcongr, radialPart2D_def]
    have hpol_cont : Continuous (polarPoint r) :=
      continuous_polarPoint.comp (continuous_const.prodMk continuous_id)
    have h1 : IntervalIntegrable (fun θ ↦ benchmarkRadial2D ‖polarPoint r θ‖)
        volume 0 (2 * Real.pi) :=
      (hcont_rad.comp (continuous_norm.comp hpol_cont)).intervalIntegrable 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun θ ↦ 0.12 * benchmarkPerturb2D (polarPoint r θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hcont_pert.comp hpol_cont)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, mul_add]
    have hrad_id : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkRadial2D ‖polarPoint r θ‖ =
        benchmarkRadial2D r := by
      rw [← radialPart2D_def (fun x ↦ benchmarkRadial2D ‖x‖),
        radialPart2D_radial benchmarkRadial2D hr.1]
    have hpert_id : (2 * Real.pi)⁻¹ *
        (0.12 * ∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkPerturb2D (polarPoint r θ)) = 0 := by
      have hp := radialPart2D_benchmarkPerturb2D r
      rw [radialPart2D_def] at hp
      calc (2 * Real.pi)⁻¹ *
              (0.12 * ∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkPerturb2D (polarPoint r θ))
          = 0.12 * ((2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkPerturb2D (polarPoint r θ)) := by ring
        _ = 0.12 * 0 := by rw [hp]
        _ = 0 := mul_zero _
    rw [hrad_id, hpert_id, add_zero]
  · simp [benchmarkMedium2D, (mem_domainBall_iff.mp hx).le]

/-- Wavenumber $k = 12$ used for the 2D benchmark on $B_1(0)$ (Section 4,
line 467). -/
def benchmarkWavenumber2D : ℝ := 12

theorem benchmarkWavenumber2D_pos : 0 < benchmarkWavenumber2D := by
  rw [benchmarkWavenumber2D]; norm_num

/-- Compactly supported 2D benchmark source
$f(x_1, x_2) = k^2 \beta(\sqrt{(x_1 + 0.36)^2 + (x_2 - 0.08)^2} / 0.34) e^{0.4 i k x_1}$
with $k = 12$ (Section 4, lines 463–470). -/
def benchmarkSource2D (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((benchmarkWavenumber2D ^ 2 *
      bumpBeta (Real.sqrt ((x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2) / 0.34) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((0.4 * benchmarkWavenumber2D * x 0 : ℝ) : ℂ))

/-- Support containment $\mathrm{supp}(f) \subset B_1(0)$ for `benchmarkSource2D`. -/
theorem support_benchmarkSource2D_subset_domainBall :
    Function.support benchmarkSource2D ⊆ domainBall 2 1 := by
  intro x hx
  rw [Function.mem_support, benchmarkSource2D] at hx
  have hbeta_ne : bumpBeta (Real.sqrt ((x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2) / 0.34) ≠ 0 := by
    intro h0; apply hx; simp [h0]
  have hlt1 : Real.sqrt ((x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2) / 0.34 < 1 := by
    by_contra hge; push Not at hge; exact hbeta_ne (bumpBeta_of_one_le hge)
  have hsqrt : Real.sqrt ((x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2) < 0.34 :=
    (div_lt_one (by norm_num)).mp hlt1
  have hsq : (x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2 < 0.34 ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2),
      Real.sqrt_nonneg ((x 0 + 0.36) ^ 2 + (x 1 - 0.08) ^ 2)]
  rw [mem_domainBall_iff]
  have hnorm_sq : ‖x‖ ^ 2 < 1 := by
    rw [norm_sq_fin2]
    have hx0_sq : (x 0 + 0.36) ^ 2 < 0.34 ^ 2 := by linarith [sq_nonneg (x 1 - 0.08)]
    have hx1_sq : (x 1 - 0.08) ^ 2 < 0.34 ^ 2 := by linarith [sq_nonneg (x 0 + 0.36)]
    have hx0 : -0.7 < x 0 ∧ x 0 < -0.02 := ⟨by nlinarith, by nlinarith⟩
    have hx1 : -0.26 < x 1 ∧ x 1 < 0.42 := ⟨by nlinarith, by nlinarith⟩
    nlinarith
  nlinarith [norm_nonneg x]

/-! ### Section 4: Nonzero $m = 1$ Spectral Correction and Minimax Contractivity -/

private theorem integral_cos_six_mul_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (6 * θ) = 0 := by
  simpa using integral_cos_nat_mul_zero_two_pi 6 (by norm_num)

/-- Exact angular pairing between `benchmarkPerturb2D` and the squared $m = 1$ angular mode
$\cos^2\theta$:
$\int_0^{2\pi} Q(r\cos\theta, r\sin\theta)\cos^2\theta\,d\theta = \frac{\pi r^2}{2.7}$. -/
theorem integral_benchmarkPerturb2D_mul_cos_sq (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), benchmarkPerturb2D (polarPoint r θ) * Real.cos θ ^ 2 =
      Real.pi * r ^ 2 / 2.7 := by
  let g : ℝ → ℝ := fun θ ↦
    (1 / 1.35) * ((r ^ 2 / 4) +
      (r ^ 2 / 2 + 0.35 * r ^ 4 / 4) * Real.cos (2 * θ) +
      (r ^ 2 / 4 + 0.35 * r ^ 4 / 2) * Real.cos (4 * θ) +
      (0.35 * r ^ 4 / 4) * Real.cos (6 * θ))
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      benchmarkPerturb2D (polarPoint r θ) * Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [benchmarkPerturb2D_polarPoint]
    have hcos2 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_two_mul]; ring
    have hcos4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have hcos2_sq : Real.cos (2 * θ) ^ 2 = (1 + Real.cos (4 * θ)) / 2 := by
      linarith
    have hprod : Real.cos (4 * θ) * Real.cos (2 * θ) =
        (Real.cos (6 * θ) + Real.cos (2 * θ)) / 2 := by
      have hsum := Real.cos_add (4 * θ) (2 * θ)
      have hsub := Real.cos_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at hsum
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at hsub
      linarith
    dsimp only [g]
    calc (1 / 1.35) * (r ^ 2 * Real.cos (2 * θ) + 0.35 * r ^ 4 * Real.cos (4 * θ)) *
            Real.cos θ ^ 2
        = (1 / 1.35) * (r ^ 2 * (Real.cos (2 * θ) + Real.cos (2 * θ) ^ 2) / 2 +
            0.35 * r ^ 4 * (Real.cos (4 * θ) + Real.cos (4 * θ) * Real.cos (2 * θ)) / 2) := by
          rw [hcos2]; ring
      _ = (1 / 1.35) * ((r ^ 2 / 4) +
            (r ^ 2 / 2 + 0.35 * r ^ 4 / 4) * Real.cos (2 * θ) +
            (r ^ 2 / 4 + 0.35 * r ^ 4 / 2) * Real.cos (4 * θ) +
            (0.35 * r ^ 4 / 4) * Real.cos (6 * θ)) := by
          rw [hcos2_sq, hprod]; ring
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ r ^ 2 / 4) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun θ ↦ (r ^ 2 / 2 + 0.35 * r ^ 4 / 4) * Real.cos (2 * θ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi4 : IntervalIntegrable (fun θ ↦ (r ^ 2 / 4 + 0.35 * r ^ 4 / 2) * Real.cos (4 * θ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi6 : IntervalIntegrable (fun θ ↦ (0.35 * r ^ 4 / 4) * Real.cos (6 * θ))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [hcongr]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi0.add hi2).add hi4) hi6,
    intervalIntegral.integral_add (hi0.add hi2) hi4,
    intervalIntegral.integral_add hi0 hi2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_two_mul_zero_two_pi, integral_cos_four_mul_zero_two_pi,
    integral_cos_six_mul_zero_two_pi]
  ring

/-- Normalized first angular cosine mode $x_1 / \|x\|$ on $\mathbb{R}^2 \setminus \{0\}$
(equal to $\cos\theta$ at $x = (r\cos\theta, r\sin\theta)$ for $r > 0$). -/
def mode1Cos2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else x 0 / ‖x‖

theorem mode1Cos2D_polarPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    mode1Cos2D (polarPoint r θ) = Real.cos θ := by
  have hnorm : ‖polarPoint r θ‖ = r := norm_polarPoint_of_nonneg hr.le θ
  have hne : polarPoint r θ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; linarith
  simp [mode1Cos2D, hne, hnorm, mul_div_cancel_left₀ _ hr.ne']

/-- Exact polar reduction of $\int_{B_1} Q(x) \varphi(x)^2\,dx$ for any $m = 1$ separated mode
$\varphi(x) = \varphi_{\mathrm{rad}}(\|x\|)\cos\theta$ in the Section 4 benchmark perturbation
`benchmarkPerturb2D`. -/
theorem integral_benchmarkPerturb2D_mul_mode1_sq {φ : Lp ℂ 2 (measureBall 2 1)}
    {φRad : ℝ → ℂ}
    (hφ_mode : ∀ᵐ x ∂measureBall 2 1, φ x = φRad ‖x‖ * (mode1Cos2D x : ℂ)) :
    (∫ x, (benchmarkPerturb2D x : ℂ) * φ x ^ 2 ∂measureBall 2 1) =
      ((Real.pi / 2.7 : ℝ) : ℂ) *
        ∫ r in Set.Ioc (0 : ℝ) 1, ((r ^ 3 : ℝ) : ℂ) * φRad r ^ 2 := by
  have hQ : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (benchmarkPerturb2D x : ℂ))
      ⊤ (measureBall 2 1) :=
    memLp_benchmarkPerturb2D.ofReal
  have hcongr : (∫ x, (benchmarkPerturb2D x : ℂ) * φ x ^ 2 ∂measureBall 2 1) =
      ∫ x, (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2
        ∂measureBall 2 1 :=
    integral_congr_ae (hφ_mode.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  have hint_ball : IntegrableOn
      (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
      (domainBall 2 1) volume := by
    rw [IntegrableOn, ← measureBall_def]
    refine ((Lp.memLp (mulBoundedCLM (measureBall 2 1)
        (fun x ↦ (benchmarkPerturb2D x : ℂ)) hQ φ)).integrable_mul (Lp.memLp φ)).congr ?_
    filter_upwards [coeFn_mulBoundedCLM (measureBall 2 1) hQ φ, hφ_mode] with x hx1 hx2
    rw [Pi.mul_apply, hx1, hx2]; ring
  rw [measureBall_def, ← integral_indicator (measurableSet_domainBall 2 1)]
  have hint_vol : Integrable ((domainBall 2 1).indicator
      (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)) volume :=
    hint_ball.integrable_indicator (measurableSet_domainBall 2 1)
  rw [MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi hint_vol]
  have hIoo : (∫ r in Set.Ioi (0 : ℝ),
      r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (domainBall 2 1).indicator
          (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
          (MeasureTheory.polarVec2D r θ)) =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (domainBall 2 1).indicator
            (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
            (MeasureTheory.polarVec2D r θ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr0 : 0 < r
    · by_cases hr1 : r < 1
      · simp [Set.mem_Ioi.mpr hr0, Set.mem_Ioo.mpr ⟨hr0, hr1⟩]
      · have hnot : r ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hr1 h.2
        have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (domainBall 2 1).indicator
              (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
              (MeasureTheory.polarVec2D r θ)) = 0 := by
          have hfn : ∀ θ, (domainBall 2 1).indicator
              (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
              (MeasureTheory.polarVec2D r θ) = 0 := fun θ ↦ by
            refine Set.indicator_of_notMem ?_ _
            rw [mem_domainBall_iff, MeasureTheory.norm_polarVec2D_of_nonneg hr0.le]
            exact hr1
          simp [hfn]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_notMem hnot,
          hzero, smul_zero]
    · simp [hr0]
  rw [hIoo, MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hpv : ∀ θ, MeasureTheory.polarVec2D r θ = polarPoint r θ := fun θ ↦ by
    ext i; fin_cases i <;> simp
  have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (domainBall 2 1).indicator
        (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
        (MeasureTheory.polarVec2D r θ)) =
      φRad r ^ 2 * ((Real.pi * r ^ 2 / 2.7 : ℝ) : ℂ) := by
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (domainBall 2 1).indicator
          (fun x ↦ (benchmarkPerturb2D x : ℂ) * (φRad ‖x‖ * (mode1Cos2D x : ℂ)) ^ 2)
          (MeasureTheory.polarVec2D r θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          φRad r ^ 2 * ((benchmarkPerturb2D (polarPoint r θ) * Real.cos θ ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hpv]
      have hmem : polarPoint r θ ∈ domainBall 2 1 := by
        rw [mem_domainBall_iff, norm_polarPoint_of_nonneg hr.1.le]; exact hr.2
      rw [Set.indicator_of_mem hmem, norm_polarPoint_of_nonneg hr.1.le,
        mode1Cos2D_polarPoint hr.1]
      push_cast; ring
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_benchmarkPerturb2D_mul_cos_sq r]
  rw [hinner, Complex.real_smul]
  push_cast; ring

/-- Nonzero first-order non-radial spectral correction $\mu \ne 0$ for any $m = 1$ separated
angular mode in the Section 4 benchmark medium `benchmarkMedium2D` (main.tex,
lines 450–461). -/
theorem firstOrder_spectral_correction_2D_ne_zero_of_mode1 {k : ℝ} (hk : 0 < k)
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (benchmarkRadial2D ‖x‖ : ℂ))
      ⊤ (measureBall 2 1)}
    {hQ : MemLp (fun x ↦ (benchmarkPerturb2D x : ℂ)) ⊤ (measureBall 2 1)}
    {lam μ : ℂ} (hlam : lam ≠ 0) {φ ψ : Lp ℂ 2 (measureBall 2 1)}
    (hφ : ((k : ℂ) ^ 2 • volumePotential2D k 1 hk zero_lt_one
      (fun x ↦ (benchmarkRadial2D ‖x‖ : ℂ)) hqRad) φ = lam • φ)
    (habc : SatisfiesFirstOrderPerturbation2D k 1 hk zero_lt_one
      benchmarkRadial2D hqRad benchmarkPerturb2D hQ lam μ φ ψ)
    {φRad : ℝ → ℂ}
    (hφ_mode : ∀ᵐ x ∂measureBall 2 1, φ x = φRad ‖x‖ * (mode1Cos2D x : ℂ))
    (hr_ne : (∫ r in Set.Ioc (0 : ℝ) 1, ((r ^ 3 : ℝ) : ℂ) * φRad r ^ 2) ≠ 0)
    (hden : (∫ x, (benchmarkRadial2D ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 2 1) ≠ 0) :
    μ ≠ 0 := by
  have hmu := firstOrder_spectral_correction_2D hk zero_lt_one hφ habc hden
  rw [hmu, integral_benchmarkPerturb2D_mul_mode1_sq hφ_mode]
  have hc_ne : ((Real.pi / 2.7 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero Real.pi_ne_zero (by norm_num : (2.7 : ℝ) ≠ 0))
  exact mul_ne_zero hlam (div_ne_zero (mul_ne_zero hc_ne hr_ne) hden)

/-- Strict minimax contractivity $\varrho_{\mathrm{opt}} < 1$ on `admissibleBox` for the
Section 4 2D benchmark tail radius $\delta = 0.25$ (Section 4, line 494):
whenever the retained estimated eigenvalues $\widehat{\Lambda}$ lie in the cone
$(1 - \mathrm{Re}\,\hat{\lambda}) + M\,\mathrm{Im}\,\hat{\lambda} > 0$ with
$0 < M$ and $\frac{1}{4}\sqrt{1 + M^2} < 1$ (for example any cone with slope $0 < M < \sqrt{15}$),
there exists a minimax optimal preconditioner $\gamma_{\mathrm{opt}} \in
[0, \gamma_{\mathrm{Re,max}}] \times [0, \gamma_{\mathrm{Im,max}}]$ achieving
`contractionMetric Λhat 0.25 γOpt < 1`. -/
theorem exists_strict_minimax_contraction_section4_2D {γReMax γImMax : ℝ}
    (hRe : 0 < γReMax) (hIm : 0 < γImMax) {Λhat : Finset ℂ}
    (hcone : ∃ M > 0, (0.25 : ℝ) * Real.sqrt (1 + M ^ 2) < 1 ∧
      ∀ lam ∈ Λhat, 0 < (1 - lam.re) + M * lam.im) :
    ∃ γOpt ∈ admissibleBox γReMax γImMax,
      (∀ γ ∈ admissibleBox γReMax γImMax,
        contractionMetric Λhat 0.25 γOpt ≤ contractionMetric Λhat 0.25 γ) ∧
      contractionMetric Λhat 0.25 γOpt < 1 := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_lt⟩ :=
    exists_mem_admissibleBox_contractionMetric_lt_one hRe hIm hcone
  obtain ⟨γOpt, hγOpt_mem, hγOpt_min⟩ :=
    exists_min_contractionMetric_on_admissibleBox hRe.le hIm.le Λhat 0.25
  exact ⟨γOpt, hγOpt_mem, hγOpt_min, lt_of_le_of_lt (hγOpt_min γ₀ hγ₀_mem) hγ₀_lt⟩

end Papers.arxiv_2610_23428

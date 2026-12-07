module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2606_23841.BezierDistribution

/-!
# Bézier Probability Measures, Convolutions, Inverse-Transform Quantiles, and Empirical MSE

Formalization of Bézier probability measures, cumulative distribution functions, probability density
functions, fundamental-theorem-of-calculus derivatives, parametric and real-line convolution CDF
formulas, inverse-transform quantile sampling, and the empirical CDF
and parametric mean squared error fitting objective from Sections 2.1, 3, and 5 of Leiva, Medaglia,
and Zuluaga (`arXiv:2606.23841v1`).

## Main declarations

- **Bézier probability measure, CDF, PDF, and derivative**:
  `bezierMeasure`, `bezierCdf`, `bezierPdf`, `isProbabilityMeasure_bezierMeasure`,
  `bezierCdf_bezierCoord_eq`, `bezierCdf_eq_zero_of_le`, `bezierCdf_eq_one_of_le`,
  `bezierCdf_eq_comp_bezierParamInv`, `bezierPdf_bezierCoord_eq`, `continuousOn_bezierPdf`,
  `bezierMeasure_eq_withDensity_bezierPdf`, `integral_bezierMeasure_eq_parametric_integral`,
  `integral_bezierMeasure_eq_real_integral`, `hasDerivAt_bezierCdf`,
  `deriv_bezierCdf_eq_bezierPdf`.
- **Inverse-transform sampling and independent convolution**:
  `bezierQuantile`, `bezierCdf_bezierQuantile`, `bezierQuantile_bezierCdf`,
  `map_volume_Icc_bezierQuantile_eq_bezierMeasure`, `shiftedCounterexampleX`,
  `inverseTransform_shiftedCounterexample_witness`,
  `cdf_add_indepFun_bezier_eq_parametric_integral`, `cdf_add_indepFun_bezier_eq_real_integral`.
- **Empirical CDF bridge and parametric MSE objective**:
  `empiricalCdfOfFintype_fin_eq_sum_ite`, `empiricalCdfOfFintype_mem_Icc`,
  `empiricalCdfOfFintype_eq_zero_of_forall_lt`, `empiricalCdfOfFintype_eq_one_of_forall_le`,
  `bezierMseObj`, `bezierMseObj_def`, `bezierMseObj_apply`, `bezierMseObj_nonneg`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Sections 2.1, 3, 5):
- Section 2.1 (`main.tex:189-208`, Eqs. (2)–(3)): `bezierMeasure`, `bezierCdf`, `bezierPdf`,
  `bezierCdf_bezierCoord_eq`, `bezierPdf_bezierCoord_eq`, `continuousOn_bezierPdf`,
  `hasDerivAt_bezierCdf`, `deriv_bezierCdf_eq_bezierPdf`.
- Section 3 (`main.tex:210-233`, Eq. (4a)):
  `empiricalCdfOfFintype_fin_eq_sum_ite`, `empiricalCdfOfFintype_mem_Icc`,
  `empiricalCdfOfFintype_eq_zero_of_forall_lt`, `empiricalCdfOfFintype_eq_one_of_forall_le`,
  `bezierMseObj`, `bezierMseObj_nonneg`.
- Section 5 (`main.tex:472-483`, Eq. (15)): `bezierCdf_eq_comp_bezierParamInv`,
  `bezierQuantile`, `bezierCdf_bezierQuantile`, `bezierQuantile_bezierCdf`,
  `map_volume_Icc_bezierQuantile_eq_bezierMeasure`,
  `inverseTransform_shiftedCounterexample_witness`,
  `cdf_add_indepFun_bezier_eq_parametric_integral`, `cdf_add_indepFun_bezier_eq_real_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Bézier probability measure, CDF, PDF, quantile, and convolution identity -/

section ProbabilityAndConvolution

/-- Real probability law of a degree-$n$ Bézier distribution, defined as the pushforward along
$P_x$ of the measure on $[0, 1]$ with density $P_z'$. -/
@[expose]
noncomputable def bezierMeasure (n : ℕ) (x z : Fin (n + 1) → ℝ) : Measure ℝ :=
  ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
    (fun t ↦ ENNReal.ofReal (deriv (bezierCoord n z) t))).map (bezierCoord n x)

/-- Definitional unfolding of `bezierMeasure`. -/
lemma bezierMeasure_def (n : ℕ) (x z : Fin (n + 1) → ℝ) :
    bezierMeasure n x z =
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv (bezierCoord n z) t))).map (bezierCoord n x) := rfl

/-- Cumulative distribution function of `bezierMeasure n x z` as a `StieltjesFunction ℝ`. -/
@[expose]
noncomputable def bezierCdf (n : ℕ) (x z : Fin (n + 1) → ℝ) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (bezierMeasure n x z)

/-- Definitional unfolding of `bezierCdf`. -/
lemma bezierCdf_def (n : ℕ) (x z : Fin (n + 1) → ℝ) :
    bezierCdf n x z = ProbabilityTheory.cdf (bezierMeasure n x z) := rfl

/-- Real-line probability density function of a Bézier distribution, supported on $(x_0, x_n)$ and
given there by $f_X(u) = f_X(P_x^{-1}(u); n, \mathbf{x}, \mathbf{z})$. -/
@[expose]
noncomputable def bezierPdf (n : ℕ) (x z : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (x 0) (x (Fin.last n)) then
    bezierParametricPdf n x z (bezierParamInv n x u)
  else 0

/-- Definitional unfolding of `bezierPdf`. -/
lemma bezierPdf_def (n : ℕ) (x z : Fin (n + 1) → ℝ) (u : ℝ) :
    bezierPdf n x z u =
      if u ∈ Set.Ioo (x 0) (x (Fin.last n)) then
        bezierParametricPdf n x z (bezierParamInv n x u)
      else 0 := rfl

private lemma setLIntegral_deriv_bezierCoord_Icc {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (deriv (bezierCoord n p.2) s) =
      ENNReal.ofReal (bezierCoord n p.2 t) := by
  have hcont := continuous_deriv_bezierCoord n p.2
  have hint : IntegrableOn (deriv (bezierCoord n p.2)) (Set.Icc 0 t) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), 0 ≤ deriv (bezierCoord n p.2) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun s hs ↦ hp.2.2.2.2.2 s ⟨hs.1, hs.2.trans ht.2⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := bezierCoord n p.2) (f' := deriv (bezierCoord n p.2))
    (fun s _ ↦ differentiable_bezierCoord.differentiableAt.hasDerivAt)
    (hcont.intervalIntegrable 0 t)
  rw [hftc, bezierCoord_zero, hp.2.2.1, sub_zero]

/-- For every $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$, `bezierMeasure n p.1 p.2` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_bezierMeasure {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    IsProbabilityMeasure (bezierMeasure n p.1 p.2) := by
  have : IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv (bezierCoord n p.2) t))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict MeasurableSet.univ,
      Set.univ_inter,
      setLIntegral_deriv_bezierCoord_Icc hp (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      bezierCoord_one, hp.2.2.2.1, ENNReal.ofReal_one]
  rw [bezierMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_bezierCoord.measurable.aemeasurable).mpr this

/-- Parametric CDF identity $F_X(P_x(t; n, \mathbf{x})) = P_z(t; n, \mathbf{z})$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $t \in [0, 1]$. -/
theorem bezierCdf_bezierCoord_eq {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bezierCdf n p.1 p.2 (bezierCoord n p.1 t) = bezierCoord n p.2 t := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  rw [bezierCdf_def, ProbabilityTheory.cdf_eq_real, bezierMeasure_def,
    map_measureReal_apply continuous_bezierCoord.measurable measurableSet_Iic,
    measureReal_def, withDensity_apply _ (continuous_bezierCoord.measurable measurableSet_Iic),
    Measure.restrict_restrict (continuous_bezierCoord.measurable measurableSet_Iic)]
  have hset : bezierCoord n p.1 ⁻¹' Set.Iic (bezierCoord n p.1 t) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc 0 t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
    refine ⟨fun hs ↦ ⟨hs.2.1, ?_⟩, fun hs ↦ ⟨?_, hs.1, hs.2.trans ht.2⟩⟩
    · by_contra hgt
      exact absurd (strictMonoOn_bezierCoord_fst hp ht hs.2 (lt_of_not_ge hgt)) (not_lt.mpr hs.1)
    · exact (strictMonoOn_bezierCoord_fst hp).monotoneOn ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
  rw [hset, setLIntegral_deriv_bezierCoord_Icc hp ht,
    ENNReal.toReal_ofReal (bezierCoord_snd_mem_Icc hp ht).1]

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $u \le a$, `bezierCdf n p.1 p.2 u = 0`. -/
theorem bezierCdf_eq_zero_of_le {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ≤ a) :
    bezierCdf n p.1 p.2 u = 0 := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  have hle : bezierCdf n p.1 p.2 u ≤ bezierCdf n p.1 p.2 (bezierCoord n p.1 0) := by
    rw [bezierCoord_zero, hp.1]
    exact (bezierCdf n p.1 p.2).mono hu
  rw [bezierCdf_bezierCoord_eq hp ⟨le_rfl, zero_le_one⟩, bezierCoord_zero, hp.2.2.1] at hle
  exact le_antisymm hle (ProbabilityTheory.cdf_nonneg _ u)

/-- For $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $b \le u$, `bezierCdf n p.1 p.2 u = 1`. -/
theorem bezierCdf_eq_one_of_le {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : b ≤ u) :
    bezierCdf n p.1 p.2 u = 1 := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  have hge : bezierCdf n p.1 p.2 (bezierCoord n p.1 1) ≤ bezierCdf n p.1 p.2 u := by
    rw [bezierCoord_one, hp.2.1]
    exact (bezierCdf n p.1 p.2).mono hu
  rw [bezierCdf_bezierCoord_eq hp ⟨zero_le_one, le_rfl⟩, bezierCoord_one, hp.2.2.2.1] at hge
  exact le_antisymm (ProbabilityTheory.cdf_le_one _ u) hge

/-- Explicit functional representation $F_X(u) = P_z(P_x^{-1}(u); n, \mathbf{z})$ on $[a, b]$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem bezierCdf_eq_comp_bezierParamInv {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    bezierCdf n p.1 p.2 u = bezierCoord n p.2 (bezierParamInv n p.1 u) := by
  conv_lhs => rw [← bezierCoord_bezierParamInv hp hu]
  exact bezierCdf_bezierCoord_eq hp (bezierParamInv_mem_Icc hp hu)

/-- Inverse-transform quantile map $F_X^{-1}(q) = P_x(P_z^{-1}(q); n, \mathbf{x})$ for
$q \in [0, 1]$ (Section 5, inverse-transform sampling of a Bézier random variable). -/
@[expose]
noncomputable def bezierQuantile (n : ℕ) (x z : Fin (n + 1) → ℝ) (q : ℝ) : ℝ :=
  bezierCoord n x (bezierParamInv n z q)

/-- Definitional unfolding of `bezierQuantile`. -/
lemma bezierQuantile_def (n : ℕ) (x z : Fin (n + 1) → ℝ) (q : ℝ) :
    bezierQuantile n x z q = bezierCoord n x (bezierParamInv n z q) := rfl

/-- Right-inverse identity $F_X(F_X^{-1}(q)) = q$ for $q \in [0, 1]$ and any
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem bezierCdf_bezierQuantile {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bezierCdf n p.1 p.2 (bezierQuantile n p.1 p.2 q) = q := by
  rw [bezierQuantile_def, bezierCdf_bezierCoord_eq hp (bezierParamInv_snd_mem_Icc hp hq),
    bezierCoord_snd_bezierParamInv hp hq]

/-- Left-inverse identity $F_X^{-1}(F_X(u)) = u$ for $u \in [a, b]$ and any
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem bezierQuantile_bezierCdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    bezierQuantile n p.1 p.2 (bezierCdf n p.1 p.2 u) = u := by
  rw [bezierQuantile_def, bezierCdf_eq_comp_bezierParamInv hp hu,
    bezierParamInv_snd_bezierCoord hp (bezierParamInv_mem_Icc hp hu),
    bezierCoord_bezierParamInv hp hu]

/-- Inverse-transform sampling law: pushing forward `volume.restrict (Set.Icc 0 1)` along
`bezierQuantile n p.1 p.2` reproduces `bezierMeasure n p.1 p.2` for every
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem map_volume_Icc_bezierQuantile_eq_bezierMeasure {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (bezierQuantile n p.1 p.2) =
      bezierMeasure n p.1 p.2 := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  have hmeas_q : AEMeasurable (bezierQuantile n p.1 p.2) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuous_bezierCoord.measurable.comp_aemeasurable
      ((continuousOn_bezierParamInv_snd hp).aemeasurable measurableSet_Icc)
  have hprob_q : IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (bezierQuantile n p.1 p.2)) := by
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine ⟨?_⟩; simp [Real.volume_Icc]
    exact (Measure.isProbabilityMeasure_map_iff hmeas_q).mpr this
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun u ↦ ?_)
  rw [ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply_of_aemeasurable hmeas_q measurableSet_Iic,
    measureReal_def, Measure.restrict_apply' measurableSet_Icc, ← bezierCdf_def]
  by_cases hu_lt : u < a
  · have hemp : bezierQuantile n p.1 p.2 ⁻¹' Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hqu hq
      have hge := (bezierCoord_fst_mem_Icc hp (bezierParamInv_snd_mem_Icc hp hq)).1
      dsimp only at hge
      rw [← bezierQuantile_def] at hge
      linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, bezierCdf_eq_zero_of_le hp hu_lt.le]
  · have ha_le : a ≤ u := not_lt.mp hu_lt
    have hpre : bezierQuantile n p.1 p.2 ⁻¹' Set.Iic u ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc 0 (bezierCdf n p.1 p.2 u) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      refine ⟨fun ⟨hqu, hq0, hq1⟩ ↦ ⟨hq0, ?_⟩, fun ⟨hq0, hqu⟩ ↦ ⟨?_, hq0, ?_⟩⟩
      · have hmono := (bezierCdf n p.1 p.2).mono hqu
        rwa [bezierCdf_bezierQuantile hp ⟨hq0, hq1⟩] at hmono
      · by_cases hb_u : b ≤ u
        · have hq1 : q ≤ 1 := hqu.trans (ProbabilityTheory.cdf_le_one _ u)
          have hle_b := (bezierCoord_fst_mem_Icc hp (bezierParamInv_snd_mem_Icc hp ⟨hq0, hq1⟩)).2
          exact hle_b.trans hb_u
        · have hu_ab : u ∈ Set.Icc a b := ⟨ha_le, (not_le.mp hb_u).le⟩
          have hq1 : q ≤ 1 := hqu.trans (ProbabilityTheory.cdf_le_one _ u)
          have hmono := (strictMonoOn_bezierCoord_fst hp).monotoneOn
          have hinv_le : bezierParamInv n p.2 q ≤ bezierParamInv n p.2 (bezierCdf n p.1 p.2 u) :=
            (strictMonoOn_bezierParamInv_snd hp).monotoneOn ⟨hq0, hq1⟩
              ⟨ProbabilityTheory.cdf_nonneg _ u, ProbabilityTheory.cdf_le_one _ u⟩ hqu
          have hres := hmono (bezierParamInv_snd_mem_Icc hp ⟨hq0, hq1⟩)
            (bezierParamInv_snd_mem_Icc hp ⟨ProbabilityTheory.cdf_nonneg _ u,
              ProbabilityTheory.cdf_le_one _ u⟩) hinv_le
          dsimp only at hres
          rw [← bezierQuantile_def, ← bezierQuantile_def, ← bezierCdf_def,
            bezierQuantile_bezierCdf hp hu_ab] at hres
          exact hres
      · exact hqu.trans (ProbabilityTheory.cdf_le_one _ u)
    rw [hpre, Real.volume_Icc, sub_zero, bezierCdf_def,
      ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg _ u)]

/-- Shifted degree-$3$ $x$-control coordinates $(2, 19/5, 16/5, 5)$ on support $[2, 5]$. -/
@[expose]
noncomputable def shiftedCounterexampleX : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2, (19 / 5 : ℝ), (16 / 5 : ℝ), 5]

/-- Non-vacuity witness for inverse-transform sampling on a non-`[0, 1]` support `[2, 5]` with
an interior zero of $P_z'$ (shifted Example 1: `(shiftedCounterexampleX, counterexampleZ)`). -/
theorem inverseTransform_shiftedCounterexample_witness :
    (shiftedCounterexampleX, counterexampleZ) ∈ bezierValidSet 3 2 5 ∧
      deriv (bezierCoord 3 counterexampleZ) (1 / 2) = 0 ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        bezierCdf 3 shiftedCounterexampleX counterexampleZ
          (bezierQuantile 3 shiftedCounterexampleX counterexampleZ q) = q) ∧
      (∀ u ∈ Set.Icc (2 : ℝ) 5,
        bezierQuantile 3 shiftedCounterexampleX counterexampleZ
          (bezierCdf 3 shiftedCounterexampleX counterexampleZ u) = u) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
          (bezierQuantile 3 shiftedCounterexampleX counterexampleZ) =
        bezierMeasure 3 shiftedCounterexampleX counterexampleZ := by
  have hvalid : (shiftedCounterexampleX, counterexampleZ) ∈ bezierValidSet 3 2 5 := by
    have hcz := counterexample_mem_bezierValidSet_diff_bezierMonotoneSet.1
    rw [mem_bezierValidSet_iff]
    refine ⟨by simp [shiftedCounterexampleX], by simp [shiftedCounterexampleX, Fin.last],
      hcz.2.2.1, hcz.2.2.2.1, ?_, ?_⟩
    · intro t _
      have hcd : ∀ i : Fin 3,
          controlDiff shiftedCounterexampleX i = 3 * controlDiff counterexampleX i := by
        rintro ⟨i, hi⟩
        have s0 : shiftedCounterexampleX 0 = 2 := rfl
        have s1 : shiftedCounterexampleX 1 = 19 / 5 := rfl
        have s2 : shiftedCounterexampleX 2 = 16 / 5 := rfl
        have s3 : shiftedCounterexampleX 3 = 5 := rfl
        have c0 : counterexampleX 0 = 0 := rfl
        have c1 : counterexampleX 1 = 3 / 5 := rfl
        have c2 : counterexampleX 2 = 2 / 5 := rfl
        have c3 : counterexampleX 3 = 1 := rfl
        rcases i with _ | _ | _ | i
        · have hs : controlDiff shiftedCounterexampleX ⟨0, hi⟩ = 9 / 5 := by
            change shiftedCounterexampleX 1 - shiftedCounterexampleX 0 = 9 / 5
            rw [s0, s1]; norm_num
          have hc : controlDiff counterexampleX ⟨0, hi⟩ = 3 / 5 := by
            change counterexampleX 1 - counterexampleX 0 = 3 / 5
            rw [c0, c1]; norm_num
          rw [hs, hc]; norm_num
        · have hs : controlDiff shiftedCounterexampleX ⟨1, hi⟩ = -3 / 5 := by
            change shiftedCounterexampleX 2 - shiftedCounterexampleX 1 = -3 / 5
            rw [s1, s2]; norm_num
          have hc : controlDiff counterexampleX ⟨1, hi⟩ = -1 / 5 := by
            change counterexampleX 2 - counterexampleX 1 = -1 / 5
            rw [c1, c2]; norm_num
          rw [hs, hc]; norm_num
        · have hs : controlDiff shiftedCounterexampleX ⟨2, hi⟩ = 9 / 5 := by
            change shiftedCounterexampleX 3 - shiftedCounterexampleX 2 = 9 / 5
            rw [s2, s3]; norm_num
          have hc : controlDiff counterexampleX ⟨2, hi⟩ = 3 / 5 := by
            change counterexampleX 3 - counterexampleX 2 = 3 / 5
            rw [c2, c3]; norm_num
          rw [hs, hc]; norm_num
        · omega
      have hderiv : deriv (bezierCoord 3 shiftedCounterexampleX) t =
          3 * deriv (bezierCoord 3 counterexampleX) t := by
        rw [deriv_bezierCoord, deriv_bezierCoord]
        simp_rw [hcd]
        have hsum :
            (∑ i : Fin 3,
              (bernsteinPolynomial ℝ (3 - 1) i).eval t *
                (3 * controlDiff counterexampleX i)) =
              3 * ∑ i : Fin 3,
                (bernsteinPolynomial ℝ (3 - 1) i).eval t *
                  controlDiff counterexampleX i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum]
        ring
      rw [hderiv, deriv_bezierCoord_counterexampleX]
      have hpos : 0 < (8 / 5 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 5 := by positivity
      linarith [show (8 / 5 : ℝ) * t ^ 2 - (8 / 5 : ℝ) * t + (3 / 5 : ℝ) =
        (8 / 5 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 5 by ring]
    · intro t _
      rw [deriv_bezierCoord_counterexampleZ]
      positivity
  refine ⟨hvalid, ?_, ?_, ?_, ?_⟩
  · rw [deriv_bezierCoord_counterexampleZ]
    norm_num
  · intro q hq
    have hc := bezierCdf_bezierQuantile hvalid hq
    dsimp only at hc
    exact hc
  · intro u hu
    have hq := bezierQuantile_bezierCdf hvalid hu
    dsimp only at hq
    exact hq
  · have hm := map_volume_Icc_bezierQuantile_eq_bezierMeasure hvalid
    dsimp only at hm
    exact hm

/-- Parametric change-of-variables formula for integrating any measurable function against
`bezierMeasure`. -/
theorem integral_bezierMeasure_eq_parametric_integral {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {g : ℝ → ℝ} (hg_meas : Measurable g) :
    ∫ u, g u ∂(bezierMeasure n p.1 p.2) =
      ∫ t in (0 : ℝ)..1,
        bezierParametricPdf n p.1 p.2 t * g (bezierCoord n p.1 t) *
          deriv (bezierCoord n p.1) t := by
  have hcont_z := continuous_deriv_bezierCoord n p.2
  have hmeas_z : Measurable (fun t ↦ ENNReal.ofReal (deriv (bezierCoord n p.2) t)) :=
    ENNReal.measurable_ofReal.comp hcont_z.measurable
  rw [bezierMeasure_def, integral_map continuous_bezierCoord.measurable.aemeasurable
      hg_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmeas_z
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_Icc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  dsimp only
  have hx_pos : 0 < deriv (bezierCoord n p.1) t := hp.2.2.2.2.1 t ht
  have hz_nn : 0 ≤ deriv (bezierCoord n p.2) t := hp.2.2.2.2.2 t ⟨ht.1.le, ht.2.le⟩
  rw [ENNReal.toReal_ofReal hz_nn, smul_eq_mul, bezierParametricPdf_def]
  field_simp [hx_pos.ne']

private lemma image_bezierCoord_fst_Ioo {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    bezierCoord n p.1 '' Set.Ioo 0 1 = Set.Ioo a b := by
  have hmono := strictMonoOn_bezierCoord_fst hp
  ext u
  simp only [Set.mem_image, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have h1 := hmono ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
    rw [bezierCoord_zero, hp.1] at h0
    rw [bezierCoord_one, hp.2.1] at h1
    exact ⟨h0, h1⟩
  · intro hu
    have hu_mem : u ∈ bezierCoord n p.1 '' Set.Icc 0 1 := by
      rw [image_bezierCoord_fst_Icc hp]
      exact ⟨hu.1.le, hu.2.le⟩
    rcases hu_mem with ⟨t, ht, rfl⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · refine lt_of_le_of_ne ht.1 fun h0 ↦ ?_
      subst h0
      rw [bezierCoord_zero, hp.1] at hu
      exact lt_irrefl a hu.1
    · refine lt_of_le_of_ne ht.2 fun h1 ↦ ?_
      subst h1
      rw [bezierCoord_one, hp.2.1] at hu
      exact lt_irrefl b hu.2

/-- Parametric PDF evaluation identity
$f_X(P_x(t; n, \mathbf{x})) = f_X(t; n, \mathbf{x}, \mathbf{z})$ for
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $t \in (0, 1)$. -/
theorem bezierPdf_bezierCoord_eq {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    bezierPdf n p.1 p.2 (bezierCoord n p.1 t) = bezierParametricPdf n p.1 p.2 t := by
  have hu : bezierCoord n p.1 t ∈ Set.Ioo (p.1 0) (p.1 (Fin.last n)) := by
    rw [hp.1, hp.2.1, ← image_bezierCoord_fst_Ioo hp]
    exact ⟨t, ht, rfl⟩
  rw [bezierPdf_def, ite_eq_left hu, bezierParamInv_bezierCoord hp ⟨ht.1.le, ht.2.le⟩]

private lemma bezierParamInv_mem_Ioo {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    bezierParamInv n p.1 u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hab : a ≤ b := (lt_of_mem_bezierValidSet hp).le
  have hmono := strictMonoOn_bezierParamInv hp
  refine ⟨?_, ?_⟩
  · have h0 := hmono ⟨le_rfl, hab⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    rwa [bezierParamInv_left hp] at h0
  · have h1 := hmono ⟨hu.1.le, hu.2.le⟩ ⟨hab, le_rfl⟩ hu.2
    rwa [bezierParamInv_right hp] at h1

/-- Continuity of the probability density function `bezierPdf n p.1 p.2` on the open support
$(a, b)$ for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem continuousOn_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    ContinuousOn (bezierPdf n p.1 p.2) (Set.Ioo a b) := by
  have hparam : ContinuousOn (bezierParametricPdf n p.1 p.2) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_deriv_bezierCoord n p.2).continuousOn.div
      (continuous_deriv_bezierCoord n p.1).continuousOn
      fun t ht ↦ (hp.2.2.2.2.1 t ht).ne'
  have hinv : ContinuousOn (bezierParamInv n p.1) (Set.Ioo a b) :=
    (continuousOn_bezierParamInv hp).mono Set.Ioo_subset_Icc_self
  have hmaps : Set.MapsTo (bezierParamInv n p.1) (Set.Ioo a b) (Set.Ioo (0 : ℝ) 1) :=
    fun _ hu ↦ bezierParamInv_mem_Ioo hp hu
  refine (hparam.comp hinv hmaps).congr fun u hu ↦ ?_
  have hu' : u ∈ Set.Ioo (p.1 0) (p.1 (Fin.last n)) := by
    rwa [hp.1, hp.2.1]
  rw [bezierPdf_def, ite_eq_left hu']
  rfl

private lemma measurable_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    Measurable (bezierPdf n p.1 p.2) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (Set.Ioo a b ∩ bezierPdf n p.1 p.2 ⁻¹' U) :=
    (continuousOn_bezierPdf hp).isOpen_inter_preimage isOpen_Ioo hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : bezierPdf n p.1 p.2 ⁻¹' U =
        (Set.Ioo a b ∩ bezierPdf n p.1 p.2 ⁻¹' U) ∪ (Set.Ioo a b)ᶜ := by
      ext u
      by_cases hu : u ∈ Set.Ioo a b
      · simp [hu]
      · have hz : bezierPdf n p.1 p.2 u = 0 := by
          rw [bezierPdf_def, hp.1, hp.2.1, ite_eq_right hu]
        simp [hu, hz, h0]
    rw [heq]
    exact hopen.measurableSet.union measurableSet_Ioo.compl
  · have heq : bezierPdf n p.1 p.2 ⁻¹' U = Set.Ioo a b ∩ bezierPdf n p.1 p.2 ⁻¹' U := by
      ext u
      by_cases hu : u ∈ Set.Ioo a b
      · simp [hu]
      · have hz : bezierPdf n p.1 p.2 u = 0 := by
          rw [bezierPdf_def, hp.1, hp.2.1, ite_eq_right hu]
        simp [hu, hz, h0]
    rw [heq]
    exact hopen.measurableSet

private lemma bezierPdf_nonneg {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) (u : ℝ) :
    0 ≤ bezierPdf n p.1 p.2 u := by
  rw [bezierPdf_def]
  split_ifs with hu
  · rw [hp.1, hp.2.1, ← image_bezierCoord_fst_Ioo hp] at hu
    rcases hu with ⟨t, ht, rfl⟩
    rw [bezierParamInv_bezierCoord hp ⟨ht.1.le, ht.2.le⟩, bezierParametricPdf_def]
    exact div_nonneg (hp.2.2.2.2.2 t ⟨ht.1.le, ht.2.le⟩) (hp.2.2.2.2.1 t ht).le
  · exact le_rfl

/-- Absolute continuity and density identity: for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$,
`bezierMeasure n p.1 p.2` equals Lebesgue measure weighted by `bezierPdf n p.1 p.2`. -/
theorem bezierMeasure_eq_withDensity_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    bezierMeasure n p.1 p.2 =
      volume.withDensity (fun u ↦ ENNReal.ofReal (bezierPdf n p.1 p.2 u)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [bezierMeasure_def, Measure.map_apply continuous_bezierCoord.measurable hs,
    withDensity_apply _ (continuous_bezierCoord.measurable hs),
    Measure.restrict_restrict (continuous_bezierCoord.measurable hs),
    withDensity_apply _ hs]
  have hleft : ∫⁻ t in bezierCoord n p.1 ⁻¹' s ∩ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (deriv (bezierCoord n p.2) t) =
      ∫⁻ t in bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (deriv (bezierCoord n p.2) t) := by
    refine setLIntegral_congr ?_
    have hdiff : (bezierCoord n p.1 ⁻¹' s ∩ Set.Icc (0 : ℝ) 1) \
        (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ⊆ {0, 1} := by
      intro t ht
      rcases ht with ⟨⟨_, ht0, ht1⟩, hnot⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, not_and] at hnot
      by_cases h0 : t = 0
      · exact Or.inl h0
      · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have hge1 : 1 ≤ t := not_lt.mp (hnot ‹_› hpos)
        exact Or.inr (le_antisymm ht1 hge1)
    have hfin : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert 0
    refine ae_eq_set.mpr ⟨measure_mono_null hdiff (hfin.measure_zero volume),
      measure_mono_null (fun t ht ↦ ?_) (measure_empty (μ := volume))⟩
    exact absurd ⟨ht.1.1, ht.1.2.1.le, ht.1.2.2.le⟩ ht.2
  have hright : ∫⁻ u in s, ENNReal.ofReal (bezierPdf n p.1 p.2 u) =
      ∫⁻ u in bezierCoord n p.1 '' (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1),
        ENNReal.ofReal (bezierPdf n p.1 p.2 u) := by
    have himg_eq : bezierCoord n p.1 '' (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) =
        s ∩ Set.Ioo a b := by
      rw [Set.inter_comm, Set.image_inter_preimage, image_bezierCoord_fst_Ioo hp, Set.inter_comm]
    rw [himg_eq, ← lintegral_indicator hs, ← lintegral_indicator (hs.inter measurableSet_Ioo)]
    congr 1 with u
    by_cases hu : u ∈ Set.Ioo a b
    · by_cases hus : u ∈ s <;> simp [hus, hu]
    · have h0 : bezierPdf n p.1 p.2 u = 0 := by
        rw [bezierPdf_def, hp.1, hp.2.1, ite_eq_right hu]
      simp [hu, h0]
  rw [hleft, hright]
  have hmeas_sub : MeasurableSet (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) :=
    (continuous_bezierCoord.measurable hs).inter measurableSet_Ioo
  have hsub_Icc : bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨ht.2.1.le, ht.2.2.le⟩
  have hinj : Set.InjOn (bezierCoord n p.1) (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) :=
    (strictMonoOn_bezierCoord_fst hp).injOn.mono hsub_Icc
  have hderiv : ∀ t ∈ bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (bezierCoord n p.1) (deriv (bezierCoord n p.1) t)
        (bezierCoord n p.1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) t :=
    fun t _ ↦ differentiable_bezierCoord.differentiableAt.hasDerivAt.hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hmeas_sub hderiv hinj]
  refine setLIntegral_congr_fun hmeas_sub fun t ht ↦ ?_
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ht.2
  have hx_pos : 0 < deriv (bezierCoord n p.1) t := hp.2.2.2.2.1 t ht_Ioo
  have hu_Ioo : bezierCoord n p.1 t ∈ Set.Ioo (p.1 0) (p.1 (Fin.last n)) := by
    rw [hp.1, hp.2.1, ← image_bezierCoord_fst_Ioo hp]
    exact ⟨t, ht_Ioo, rfl⟩
  rw [abs_of_pos hx_pos, bezierPdf_def, ite_eq_left hu_Ioo,
    bezierParamInv_bezierCoord hp ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, bezierParametricPdf_def,
    ← ENNReal.ofReal_mul hx_pos.le, mul_div_cancel₀ _ hx_pos.ne']

/-- Real-line density integral formula for integrating any function against `bezierMeasure`. -/
theorem integral_bezierMeasure_eq_real_integral {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) (g : ℝ → ℝ) :
    ∫ u, g u ∂(bezierMeasure n p.1 p.2) =
      ∫ u, bezierPdf n p.1 p.2 u * g u := by
  have hmeas : Measurable (fun u ↦ ENNReal.ofReal (bezierPdf n p.1 p.2 u)) :=
    ENNReal.measurable_ofReal.comp (measurable_bezierPdf hp)
  rw [bezierMeasure_eq_withDensity_bezierPdf hp,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bezierPdf_nonneg hp u), smul_eq_mul]

private lemma integrable_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) :
    Integrable (bezierPdf n p.1 p.2) volume := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  refine ⟨(measurable_bezierPdf hp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (bezierPdf_nonneg hp))]
  have huniv : ∫⁻ u, ENNReal.ofReal (bezierPdf n p.1 p.2 u) = 1 := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← bezierMeasure_eq_withDensity_bezierPdf hp, measure_univ]
  rw [huniv]
  exact ENNReal.one_lt_top

private lemma bezierCdf_eq_intervalIntegral_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {v : ℝ} (hv : a ≤ v) :
    bezierCdf n p.1 p.2 v = ∫ w in a..v, bezierPdf n p.1 p.2 w := by
  have hprob := isProbabilityMeasure_bezierMeasure hp
  have hind : ∫ w, (Set.Iic v).indicator (fun _ ↦ (1 : ℝ)) w ∂(bezierMeasure n p.1 p.2) =
      bezierCdf n p.1 p.2 v := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      bezierCdf_def, ProbabilityTheory.cdf_eq_real]
  rw [← hind, integral_bezierMeasure_eq_real_integral hp,
    intervalIntegral.integral_of_le hv, ← integral_indicator measurableSet_Ioc]
  congr 1 with w
  by_cases hw_le : w ≤ v
  · by_cases ha_lt : a < w
    · have h1 : w ∈ Set.Iic v := hw_le
      have h2 : w ∈ Set.Ioc a v := ⟨ha_lt, hw_le⟩
      simp [h1, h2]
    · have hwa : w ≤ a := not_lt.mp ha_lt
      have h2 : w ∉ Set.Ioc a v := fun h ↦ ha_lt h.1
      have h0 : bezierPdf n p.1 p.2 w = 0 := by
        rw [bezierPdf_def, hp.1]
        exact ite_eq_right fun h ↦ not_lt_of_ge hwa h.1
      simp [h2, h0]
  · have h1 : w ∉ Set.Iic v := hw_le
    have h2 : w ∉ Set.Ioc a v := fun h ↦ hw_le h.2
    simp [h1, h2]

/-- Fundamental-theorem-of-calculus derivative of `bezierCdf n p.1 p.2` on the open support
$(a, b)$: for $(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$ and $u \in (a, b)$,
`HasDerivAt (bezierCdf n p.1 p.2) (bezierPdf n p.1 p.2 u) u`. -/
theorem hasDerivAt_bezierCdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    HasDerivAt (bezierCdf n p.1 p.2) (bezierPdf n p.1 p.2 u) u := by
  have hFTC := intervalIntegral.integral_hasDerivAt_right (a := a)
    ((integrable_bezierPdf hp).intervalIntegrable (a := a) (b := u))
    (measurable_bezierPdf hp).stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousOn_bezierPdf hp).continuousAt (Ioo_mem_nhds hu.1 hu.2))
  refine hFTC.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  exact bezierCdf_eq_intervalIntegral_bezierPdf hp hv.1.le

/-- Pointwise derivative identity $F_X'(u) = f_X(u)$ on the open support $(a, b)$ for every
$(\mathbf{x}, \mathbf{z}) \in \mathcal{S}_n$. -/
theorem deriv_bezierCdf_eq_bezierPdf {n : ℕ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    deriv (bezierCdf n p.1 p.2) u = bezierPdf n p.1 p.2 u :=
  (hasDerivAt_bezierCdf hp hu).deriv

/-- Parametric convolution CDF identity for the sum $X + Y$ of two independent Bézier random
variables:
$$F_{X + Y}(z) = \int_0^1 f_X(t; n_X, \mathbf{x}^X, \mathbf{z}^X)\,
  F_Y(z - P_x(t; n_X, \mathbf{x}^X))\, P_x'(t; n_X, \mathbf{x}^X)\,\mathrm{d}t.$$ -/
theorem cdf_add_indepFun_bezier_eq_parametric_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) {nX nY : ℕ} {aX bX aY bY : ℝ}
    {pX : EuclideanSpace ℝ (Fin (nX + 1)) × EuclideanSpace ℝ (Fin (nX + 1))}
    {pY : EuclideanSpace ℝ (Fin (nY + 1)) × EuclideanSpace ℝ (Fin (nY + 1))}
    (hpX : pX ∈ bezierValidSet nX aX bX) (hpY : pY ∈ bezierValidSet nY aY bY)
    (hX : P.map X = bezierMeasure nX pX.1 pX.2) (hY : P.map Y = bezierMeasure nY pY.1 pY.2)
    (z : ℝ) :
    ProbabilityTheory.cdf (P.map (X + Y)) z =
      ∫ t in (0 : ℝ)..1,
        bezierParametricPdf nX pX.1 pX.2 t *
          bezierCdf nY pY.1 pY.2 (z - bezierCoord nX pX.1 t) *
          deriv (bezierCoord nX pX.1) t := by
  have : IsProbabilityMeasure (bezierMeasure nX pX.1 pX.2) :=
    isProbabilityMeasure_bezierMeasure hpX
  have : IsProbabilityMeasure (bezierMeasure nY pY.1 pY.2) :=
    isProbabilityMeasure_bezierMeasure hpY
  rw [hXY.map_add_eq_map_conv_map₀ hX_meas hY_meas, hX, hY, Measure.cdf_conv, ← bezierCdf_def]
  exact integral_bezierMeasure_eq_parametric_integral hpX
    ((bezierCdf nY pY.1 pY.2).mono.measurable.comp (measurable_const.sub measurable_id))

/-- Real-line convolution CDF identity for the sum $X + Y$ of two independent Bézier random
variables:
$$F_{X + Y}(z) = \int_{-\infty}^{\infty} f_X(u)\, F_Y(z - u)\,\mathrm{d}u.$$ -/
theorem cdf_add_indepFun_bezier_eq_real_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) {nX nY : ℕ} {aX bX aY bY : ℝ}
    {pX : EuclideanSpace ℝ (Fin (nX + 1)) × EuclideanSpace ℝ (Fin (nX + 1))}
    {pY : EuclideanSpace ℝ (Fin (nY + 1)) × EuclideanSpace ℝ (Fin (nY + 1))}
    (hpX : pX ∈ bezierValidSet nX aX bX) (hpY : pY ∈ bezierValidSet nY aY bY)
    (hX : P.map X = bezierMeasure nX pX.1 pX.2) (hY : P.map Y = bezierMeasure nY pY.1 pY.2)
    (z : ℝ) :
    ProbabilityTheory.cdf (P.map (X + Y)) z =
      ∫ u, bezierPdf nX pX.1 pX.2 u * bezierCdf nY pY.1 pY.2 (z - u) := by
  have : IsProbabilityMeasure (bezierMeasure nX pX.1 pX.2) :=
    isProbabilityMeasure_bezierMeasure hpX
  have : IsProbabilityMeasure (bezierMeasure nY pY.1 pY.2) :=
    isProbabilityMeasure_bezierMeasure hpY
  rw [hXY.map_add_eq_map_conv_map₀ hX_meas hY_meas, hX, hY, Measure.cdf_conv, ← bezierCdf_def]
  exact integral_bezierMeasure_eq_real_integral hpX
    (fun u ↦ bezierCdf nY pY.1 pY.2 (z - u))

end ProbabilityAndConvolution

/-! ### Empirical CDF bridge and parametric MSE objective -/

section EmpiricalCdfAndMse

/-- For a nonempty sample $X : \mathrm{Fin}\, m \to \mathbb{R}$,
`empiricalCdfOfFintype X u` equals the normalized indicator sum
$\frac{1}{m} \sum_{j=0}^{m-1} \mathbf{1}(X_j \le u)$. -/
theorem empiricalCdfOfFintype_fin_eq_sum_ite {m : ℕ} [NeZero m] (X : Fin m → ℝ) (u : ℝ) :
    empiricalCdfOfFintype X u =
      (1 / (m : ℝ)) * ∑ j : Fin m, @ite ℝ (X j ≤ u) (Classical.propDecidable _) 1 0 := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, one_div]
  congr 1

/-- Every value of `empiricalCdfOfFintype X` lies in `Set.Icc 0 1`. -/
theorem empiricalCdfOfFintype_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (X : κ → ℝ) (u : ℝ) :
    empiricalCdfOfFintype X u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empiricalCdfOfFintype_nonneg X u, empiricalCdfOfFintype_le_one X u⟩

/-- When $u < X_j$ for every sample index $j$, `empiricalCdfOfFintype X u = 0`. -/
theorem empiricalCdfOfFintype_eq_zero_of_forall_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → ℝ} {u : ℝ} (h : ∀ j : κ, u < X j) :
    empiricalCdfOfFintype X u = 0 := by
  rw [empiricalCdfOfFintype_apply]
  have hsum : ∑ j : κ, (Set.Iic u).indicator (1 : ℝ → ℝ) (X j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (not_le.mpr (h j)) _
  rw [hsum, mul_zero]

/-- When $X_j \le u$ for every sample index $j$, `empiricalCdfOfFintype X u = 1`. -/
theorem empiricalCdfOfFintype_eq_one_of_forall_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : κ → ℝ} {u : ℝ} (h : ∀ j : κ, X j ≤ u) :
    empiricalCdfOfFintype X u = 1 := by
  rw [empiricalCdfOfFintype_apply]
  have hsum : ∑ j : κ, (Set.Iic u).indicator (1 : ℝ → ℝ) (X j) = (Fintype.card κ : ℝ) := by
    calc ∑ j : κ, (Set.Iic u).indicator (1 : ℝ → ℝ) (X j)
        = ∑ _j : κ, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ Set.indicator_of_mem (h j) _
      _ = (Fintype.card κ : ℝ) := by simp
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, inv_mul_cancel₀ hcard]

/-- Parametric mean squared error objective
$\frac{1}{m} \sum_{j=0}^{m-1} (F_m(X_j) - P_z(t_j; n, \mathbf{z}))^2$ for fitting a degree-$n$
Bézier cumulative distribution function to a nonempty sample $X : \mathrm{Fin}\, m \to \mathbb{R}$
at parameters $t : \mathrm{Fin}\, m \to \mathbb{R}$. -/
@[expose]
noncomputable def bezierMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (z : Fin (n + 1) → ℝ) (t : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2

/-- Definitional unfolding of `bezierMseObj`. -/
theorem bezierMseObj_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ)
    (t : Fin m → ℝ) :
    bezierMseObj X n z t =
      (1 / (m : ℝ)) *
        ∑ j : Fin m, (empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 := rfl

/-- Sample-sum evaluation of `bezierMseObj`. -/
@[simp, grind =]
theorem bezierMseObj_apply {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ)
    (t : Fin m → ℝ) :
    bezierMseObj X n z t =
      (1 / (m : ℝ)) *
        ∑ j : Fin m, (empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 := rfl

/-- Non-negativity of the parametric mean squared error objective `bezierMseObj`. -/
theorem bezierMseObj_nonneg {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ)
    (t : Fin m → ℝ) :
    0 ≤ bezierMseObj X n z t := by
  rw [bezierMseObj_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end EmpiricalCdfAndMse

end Papers.arxiv_2606_23841

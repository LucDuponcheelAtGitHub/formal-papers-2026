module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_27275.LevelSetsAndIPS

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two-Sided Threshold Regularity, Proposal Minorization, and the Radial Benchmark

Two-sided threshold-regularity conditional-survival bounds, subset accept–reject proposal
minorization versus reversible subset-conditional resampling, and the two-dimensional radial
failure-probability benchmark on $[-1, 1]^2$ from Rubén Aylwin and José Pinto, *A Multilevel
Interacting Particle System Method for the estimation of Failure Probabilities*
(`arXiv:2608.27275v1`, Section 4.4 and Section 5.1).

## Main declarations

- **Two-sided threshold regularity & survival bridge**:
  `HasTwoSidedThresholdRegularity`,
  `hasTwoSidedThresholdRegularity_iff`,
  `closedBand_subset_mlipsActiveSet`,
  `exists_measureReal_mlipsActiveSet_ge`,
  `exists_condSurvival_lower_bound_of_twoSided`.
- **Proposal minorization & reversible subset resampling**:
  `not_minorized_subsetAcceptRejectKernel_of_noAtoms`,
  `symmetricUnitInterval_atomless_acceptReject_not_minorized`,
  `subsetCondResampleKernel`, `subsetCondResampleKernel_of_mem`,
  `subsetCondResampleKernel_of_notMem`,
  `isMarkovKernel_subsetCondResampleKernel`,
  `isReversible_subsetCondResampleKernel`,
  `subsetAcceptRejectKernel_subsetCondResampleKernel_eq`,
  `minorized_subsetAcceptRejectKernel_subsetCondResampleKernel`,
  `subsetAcceptRejectKernel_subsetCondResampleKernel_pos`,
  `exists_minorized_subsetResample_mlipsFamily`.
- **Two-dimensional radial benchmark on $[-1, 1]^2$**:
  `UnitSquareParam`, `unitSquareMeasure`,
  `instIsProbabilityMeasureUnitSquareMeasure`,
  `radialBenchmarkQoI`, `shiftedRadialBenchmarkQoI`,
  `radialBenchmarkOperatorEq`,
  `isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq`,
  `operatorSolutionMap_radialBenchmarkOperatorEq_apply`,
  `norm_operatorSolutionMap_radialBenchmarkOperatorEq_le`,
  `compositeQoI_operatorSolutionMap_radialBenchmarkOperatorEq`,
  `memLp_operatorSolutionMap_radialBenchmarkOperatorEq`,
  `radialBenchmarkPerturb`, `abs_radialBenchmarkPerturb_le_one`,
  `memLp_radialBenchmarkPerturb`,
  `eLpNorm_radialBenchmarkPerturb_zero_eq_one`,
  `abs_radialBenchmarkPerturb_le_of_two_le`,
  `eLpNorm_radialBenchmarkPerturb_le_of_two_le`,
  `eLpNorm_radialBenchmarkPerturb_lt_one_of_two_le`,
  `eLpNorm_radialBenchmarkPerturb_two_lt_one`,
  `shiftedRadialBenchmarkApprox`, `dyadicLevelWork`,
  `dyadicLevelWork_eq_two_rpow`,
  `hasMultilevelApproxAndWork_shiftedRadialBenchmark`,
  `unitSquareMeasure_radialBenchmarkQoI_lt_eq`,
  `unitSquareMeasure_shiftedRadialBenchmarkQoI_lt_zero_eq`,
  `unitSquareMeasure_radialBenchmarkQoI_le_eq`,
  `unitSquareMeasure_shiftedRadialBenchmarkQoI_mem_Ioo_eq`,
  `hasTwoSidedThresholdRegularity_shiftedRadialBenchmarkQoI`,
  `exists_subseq_tendsto_interface_shiftedRadialBenchmark`,
  `exists_condSurvival_and_mlmc_shiftedRadialBenchmark`.

## Source correspondence

- `article_arx.tex` (`arXiv:2608.27275v1`):
  - Section 4.4 (Assumption 18, Lemma 19, lines 762--802):
    `HasTwoSidedThresholdRegularity`,
    `exists_condSurvival_lower_bound_of_twoSided`,
    `subsetCondResampleKernel`,
    `minorized_subsetAcceptRejectKernel_subsetCondResampleKernel`,
    `subsetAcceptRejectKernel_subsetCondResampleKernel_pos`.
  - Section 5 (lines 881--886):
    `not_minorized_subsetAcceptRejectKernel_of_noAtoms`,
    `symmetricUnitInterval_atomless_acceptReject_not_minorized`.
  - Section 5.1 (lines 887--910 and 1008--1033):
    `radialBenchmarkQoI`, `shiftedRadialBenchmarkQoI`,
    `radialBenchmarkOperatorEq`, `radialBenchmarkPerturb`,
    `abs_radialBenchmarkPerturb_le_one`,
    `eLpNorm_radialBenchmarkPerturb_zero_eq_one`,
    `eLpNorm_radialBenchmarkPerturb_lt_one_of_two_le`,
    `eLpNorm_radialBenchmarkPerturb_two_lt_one`,
    `hasMultilevelApproxAndWork_shiftedRadialBenchmark`,
    `unitSquareMeasure_radialBenchmarkQoI_lt_eq`,
    `unitSquareMeasure_shiftedRadialBenchmarkQoI_mem_Ioo_eq`,
    `hasTwoSidedThresholdRegularity_shiftedRadialBenchmarkQoI`.

## Formalization Notes

- **Atomless accept–reject proposals versus pairwise Doeblin minorization in Section 5
  (`arXiv:2608.27275v1`, lines 881--886; cf. Eq. (25) and Assumption 18)**: Section 5
  chooses each auxiliary proposal $\widetilde{M}_\ell(x, \mathrm{d}y)$ on $\mathcal{P} = [-1, 1]^s$
  as a reflected Gaussian distribution whose Lebesgue density is bounded positively from below and
  above, and remarks that the hypotheses of Lemma 19 (via Assumption 18) are therefore satisfied.
  While positive upper and lower density bounds minorize the unconstrained proposal
  $\widetilde{M}_\ell$, the subset accept–reject kernel $M_\ell$ in Eq. (25) retains the on-site
  rejection atom $\widetilde{M}_\ell(x, \mathcal{A}_{\ell - 1}^c)\,\delta_x$. Whenever
  $\widetilde{M}_\ell$ is atomless ($\widetilde{M}_\ell(x, \{y\}) = 0$) and has positive rejection
  probability $\widetilde{M}_\ell(y, \mathcal{A}_{\ell - 1}^c) > 0$, evaluating on $B = \{y\}$
  for any distinct $x \ne y$ in $\mathcal{A}_{\ell - 1}$ gives $M_\ell(x, \{y\}) = 0$ whereas
  $M_\ell(y, \{y\}) \ge \widetilde{M}_\ell(y, \mathcal{A}_{\ell - 1}^c) > 0$, precluding
  $M_\ell(x, B) \ge c\,M_\ell(y, B)$ for every $c > 0$
  (`not_minorized_subsetAcceptRejectKernel_of_noAtoms`, specialized to $[-1, 1]$
  in `symmetricUnitInterval_atomless_acceptReject_not_minorized`). Using a
  subset-supported $\mu$-reversible proposal with zero rejection on $\mathcal{A}_{\ell - 1}$, such
  as `subsetCondResampleKernel`, satisfies both Eq. (25) invariance and Assumption 18 pairwise
  Doeblin minorization simultaneously
  (`minorized_subsetAcceptRejectKernel_subsetCondResampleKernel`).
- **Essential-supremum norm of the radial benchmark perturbation $h_\ell$ in Section 5.1
  (`arXiv:2608.27275v1`, lines 895--902)**: Section 5.1 asserts
  $\mathrm{ess\,sup}_{y \in [-1, 1]^2} |h_\ell(y)| = 1$ for every $\ell \in \mathbb{N}_0$, where
  $h_\ell(y) = \frac{1}{2}(\sin(\frac{\pi}{\ell + 1} y_1) - \cos(\frac{\pi}{\ell + 1} y_2))$.
  While $\|h_0\|_{L^\infty} = 1$ at $\ell = 0$ (`eLpNorm_radialBenchmarkPerturb_zero_eq_one`),
  whenever $\ell \ge 2$ we have $\frac{\pi}{\ell + 1} \le \frac{\pi}{3} < \frac{\pi}{2}$ and
  hence $|h_\ell(y)| \le \frac{2 + \sqrt{3}}{4} < 1$ everywhere on $[-1, 1]^2$
  (`abs_radialBenchmarkPerturb_le_of_two_le`,
  `eLpNorm_radialBenchmarkPerturb_lt_one_of_two_le`,
  `eLpNorm_radialBenchmarkPerturb_two_lt_one`). Because the upper bound $|h_\ell(y)| \le 1$
  (`abs_radialBenchmarkPerturb_le_one`) already suffices for `HasQoIApproxRate`
  (`hasMultilevelApproxAndWork_shiftedRadialBenchmark`), all Section 5.1 convergence results hold
  intact.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### Two-sided threshold regularity and uniform conditional survival -/

section SurvivalBridge

/-- Under `HasQoIApproxRate G GApprox CG α q`, at every level $\ell \in \mathbb{N}$ the closed exact
threshold band of half-width $C_G (2 \alpha^q / (1 - \alpha^q)) \alpha^{q \ell}$ is contained in
`mlipsActiveSet GApprox CG α q ℓ`. -/
theorem closedBand_subset_mlipsActiveSet {P : Type*} {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    {CG α q : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q) (ℓ : ℕ) :
    {y : P | |G y| ≤ CG * (2 * α ^ q / (1 - α ^ q)) * α ^ (q * (ℓ : ℝ))} ⊆
      mlipsActiveSet GApprox CG α q ℓ := by
  obtain ⟨_, hα0, hα1, hq, hbound⟩ := hasQoIApproxRate_iff.mp happrox
  rw [mlipsActiveSet_eq_closed_band GApprox CG hα0 hα1 hq ℓ]
  have h1m : 1 - α ^ q ≠ 0 := (sub_pos.mpr (Real.rpow_lt_one hα0.le hα1 hq)).ne'
  intro y hy
  have htri : |GApprox ℓ y| ≤ |G y - GApprox ℓ y| + |G y| := by
    simpa only [abs_sub_comm (G y) (GApprox ℓ y), sub_add_cancel] using
      abs_add_le (GApprox ℓ y - G y) (G y)
  have hcoef : CG * α ^ (q * (ℓ : ℝ)) + CG * (2 * α ^ q / (1 - α ^ q)) * α ^ (q * (ℓ : ℝ)) =
      CG * (α ^ q + 1) / (1 - α ^ q) * α ^ (q * (ℓ : ℝ)) := by field_simp [h1m]; ring
  exact Set.mem_ofPred.mpr (htri.trans ((add_le_add (hbound ℓ y) hy).trans_eq hcoef))

section MeasurableSurvival
variable {P : Type*} [MeasurableSpace P]

/-- Two-sided linear probability scaling near $G(y) = 0$, combining `HasThresholdRegularity` with a
linear lower bound $c_{\mathrm{reg}} \varepsilon \le \mu(\{y \mid G(y) \in (-\varepsilon,
\varepsilon)\})$ on $(0, \varepsilon_0)$. -/
def HasTwoSidedThresholdRegularity (μ : Measure P) (G : P → ℝ) (ε₀ CG : ℝ) : Prop :=
  HasThresholdRegularity μ G ε₀ CG ∧
    ∃ creg > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → creg * ε ≤ μ.real {y : P | G y ∈ Set.Ioo (-ε) ε}

lemma hasTwoSidedThresholdRegularity_def (μ : Measure P) (G : P → ℝ) (ε₀ CG : ℝ) :
    HasTwoSidedThresholdRegularity μ G ε₀ CG =
      (HasThresholdRegularity μ G ε₀ CG ∧
        ∃ creg > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          creg * ε ≤ μ.real {y : P | G y ∈ Set.Ioo (-ε) ε}) := by
  rfl

@[grind =]
lemma hasTwoSidedThresholdRegularity_iff {μ : Measure P} {G : P → ℝ} {ε₀ CG : ℝ} :
    HasTwoSidedThresholdRegularity μ G ε₀ CG ↔
      HasThresholdRegularity μ G ε₀ CG ∧
        ∃ creg > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          creg * ε ≤ μ.real {y : P | G y ∈ Set.Ioo (-ε) ε} := Iff.rfl

/-- Under `HasQoIApproxRate` and `HasTwoSidedThresholdRegularity` on a probability space,
`mlipsActiveSet` satisfies $c \alpha^{q \ell} \le \mu.\mathrm{real}(\mathcal{A}_\ell)$ for all
$\ell \in \mathbb{N}$. -/
theorem exists_measureReal_mlipsActiveSet_ge {μ : Measure P} [IsProbabilityMeasure μ]
    {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q ε₀ : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasTwoSidedThresholdRegularity μ G ε₀ CG) :
    ∃ c > 0, ∀ ℓ : ℕ, c * α ^ (q * (ℓ : ℝ)) ≤ μ.real (mlipsActiveSet GApprox CG α q ℓ) := by
  obtain ⟨hCG, hα0, hα1, hq, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hreg_up, creg, hcreg_pos, hcreg⟩ := hasTwoSidedThresholdRegularity_iff.mp hreg
  obtain ⟨hε₀, _, _⟩ := hasThresholdRegularity_iff.mp hreg_up
  let K₀ : ℝ := CG * (2 * α ^ q / (1 - α ^ q))
  have hK₀_pos : 0 < K₀ := by
    have h1 : 0 < α ^ q := Real.rpow_pos_of_pos hα0 q
    have h2 : 0 < 1 - α ^ q := sub_pos.mpr (Real.rpow_lt_one hα0.le hα1 hq)
    dsimp only [K₀]; positivity
  let δ : ℝ := min K₀ (ε₀ / 2)
  have hδ_pos : 0 < δ := lt_min hK₀_pos (half_pos hε₀)
  refine ⟨creg * δ, mul_pos hcreg_pos hδ_pos, fun ℓ ↦ ?_⟩
  let r : ℝ := α ^ (q * (ℓ : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hα0 _
  have hr_le_one : r ≤ 1 := Real.rpow_le_one hα0.le hα1.le (mul_nonneg hq.le (Nat.cast_nonneg ℓ))
  have hε_lt : δ * r < ε₀ := (mul_le_of_le_one_right hδ_pos.le hr_le_one).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hε₀))
  have hsub : {y : P | G y ∈ Set.Ioo (-(δ * r)) (δ * r)} ⊆ mlipsActiveSet GApprox CG α q ℓ :=
    Subset.trans (fun _ hy ↦ (abs_lt.mpr hy).le.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le))
      (closedBand_subset_mlipsActiveSet happrox ℓ)
  calc creg * δ * r = creg * (δ * r) := mul_assoc creg δ r
    _ ≤ μ.real {y : P | G y ∈ Set.Ioo (-(δ * r)) (δ * r)} :=
        hcreg (δ * r) (mul_pos hδ_pos hr_pos) hε_lt
    _ ≤ μ.real (mlipsActiveSet GApprox CG α q ℓ) :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)

/-- Under `HasQoIApproxRate` and `HasTwoSidedThresholdRegularity` on a probability space, there
exists $q_{\min} \in (0, 1]$ bounding $\mu.\mathrm{real}(\mathcal{A}_0)$ and every conditional
survival ratio $\mu.\mathrm{real}(\mathcal{A}_{p + 1}) / \mu.\mathrm{real}(\mathcal{A}_p)$ from
below. -/
theorem exists_condSurvival_lower_bound_of_twoSided {μ : Measure P} [IsProbabilityMeasure μ]
    {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q ε₀ : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasTwoSidedThresholdRegularity μ G ε₀ CG) :
    ∃ qmin : ℝ, 0 < qmin ∧ qmin ≤ 1 ∧ qmin ≤ μ.real (mlipsActiveSet GApprox CG α q 0) ∧
      ∀ p : ℕ, qmin * μ.real (mlipsActiveSet GApprox CG α q p) ≤
        μ.real (mlipsActiveSet GApprox CG α q (p + 1)) := by
  obtain ⟨_, hα0, _, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨C, hC_pos, hC_le⟩ := exists_measureReal_mlipsActiveSet_le happrox
    (hasTwoSidedThresholdRegularity_iff.mp hreg).1
  obtain ⟨c, hc_pos, hc_ge⟩ := exists_measureReal_mlipsActiveSet_ge happrox hreg
  have hαq_pos : 0 < α ^ q := Real.rpow_pos_of_pos hα0 q
  let qmin : ℝ := min c (c * α ^ q / C)
  have hc_le_A0 : c ≤ μ.real (mlipsActiveSet GApprox CG α q 0) := by simpa using hc_ge 0
  have hA0_le_one : μ.real (mlipsActiveSet GApprox CG α q 0) ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))).trans_eq probReal_univ
  refine ⟨qmin, lt_min hc_pos (by positivity), (min_le_left _ _).trans (hc_le_A0.trans hA0_le_one),
    (min_le_left _ _).trans hc_le_A0, fun p ↦ ?_⟩
  have hexp : α ^ (q * ((p + 1 : ℕ) : ℝ)) = α ^ (q * (p : ℝ)) * α ^ q := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hα0]
  calc qmin * μ.real (mlipsActiveSet GApprox CG α q p)
      ≤ (c * α ^ q / C) * μ.real (mlipsActiveSet GApprox CG α q p) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg
    _ ≤ (c * α ^ q / C) * (C * α ^ (q * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC_le p) (by positivity)
    _ = c * α ^ (q * ((p + 1 : ℕ) : ℝ)) := by rw [hexp]; field_simp [hC_pos.ne']
    _ ≤ μ.real (mlipsActiveSet GApprox CG α q (p + 1)) := hc_ge (p + 1)

end MeasurableSurvival
end SurvivalBridge

/-! ### Atomless accept–reject proposals versus reversible subset resampling -/

section ProposalMinorization

private lemma symmetricUnitIntervalMeasure_preimage {A : Set ℝ} (hA : MeasurableSet A) :
    symmetricUnitIntervalMeasure (Subtype.val ⁻¹' A) =
      (2 : ℝ≥0∞)⁻¹ * (volume.restrict (Set.Icc (-1 : ℝ) 1)) A := by
  rw [symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [hemb.comap_apply, Subtype.image_preimage_coe,
    Measure.restrict_apply (measurableSet_Icc.inter hA), Measure.restrict_apply hA,
    inter_comm (Set.Icc (-1 : ℝ) 1) A, inter_assoc, inter_self]

private lemma symmetricUnitIntervalMeasure_singleton (y : Set.Icc (-1 : ℝ) 1) :
    symmetricUnitIntervalMeasure {y} = 0 := by
  have hpre : ({y} : Set (Set.Icc (-1 : ℝ) 1)) = Subtype.val ⁻¹' {y.1} := by
    ext z; simp [Subtype.ext_iff]
  rw [hpre, symmetricUnitIntervalMeasure_preimage (measurableSet_singleton y.1)]
  have hzero : (volume.restrict (Set.Icc (-1 : ℝ) 1)) {y.1} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton y.1))
  rw [hzero, mul_zero]

private lemma symmetricUnitIntervalMeasure_Ioo_eq {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    symmetricUnitIntervalMeasure {z : Set.Icc (-1 : ℝ) 1 | z.1 ∈ Set.Ioo a b} =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b - a) := by
  have hsub : Set.Ioo a b ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hu ↦ ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩
  change symmetricUnitIntervalMeasure (Subtype.val ⁻¹' Set.Ioo a b) = _
  rw [symmetricUnitIntervalMeasure_preimage measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub, Real.volume_Ioo]

private lemma symmetricUnitIntervalMeasure_abs_le_eq {r : ℝ} (hr1 : r ≤ 1) :
    symmetricUnitIntervalMeasure {z : Set.Icc (-1 : ℝ) 1 | |z.1| ≤ r} = ENNReal.ofReal r := by
  have hpre : {z : Set.Icc (-1 : ℝ) 1 | |z.1| ≤ r} = Subtype.val ⁻¹' Set.Icc (-r) r := by
    ext z; simp [abs_le]
  have hsub : Set.Icc (-r) r ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hpre, symmetricUnitIntervalMeasure_preimage measurableSet_Icc,
    Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub, Real.volume_Icc,
    show r - -r = 2 * r by ring, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

/-- Any atomless Markov proposal $\widetilde{M}$ on a measurable space with measurable singletons
fails one-step pairwise Doeblin minorization under `subsetAcceptRejectKernel Mtilde S` between
distinct points $x \ne y$ in a measurable set $S$ whenever $\widetilde{M}(y, S^c) > 0$. -/
theorem not_minorized_subsetAcceptRejectKernel_of_noAtoms {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] {Mtilde : Kernel P P} [IsMarkovKernel Mtilde]
    (hnoAtoms : ∀ x y : P, Mtilde x {y} = 0) {S : Set P} (hS : MeasurableSet S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hrej : 0 < Mtilde y Sᶜ) :
    ¬ ∃ c > 0, ∀ B : Set P, MeasurableSet B →
        ENNReal.ofReal c * subsetAcceptRejectKernel Mtilde S y B ≤
          subsetAcceptRejectKernel Mtilde S x B := by
  rintro ⟨c, hc_pos, hmin⟩
  have hle := hmin {y} (measurableSet_singleton y)
  have hx_zero : subsetAcceptRejectKernel Mtilde S x {y} = 0 := by
    rw [subsetAcceptRejectKernel_of_mem Mtilde hS hx, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' x (measurableSet_singleton y),
      indicator_of_notMem (by simpa [eq_comm] using hne), mul_zero, add_zero]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (hnoAtoms x y))
  have hy_ge : Mtilde y Sᶜ ≤ subsetAcceptRejectKernel Mtilde S y {y} := by
    rw [subsetAcceptRejectKernel_of_mem Mtilde hS hy, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' y (measurableSet_singleton y), indicator_of_mem (mem_singleton y),
      Pi.one_apply, mul_one]
    exact le_add_self
  rw [hx_zero] at hle
  exact (not_le_of_gt (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
    (lt_of_lt_of_le hrej hy_ge).ne')) hle

/-- Concrete specialization on `Set.Icc (-1 : ℝ) 1`: the uniform atomless $\mu$-reversible proposal
$\widetilde{M} = \mathrm{const}(\mu)$ satisfies all multilevel QoI, work, and two-sided regularity
assumptions on $S = \mathcal{A}_1 = [-1/8, 1/8]$, yet `subsetAcceptRejectKernel Mtilde S` fails
pairwise Doeblin minorization on $S$. -/
theorem symmetricUnitInterval_atomless_acceptReject_not_minorized :
    let G : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
    let GApprox : ℕ → Set.Icc (-1 : ℝ) 1 → ℝ := fun _ z ↦ z.1
    let W : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ ℓ
    let S : Set (Set.Icc (-1 : ℝ) 1) := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 1
    let Mtilde := Kernel.const (Set.Icc (-1 : ℝ) 1) symmetricUnitIntervalMeasure
    HasMultilevelApproxAndWork G GApprox W (1 / 12) (1 / 2) 1 1 ∧
      HasTwoSidedThresholdRegularity symmetricUnitIntervalMeasure G 1 (1 / 12) ∧
      Mtilde.IsReversible symmetricUnitIntervalMeasure ∧
      (∀ x y : Set.Icc (-1 : ℝ) 1, Mtilde x {y} = 0) ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ¬ ∃ c > 0, ∀ B : Set (Set.Icc (-1 : ℝ) 1), MeasurableSet B →
            ENNReal.ofReal c * subsetAcceptRejectKernel Mtilde S y B ≤
              subsetAcceptRejectKernel Mtilde S x B := by
  dsimp only
  let G : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
  let GApprox : ℕ → Set.Icc (-1 : ℝ) 1 → ℝ := fun _ z ↦ z.1
  let S : Set (Set.Icc (-1 : ℝ) 1) := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 1
  let Mtilde := Kernel.const (Set.Icc (-1 : ℝ) 1) symmetricUnitIntervalMeasure
  have hmw : HasMultilevelApproxAndWork G GApprox (fun ℓ ↦ (2 : ℝ) ^ ℓ) (1 / 12) (1 / 2) 1 1 := by
    rw [hasMultilevelApproxAndWork_iff, hasQoIApproxRate_iff, hasLevelWorkBound_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ z ↦ by
        simp only [G, GApprox, sub_self, abs_zero]; positivity⟩,
      ⟨fun ℓ ↦ by positivity, pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2), by norm_num,
        1, zero_lt_one, fun ℓ ↦ by
          rw [one_mul, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
            show -(-1 * (ℓ : ℝ)) = (ℓ : ℝ) by ring, Real.rpow_natCast]⟩⟩
  have hIoo_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      symmetricUnitIntervalMeasure.real {z : Set.Icc (-1 : ℝ) 1 | G z ∈ Set.Ioo (-ε) ε} = ε := by
    intro ε hε0 hε1
    rw [Measure.real, symmetricUnitIntervalMeasure_Ioo_eq (by linarith) hε1.le,
      show ε - -ε = 2 * ε by ring, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num), ENNReal.toReal_ofReal hε0.le]
  have hreg2 : HasTwoSidedThresholdRegularity symmetricUnitIntervalMeasure G 1 (1 / 12) := by
    rw [hasTwoSidedThresholdRegularity_iff, hasThresholdRegularity_iff]
    refine ⟨⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ by
        rw [one_mul, hIoo_eq ε hε0 hε1]⟩,
      1, zero_lt_one, fun ε hε0 hε1 ↦ by rw [one_mul, hIoo_eq ε hε0 hε1]⟩
  have hS_meas : MeasurableSet S := measurableSet_mlipsActiveSet measurable_subtype_coe
  have hS_eq : S = {z : Set.Icc (-1 : ℝ) 1 | |z.1| ≤ 1 / 8} := by
    change mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 1 = _
    rw [mlipsActiveSet_eq_closed_band GApprox (1 / 12) (by norm_num) (by norm_num) (by norm_num) 1]
    norm_num [GApprox]
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let y₀ : Set.Icc (-1 : ℝ) 1 := ⟨1 / 8, by norm_num⟩
  have hx₀ : x₀ ∈ S := by rw [hS_eq]; norm_num [x₀]
  have hy₀ : y₀ ∈ S := by rw [hS_eq]; norm_num [y₀]
  have hne : x₀ ≠ y₀ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [x₀, y₀] at hv
  have hrej : 0 < Mtilde y₀ Sᶜ := by
    simp only [Mtilde, Kernel.const_apply]
    rw [measure_compl hS_meas (measure_ne_top _ _), measure_univ, hS_eq,
      symmetricUnitIntervalMeasure_abs_le_eq (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact ⟨hmw, hreg2, fun _ _ _ _ ↦ by simp [mul_comm],
    fun _ y ↦ symmetricUnitIntervalMeasure_singleton y, x₀, hx₀, y₀, hy₀, hne,
    not_minorized_subsetAcceptRejectKernel_of_noAtoms
      (fun _ y ↦ symmetricUnitIntervalMeasure_singleton y) hS_meas hx₀ hy₀ hne hrej⟩

section SubsetCondResample
variable {P : Type*} [MeasurableSpace P]

/-- Subset-conditional resampling kernel equal to $\mathrm{const}(\mu[|S])$ on $S$ and to
`Kernel.id` on $S^c$ when $S$ is measurable (and $0$ otherwise). -/
noncomputable def subsetCondResampleKernel (μ : Measure P) (S : Set P) : Kernel P P :=
  @dite _ (MeasurableSet S) (Classical.dec _)
    (fun hS ↦
      let _ : DecidablePred (· ∈ S) := Classical.decPred _
      Kernel.piecewise hS (Kernel.const P (μ[|S])) Kernel.id)
    (fun _ ↦ 0)

lemma subsetCondResampleKernel_def (μ : Measure P) (S : Set P) :
    subsetCondResampleKernel μ S =
      @dite _ (MeasurableSet S) (Classical.dec _)
        (fun hS ↦
          let _ : DecidablePred (· ∈ S) := Classical.decPred _
          Kernel.piecewise hS (Kernel.const P (μ[|S])) Kernel.id)
        (fun _ ↦ 0) := by rfl

/-- Inside a measurable subset $S$, `subsetCondResampleKernel μ S x` evaluates to $\mu[|S]$. -/
@[simp]
theorem subsetCondResampleKernel_of_mem (μ : Measure P) {S : Set P} (hS : MeasurableSet S)
    {x : P} (hx : x ∈ S) : subsetCondResampleKernel μ S x = μ[|S] := by
  classical
  rw [subsetCondResampleKernel_def, dite_eq_left hS]; dsimp only
  rw [Kernel.piecewise_apply, ite_eq_left hx, Kernel.const_apply]

/-- Outside a measurable subset $S$, `subsetCondResampleKernel μ S x` evaluates to $\delta_x$. -/
@[simp]
theorem subsetCondResampleKernel_of_notMem (μ : Measure P) {S : Set P} (hS : MeasurableSet S)
    {x : P} (hx : x ∉ S) : subsetCondResampleKernel μ S x = Measure.dirac x := by
  classical
  rw [subsetCondResampleKernel_def, dite_eq_left hS]; dsimp only
  rw [Kernel.piecewise_apply, ite_eq_right hx, Kernel.id_apply]

/-- On a probability space, `subsetCondResampleKernel μ S` is a Markov kernel whenever $S$ is
measurable and $\mu(S) > 0$. -/
theorem isMarkovKernel_subsetCondResampleKernel {μ : Measure P} [IsProbabilityMeasure μ]
    {S : Set P} (hS : MeasurableSet S) (hpos : 0 < μ S) :
    IsMarkovKernel (subsetCondResampleKernel μ S) := by
  classical
  have : IsProbabilityMeasure (μ[|S]) := cond_isProbabilityMeasure hpos.ne'
  rw [subsetCondResampleKernel_def, dite_eq_left hS]; dsimp only; infer_instance

/-- Detailed balance of `subsetCondResampleKernel μ S` with respect to $\mu$ for measurable $S$. -/
theorem isReversible_subsetCondResampleKernel (μ : Measure P) {S : Set P} (hS : MeasurableSet S) :
    (subsetCondResampleKernel μ S).IsReversible μ := by
  intro A B hA hB
  have hdecomp : ∀ (C : Set P), MeasurableSet C → ∀ x : P,
      subsetCondResampleKernel μ S x C =
        S.indicator (fun _ ↦ μ[C | S]) x + (Sᶜ ∩ C).indicator 1 x := by
    intro C hC x
    by_cases hx : x ∈ S
    · rw [subsetCondResampleKernel_of_mem μ hS hx, indicator_of_mem hx,
        indicator_of_notMem (fun h : x ∈ Sᶜ ∩ C ↦ h.1 hx), add_zero]
    · rw [subsetCondResampleKernel_of_notMem μ hS hx, Measure.dirac_apply' x hC,
        indicator_of_notMem hx, zero_add]
      by_cases hxC : x ∈ C <;> simp [hx, hxC]
  have heval : ∀ (D C : Set P), MeasurableSet D → MeasurableSet C →
      ∫⁻ x in D, subsetCondResampleKernel μ S x C ∂μ =
        (μ S)⁻¹ * (μ (S ∩ C) * μ (S ∩ D)) + μ (Sᶜ ∩ C ∩ D) := by
    intro D C _ hC
    simp_rw [hdecomp C hC]
    rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator hS,
      Measure.restrict_restrict hS, lintegral_const, Measure.restrict_apply_univ,
      cond_apply hS μ C, mul_assoc, lintegral_indicator_one (hS.compl.inter hC),
      Measure.restrict_apply (hS.compl.inter hC)]
  rw [heval A B hA hB, heval B A hB hA, mul_comm (μ (S ∩ B)) (μ (S ∩ A)),
    inter_right_comm (Sᶜ) B A]

/-- Wrapping `subsetCondResampleKernel μ S` in `subsetAcceptRejectKernel` leaves it unchanged
whenever $S$ is measurable with $\mu(S) > 0$. -/
theorem subsetAcceptRejectKernel_subsetCondResampleKernel_eq {μ : Measure P}
    [IsProbabilityMeasure μ] {S : Set P} (hS : MeasurableSet S) (hpos : 0 < μ S) :
    subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S = subsetCondResampleKernel μ S := by
  let κ := subsetCondResampleKernel μ S
  have : IsMarkovKernel κ := isMarkovKernel_subsetCondResampleKernel hS hpos
  ext x B hB
  by_cases hx : x ∈ S
  · rw [subsetAcceptRejectKernel_of_mem κ hS hx, subsetCondResampleKernel_of_mem μ hS hx, add_apply,
      Measure.restrict_apply hB, smul_apply, smul_eq_mul, cond_apply hS μ (B ∩ S),
      cond_apply hS μ Sᶜ, inter_compl_self, measure_empty, mul_zero, zero_mul, add_zero,
      inter_left_comm S B S, inter_self, inter_comm B S, ← cond_apply hS μ B]
  · rw [subsetAcceptRejectKernel_of_notMem κ hS hx, subsetCondResampleKernel_of_notMem μ hS hx]

/-- Pairwise Doeblin minorization on $S$: for every $c \le 1$ and $x, y \in S$,
`subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S` satisfies
$\mathrm{ofReal}(c)\,M(y, B) \le M(x, B)$ for all $B \subseteq \mathcal{P}$. -/
theorem minorized_subsetAcceptRejectKernel_subsetCondResampleKernel {μ : Measure P}
    [IsProbabilityMeasure μ] {S : Set P} (hS : MeasurableSet S) (hpos : 0 < μ S)
    {c : ℝ} (hc : c ≤ 1) {x y : P} (hx : x ∈ S) (hy : y ∈ S) (B : Set P) :
    ENNReal.ofReal c * subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S y B ≤
      subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S x B := by
  rw [subsetAcceptRejectKernel_subsetCondResampleKernel_eq hS hpos,
    subsetCondResampleKernel_of_mem μ hS hx, subsetCondResampleKernel_of_mem μ hS hy]
  have hc1 : ENNReal.ofReal c ≤ 1 := (ENNReal.ofReal_le_ofReal hc).trans_eq ENNReal.ofReal_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (zero_le (a := μ[B | S]))

/-- Strict subset accessibility of `subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S` for
$x \in S$ and $A \subseteq S$ with $\mu(A) > 0$. -/
theorem subsetAcceptRejectKernel_subsetCondResampleKernel_pos {μ : Measure P}
    [IsProbabilityMeasure μ] {S A : Set P} (hS : MeasurableSet S) (hAS : A ⊆ S)
    {x : P} (hx : x ∈ S) (hA_pos : 0 < μ A) :
    0 < subsetAcceptRejectKernel (subsetCondResampleKernel μ S) S x A := by
  have hS_pos : 0 < μ S := lt_of_lt_of_le hA_pos (measure_mono hAS)
  rw [subsetAcceptRejectKernel_subsetCondResampleKernel_eq hS hS_pos,
    subsetCondResampleKernel_of_mem μ hS hx, cond_apply hS μ A,
    inter_eq_self_of_subset_right hAS]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ S)) hA_pos.ne'

/-- Under measurable $G_\ell$, `HasQoIApproxRate`, and `HasTwoSidedThresholdRegularity`, choosing
$\widetilde{M}_p = \mathrm{subsetCondResampleKernel}\,\mu\,\mathcal{A}_p$ yields $\mu$-reversible
Markov proposals whose subset accept–reject transitions preserve $\mu$ and $\mu[|\mathcal{A}_p]$,
satisfy pairwise Doeblin minorization for every $c \in (0, 1)$, and satisfy
$M_p(x, \mathcal{A}_{p + 1}) > 0$ on $\mathcal{A}_p$. -/
theorem exists_minorized_subsetResample_mlipsFamily {μ : Measure P} [IsProbabilityMeasure μ]
    {G : P → ℝ} {GApprox : ℕ → P → ℝ} (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ))
    {CG α q ε₀ : ℝ} (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasTwoSidedThresholdRegularity μ G ε₀ CG) :
    let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
    let Mtilde : ℕ → Kernel P P := fun p ↦ subsetCondResampleKernel μ (A p)
    let M : ℕ → Kernel P P := fun p ↦ subsetAcceptRejectKernel (Mtilde p) (A p)
    0 < μ (A 0) ∧ (∀ p : ℕ, IsMarkovKernel (Mtilde p)) ∧
      (∀ p : ℕ, (Mtilde p).IsReversible μ) ∧ (∀ p : ℕ, Kernel.Invariant (M p) μ) ∧
      (∀ p : ℕ, Kernel.Invariant (M p) (μ[|A p])) ∧
      (∀ p : ℕ, ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A p, ∀ y ∈ A p, ∀ B : Set P,
        ENNReal.ofReal c * M p y B ≤ M p x B) ∧
      (∀ p : ℕ, ∀ x ∈ A p, 0 < M p x (A (p + 1))) := by
  dsimp only
  let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
  obtain ⟨_, hα0, _, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨c₀, hc₀_pos, hc₀_ge⟩ := exists_measureReal_mlipsActiveSet_ge happrox hreg
  have hA_meas : ∀ p : ℕ, MeasurableSet (A p) := fun p ↦ measurableSet_mlipsActiveSet (hGApprox p)
  have hA_pos : ∀ p : ℕ, 0 < μ (A p) := fun p ↦ by
    have hrp : 0 < μ.real (A p) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (Real.rpow_pos_of_pos hα0 _)) (hc₀_ge p)
    exact pos_iff_ne_zero.mpr fun hzero ↦ by simp [Measure.real, hzero] at hrp
  have hMtilde_markov : ∀ p : ℕ, IsMarkovKernel (subsetCondResampleKernel μ (A p)) :=
    fun p ↦ isMarkovKernel_subsetCondResampleKernel (hA_meas p) (hA_pos p)
  have hMtilde_rev : ∀ p : ℕ, (subsetCondResampleKernel μ (A p)).IsReversible μ :=
    fun p ↦ isReversible_subsetCondResampleKernel μ (hA_meas p)
  refine ⟨hA_pos 0, hMtilde_markov, hMtilde_rev, ?_, ?_, ?_, ?_⟩
  · intro p; have := hMtilde_markov p
    exact invariant_subsetAcceptRejectKernel (hA_meas p) (hMtilde_rev p)
  · intro p; have := hMtilde_markov p
    exact invariant_subsetAcceptRejectKernel_cond (hA_meas p) (hMtilde_rev p)
  · exact fun p c hc x hx y hy B ↦
      minorized_subsetAcceptRejectKernel_subsetCondResampleKernel (hA_meas p) (hA_pos p)
        hc.2.le hx hy B
  · exact fun p x hx ↦ subsetAcceptRejectKernel_subsetCondResampleKernel_pos (hA_meas p)
      (mlipsActiveSet_succ_subset happrox p) hx (hA_pos (p + 1))

end SubsetCondResample
end ProposalMinorization

/-! ### Two-dimensional radial benchmark on $[-1, 1]^2$ -/

section TwoDimRadialBenchmark

/-- Compact two-dimensional parameter square $\mathcal{P} = [-1, 1] \times [-1, 1]$. -/
abbrev UnitSquareParam : Type := Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

/-- Normalized uniform Lebesgue probability measure $\frac{1}{4}\,\lambda|_{[-1, 1]^2}$ on
`UnitSquareParam`. -/
noncomputable def unitSquareMeasure : Measure UnitSquareParam :=
  symmetricUnitIntervalMeasure.prod symmetricUnitIntervalMeasure

lemma unitSquareMeasure_def :
    unitSquareMeasure = symmetricUnitIntervalMeasure.prod symmetricUnitIntervalMeasure := by
  rfl

/-- `unitSquareMeasure` is a probability measure on `UnitSquareParam`. -/
instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]; infer_instance

/-- Radial benchmark quantity of interest $\mathcal{G}(y) = (y_1^2 + y_2^2) / 4$. -/
noncomputable def radialBenchmarkQoI (y : UnitSquareParam) : ℝ :=
  ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) / 4

lemma radialBenchmarkQoI_def :
    radialBenchmarkQoI = fun y : UnitSquareParam ↦ ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) / 4 := by
  rfl
@[simp, grind =] lemma radialBenchmarkQoI_apply (y : UnitSquareParam) :
    radialBenchmarkQoI y = ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) / 4 := by
  rfl

/-- Pointwise nonnegativity $0 \le \mathcal{G}(y)$ of `radialBenchmarkQoI`. -/
lemma radialBenchmarkQoI_nonneg (y : UnitSquareParam) : 0 ≤ radialBenchmarkQoI y := by
  rw [radialBenchmarkQoI_apply]; positivity

/-- Pointwise upper bound $\mathcal{G}(y) \le 1 / 2$ on `UnitSquareParam`. -/
lemma radialBenchmarkQoI_le_half (y : UnitSquareParam) : radialBenchmarkQoI y ≤ 1 / 2 := by
  rw [radialBenchmarkQoI_apply]
  have h1 : (y.1 : ℝ) ^ 2 ≤ 1 := by nlinarith [y.1.2.1, y.1.2.2]
  have h2 : (y.2 : ℝ) ^ 2 ≤ 1 := by nlinarith [y.2.2.1, y.2.2.2]
  linarith

/-- Continuity of `radialBenchmarkQoI` on `UnitSquareParam`. -/
theorem continuous_radialBenchmarkQoI : Continuous radialBenchmarkQoI := by
  rw [radialBenchmarkQoI_def]
  exact (((continuous_subtype_val.comp continuous_fst).pow 2).add
    ((continuous_subtype_val.comp continuous_snd).pow 2)).div_const 4

/-- Measurability of `radialBenchmarkQoI` on `UnitSquareParam`. -/
theorem measurable_radialBenchmarkQoI : Measurable radialBenchmarkQoI :=
  continuous_radialBenchmarkQoI.measurable

/-- Cutoff-shifted radial benchmark QoI $\mathcal{G}_\vartheta(y) = \mathcal{G}(y) - \vartheta$. -/
noncomputable def shiftedRadialBenchmarkQoI (ϑ : ℝ) (y : UnitSquareParam) : ℝ :=
  radialBenchmarkQoI y - ϑ

lemma shiftedRadialBenchmarkQoI_def (ϑ : ℝ) :
    shiftedRadialBenchmarkQoI ϑ = fun y : UnitSquareParam ↦ radialBenchmarkQoI y - ϑ := by
  rfl
@[simp, grind =] lemma shiftedRadialBenchmarkQoI_apply (ϑ : ℝ) (y : UnitSquareParam) :
    shiftedRadialBenchmarkQoI ϑ y = radialBenchmarkQoI y - ϑ := by
  rfl

/-- Continuity of `shiftedRadialBenchmarkQoI` for any $\vartheta \in \mathbb{R}$. -/
theorem continuous_shiftedRadialBenchmarkQoI (ϑ : ℝ) :
    Continuous (shiftedRadialBenchmarkQoI ϑ) :=
  continuous_radialBenchmarkQoI.sub continuous_const

/-- Measurability of `shiftedRadialBenchmarkQoI` for any $\vartheta \in \mathbb{R}$. -/
theorem measurable_shiftedRadialBenchmarkQoI (ϑ : ℝ) :
    Measurable (shiftedRadialBenchmarkQoI ϑ) :=
  (continuous_shiftedRadialBenchmarkQoI ϑ).measurable

/-- Scalar Hilbert-space parametric operator equation $\mathcal{N}_\vartheta(y, v) =
(v - (\mathcal{G}(y) - \vartheta))\,\mathrm{id}_{\mathbb{R}} \in \mathbb{R}'$. -/
noncomputable def radialBenchmarkOperatorEq (ϑ : ℝ) (y : UnitSquareParam) (v : ℝ) :
    StrongDual ℝ ℝ := (v - shiftedRadialBenchmarkQoI ϑ y) • ContinuousLinearMap.id ℝ ℝ

lemma radialBenchmarkOperatorEq_def (ϑ : ℝ) : radialBenchmarkOperatorEq ϑ =
    fun y v ↦ (v - shiftedRadialBenchmarkQoI ϑ y) • ContinuousLinearMap.id ℝ ℝ := by
  rfl
@[simp, grind =] lemma radialBenchmarkOperatorEq_apply (ϑ : ℝ) (y : UnitSquareParam) (v : ℝ) :
    radialBenchmarkOperatorEq ϑ y v =
      (v - shiftedRadialBenchmarkQoI ϑ y) • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- Unique solvability of `radialBenchmarkOperatorEq` for every $\vartheta \in \mathbb{R}$. -/
theorem isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq (ϑ : ℝ) :
    IsUniquelySolvableOperatorEq (radialBenchmarkOperatorEq ϑ) := by
  rw [isUniquelySolvableOperatorEq_iff]
  refine fun y ↦ ⟨shiftedRadialBenchmarkQoI ϑ y, by simp, fun v hv ↦ ?_⟩
  have heval := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hv
  simp only [radialBenchmarkOperatorEq_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, zero_apply] at heval
  exact sub_eq_zero.mp heval

/-- The canonical solution map of `radialBenchmarkOperatorEq` equals `shiftedRadialBenchmarkQoI`. -/
@[simp, grind =]
theorem operatorSolutionMap_radialBenchmarkOperatorEq_apply (ϑ : ℝ) (y : UnitSquareParam) :
    operatorSolutionMap (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ) y =
      shiftedRadialBenchmarkQoI ϑ y :=
  (eq_operatorSolutionMap_of_eq_zero
    (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ) (by simp)).symm

/-- Uniform norm bound $\|u_\vartheta(y)\| \le 1 / 2 + |\vartheta|$ on the solution map. -/
theorem norm_operatorSolutionMap_radialBenchmarkOperatorEq_le (ϑ : ℝ) (y : UnitSquareParam) :
    ‖operatorSolutionMap (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ) y‖ ≤
      1 / 2 + |ϑ| := by
  rw [operatorSolutionMap_radialBenchmarkOperatorEq_apply, Real.norm_eq_abs,
    shiftedRadialBenchmarkQoI_apply]
  have h_abs_G : |radialBenchmarkQoI y| ≤ 1 / 2 :=
    (abs_of_nonneg (radialBenchmarkQoI_nonneg y)).trans_le (radialBenchmarkQoI_le_half y)
  exact (abs_sub _ _).trans (add_le_add h_abs_G le_rfl)

/-- `compositeQoI id` along `operatorSolutionMap` recovers `shiftedRadialBenchmarkQoI ϑ`. -/
theorem compositeQoI_operatorSolutionMap_radialBenchmarkOperatorEq (ϑ : ℝ) :
    compositeQoI id
        (operatorSolutionMap (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ)) =
      shiftedRadialBenchmarkQoI ϑ := by ext y; simp

/-- Square-integrability in $L^2(\mathrm{unitSquareMeasure})$ of the solution map and composite QoI.
-/
theorem memLp_operatorSolutionMap_radialBenchmarkOperatorEq (ϑ : ℝ) :
    MemLp (operatorSolutionMap (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ))
        2 unitSquareMeasure ∧ MemLp (shiftedRadialBenchmarkQoI ϑ) 2 unitSquareMeasure := by
  have hmeas : Measurable
      (operatorSolutionMap (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ)) := by
    rw [funext (operatorSolutionMap_radialBenchmarkOperatorEq_apply ϑ)]
    exact measurable_shiftedRadialBenchmarkQoI ϑ
  have hlp := memLp_operatorSolutionMap_and_compositeQoI (μ := unitSquareMeasure)
    (isUniquelySolvableOperatorEq_radialBenchmarkOperatorEq ϑ) hmeas
    (norm_operatorSolutionMap_radialBenchmarkOperatorEq_le ϑ) continuous_id zero_le_one
    (fun v ↦ by simp [Real.norm_eq_abs])
  rwa [compositeQoI_operatorSolutionMap_radialBenchmarkOperatorEq] at hlp

/-- Level-$\ell$ oscillatory benchmark perturbation
$h_\ell(y) = \frac{1}{2}(\sin(\frac{\pi}{\ell + 1} y_1) - \cos(\frac{\pi}{\ell + 1} y_2))$. -/
noncomputable def radialBenchmarkPerturb (ℓ : ℕ) (y : UnitSquareParam) : ℝ :=
  (Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)) -
    Real.cos (Real.pi / ((ℓ : ℝ) + 1) * (y.2 : ℝ))) / 2

lemma radialBenchmarkPerturb_def (ℓ : ℕ) : radialBenchmarkPerturb ℓ = fun y ↦
    (Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)) -
      Real.cos (Real.pi / ((ℓ : ℝ) + 1) * (y.2 : ℝ))) / 2 := by
  rfl
@[simp, grind =] lemma radialBenchmarkPerturb_apply (ℓ : ℕ) (y : UnitSquareParam) :
    radialBenchmarkPerturb ℓ y =
      (Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)) -
        Real.cos (Real.pi / ((ℓ : ℝ) + 1) * (y.2 : ℝ))) / 2 := by
  rfl

/-- Continuity of `radialBenchmarkPerturb` at every level $\ell \in \mathbb{N}$. -/
theorem continuous_radialBenchmarkPerturb (ℓ : ℕ) : Continuous (radialBenchmarkPerturb ℓ) := by
  rw [radialBenchmarkPerturb_def]
  exact ((Real.continuous_sin.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).sub
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).div_const 2

/-- Measurability of `radialBenchmarkPerturb` at every level $\ell \in \mathbb{N}$. -/
theorem measurable_radialBenchmarkPerturb (ℓ : ℕ) : Measurable (radialBenchmarkPerturb ℓ) :=
  (continuous_radialBenchmarkPerturb ℓ).measurable

/-- Uniform pointwise bound $|h_\ell(y)| \le 1$ on `radialBenchmarkPerturb`. -/
theorem abs_radialBenchmarkPerturb_le_one (ℓ : ℕ) (y : UnitSquareParam) :
    |radialBenchmarkPerturb ℓ y| ≤ 1 := by
  rw [radialBenchmarkPerturb_apply, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := (abs_sub _ _).trans (add_le_add
    (Real.abs_sin_le_one (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)))
    (Real.abs_cos_le_one (Real.pi / ((ℓ : ℝ) + 1) * (y.2 : ℝ))))
  linarith

/-- Square-integrability $h_\ell \in L^2(\mathrm{unitSquareMeasure})$ at every level $\ell$. -/
theorem memLp_radialBenchmarkPerturb (ℓ : ℕ) :
    MemLp (radialBenchmarkPerturb ℓ) 2 unitSquareMeasure :=
  MemLp.of_bound (measurable_radialBenchmarkPerturb ℓ).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using abs_radialBenchmarkPerturb_le_one ℓ y)

/-- Essential-supremum norm $\|h_0\|_{L^\infty(\mathrm{unitSquareMeasure})} = 1$ at $\ell = 0$. -/
theorem eLpNorm_radialBenchmarkPerturb_zero_eq_one :
    (eLpNorm (radialBenchmarkPerturb 0) ⊤ unitSquareMeasure).toReal = 1 := by
  have hsm : AEStronglyMeasurable (radialBenchmarkPerturb 0) unitSquareMeasure :=
    (measurable_radialBenchmarkPerturb 0).aestronglyMeasurable
  rw [eLpNorm_exponent_top hsm]
  have hle : eLpNormEssSup (radialBenchmarkPerturb 0) unitSquareMeasure ≤ 1 := by
    have hb : ∀ᵐ y ∂unitSquareMeasure, ‖radialBenchmarkPerturb 0 y‖ ≤ (1 : ℝ) :=
      Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_radialBenchmarkPerturb_le_one 0 y
    simpa only [ENNReal.ofReal_one] using eLpNormEssSup_le_of_ae_bound hb
  have hge : (1 : ℝ≥0∞) ≤ eLpNormEssSup (radialBenchmarkPerturb 0) unitSquareMeasure := by
    by_contra hlt_not; push Not at hlt_not
    let M : ℝ≥0∞ := eLpNormEssSup (radialBenchmarkPerturb 0) unitSquareMeasure
    have hM_ne_top : M ≠ ⊤ := (hlt_not.trans_le le_rfl).ne_top
    have hm_lt : M.toReal < 1 := (ENNReal.toReal_lt_toReal hM_ne_top ENNReal.one_ne_top).mpr hlt_not
    let y₀ : UnitSquareParam := (⟨-1 / 2, by norm_num⟩, ⟨0, by norm_num⟩)
    have hy₀_val : |radialBenchmarkPerturb 0 y₀| = 1 := by
      rw [radialBenchmarkPerturb_apply]
      simp only [y₀, Nat.cast_zero, zero_add, div_one, mul_zero, Real.cos_zero]
      rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    let U : Set UnitSquareParam := {y : UnitSquareParam | M.toReal < |radialBenchmarkPerturb 0 y|}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_radialBenchmarkPerturb 0))
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y₀ (by change _ < _; rwa [hy₀_val])
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    let I₁ := {z : Set.Icc (-1 : ℝ) 1 | z.1 ∈ Set.Ioo (-1 / 2 - δ) (-1 / 2 + δ)}
    let I₂ := {z : Set.Icc (-1 : ℝ) 1 | z.1 ∈ Set.Ioo (-δ) δ}
    have hrect : I₁ ×ˢ I₂ ⊆ U := fun y hy ↦ hball <| Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · change |(y.1 : ℝ) - (-1 / 2)| < r
        exact (abs_lt.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩).trans hδ_lt
      · change |(y.2 : ℝ) - 0| < r; rw [sub_zero]; exact (abs_lt.mpr ⟨hy.2.1, hy.2.2⟩).trans hδ_lt
    have hI₁ : 0 < symmetricUnitIntervalMeasure I₁ := by
      rw [symmetricUnitIntervalMeasure_Ioo_eq (by linarith) (by linarith)]
      exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hI₂ : 0 < symmetricUnitIntervalMeasure I₂ := by
      rw [symmetricUnitIntervalMeasure_Ioo_eq (by linarith) (by linarith)]
      exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hU_pos : 0 < unitSquareMeasure U := lt_of_lt_of_le
      (by rw [unitSquareMeasure_def, Measure.prod_prod]; exact ENNReal.mul_pos hI₁.ne' hI₂.ne')
      (measure_mono hrect)
    have hae : ∀ᵐ y ∂unitSquareMeasure, y ∉ U := by
      filter_upwards [ae_le_eLpNormEssSup (f := radialBenchmarkPerturb 0) (μ := unitSquareMeasure)]
        with y hy hyU
      have h1 : ENNReal.ofReal |radialBenchmarkPerturb 0 y| ≤ M := by
        simpa [Real.eNorm_eq_ofReal_abs] using hy
      exact (not_lt_of_ge ((ENNReal.ofReal_le_iff_le_toReal hM_ne_top).mp h1)) hyU
    exact hU_pos.ne' (measure_eq_zero_iff_ae_notMem.mpr hae)
  rw [le_antisymm hle hge, ENNReal.toReal_one]

/-- Pointwise bound $|h_\ell(y)| \le \frac{2 + \sqrt{3}}{4}$ on `UnitSquareParam` for $\ell \ge 2$,
refuting the Section 5.1 claim that $\mathrm{ess\,sup}_{[-1, 1]^2} |h_\ell| = 1$ for all
$\ell \in \mathbb{N}_0$. -/
theorem abs_radialBenchmarkPerturb_le_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (y : UnitSquareParam) :
    |radialBenchmarkPerturb ℓ y| ≤ (2 + Real.sqrt 3) / 4 := by
  have hℓ_ge : (3 : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hℓ
  have hc_pos : 0 < Real.pi / ((ℓ : ℝ) + 1) := div_pos Real.pi_pos (by positivity)
  have hc_le : Real.pi / ((ℓ : ℝ) + 1) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hℓ_ge
  have hIcc1 : -(Real.pi / 3) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hIcc2 : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hle1 : -(Real.pi / 3) ≤ Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ) := by
    nlinarith [y.1.2.1, hc_pos, hc_le]
  have hle2 : Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ) ≤ Real.pi / 3 := by
    nlinarith [y.1.2.2, hc_pos, hc_le]
  have harg : Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hIcc1.1.trans hle1, hle2.trans hIcc2.2⟩
  have hsin_hi : Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)) ≤ Real.sin (Real.pi / 3) :=
    Real.strictMonoOn_sin.monotoneOn harg hIcc2 hle2
  have hsin_lo : -Real.sin (Real.pi / 3) ≤ Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ)) := by
    simpa [Real.sin_neg] using Real.strictMonoOn_sin.monotoneOn hIcc1 harg hle1
  have habs_sin : |Real.sin (Real.pi / ((ℓ : ℝ) + 1) * (y.1 : ℝ))| ≤ Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]; exact abs_le.mpr ⟨hsin_lo, hsin_hi⟩
  rw [radialBenchmarkPerturb_apply, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := (abs_sub _ _).trans (add_le_add habs_sin
    (Real.abs_cos_le_one (Real.pi / ((ℓ : ℝ) + 1) * (y.2 : ℝ))))
  linarith

/-- Essential-supremum upper bound $\|h_\ell\|_{L^\infty(\mathrm{unitSquareMeasure})} \le
\frac{2 + \sqrt{3}}{4}$ for every $\ell \ge 2$. -/
theorem eLpNorm_radialBenchmarkPerturb_le_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (eLpNorm (radialBenchmarkPerturb ℓ) ⊤ unitSquareMeasure).toReal ≤ (2 + Real.sqrt 3) / 4 := by
  rw [eLpNorm_exponent_top (measurable_radialBenchmarkPerturb ℓ).aestronglyMeasurable]
  have hb : ∀ᵐ y ∂unitSquareMeasure, ‖radialBenchmarkPerturb ℓ y‖ ≤ (2 + Real.sqrt 3) / 4 :=
    Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_radialBenchmarkPerturb_le_of_two_le hℓ y
  have hnn : 0 ≤ (2 + Real.sqrt 3) / 4 := by positivity
  exact ENNReal.toReal_le_of_le_ofReal hnn (eLpNormEssSup_le_of_ae_bound hb)

/-- Strict essential-supremum counterexample to Section 5.1 (`arXiv:2608.27275v1`, lines
895--902): for every $\ell \ge 2$, $\|h_\ell\|_{L^\infty(\mathrm{unitSquareMeasure})} < 1$. -/
theorem eLpNorm_radialBenchmarkPerturb_lt_one_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (eLpNorm (radialBenchmarkPerturb ℓ) ⊤ unitSquareMeasure).toReal < 1 := by
  have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact (eLpNorm_radialBenchmarkPerturb_le_of_two_le hℓ).trans_lt (by linarith)

/-- Concrete level-$\ell = 2$ counterexample to $\mathrm{ess\,sup}_{[-1, 1]^2} |h_\ell| = 1$ in
Section 5.1: $\|h_2\|_{L^\infty(\mathrm{unitSquareMeasure})} \le \frac{2 + \sqrt{3}}{4} < 1$. -/
theorem eLpNorm_radialBenchmarkPerturb_two_lt_one :
    (eLpNorm (radialBenchmarkPerturb 2) ⊤ unitSquareMeasure).toReal ≤ (2 + Real.sqrt 3) / 4 ∧
      (eLpNorm (radialBenchmarkPerturb 2) ⊤ unitSquareMeasure).toReal < 1 :=
  ⟨eLpNorm_radialBenchmarkPerturb_le_of_two_le le_rfl,
    eLpNorm_radialBenchmarkPerturb_lt_one_of_two_le le_rfl⟩

/-- Level-$\ell$ numerical approximation $\mathcal{G}_{\vartheta, \ell}(y) =
(\mathcal{G}(y) - \vartheta) + \varepsilon (1 / 2)^{q \ell} h_\ell(y)$. -/
noncomputable def shiftedRadialBenchmarkApprox (ϑ ε q : ℝ) (ℓ : ℕ) (y : UnitSquareParam) : ℝ :=
  shiftedRadialBenchmarkQoI ϑ y + ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) * radialBenchmarkPerturb ℓ y

lemma shiftedRadialBenchmarkApprox_def (ϑ ε q : ℝ) (ℓ : ℕ) :
    shiftedRadialBenchmarkApprox ϑ ε q ℓ = fun y : UnitSquareParam ↦
      shiftedRadialBenchmarkQoI ϑ y +
        ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) * radialBenchmarkPerturb ℓ y := by
  rfl
@[simp, grind =]
lemma shiftedRadialBenchmarkApprox_apply (ϑ ε q : ℝ) (ℓ : ℕ) (y : UnitSquareParam) :
    shiftedRadialBenchmarkApprox ϑ ε q ℓ y = shiftedRadialBenchmarkQoI ϑ y +
      ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) * radialBenchmarkPerturb ℓ y := by
  rfl

/-- Continuity of `shiftedRadialBenchmarkApprox` at every level $\ell \in \mathbb{N}$. -/
theorem continuous_shiftedRadialBenchmarkApprox (ϑ ε q : ℝ) (ℓ : ℕ) :
    Continuous (shiftedRadialBenchmarkApprox ϑ ε q ℓ) :=
  (continuous_shiftedRadialBenchmarkQoI ϑ).add
    (continuous_const.mul (continuous_radialBenchmarkPerturb ℓ))

/-- Measurability of `shiftedRadialBenchmarkApprox` at every level $\ell \in \mathbb{N}$. -/
theorem measurable_shiftedRadialBenchmarkApprox (ϑ ε q : ℝ) (ℓ : ℕ) :
    Measurable (shiftedRadialBenchmarkApprox ϑ ε q ℓ) :=
  (continuous_shiftedRadialBenchmarkApprox ϑ ε q ℓ).measurable

/-- Dyadic per-sample computational work $\mathcal{W}_\ell = (1 / 2)^{-r \ell}$ at level $\ell$. -/
noncomputable def dyadicLevelWork (r : ℝ) (ℓ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (-r * (ℓ : ℝ))

lemma dyadicLevelWork_def (r : ℝ) :
    dyadicLevelWork r = fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ (-r * (ℓ : ℝ)) := by
  rfl
@[simp, grind =] lemma dyadicLevelWork_apply (r : ℝ) (ℓ : ℕ) :
    dyadicLevelWork r ℓ = (1 / 2 : ℝ) ^ (-r * (ℓ : ℝ)) := by
  rfl

/-- Base-$2$ power representation `dyadicLevelWork r ℓ = 2 ^ (r * ℓ)`. -/
theorem dyadicLevelWork_eq_two_rpow (r : ℝ) (ℓ : ℕ) :
    dyadicLevelWork r ℓ = (2 : ℝ) ^ (r * (ℓ : ℝ)) := by
  rw [dyadicLevelWork_apply, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
    neg_mul, neg_neg]

/-- For $\varepsilon, q, r > 0$, `shiftedRadialBenchmarkQoI ϑ`,
`shiftedRadialBenchmarkApprox ϑ ε q`, and `dyadicLevelWork r` satisfy `HasMultilevelApproxAndWork`
with constant $\varepsilon$ and $\alpha = 1 / 2$. -/
theorem hasMultilevelApproxAndWork_shiftedRadialBenchmark (ϑ : ℝ) {ε q r : ℝ}
    (hε : 0 < ε) (hq : 0 < q) (hr : 0 < r) :
    HasMultilevelApproxAndWork (shiftedRadialBenchmarkQoI ϑ)
      (shiftedRadialBenchmarkApprox ϑ ε q) (dyadicLevelWork r) ε (1 / 2) q r := by
  rw [hasMultilevelApproxAndWork_iff, hasQoIApproxRate_iff, hasLevelWorkBound_iff]
  refine ⟨⟨hε, by norm_num, by norm_num, hq, fun ℓ y ↦ ?_⟩,
    ⟨fun ℓ ↦ Real.rpow_pos_of_pos (by norm_num) _, fun ℓ₁ ℓ₂ h12 ↦ ?_, hr, 1, zero_lt_one,
      fun ℓ ↦ by rw [dyadicLevelWork_apply, one_mul]⟩⟩
  · rw [shiftedRadialBenchmarkApprox_apply]
    have hfac_nonneg : 0 ≤ ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) :=
      mul_nonneg hε.le (Real.rpow_nonneg (by norm_num) _)
    rw [show shiftedRadialBenchmarkQoI ϑ y -
        (shiftedRadialBenchmarkQoI ϑ y +
          ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) * radialBenchmarkPerturb ℓ y) =
        -(ε * (1 / 2 : ℝ) ^ (q * (ℓ : ℝ)) * radialBenchmarkPerturb ℓ y) by ring,
      abs_neg, abs_mul, abs_of_nonneg hfac_nonneg]
    exact mul_le_of_le_one_right hfac_nonneg (abs_radialBenchmarkPerturb_le_one ℓ y)
  · rw [dyadicLevelWork_eq_two_rpow, dyadicLevelWork_eq_two_rpow]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h12) hr.le)

private lemma map_subtype_symmetricUnitIntervalMeasure :
    Measure.map (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) symmetricUnitIntervalMeasure =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA, symmetricUnitIntervalMeasure_preimage hA,
    smul_apply, smul_eq_mul]

private lemma unitSquareMeasure_preimage_coeProd {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    unitSquareMeasure ((Prod.map Subtype.val Subtype.val) ⁻¹' E) =
      (4 : ℝ≥0∞)⁻¹ * volume E := by
  let f : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
  have hf : Measurable f := measurable_subtype_coe
  have hm : Measurable (Prod.map f f) := hf.prodMap hf
  rw [← Measure.map_apply hm hE, unitSquareMeasure_def,
    ← Measure.map_prod_map symmetricUnitIntervalMeasure symmetricUnitIntervalMeasure hf hf,
    map_subtype_symmetricUnitIntervalMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.prod_restrict, ← Measure.volume_eq_prod, smul_apply, smul_eq_mul,
    Measure.restrict_apply hE, inter_eq_self_of_subset_left hsub]
  congr 1
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private lemma prod_toLp_finTwo_norm_sq (p : ℝ × ℝ) :
    ‖WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm p)‖ ^ 2 =
      p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma prod_subset_unitSquare_of_sq_add_sq_le {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  have h1 : p.1 ^ 2 ≤ 1 := by linarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ 1 := by linarith [sq_nonneg p.1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma unitSquareMeasure_radialDisk_eq {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 4) :
    unitSquareMeasure.real {y : UnitSquareParam | radialBenchmarkQoI y ≤ ϑ} = Real.pi * ϑ ∧
      (0 < ϑ →
        unitSquareMeasure.real {y : UnitSquareParam | radialBenchmarkQoI y < ϑ} = Real.pi * ϑ) := by
  let R : ℝ := 2 * Real.sqrt ϑ
  have hR_nonneg : 0 ≤ R := mul_nonneg zero_le_two (Real.sqrt_nonneg ϑ)
  have hR_sq : R ^ 2 = 4 * ϑ := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hϑ0]; ring
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ∘ (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
  have hmp : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hE_sub : {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 4 ≤ ϑ} ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun p hp ↦
    prod_subset_unitSquare_of_sq_add_sq_le (by change _ ≤ ϑ at hp; linarith)
  have hcalc : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet B →
      volume B = ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi →
      (φ ⁻¹' B) ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 →
      unitSquareMeasure.real ((Prod.map Subtype.val Subtype.val) ⁻¹' (φ ⁻¹' B)) = Real.pi * ϑ := by
    intro B hBm hBvol hBsub
    rw [Measure.real, unitSquareMeasure_preimage_coeProd (hmp.measurable hBm) hBsub,
      hmp.measure_preimage hBm.nullMeasurableSet, hBvol, ← ENNReal.ofReal_pow hR_nonneg,
      ← ENNReal.ofReal_mul (sq_nonneg R), hR_sq, show 4 * ϑ * Real.pi = 4 * (Real.pi * ϑ) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (mul_nonneg Real.pi_nonneg hϑ0)]
  have hE_closed : {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 4 ≤ ϑ} = φ ⁻¹' Metric.closedBall 0 R := by
    ext p; simp only [φ, mem_ofPred_eq, mem_preimage, Function.comp_apply, Metric.mem_closedBall,
      dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hR_nonneg, prod_toLp_finTwo_norm_sq, hR_sq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨?_, fun hϑ_pos ↦ ?_⟩
  · change unitSquareMeasure.real ((Prod.map Subtype.val Subtype.val) ⁻¹'
      {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 4 ≤ ϑ}) = _
    rw [hE_closed]; exact hcalc Metric.isClosed_closedBall.measurableSet
      (EuclideanSpace.volume_closedBall_fin_two 0 R) (hE_closed ▸ hE_sub)
  · have hR_pos : 0 < R := mul_pos zero_lt_two (Real.sqrt_pos.mpr hϑ_pos)
    have hE_open : {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 4 < ϑ} = φ ⁻¹' Metric.ball 0 R := by
      ext p; simp only [φ, mem_ofPred_eq, mem_preimage, Function.comp_apply, Metric.mem_ball,
        dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR_pos.le, prod_toLp_finTwo_norm_sq, hR_sq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    change unitSquareMeasure.real ((Prod.map Subtype.val Subtype.val) ⁻¹'
      {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 4 < ϑ}) = _
    rw [hE_open]; exact hcalc Metric.isOpen_ball.measurableSet
      (EuclideanSpace.volume_ball_fin_two 0 R)
      (hE_open ▸ Subset.trans (fun _ (hp : _ < ϑ) ↦ Set.mem_ofPred.mpr (le_of_lt hp)) hE_sub)

/-- Exact failure probability $\mu(\{y \in [-1, 1]^2 \mid \mathcal{G}(y) < \vartheta\}) =
\pi \vartheta$ for $\vartheta \in (0, 1 / 4)$. -/
theorem unitSquareMeasure_radialBenchmarkQoI_lt_eq {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) :
    unitSquareMeasure.real {y : UnitSquareParam | radialBenchmarkQoI y < ϑ} = Real.pi * ϑ :=
  (unitSquareMeasure_radialDisk_eq hϑ0.le hϑ1.le).2 hϑ0

/-- Exact failure probability $\mu(\{y \in [-1, 1]^2 \mid \mathcal{G}_\vartheta(y) < 0\}) =
\pi \vartheta$ for `shiftedRadialBenchmarkQoI` whenever $\vartheta \in (0, 1 / 4)$. -/
theorem unitSquareMeasure_shiftedRadialBenchmarkQoI_lt_zero_eq {ϑ : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) :
    unitSquareMeasure.real {y : UnitSquareParam | shiftedRadialBenchmarkQoI ϑ y < 0} =
      Real.pi * ϑ := by
  have hset : {y : UnitSquareParam | shiftedRadialBenchmarkQoI ϑ y < 0} =
      {y : UnitSquareParam | radialBenchmarkQoI y < ϑ} := by
    ext y; simp [shiftedRadialBenchmarkQoI_apply]
  rw [hset, unitSquareMeasure_radialBenchmarkQoI_lt_eq hϑ0 hϑ1]

/-- Closed-disk probability identity $\mu(\{y \in [-1, 1]^2 \mid \mathcal{G}(y) \le \vartheta\}) =
\pi \vartheta$ for every $\vartheta \in [0, 1 / 4]$. -/
theorem unitSquareMeasure_radialBenchmarkQoI_le_eq {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 4) :
    unitSquareMeasure.real {y : UnitSquareParam | radialBenchmarkQoI y ≤ ϑ} = Real.pi * ϑ :=
  (unitSquareMeasure_radialDisk_eq hϑ0 hϑ1).1

/-- Exact open-annulus probability $\mu(\{y \in [-1, 1]^2 \mid \mathcal{G}(y) - \vartheta \in
(-\delta, \delta)\}) = 2 \pi \delta$ for $\vartheta \in (0, 1 / 4)$ and
$0 < \delta < \min(\vartheta, 1 / 4 - \vartheta)$. -/
theorem unitSquareMeasure_shiftedRadialBenchmarkQoI_mem_Ioo_eq {ϑ δ : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < min ϑ (1 / 4 - ϑ)) :
    unitSquareMeasure.real
        {y : UnitSquareParam | shiftedRadialBenchmarkQoI ϑ y ∈ Set.Ioo (-δ) δ} =
      2 * Real.pi * δ := by
  have hδ_lt_ϑ : δ < ϑ := hδ1.trans_le (min_le_left _ _)
  have hδ_lt_rem : δ < 1 / 4 - ϑ := hδ1.trans_le (min_le_right _ _)
  let B : Set UnitSquareParam := {y : UnitSquareParam | radialBenchmarkQoI y < ϑ + δ}
  let A : Set UnitSquareParam := {y : UnitSquareParam | radialBenchmarkQoI y ≤ ϑ - δ}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_radialBenchmarkQoI measurable_const
  have hAB : A ⊆ B :=
    fun y (hy : radialBenchmarkQoI y ≤ ϑ - δ) ↦ lt_of_le_of_lt hy (by linarith)
  have hset : {y : UnitSquareParam | shiftedRadialBenchmarkQoI ϑ y ∈ Set.Ioo (-δ) δ} = B \ A := by
    ext y
    simp only [B, A, shiftedRadialBenchmarkQoI_apply, mem_ofPred_eq, mem_Ioo, Set.mem_sdiff, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset, MeasureTheory.measureReal_sdiff hAB hA_meas,
    unitSquareMeasure_radialBenchmarkQoI_lt_eq (add_pos hϑ0 hδ0) (lt_sub_iff_add_lt'.mp hδ_lt_rem),
    unitSquareMeasure_radialBenchmarkQoI_le_eq (sub_pos.mpr hδ_lt_ϑ).le
      ((sub_lt_self ϑ hδ0).le.trans hϑ1.le)]
  ring

/-- Two-sided threshold regularity of `shiftedRadialBenchmarkQoI ϑ` on `unitSquareMeasure` with
radius $\min(\vartheta, 1 / 4 - \vartheta)$ and exact upper and lower linear constants $2 \pi$ for
$\vartheta \in (0, 1 / 4)$ and $\varepsilon < \min(\vartheta, 1 / 4 - \vartheta)$. -/
theorem hasTwoSidedThresholdRegularity_shiftedRadialBenchmarkQoI {ϑ ε : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) (hε : ε < min ϑ (1 / 4 - ϑ)) :
    HasTwoSidedThresholdRegularity unitSquareMeasure (shiftedRadialBenchmarkQoI ϑ)
      (min ϑ (1 / 4 - ϑ)) ε := by
  rw [hasTwoSidedThresholdRegularity_iff, hasThresholdRegularity_iff]
  have hε₀ : 0 < min ϑ (1 / 4 - ϑ) := lt_min hϑ0 (sub_pos.mpr hϑ1)
  have h2pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  refine ⟨⟨hε₀, hε, 2 * Real.pi, h2pi, fun δ hδ0 hδ1 ↦ ?_⟩,
    2 * Real.pi, h2pi, fun δ hδ0 hδ1 ↦ ?_⟩ <;>
    rw [unitSquareMeasure_shiftedRadialBenchmarkQoI_mem_Ioo_eq hϑ0 hϑ1 hδ0 hδ1]

/-- Interface accumulation for the radial benchmark: every sequence of active-set points
$y_\ell \in \mathcal{A}_\ell$ on `UnitSquareParam` admits a convergent subsequence whose limit lies
on the circle $\mathcal{G}(y_*) = \vartheta$. -/
theorem exists_subseq_tendsto_interface_shiftedRadialBenchmark (ϑ : ℝ) {ε q : ℝ}
    (hε : 0 < ε) (hq : 0 < q) {y : ℕ → UnitSquareParam}
    (hy : ∀ ℓ : ℕ, y ℓ ∈ mlipsActiveSet (shiftedRadialBenchmarkApprox ϑ ε q) ε (1 / 2) q ℓ) :
    ∃ (yLim : UnitSquareParam) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (y ∘ φ) atTop (nhds yLim) ∧ radialBenchmarkQoI yLim = ϑ := by
  have happrox := (hasMultilevelApproxAndWork_iff.mp
    (hasMultilevelApproxAndWork_shiftedRadialBenchmark ϑ hε hq zero_lt_one)).1
  obtain ⟨yLim, φ, hφ_mono, hφ_lim, hzero⟩ :=
    exists_subseq_tendsto_zero_of_mem_mlipsActiveSet_compact happrox
      (continuous_shiftedRadialBenchmarkQoI ϑ) hy
  exact ⟨yLim, φ, hφ_mono, hφ_lim, sub_eq_zero.mp hzero⟩

/-- End-to-end benchmark synthesis on `UnitSquareParam`: for $\vartheta \in (0, 1 / 4)$,
$0 < \varepsilon < \min(\vartheta, 1 / 4 - \vartheta)$, and $q, r > 0$, the radial benchmark
admits both a uniform conditional survival lower bound $q_{\min} \in (0, 1]$ and uniform Multilevel
Monte Carlo sample-complexity bounds for estimating the failure probability $\pi \vartheta$. -/
theorem exists_condSurvival_and_mlmc_shiftedRadialBenchmark {ϑ ε q r : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) (hε0 : 0 < ε) (hε1 : ε < min ϑ (1 / 4 - ϑ))
    (hq : 0 < q) (hr : 0 < r) :
    let GApprox := shiftedRadialBenchmarkApprox ϑ ε q
    let A := mlipsActiveSet GApprox ε (1 / 2) q
    (∃ qmin : ℝ, 0 < qmin ∧ qmin ≤ 1 ∧ qmin ≤ unitSquareMeasure.real (A 0) ∧
      ∀ p : ℕ, qmin * unitSquareMeasure.real (A p) ≤ unitSquareMeasure.real (A (p + 1))) ∧
    ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ L ℓ : ℕ, 0 < N L ℓ) ∧ 0 < Cerr ∧ 0 < Cwk ∧
      (∀ L : ℕ,
        (∫ ω, |Real.pi * ϑ - mlmcApprox (fun ℓ ↦ failureIndicator (GApprox ℓ)) L (N L) ω| ^ 2
          ∂mlmcSampleMeasure unitSquareMeasure L (N L)) ^ ((1 : ℝ) / 2) ≤
          Cerr * (1 / 2 : ℝ) ^ (q * (L : ℝ))) ∧
      (∀ L : ℕ, mlmcWork L (N L) (dyadicLevelWork r) ≤
        Cwk * mlmcUniformWorkEnvelope (1 / 2) q r L) := by
  dsimp only
  have hmw := hasMultilevelApproxAndWork_shiftedRadialBenchmark ϑ hε0 hq hr
  have hreg2 := hasTwoSidedThresholdRegularity_shiftedRadialBenchmarkQoI hϑ0 hϑ1 hε1
  refine ⟨exists_condSurvival_lower_bound_of_twoSided (hasMultilevelApproxAndWork_iff.mp hmw).1
    hreg2, ?_⟩
  obtain ⟨N, Cerr, Cwk, hN, hCerr, hCwk, herr, hwk⟩ :=
    exists_mlmc_sample_rate_uniform (measurable_shiftedRadialBenchmarkQoI ϑ)
      (measurable_shiftedRadialBenchmarkApprox ϑ ε q) hmw
      (hasTwoSidedThresholdRegularity_iff.mp hreg2).1
  have hint_eq : (∫ y, failureIndicator (shiftedRadialBenchmarkQoI ϑ) y ∂unitSquareMeasure) =
      Real.pi * ϑ := by
    rw [← measureReal_lt_zero_eq_integral_failureIndicator unitSquareMeasure
      (measurable_shiftedRadialBenchmarkQoI ϑ),
      unitSquareMeasure_shiftedRadialBenchmarkQoI_lt_zero_eq hϑ0 hϑ1]
  rw [hint_eq] at herr
  exact ⟨N, Cerr, Cwk, hN, hCerr, hCwk, herr, hwk⟩

end TwoDimRadialBenchmark

end Papers.arxiv_2608_27275

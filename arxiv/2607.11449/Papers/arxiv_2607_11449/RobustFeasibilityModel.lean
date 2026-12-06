module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "Robust sensor
   coverage in the presence of spatial obstacles and exclusion zones", arXiv:2607.11449v3,
   https://arxiv.org/abs/2607.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Optimization.LinearProgramming.RobustFeasibility

/-!
# Robust Feasibility, Planar Directional Sensing, and Uncertainty Modeling

Formalization of Sections 2.1, 2.2, and 3.4 of Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`arXiv:2607.11449v3`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Section 2.1 (Parametric linear systems, Minkowski gauge, and RRF)**:
  - `Papers.arxiv_2607_11449.robustFeasibleSet`, `Papers.arxiv_2607_11449.rrfOfLinearSystem`,
    `robustFeasibleSet_coupled_eq`, `rrfOfLinearSystem_coupled_eq`:
    robust counterpart feasible sets and radius of robust feasibility bridged to
    `LinearProgramming.robustCounterpartFeasible` and `LinearProgramming.radiusRobustFeas`.
  - `minkowskiGauge_char_of_convex_zero_mem_interior`: sublinearity and continuity of
    `gauge ω`, `{x | gauge ω x ≤ 1} = closure ω`, and the Minkowski norm characterization via
    `Convex.IsCenteredSymmetricConvexBody` and `Convex.MinkowskiNormedSpace`.
  - `rrf_exact_formula`, `rrf_exact_formula_eucBall`: exact RRF formula on
    `EuclideanSpace ℝ (Fin n)` for coupled uncertainty sets `{(aBar i, bBar i)} + α • Z`.
  - `erratum_rrf_uncoupled_Z_ne`: counterexample when `Z` is uncoupled from `U`.
- **Section 2.2 (Two-dimensional directional sensing model)**:
  - `Papers.arxiv_2607_11449.sensingRegion2D`, `Papers.arxiv_2607_11449.sensingRegion2D_eq_atan2`,
    `sensingRegion2D_area`: rotation-invariant annular sensing sector, agreement with
    `Real.arctan2` on `(-π, π]` (`0 < r`), and exact planar Lebesgue area `θ / 2 * (R ^ 2 - r ^ 2)`.
  - `Papers.arxiv_2607_11449.erratum_sensingArea_atan2_branchCut`: branch-cut (`o = π`, `θ = π / 2`)
    separation from `Real.arctan2`; `self_mem_sensingRegion2D_zero_notMem_atan2`:
    sharpness witness for `0 < r` in `sensingRegion2D_eq_atan2`.
- **Section 3.4 (Positional uncertainty, directional displacement, and grid coverage)**:
  - `Papers.arxiv_2607_11449.uncertaintySet2D`, `Papers.arxiv_2607_11449.closedUncertaintySet2D`,
    `Papers.arxiv_2607_11449.uncertaintySet2D_eq_singleton_add_smul_ball`,
    `Papers.arxiv_2607_11449.closedUncertaintySet2D_eq_singleton_add_smul_closedBall`.
  - `Papers.arxiv_2607_11449.worstCaseLocation`, `Papers.arxiv_2607_11449.robustLocation`,
    `dist_worstCaseLocation_eq`, `dist_robustLocation_eq`,
    `Papers.arxiv_2607_11449.worstCaseLocation_mem_closedUncertaintySet2D`,
    `Papers.arxiv_2607_11449.worstCaseLocation_notMem_uncertaintySet2D`,
    `Papers.arxiv_2607_11449.robustLocation_mem_closedUncertaintySet2D`,
    `Papers.arxiv_2607_11449.robustLocation_mem_uncertaintySet2D`.
  - `sensorGridCovIndicator`, `gridCovCount`, `gridCovCount_le_card`,
    `gridCovCount_eq_ncard`, `gridCovCount_mono_angle`,
    `gridCovCount_mono_outerRadius`, `gridCovCount_anti_innerRadius`.
  - `intendedDomain_robustSensing_witness`: concrete `EuclideanSpace ℝ (Fin 2)` witness
    combining `x₀ + x₁ ≤ 2, -x₀ ≤ 0, -x₁ ≤ 0` (`RRF = 2 / √17`) with `robustLocation`,
    `sensingRegion2D_area`, and `gridCovCount`.

## Source correspondence

`main.tex`:
- Section 2.1 (Definition 2.1, Definition 2.2, Eqs. (2.1)--(2.6), Lemma 2.1, Theorem 2.2):
  `Papers.arxiv_2607_11449.robustFeasibleSet`, `Papers.arxiv_2607_11449.rrfOfLinearSystem`,
  `minkowskiGauge_char_of_convex_zero_mem_interior`, `rrf_exact_formula`,
  `Papers.arxiv_2607_11449.erratum_rrf_uncoupled_Z_ne`.
- Section 2.2 (Eq. (2.7)):
  `Papers.arxiv_2607_11449.sensingRegion2D`, `Papers.arxiv_2607_11449.sensingRegion2D_eq_atan2`,
  `sensingRegion2D_area`, `erratum_sensingArea_atan2_branchCut`.
- Section 3.4 (Eqs. (3.13)--(3.17)):
  `Papers.arxiv_2607_11449.uncertaintySet2D`, `Papers.arxiv_2607_11449.closedUncertaintySet2D`,
  `worstCaseLocation`, `robustLocation`, `sensorGridCovIndicator`,
  `gridCovCount`, `intendedDomain_robustSensing_witness`.
-/

public section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2607_11449

/-! ### Section 2.1: Parametric Linear Systems, Minkowski Gauge, and RRF -/

section RadiusOfRobustFeasibility

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feasible set $F_R^\alpha$ of the robust counterpart of a parametric linear inequality system
with uncertainty regions `U : ℝ → ι → Set (E × ℝ)`. -/
@[expose] def robustFeasibleSet (U : ℝ → ι → Set (E × ℝ)) (α : ℝ) : Set E :=
  {x : E | ∀ i : ι, ∀ p ∈ U α i, ⟪p.1, x⟫_ℝ ≤ p.2}

/-- Definitional unfolding of `Papers.arxiv_2607_11449.robustFeasibleSet`. -/
lemma robustFeasibleSet_def (U : ℝ → ι → Set (E × ℝ)) (α : ℝ) :
    robustFeasibleSet U α = {x : E | ∀ i : ι, ∀ p ∈ U α i, ⟪p.1, x⟫_ℝ ≤ p.2} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_11449.robustFeasibleSet`. -/
@[grind =]
lemma mem_robustFeasibleSet_iff {U : ℝ → ι → Set (E × ℝ)} {α : ℝ} {x : E} :
    x ∈ robustFeasibleSet U α ↔ ∀ i : ι, ∀ p ∈ U α i, ⟪p.1, x⟫_ℝ ≤ p.2 :=
  Iff.rfl

/-- Coordinate `dotProduct` membership characterization of `robustFeasibleSet` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_robustFeasibleSet_euclidean_iff {n : ℕ}
    {U : ℝ → ι → Set (EuclideanSpace ℝ (Fin n) × ℝ)} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ robustFeasibleSet U α ↔ ∀ i : ι, ∀ p ∈ U α i, p.1.ofLp ⬝ᵥ x.ofLp ≤ p.2 := by
  simp only [mem_robustFeasibleSet_iff]
  refine forall₂_congr fun i p ↦ forall_congr' fun _ ↦ ?_
  have hinner : ⟪p.1, x⟫_ℝ = p.1.ofLp ⬝ᵥ x.ofLp := by
    simpa [dotProduct_comm] using EuclideanSpace.inner_eq_star_dotProduct p.1 x
  rw [hinner]

/-- For coupled uncertainty regions `U r i = {(a i, b i)} + r • Z`, `robustFeasibleSet U α`
coincides with `LinearProgramming.robustCounterpartFeasible a b Z α`. -/
theorem robustFeasibleSet_coupled_eq (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) (α : ℝ) :
    robustFeasibleSet (fun r i ↦ {(a i, b i)} + r • Z) α =
      LinearProgramming.robustCounterpartFeasible a b Z α := by
  ext x
  simp only [mem_robustFeasibleSet_iff, LinearProgramming.mem_robustCounterpartFeasible_iff,
    Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set]
  constructor
  · intro hx i z hz
    have hmem : (a i, b i) + α • z ∈ {(a i, b i)} + α • Z :=
      ⟨(a i, b i), rfl, α • z, ⟨z, hz, rfl⟩, rfl⟩
    simpa [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      hx i ((a i, b i) + α • z) hmem
  · rintro hx i p ⟨_, rfl, _, ⟨z, hz, rfl⟩, rfl⟩
    simpa [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hx i z hz

/-- Radius of robust feasibility $\rho = \sup \{\alpha \ge 0 : F_R^\alpha \neq \emptyset\}$ of a
parametric linear inequality system with uncertainty regions `U : ℝ → ι → Set (E × ℝ)`. -/
@[expose] noncomputable def rrfOfLinearSystem (U : ℝ → ι → Set (E × ℝ)) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ (robustFeasibleSet U α).Nonempty}

/-- Definitional unfolding of `Papers.arxiv_2607_11449.rrfOfLinearSystem`. -/
lemma rrfOfLinearSystem_def (U : ℝ → ι → Set (E × ℝ)) :
    rrfOfLinearSystem U = sSup {α : ℝ | 0 ≤ α ∧ (robustFeasibleSet U α).Nonempty} :=
  rfl

/-- The radius of robust feasibility is always nonnegative. -/
theorem rrfOfLinearSystem_nonneg (U : ℝ → ι → Set (E × ℝ)) : 0 ≤ rrfOfLinearSystem U :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Bridge identifying `Papers.arxiv_2607_11449.rrfOfLinearSystem` on coupled uncertainty sets with
`LinearProgramming.radiusRobustFeas`. -/
theorem rrfOfLinearSystem_coupled_eq (a : ι → E) (b : ι → ℝ) (Z : Set (E × ℝ)) :
    rrfOfLinearSystem (fun r i ↦ {(a i, b i)} + r • Z) =
      LinearProgramming.radiusRobustFeas a b Z := by
  rw [rrfOfLinearSystem_def, LinearProgramming.radiusRobustFeas_def]
  simp only [robustFeasibleSet_coupled_eq]

end RadiusOfRobustFeasibility

section MinkowskiLemma

/-- Characterization of the Minkowski gauge function `gauge ω` of a convex set `ω ⊆ E` with
`0 ∈ interior ω`:
1. `gauge ω` is sublinear (positively homogeneous on `ℝ≥0` and subadditive) and continuous;
2. `{x : E | gauge ω x ≤ 1} = closure ω`;
3. when `ω` is bounded and centrally symmetric, `gauge ω` satisfies the norm axioms on `E`, and
   when `ω` is additionally closed, `ω` is a centered symmetric convex body whose induced
   `Convex.MinkowskiNormedSpace` norm equals `gauge ω` with closed unit ball `ofMinkowski ⁻¹' ω`.
-/
theorem minkowskiGauge_char_of_convex_zero_mem_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : Set E}
    (hωc : Convex ℝ ω) (hω0 : (0 : E) ∈ interior ω) :
    ((∀ c : ℝ, 0 ≤ c → ∀ x : E, gauge ω (c • x) = c * gauge ω x) ∧
      (∀ x y : E, gauge ω (x + y) ≤ gauge ω x + gauge ω y) ∧
      Continuous (gauge ω)) ∧
    ({x : E | gauge ω x ≤ 1} = closure ω) ∧
    (Bornology.IsBounded ω → (∀ x ∈ ω, -x ∈ ω) →
      (∀ x : E, gauge ω x = 0 ↔ x = 0) ∧
      (∀ r : ℝ, ∀ x : E, gauge ω (r • x) = |r| * gauge ω x) ∧
      (∀ x y : E, gauge ω (x + y) ≤ gauge ω x + gauge ω y) ∧
      (IsClosed ω → Convex.IsCenteredSymmetricConvexBody ω) ∧
      (∀ hK : Convex.IsCenteredSymmetricConvexBody ω,
        (∀ x : E, ‖Convex.MinkowskiNormedSpace.toMinkowski ω hK x‖ = gauge ω x) ∧
        Metric.closedBall (0 : Convex.MinkowskiNormedSpace ω hK) 1 =
          Convex.MinkowskiNormedSpace.ofMinkowski ⁻¹' ω)) := by
  have hωnhds : ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hω0
  have hωabs : Absorbent ℝ ω := absorbent_nhds_zero hωnhds
  refine ⟨⟨fun c hc x ↦ by simpa [smul_eq_mul] using gauge_smul_of_nonneg hc x,
    gauge_add_le hωc hωabs, continuous_gauge hωc hωnhds⟩, ?_, ?_⟩
  · ext x
    exact gauge_le_one_iff_mem_closure hωc hωnhds
  · intro hωb hωs
    have hωvnb : Bornology.IsVonNBounded ℝ ω := (NormedSpace.isVonNBounded_iff ℝ).mpr hωb
    have hωbal : Balanced ℝ ω := by
      intro a ha
      rw [Real.norm_eq_abs, abs_le] at ha
      rintro _ ⟨x, hx, rfl⟩
      have hmem := hωc hx (hωs x hx) (by linarith : 0 ≤ (1 + a) / 2)
        (by linarith : 0 ≤ (1 - a) / 2) (by ring)
      have hcomb : ((1 + a) / 2) • x + ((1 - a) / 2) • (-x) = a • x := by
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
        congr 1
        ring
      rwa [hcomb] at hmem
    refine ⟨fun x ↦ gauge_eq_zero hωabs hωvnb,
      fun r x ↦ by simpa [Real.norm_eq_abs] using gauge_smul hωbal r x,
      gauge_add_le hωc hωabs,
      fun hωcl ↦ (Convex.isCenteredSymmetricConvexBody_iff ω).mpr ⟨hωc, hωcl, hωb, hω0, hωs⟩,
      fun hK ↦ ⟨fun x ↦ by simp, Convex.MinkowskiNormedSpace.closedBall_zero_one_eq⟩⟩

end MinkowskiLemma

section ExactRRFFormula

/-- **Exact RRF formula on `EuclideanSpace ℝ (Fin n)`:** for a finite nonempty nominal linear
inequality system `(aBar i, bBar i)` with coupled uncertainty sets
`U α i = {(aBar i, bBar i)} + α • Z`, where `Z ⊆ EuclideanSpace ℝ (Fin n) × ℝ` is convex,
compact, and contains `0` in its interior, nominal feasibility implies
`rrfOfLinearSystem U = sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar)`. -/
theorem rrf_exact_formula {ι : Type*} [Finite ι] [Nonempty ι] {n : ℕ}
    {aBar : ι → EuclideanSpace ℝ (Fin n)} {bBar : ι → ℝ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hZc : Convex ℝ Z) (hZk : IsCompact Z)
    (hZ0 : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ interior Z)
    (hnom : ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : ι, (aBar i).ofLp ⬝ᵥ x.ofLp ≤ bBar i) :
    rrfOfLinearSystem (fun α i ↦ {(aBar i, bBar i)} + α • Z) =
      sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar) := by
  rw [rrfOfLinearSystem_coupled_eq]
  obtain ⟨x₀, hx₀⟩ := hnom
  have hrc0 : (LinearProgramming.robustCounterpartFeasible aBar bBar Z 0).Nonempty := by
    refine ⟨x₀, ?_⟩
    rw [LinearProgramming.robustCounterpartFeasible_zero ⟨0, interior_subset hZ0⟩]
    intro i
    have hinner : ⟪aBar i, x₀⟫_ℝ = (aBar i).ofLp ⬝ᵥ x₀.ofLp := by
      simpa [dotProduct_comm] using EuclideanSpace.inner_eq_star_dotProduct (aBar i) x₀
    simpa [hinner] using hx₀ i
  exact LinearProgramming.radiusRobustFeas_eq_sInf_gauge hZc hZk hZ0 hrc0

/-- Specialization of `rrf_exact_formula` to the Euclidean product closed ball
`LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))`. -/
theorem rrf_exact_formula_eucBall {ι : Type*} [Finite ι] [Nonempty ι] {n : ℕ}
    {aBar : ι → EuclideanSpace ℝ (Fin n)} {bBar : ι → ℝ}
    (hnom : ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : ι, (aBar i).ofLp ⬝ᵥ x.ofLp ≤ bBar i) :
    rrfOfLinearSystem
        (fun α i ↦ {(aBar i, bBar i)} +
          α • LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))) =
      sInf ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.sqrt (z.1.ofLp ⬝ᵥ z.1.ofLp + z.2 ^ 2)) ''
          LinearProgramming.hypographSet aBar bBar) := by
  rw [rrfOfLinearSystem_coupled_eq]
  obtain ⟨x₀, hx₀⟩ := hnom
  have hrc0 : (LinearProgramming.robustCounterpartFeasible aBar bBar
      (LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin n))) 0).Nonempty := by
    refine ⟨x₀, ?_⟩
    rw [LinearProgramming.robustCounterpartFeasible_zero
      ⟨0, interior_subset (LinearProgramming.zero_mem_interior_eucProdClosedBall _)⟩]
    intro i
    have hinner : ⟪aBar i, x₀⟫_ℝ = (aBar i).ofLp ⬝ᵥ x₀.ofLp := by
      simpa [dotProduct_comm] using EuclideanSpace.inner_eq_star_dotProduct (aBar i) x₀
    simpa [hinner] using hx₀ i
  exact LinearProgramming.radiusRobustFeas_euclidean_eq_sInf hrc0

/-- **Erratum witness for uncoupled `Z` in the RRF formula:** when the uncertainty regions of
the parametric system are `U α i = {(aBar i, bBar i)} + α • eucProdClosedBall ℝ` for the
nominal interval system `x ≤ 1, -x ≤ 1`, while `Z = (2 : ℝ) • eucProdClosedBall ℝ` is an
independent compact convex neighborhood of `0`, all nominal and regularity hypotheses hold yet
`rrfOfLinearSystem U = 1 ≠ 1 / 2 = sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar)`.
-/
theorem erratum_rrf_uncoupled_Z_ne :
    let aBar : Fin 2 → ℝ := ![1, -1]
    let bBar : Fin 2 → ℝ := ![1, 1]
    let U : ℝ → Fin 2 → Set (ℝ × ℝ) :=
      fun α i ↦ {(aBar i, bBar i)} + α • LinearProgramming.eucProdClosedBall ℝ
    let Z : Set (ℝ × ℝ) := (2 : ℝ) • LinearProgramming.eucProdClosedBall ℝ
    Convex ℝ Z ∧ IsCompact Z ∧ (0 : ℝ × ℝ) ∈ interior Z ∧
      (robustFeasibleSet U 0).Nonempty ∧
      rrfOfLinearSystem U = 1 ∧
      sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar) = 1 / 2 ∧
      rrfOfLinearSystem U ≠ sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar) := by
  intro aBar bBar U Z
  let B := LinearProgramming.eucProdClosedBall ℝ
  have hZc : Convex ℝ Z := (LinearProgramming.convex_eucProdClosedBall ℝ).smul 2
  have hZk : IsCompact Z :=
    (LinearProgramming.isCompact_eucProdClosedBall ℝ).image (continuous_const_smul 2)
  have hZ0 : (0 : ℝ × ℝ) ∈ interior Z := by
    have hsub : (2 : ℝ) • interior B ⊆ Z := Set.smul_set_mono interior_subset
    have hopen : IsOpen ((2 : ℝ) • interior B) := isOpen_interior.smul₀ (by norm_num)
    exact interior_maximal hsub hopen
      ⟨0, LinearProgramming.zero_mem_interior_eucProdClosedBall ℝ, smul_zero 2⟩
  have hnom : (robustFeasibleSet U 0).Nonempty := by
    rw [robustFeasibleSet_coupled_eq, LinearProgramming.robustCounterpartFeasible_zero
      ⟨0, interior_subset (LinearProgramming.zero_mem_interior_eucProdClosedBall ℝ)⟩]
    exact ⟨0, fun i ↦ by fin_cases i <;> simp [aBar, bBar]⟩
  have hrrf : rrfOfLinearSystem U = 1 := by
    rw [rrfOfLinearSystem_coupled_eq]
    exact LinearProgramming.radiusRobustFeas_unitInterval_eq_one
  have hB_eq : LinearProgramming.radiusRobustFeas aBar bBar B =
      sInf (gauge B '' LinearProgramming.hypographSet aBar bBar) := by
    refine LinearProgramming.radiusRobustFeas_eq_sInf_gauge
      (LinearProgramming.convex_eucProdClosedBall ℝ)
      (LinearProgramming.isCompact_eucProdClosedBall ℝ)
      (LinearProgramming.zero_mem_interior_eucProdClosedBall ℝ) ⟨0, ?_⟩
    rw [LinearProgramming.robustCounterpartFeasible_zero
      ⟨0, interior_subset (LinearProgramming.zero_mem_interior_eucProdClosedBall ℝ)⟩]
    intro i
    fin_cases i <;> simp [aBar, bBar]
  have hsInf_B : sInf (gauge B '' LinearProgramming.hypographSet aBar bBar) = 1 := by
    rw [← hB_eq]
    exact LinearProgramming.radiusRobustFeas_unitInterval_eq_one
  have hsInf_Z : sInf (gauge Z '' LinearProgramming.hypographSet aBar bBar) = 1 / 2 := by
    have hgauge_Z : gauge Z = (2 : ℝ)⁻¹ • gauge B :=
      gauge_smul_left_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    have himg : gauge Z '' LinearProgramming.hypographSet aBar bBar =
        (2 : ℝ)⁻¹ • (gauge B '' LinearProgramming.hypographSet aBar bBar) := by
      ext r
      simp only [Set.mem_image, hgauge_Z, Pi.smul_apply, smul_eq_mul, Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨gauge B y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [himg, Real.sInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), smul_eq_mul, hsInf_B]
    norm_num
  refine ⟨hZc, hZk, hZ0, hnom, hrrf, hsInf_Z, ?_⟩
  rw [hrrf, hsInf_Z]
  norm_num

end ExactRRFFormula

/-! ### Section 2.2: Two-Dimensional Directional Sensing Region -/

section SensingRegion2D

/-- Two-dimensional directional sensing region $C_s(o)$ centered at `s : EuclideanSpace ℝ (Fin 2)`
with minimum radius `r`, maximum radius `R`, orientation angle `o`, and horizontal field-of-view
aperture `θ`, represented rotation-invariantly via `EuclideanGeometry.annularSector`. -/
@[expose] def sensingRegion2D (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.annularSector s r R o θ

/-- Definitional unfolding of `Papers.arxiv_2607_11449.sensingRegion2D`. -/
lemma sensingRegion2D_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    sensingRegion2D s r R o θ = EuclideanGeometry.annularSector s r R o θ :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_11449.sensingRegion2D`. -/
@[grind =]
lemma mem_sensingRegion2D_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    p ∈ sensingRegion2D s r R o θ ↔
      r ≤ dist p s ∧ dist p s ≤ R ∧
        ‖p - s‖ * Real.cos (θ / 2) ≤ ⟪EuclideanGeometry.unitDir o, p - s⟫_ℝ := by
  rw [sensingRegion2D_def, EuclideanGeometry.mem_annularSector_iff]

/-- Equivalence between `sensingRegion2D` and the coordinate `Real.arctan2` sector
`EuclideanGeometry.atan2AnnularSector` when `0 < r`, `0 ≤ θ`, and
`[o - θ / 2, o + θ / 2] ⊆ (-π, π]`. -/
theorem sensingRegion2D_eq_atan2 {s : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θ) (hlo : -Real.pi < o - θ / 2) (hhi : o + θ / 2 ≤ Real.pi) :
    sensingRegion2D s r R o θ = EuclideanGeometry.atan2AnnularSector s r R o θ :=
  EuclideanGeometry.annularSector_eq_atan2AnnularSector hr hθ0 hlo hhi

/-- Exact planar Lebesgue area `θ / 2 * (R ^ 2 - r ^ 2)` of `sensingRegion2D s r R o θ` for
`0 ≤ r ≤ R` and `0 ≤ θ ≤ 2 * π`. -/
theorem sensingRegion2D_area (s : EuclideanSpace ℝ (Fin 2)) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (sensingRegion2D s r R o θ) = θ / 2 * (R ^ 2 - r ^ 2) :=
  EuclideanGeometry.measureReal_annularSector s hr hrR hθ0 hθ2

/-- **Branch-cut erratum witness (`o = π`, `θ = π / 2`):** for any sensor position `s`, the point
`s + unitDir (-3 * π / 4)` lies in `sensingRegion2D s 1 2 π (π / 2)` but not in
`EuclideanGeometry.atan2AnnularSector s 1 2 π (π / 2)`, so the two sets differ. -/
theorem erratum_sensingArea_atan2_branchCut (s : EuclideanSpace ℝ (Fin 2)) :
    let p := s + EuclideanGeometry.unitDir (-3 * Real.pi / 4)
    p ∈ sensingRegion2D s 1 2 Real.pi (Real.pi / 2) ∧
      p ∉ EuclideanGeometry.atan2AnnularSector s 1 2 Real.pi (Real.pi / 2) ∧
      sensingRegion2D s 1 2 Real.pi (Real.pi / 2) ≠
        EuclideanGeometry.atan2AnnularSector s 1 2 Real.pi (Real.pi / 2) := by
  intro p
  have hmem : p ∈ sensingRegion2D s 1 2 Real.pi (Real.pi / 2) := by
    rw [sensingRegion2D_def, EuclideanGeometry.annularSector_eq_vadd_zero]
    exact ⟨EuclideanGeometry.unitDir (-3 * Real.pi / 4),
      EuclideanGeometry.unitDir_neg_three_pi_div_four_mem_annularSector, rfl⟩
  have hnot : p ∉ EuclideanGeometry.atan2AnnularSector s 1 2 Real.pi (Real.pi / 2) := by
    intro hp
    rw [EuclideanGeometry.mem_atan2AnnularSector_iff] at hp
    apply EuclideanGeometry.unitDir_neg_three_pi_div_four_notMem_atan2AnnularSector
    rw [EuclideanGeometry.mem_atan2AnnularSector_iff]
    simpa [p, dist_eq_norm, add_sub_cancel_left] using hp
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- **Zero-radius sharpness witness (`r = 0`):** the sensor center `s` lies in
`sensingRegion2D s 0 1 (π / 2) (π / 2)` but fails the `Real.arctan2` angular constraint under
`Real.arctan2 0 0 = 0`, showing why `0 < r` is required in `sensingRegion2D_eq_atan2`. -/
theorem self_mem_sensingRegion2D_zero_notMem_atan2 (s : EuclideanSpace ℝ (Fin 2)) :
    s ∈ sensingRegion2D s 0 1 (Real.pi / 2) (Real.pi / 2) ∧
      s ∉ EuclideanGeometry.atan2AnnularSector s 0 1 (Real.pi / 2) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · simp [mem_sensingRegion2D_iff]
  · intro hs
    rw [EuclideanGeometry.mem_atan2AnnularSector_iff] at hs
    simp only [sub_self, Real.arctan2_zero_zero, Set.mem_Icc] at hs
    linarith [hs.1, Real.pi_pos]

end SensingRegion2D

/-! ### Section 3.4: Positional Uncertainty, Worst-Case/Robust Locations, and Grid Coverage -/

section UncertaintyAndCoverage

/-- Open positional uncertainty set $\mathcal{U}_i^\alpha = s_0 + \alpha \mathbb{B}_2$ around
nominal 2D sensor position `s₀` with uncertainty radius `α`. -/
@[expose] noncomputable def uncertaintySet2D (s₀ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball s₀ α

/-- Definitional unfolding of `Papers.arxiv_2607_11449.uncertaintySet2D`. -/
lemma uncertaintySet2D_def (s₀ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    uncertaintySet2D s₀ α = Metric.ball s₀ α :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_11449.uncertaintySet2D`. -/
@[simp, grind =]
lemma mem_uncertaintySet2D_iff {s₀ p : EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    p ∈ uncertaintySet2D s₀ α ↔ dist p s₀ < α :=
  Metric.mem_ball

/-- Closed positional uncertainty ball `Metric.closedBall s₀ α` around nominal 2D sensor position
`s₀` with uncertainty radius `α`. -/
@[expose] noncomputable def closedUncertaintySet2D (s₀ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall s₀ α

/-- Definitional unfolding of `Papers.arxiv_2607_11449.closedUncertaintySet2D`. -/
lemma closedUncertaintySet2D_def (s₀ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    closedUncertaintySet2D s₀ α = Metric.closedBall s₀ α :=
  rfl

/-- Membership characterization for `Papers.arxiv_2607_11449.closedUncertaintySet2D`. -/
@[simp, grind =]
lemma mem_closedUncertaintySet2D_iff {s₀ p : EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    p ∈ closedUncertaintySet2D s₀ α ↔ dist p s₀ ≤ α :=
  Metric.mem_closedBall

/-- The open uncertainty set is contained in the closed uncertainty set. -/
theorem uncertaintySet2D_subset_closedUncertaintySet2D (s₀ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    uncertaintySet2D s₀ α ⊆ closedUncertaintySet2D s₀ α :=
  Metric.ball_subset_closedBall

/-- For `0 < α`, `uncertaintySet2D s₀ α` equals `{s₀} + α • Metric.ball 0 1`. -/
theorem uncertaintySet2D_eq_singleton_add_smul_ball (s₀ : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : 0 < α) :
    uncertaintySet2D s₀ α = {s₀} + α • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p
  simp only [mem_uncertaintySet2D_iff, Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set,
    Metric.mem_ball, dist_zero_right]
  constructor
  · intro hp
    refine ⟨s₀, rfl, α • (α⁻¹ • (p - s₀)), ⟨α⁻¹ • (p - s₀), ?_, rfl⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), inv_mul_lt_iff₀ hα, mul_one,
        ← dist_eq_norm]
      exact hp
    · rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul, add_sub_cancel]
  · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
    simpa using mul_lt_mul_of_pos_left hv hα

/-- For `0 ≤ α`, `closedUncertaintySet2D s₀ α` equals `{s₀} + α • Metric.closedBall 0 1`. -/
theorem closedUncertaintySet2D_eq_singleton_add_smul_closedBall
    (s₀ : EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : 0 ≤ α) :
    closedUncertaintySet2D s₀ α =
      {s₀} + α • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one)]
    ext p
    simp [eq_comm]
  · ext p
    simp only [mem_closedUncertaintySet2D_iff, Set.mem_add, Set.mem_singleton_iff,
      Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hp
      refine ⟨s₀, rfl, α • (α⁻¹ • (p - s₀)), ⟨α⁻¹ • (p - s₀), ?_, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_mul_le_iff₀ hα_pos,
          mul_one, ← dist_eq_norm]
        exact hp
      · rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul, add_sub_cancel]
    · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
      simpa using mul_le_mul_of_nonneg_left hv hα_pos.le

/-- Worst-case displaced sensor location $s_i^w = s_0 + \alpha \frac{u}{\|u\|}$ along sensing
direction `u`. -/
@[expose] noncomputable def worstCaseLocation (s₀ u : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  s₀ + (α / ‖u‖) • u

/-- Definitional unfolding of `Papers.arxiv_2607_11449.worstCaseLocation`. -/
lemma worstCaseLocation_def (s₀ u : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    worstCaseLocation s₀ u α = s₀ + (α / ‖u‖) • u :=
  rfl

/-- Robust sensor location $s_i^\rho = s_0 + \rho \frac{u}{\|u\|}$ at RRF radius `ρ` along sensing
direction `u`. -/
@[expose] noncomputable def robustLocation (s₀ u : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  s₀ + (ρ / ‖u‖) • u

/-- Definitional unfolding of `Papers.arxiv_2607_11449.robustLocation`. -/
lemma robustLocation_def (s₀ u : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    robustLocation s₀ u ρ = s₀ + (ρ / ‖u‖) • u :=
  rfl

/-- Evaluation of `worstCaseLocation` along a unit direction vector `EuclideanGeometry.unitDir o`.
-/
@[simp, grind =]
theorem worstCaseLocation_unitDir (s₀ : EuclideanSpace ℝ (Fin 2)) (o α : ℝ) :
    worstCaseLocation s₀ (EuclideanGeometry.unitDir o) α =
      s₀ + α • EuclideanGeometry.unitDir o := by
  rw [worstCaseLocation_def, EuclideanGeometry.norm_unitDir, div_one]

/-- Evaluation of `robustLocation` along a unit direction vector `EuclideanGeometry.unitDir o`. -/
@[simp, grind =]
theorem robustLocation_unitDir (s₀ : EuclideanSpace ℝ (Fin 2)) (o ρ : ℝ) :
    robustLocation s₀ (EuclideanGeometry.unitDir o) ρ =
      s₀ + ρ • EuclideanGeometry.unitDir o := by
  rw [robustLocation_def, EuclideanGeometry.norm_unitDir, div_one]

/-- Exact distance from `worstCaseLocation s₀ u α` to `s₀` when `u ≠ 0`. -/
theorem dist_worstCaseLocation_eq_abs {s₀ u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (α : ℝ) :
    dist (worstCaseLocation s₀ u α) s₀ = |α| := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [worstCaseLocation_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne']

/-- Exact distance from `worstCaseLocation s₀ u α` to `s₀` when `u ≠ 0` and `0 ≤ α`. -/
theorem dist_worstCaseLocation_eq {s₀ u : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hu : u ≠ 0) (hα : 0 ≤ α) :
    dist (worstCaseLocation s₀ u α) s₀ = α := by
  rw [dist_worstCaseLocation_eq_abs hu, abs_of_nonneg hα]

/-- Exact distance from `robustLocation s₀ u ρ` to `s₀` when `u ≠ 0` and `0 ≤ ρ`. -/
theorem dist_robustLocation_eq {s₀ u : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hu : u ≠ 0) (hρ : 0 ≤ ρ) :
    dist (robustLocation s₀ u ρ) s₀ = ρ := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [robustLocation_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_nonneg hρ, abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne']

/-- For `0 ≤ α`, `worstCaseLocation s₀ u α` always lies in `closedUncertaintySet2D s₀ α`. -/
theorem worstCaseLocation_mem_closedUncertaintySet2D {s₀ u : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hα : 0 ≤ α) :
    worstCaseLocation s₀ u α ∈ closedUncertaintySet2D s₀ α := by
  rw [mem_closedUncertaintySet2D_iff]
  by_cases hu : u = 0
  · simpa [worstCaseLocation_def, hu] using hα
  · rw [dist_worstCaseLocation_eq hu hα]

/-- When `u ≠ 0`, `worstCaseLocation s₀ u α` lies outside the open ball `uncertaintySet2D s₀ α`.
-/
theorem worstCaseLocation_notMem_uncertaintySet2D {s₀ u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (α : ℝ) :
    worstCaseLocation s₀ u α ∉ uncertaintySet2D s₀ α := by
  rw [mem_uncertaintySet2D_iff, dist_worstCaseLocation_eq_abs hu]
  exact not_lt_of_ge (le_abs_self α)

/-- For `0 ≤ ρ ≤ α`, `robustLocation s₀ u ρ` lies in `closedUncertaintySet2D s₀ α`. -/
theorem robustLocation_mem_closedUncertaintySet2D {s₀ u : EuclideanSpace ℝ (Fin 2)} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hρα : ρ ≤ α) :
    robustLocation s₀ u ρ ∈ closedUncertaintySet2D s₀ α := by
  rw [mem_closedUncertaintySet2D_iff]
  by_cases hu : u = 0
  · simpa [robustLocation_def, hu] using hρ.trans hρα
  · rw [dist_robustLocation_eq hu hρ]
    exact hρα

/-- For `0 ≤ ρ < α`, `robustLocation s₀ u ρ` lies in the open ball `uncertaintySet2D s₀ α`. -/
theorem robustLocation_mem_uncertaintySet2D {s₀ u : EuclideanSpace ℝ (Fin 2)} {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hρα : ρ < α) :
    robustLocation s₀ u ρ ∈ uncertaintySet2D s₀ α := by
  rw [mem_uncertaintySet2D_iff]
  by_cases hu : u = 0
  · simpa [robustLocation_def, hu] using hρ.trans_lt hρα
  · rw [dist_robustLocation_eq hu hρ]
    exact hρα

/-- Binary coverage indicator $G_j \in \{0, 1\}$ for a grid point `p` with respect to a
directional sensor at `s` with radial bounds `[r, R]`, orientation `o`, and aperture `θ`. -/
@[expose] noncomputable def sensorGridCovIndicator (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (sensingRegion2D s r R o θ).indicator (fun _ ↦ 1) p

/-- Definitional unfolding of `Papers.arxiv_2607_11449.sensorGridCovIndicator`. -/
lemma sensorGridCovIndicator_def (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sensorGridCovIndicator s r R o θ p = (sensingRegion2D s r R o θ).indicator (fun _ ↦ 1) p :=
  rfl

/-- Evaluation of `sensorGridCovIndicator` at a covered point. -/
@[simp]
theorem sensorGridCovIndicator_of_mem {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hp : p ∈ sensingRegion2D s r R o θ) :
    sensorGridCovIndicator s r R o θ p = 1 :=
  Set.indicator_of_mem hp _

/-- Evaluation of `sensorGridCovIndicator` at an uncovered point. -/
@[simp]
theorem sensorGridCovIndicator_of_notMem {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ}
    (hp : p ∉ sensingRegion2D s r R o θ) :
    sensorGridCovIndicator s r R o θ p = 0 :=
  Set.indicator_of_notMem hp _

/-- Equivalence characterizing `sensorGridCovIndicator s r R o θ p = 1`. -/
theorem sensorGridCovIndicator_eq_one_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    sensorGridCovIndicator s r R o θ p = 1 ↔ p ∈ sensingRegion2D s r R o θ := by
  by_cases hp : p ∈ sensingRegion2D s r R o θ <;> simp [hp]

/-- Equivalence characterizing `sensorGridCovIndicator s r R o θ p = 0`. -/
theorem sensorGridCovIndicator_eq_zero_iff {s p : EuclideanSpace ℝ (Fin 2)} {r R o θ : ℝ} :
    sensorGridCovIndicator s r R o θ p = 0 ↔ p ∉ sensingRegion2D s r R o θ := by
  by_cases hp : p ∈ sensingRegion2D s r R o θ <;> simp [hp]

/-- Every `sensorGridCovIndicator` value is at most `1`. -/
theorem sensorGridCovIndicator_le_one (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sensorGridCovIndicator s r R o θ p ≤ 1 := by
  by_cases hp : p ∈ sensingRegion2D s r R o θ <;> simp [hp]

/-- Total number of grid points in `grid` covered by a directional sensor at `s` with radial
bounds `[r, R]`, orientation `o`, and aperture `θ`. -/
@[expose] noncomputable def gridCovCount (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) : ℕ :=
  ∑ p ∈ grid, sensorGridCovIndicator s r R o θ p

/-- Definitional unfolding of `Papers.arxiv_2607_11449.gridCovCount`. -/
lemma gridCovCount_def (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    gridCovCount grid s r R o θ = ∑ p ∈ grid, sensorGridCovIndicator s r R o θ p :=
  rfl

/-- `gridCovCount` never exceeds the total number of grid points `grid.card`. -/
theorem gridCovCount_le_card (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    gridCovCount grid s r R o θ ≤ grid.card := by
  calc
    gridCovCount grid s r R o θ = ∑ p ∈ grid, sensorGridCovIndicator s r R o θ p := rfl
    _ ≤ ∑ _p ∈ grid, 1 := Finset.sum_le_sum fun p _ ↦ sensorGridCovIndicator_le_one s r R o θ p
    _ = grid.card := by simp

/-- `gridCovCount` equals the cardinality of the covered grid subset `(grid ∩ sensingRegion2D)`. -/
theorem gridCovCount_eq_ncard (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r R o θ : ℝ) :
    gridCovCount grid s r R o θ =
      ((grid : Set (EuclideanSpace ℝ (Fin 2))) ∩ sensingRegion2D s r R o θ).ncard := by
  classical
  let filt := grid.filter (· ∈ sensingRegion2D s r R o θ)
  have hcoe : (filt : Set (EuclideanSpace ℝ (Fin 2))) =
      (grid : Set (EuclideanSpace ℝ (Fin 2))) ∩ sensingRegion2D s r R o θ := by
    ext p
    simp [filt]
  rw [← hcoe, Set.ncard_coe_finset, gridCovCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ sensingRegion2D s r R o θ <;> simp [hp]

/-- Monotonicity of `gridCovCount` in the angular aperture `θ` on `[0, 2 * π]`. -/
theorem gridCovCount_mono_angle (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r R o : ℝ) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 2 * Real.pi) :
    gridCovCount grid s r R o θ₁ ≤ gridCovCount grid s r R o θ₂ := by
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∈ sensingRegion2D s r R o θ₁
  · have hp2 : p ∈ sensingRegion2D s r R o θ₂ :=
      EuclideanGeometry.annularSector_mono_angle s r R o hθ₁ hθ₁₂ hθ₂ hp
    simp [hp, hp2]
  · simp [hp]

/-- Monotonicity of `gridCovCount` in the outer sensing radius `R`. -/
theorem gridCovCount_mono_outerRadius (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (r o θ : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gridCovCount grid s r R₁ o θ ≤ gridCovCount grid s r R₂ o θ := by
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∈ sensingRegion2D s r R₁ o θ
  · have hp2 : p ∈ sensingRegion2D s r R₂ o θ :=
      EuclideanGeometry.annularSector_mono_outerRadius s r o θ hR hp
    simp [hp, hp2]
  · simp [hp]

/-- Antitoneness of `gridCovCount` in the inner sensing radius `r`. -/
theorem gridCovCount_anti_innerRadius (grid : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (R o θ : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gridCovCount grid s r₂ R o θ ≤ gridCovCount grid s r₁ R o θ := by
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∈ sensingRegion2D s r₂ R o θ
  · have hp1 : p ∈ sensingRegion2D s r₁ R o θ :=
      EuclideanGeometry.annularSector_anti_innerRadius s R o θ hr hp
    simp [hp, hp1]
  · simp [hp]

end UncertaintyAndCoverage

/-! ### Concrete Intended-Domain Witness -/

section ConcreteWitness

private lemma planarPoint_norm_sq_sub (x y x₀ y₀ : ℝ) :
    ‖EuclideanGeometry.planarPoint x y - EuclideanGeometry.planarPoint x₀ y₀‖ ^ 2 =
      (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one, sq]

private lemma norm_planarPoint_sub_zero_y (x x₀ : ℝ) :
    ‖EuclideanGeometry.planarPoint x 0 - EuclideanGeometry.planarPoint x₀ 0‖ = |x - x₀| := by
  have hsq : ‖EuclideanGeometry.planarPoint x 0 - EuclideanGeometry.planarPoint x₀ 0‖ ^ 2 =
      |x - x₀| ^ 2 := by
    rw [planarPoint_norm_sq_sub, sub_zero, zero_pow two_ne_zero, add_zero, sq_abs]
  nlinarith [norm_nonneg (EuclideanGeometry.planarPoint x 0 - EuclideanGeometry.planarPoint x₀ 0),
    abs_nonneg (x - x₀), hsq]

private lemma inner_unitDir_zero_planarPoint_sub (x y x₀ y₀ : ℝ) :
    ⟪EuclideanGeometry.unitDir 0,
        EuclideanGeometry.planarPoint x y - EuclideanGeometry.planarPoint x₀ y₀⟫_ℝ =
      x - x₀ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]

/-- **Concrete intended-domain witness** connecting all three parts of the paper on
`EuclideanSpace ℝ (Fin 2)`:
1. The nominal constraint system `x₀ + x₁ ≤ 2`, `-x₀ ≤ 0`, `-x₁ ≤ 0` under coupled Euclidean
   product closed ball uncertainty has exact radius of robust feasibility `ρ = 2 / √17`;
2. Shifting the nominal sensor at `(0, 0)` along `u = unitDir 0` gives `sρ = robustLocation s₀ u ρ`
   inside the open uncertainty ball `uncertaintySet2D s₀ 1`, while `worstCaseLocation s₀ u 1` lies
   in `closedUncertaintySet2D s₀ 1` but outside `uncertaintySet2D s₀ 1`;
3. The directional sensing sector `sensingRegion2D sρ 1 3 0 (π / 2)` has exact planar area `2 * π`
   and covers exactly `2` of `5` concrete grid points (`(2, 0)` and `(2, 1)` covered; `(0, 1)`,
   `(4, 0)`, and `(1, 0)` uncovered). -/
theorem intendedDomain_robustSensing_witness :
    let aBar : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[-1, 0], !₂[0, -1]]
    let bBar : Fin 3 → ℝ := ![2, 0, 0]
    let U : ℝ → Fin 3 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      fun α i ↦ {(aBar i, bBar i)} +
        α • LinearProgramming.eucProdClosedBall (EuclideanSpace ℝ (Fin 2))
    let ρ := rrfOfLinearSystem U
    let s₀ : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 0 0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.unitDir 0
    let sρ := robustLocation s₀ u ρ
    let sw := worstCaseLocation s₀ u 1
    let grid : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {EuclideanGeometry.planarPoint 2 0, EuclideanGeometry.planarPoint 2 1,
       EuclideanGeometry.planarPoint 0 1, EuclideanGeometry.planarPoint 4 0,
       EuclideanGeometry.planarPoint 1 0}
    ρ = 2 / Real.sqrt 17 ∧
      sρ ∈ uncertaintySet2D s₀ 1 ∧
      sw ∈ closedUncertaintySet2D s₀ 1 ∧
      sw ∉ uncertaintySet2D s₀ 1 ∧
      volume.real (sensingRegion2D sρ 1 3 0 (Real.pi / 2)) = 2 * Real.pi ∧
      grid.card = 5 ∧
      gridCovCount grid sρ 1 3 0 (Real.pi / 2) = 2 := by
  intro aBar bBar U ρ s₀ u sρ sw grid
  have hρ_eq : ρ = 2 / Real.sqrt 17 := by
    dsimp [ρ]
    rw [rrfOfLinearSystem_coupled_eq]
    exact LinearProgramming.radiusRobustFeas_euclideanTriangle_eq
  have h17_pos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have h17_lo : (4 : ℝ) < Real.sqrt 17 := by
    have hsq : (4 : ℝ) ^ 2 < Real.sqrt 17 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [h17_pos]
  have h17_hi : Real.sqrt 17 < 5 := by
    have hsq : Real.sqrt 17 ^ 2 < (5 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [h17_pos]
  have hρ_pos : 0 < ρ := hρ_eq ▸ div_pos (by norm_num) h17_pos
  have hρ_lo : 2 / 5 < ρ := by
    rw [hρ_eq, div_lt_div_iff₀ (by norm_num) h17_pos]
    linarith
  have hρ_hi : ρ < 1 / 2 := by
    rw [hρ_eq, div_lt_div_iff₀ h17_pos (by norm_num)]
    linarith
  have hρ_lt1 : ρ < 1 := by linarith
  have hsρ_mem : sρ ∈ uncertaintySet2D s₀ 1 :=
    robustLocation_mem_uncertaintySet2D hρ_pos.le hρ_lt1
  have hsw_closed : sw ∈ closedUncertaintySet2D s₀ 1 :=
    worstCaseLocation_mem_closedUncertaintySet2D zero_le_one
  have hsw_notOpen : sw ∉ uncertaintySet2D s₀ 1 :=
    worstCaseLocation_notMem_uncertaintySet2D (EuclideanGeometry.unitDir_ne_zero 0) 1
  have harea : volume.real (sensingRegion2D sρ 1 3 0 (Real.pi / 2)) = 2 * Real.pi := by
    rw [sensingRegion2D_area sρ zero_le_one (by norm_num) (by positivity)
      (by linarith [Real.pi_pos])]
    ring
  have hsρ_pt : sρ = EuclideanGeometry.planarPoint ρ 0 := by
    dsimp [sρ, s₀, u]
    rw [robustLocation_unitDir]
    ext i
    fin_cases i <;> simp
  let p₁ := EuclideanGeometry.planarPoint 2 0
  let p₂ := EuclideanGeometry.planarPoint 2 1
  let p₃ := EuclideanGeometry.planarPoint 0 1
  let p₄ := EuclideanGeometry.planarPoint 4 0
  let p₅ := EuclideanGeometry.planarPoint 1 0
  have hp₁ : p₁ ∈ sensingRegion2D sρ 1 3 0 (Real.pi / 2) := by
    rw [hsρ_pt, mem_sensingRegion2D_iff, dist_eq_norm, norm_planarPoint_sub_zero_y,
      abs_of_nonneg (by linarith), inner_unitDir_zero_planarPoint_sub]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hsqrt2 : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith
  have hp₂ : p₂ ∈ sensingRegion2D sρ 1 3 0 (Real.pi / 2) := by
    rw [hsρ_pt, mem_sensingRegion2D_iff, dist_eq_norm, inner_unitDir_zero_planarPoint_sub]
    have hnsq : ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ ^ 2 = (2 - ρ) ^ 2 + 1 := by
      rw [planarPoint_norm_sq_sub]
      norm_num
    have hdist_lo : 1 ≤ ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ := by
      have : (1 : ℝ) ^ 2 ≤ ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ ^ 2 := by
        rw [hnsq]; nlinarith
      nlinarith [norm_nonneg (p₂ - EuclideanGeometry.planarPoint ρ 0)]
    have hdist_hi : ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ ≤ 3 := by
      have : ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [hnsq]; nlinarith
      nlinarith [norm_nonneg (p₂ - EuclideanGeometry.planarPoint ρ 0)]
    refine ⟨hdist_lo, hdist_hi, ?_⟩
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hsq_ang : (‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ * (Real.sqrt 2 / 2)) ^ 2 ≤
        (2 - ρ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hnsq]
      nlinarith
    have hnn_lhs : 0 ≤ ‖p₂ - EuclideanGeometry.planarPoint ρ 0‖ * (Real.sqrt 2 / 2) := by positivity
    nlinarith
  have hp₃ : p₃ ∉ sensingRegion2D sρ 1 3 0 (Real.pi / 2) := by
    rw [hsρ_pt, mem_sensingRegion2D_iff, inner_unitDir_zero_planarPoint_sub]
    rintro ⟨_, _, hang⟩
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four] at hang
    have hnn : 0 ≤ ‖p₃ - EuclideanGeometry.planarPoint ρ 0‖ * (Real.sqrt 2 / 2) := by positivity
    linarith
  have hp₄ : p₄ ∉ sensingRegion2D sρ 1 3 0 (Real.pi / 2) := by
    rw [hsρ_pt, mem_sensingRegion2D_iff, dist_eq_norm, norm_planarPoint_sub_zero_y,
      abs_of_nonneg (by linarith)]
    rintro ⟨_, hle, _⟩
    linarith
  have hp₅ : p₅ ∉ sensingRegion2D sρ 1 3 0 (Real.pi / 2) := by
    rw [hsρ_pt, mem_sensingRegion2D_iff, dist_eq_norm, norm_planarPoint_sub_zero_y,
      abs_of_nonneg (by linarith)]
    rintro ⟨hle, _, _⟩
    linarith
  have hn45 : p₄ ∉ ({p₅} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp [p₄, p₅]
  have hn345 : p₃ ∉ ({p₄, p₅} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp [p₃, p₄, p₅]
  have hn2345 : p₂ ∉ ({p₃, p₄, p₅} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp [p₂, p₃, p₄, p₅]
  have hn12345 : p₁ ∉ ({p₂, p₃, p₄, p₅} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp [p₁, p₂, p₃, p₄, p₅]
  have hcard : grid.card = 5 := by
    change ({p₁, p₂, p₃, p₄, p₅} : Finset (EuclideanSpace ℝ (Fin 2))).card = 5
    rw [Finset.card_insert_of_notMem hn12345, Finset.card_insert_of_notMem hn2345,
      Finset.card_insert_of_notMem hn345, Finset.card_insert_of_notMem hn45,
      Finset.card_singleton]
  have hcov : gridCovCount grid sρ 1 3 0 (Real.pi / 2) = 2 := by
    rw [gridCovCount_def]
    change ∑ p ∈ ({p₁, p₂, p₃, p₄, p₅} : Finset (EuclideanSpace ℝ (Fin 2))),
        sensorGridCovIndicator sρ 1 3 0 (Real.pi / 2) p = 2
    rw [Finset.sum_insert hn12345, Finset.sum_insert hn2345, Finset.sum_insert hn345,
      Finset.sum_insert hn45, Finset.sum_singleton]
    simp [hp₁, hp₂, hp₃, hp₄, hp₅]
  exact ⟨hρ_eq, hsρ_mem, hsw_closed, hsw_notOpen, harea, hcard, hcov⟩

end ConcreteWitness

end Papers.arxiv_2607_11449

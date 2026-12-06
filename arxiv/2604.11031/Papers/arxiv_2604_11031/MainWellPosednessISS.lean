module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.CoupledBoundaryControl
public import Papers.arxiv_2604_11031.AdmissibilityISS

/-!
# Main Well-Posedness, Exponential $L^p$-ISS Characterization, and Explicit Gain Estimates

This module proves the two main abstract theorems of `arXiv:2604.11031v1` (Theorem 3.1 and
Theorem 3.2) together with Remark 3.2 under standard Lean axioms:

1. **System operator equivalence**: identification of the generator of `hca.coupledSemigroup`
   with `checkOp hca` and of the coupled boundary control problem `(3.1)` with the
   extrapolated Cauchy problem `(4.17)`.
2. **Positivity and admissibility**: positivity of `hca.coupledBoundaryControlOp` into
   `ExtrapolationSpace.nonnegCone hca.coupledSemigroup`, coupled resolvent lower bounds on $X_+$,
   Weiss $L^1$-admissibility of `(hca.coupledSemigroup, hca.coupledBoundaryControlOp)`, and
   zero-class $L^p$-admissibility for every $1 < p \le \infty$.
3. **Well-posedness (Theorem 3.1)**: existence, continuity on $[0, \infty)$, uniqueness, and
   finite-horizon norm estimates (including a $p$-independent bound across $p \in [1, \infty]$) for
   mild solutions under standing Assumptions `(A1)`–`(A4)`.
4. **Spectral small-gain ISS characterization & explicit estimate (Theorem 3.2, Remark 3.2)**:
   `IsExpLpISS hca.coupledSemigroup hca.coupledBoundaryControlOp K p` holds iff
   $s(A) < 0 \wedge r(P D_0) < 1$ for all $p \in [1, \infty]$, explicit gain bound
   eq. `(3.6)` when $\|P D_0\| < 1$ (with exact constant `c` for any caller-supplied witness
   `(lambda0, c)` with $0 \le \lambda_0$, and propagated constant `zeroResolventLowerConst hca`
   in general), and
   infinite-time $L^p$-admissibility robustness under $r(P D_0) < 1$.

## Main declarations

- **Coupled operator & positivity**: `coupledSemigroup_generator_eq_checkOp`,
  `embed_checkOp_eq_extrapolatedGeneratorCLM`, `embed_tildeA_eq_of_boundaryEq`,
  `resolventEquiv_coupledBoundaryControlOp_nonneg`, `coupledBoundaryControlOp_mem_nonnegCone`,
  `coupledResolvent_lower_bound_of_le_lambda0`, `exists_coupledResolvent_lower_bound`.
- **Admissibility & mild solutions**: `isLpAdmissible_comp_right`,
  `isLpAdmissible_one_coupledBoundaryControlOp`, `isLpAdmissible_coupledBoundaryControlOp`,
  `isZeroClassLpAdmissible_coupledBoundaryControlOp`,
  `isLpAdmissible_coupledBoundaryControlOp_comp`,
  `isZeroClassLpAdmissible_coupledBoundaryControlOp_comp`, `coupledMildSolution`,
  `coupledMildSolution_def`, `coupledMildSolution_zero`, `embed_coupledMildSolution`,
  `continuousOn_coupledMildSolution`, `eqOn_coupledMildSolution`,
  `norm_coupledMildSolution_le_uniform`.
- **Main theorems**: `main_wellPosedness`, `main_wellPosedness_uniform`, `main_wellPosedness_lp`,
  `main_isExpLpISS_iff`, `main_isExpISS_iff`,
  `norm_resolventEquiv_zero_comp_coupledBoundaryControlOp_le`, `zeroResolventLowerConst`,
  `zeroResolventLowerConst_def`, `zeroResolventLowerConst_pos`,
  `zeroResolventLowerConst_of_nonneg_lambda0`, `coupledResolvent_zero_lower_bound`,
  `main_iss_estimate_of_hasGrowthBound`, `main_iss_estimate_of_nonneg_lambda0_of_hasGrowthBound`,
  `main_iss_estimate`, `main_iss_estimate_of_witness`, `main_iss_estimate_of_nonneg_lambda0`,
  `isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_of_smallGain`,
  `isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_comp_of_smallGain`,
  `isInfiniteTimeLpAdmissible_boundaryControlOp_of_spectralBound_lt_zero`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 3 (eqs. `(3.1)`–`(3.3)`, Theorem 3.1, Remark 3.1,
Theorem 3.2, eqs. `(3.5)`–`(3.6)`, Remark 3.2) and Section 4 (
proofs of Theorem 3.1 and Theorem 3.2).

## Formalization notes

- As recorded in `BoundaryPerturbation.lean` and `PositiveOperatorCalculus.lean`, the `(A1)`
  lower-bound condition at a single witness `(lambda0, c)` with `lambda0 > s(A)` gives the exact
  constant `c` at `0` whenever `0 ≤ lambda0` (`main_iss_estimate_of_nonneg_lambda0`),
  and propagates via the resolvent identity to `zeroResolventLowerConst hca` (or the explicit
  propagated constant in `main_iss_estimate_of_witness`) in general (`main_iss_estimate`). In
  addition, `U` requires only a Banach space structure rather than a
  Banach lattice structure.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

section Helpers

private lemma isLpAdmissible_one_of_resolvent_lower_bound_posSMul
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    {μ₀ c : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet) (hc : 0 < c)
    (hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent μ₀ x‖) :
    IsLpAdmissible T B 1 := by
  let instOM : IsOrderedModule ℝ X :=
    { smul_le_smul_of_nonneg_left := fun _ hc _ _ h ↦ smul_le_smul_of_nonneg_left h hc
      smul_le_smul_of_nonneg_right := fun x hx a b hab ↦ by
        rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hab) hx }
  exact @isLpAdmissible_one_of_resolvent_lower_bound X Y _ _ _ _ _ instOM _ _ _ _ _ _
    T hpos B hB_pos μ₀ c hμ₀ hc hres_lb

private lemma isInfiniteTimeLpAdmissible_of_resolvent_lower_bound_posSMul
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (T : StronglyContinuousSemigroup X) (hpos : T.IsPositive)
    (B : Y →L[ℝ] ExtrapolationSpace T)
    (hB_pos : ∀ ⦃y : Y⦄, 0 ≤ y → B y ∈ ExtrapolationSpace.nonnegCone T)
    {μ₀ c a N : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet) (hc : 0 < c)
    (hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖T.generator.resolvent μ₀ x‖)
    (ha : 0 < a) (hb : T.HasGrowthBound (-a) N) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ hinf : IsInfiniteTimeLpAdmissible T B p,
      ∀ (t : ℝ) (v : Lp Y p posRayMeasure),
        ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc v)‖ ≤
          checkCp N a c p *
            ‖(ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).toContinuousLinearMap.comp B‖ *
              ‖v‖ := by
  let instOM : IsOrderedModule ℝ X :=
    { smul_le_smul_of_nonneg_left := fun _ hc _ _ h ↦ smul_le_smul_of_nonneg_left h hc
      smul_le_smul_of_nonneg_right := fun x hx a b hab ↦ by
        rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hab) hx }
  exact @isInfiniteTimeLpAdmissible_of_resolvent_lower_bound X Y _ _ _ _ _ instOM _ _ _ _ _ _ _
    T hpos B hB_pos μ₀ c a N hμ₀ hc hres_lb ha hb p inferInstance

private lemma memLp_comp_clm {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {p : ℝ≥0∞} {μ : Measure ℝ}
    (K : U →L[ℝ] Y) (u : Lp U p μ) :
    MemLp (fun s ↦ K (u s)) p μ := by
  have hae : AEStronglyMeasurable (fun s ↦ K (u s)) μ :=
    K.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  refine ((Lp.memLp u).const_smul ‖K‖).of_le hae (Eventually.of_forall fun s ↦ ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg K)]
  exact K.le_opNorm (u s)

private lemma norm_toLp_comp_clm_le {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {p : ℝ≥0∞} {μ : Measure ℝ}
    (K : U →L[ℝ] Y) (u : Lp U p μ) :
    ‖(memLp_comp_clm K u).toLp (fun s ↦ K (u s))‖ ≤ ‖K‖ * ‖u‖ := by
  have hae : AEStronglyMeasurable (fun s ↦ K (u s)) μ :=
    K.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_comp_clm K u))]
  have he_le : eLpNorm (fun s ↦ K (u s)) p μ ≤
      eLpNorm (‖K‖ • (u : ℝ → U)) p μ := by
    refine eLpNorm_mono hae fun s ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg K)]
    exact K.le_opNorm (u s)
  have he_smul : eLpNorm (‖K‖ • (u : ℝ → U)) p μ = ENNReal.ofReal ‖K‖ * eLpNorm u p μ := by
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg K)] using
      eLpNorm_const_smul ‖K‖ (u : ℝ → U) p μ
  have he_fin : ENNReal.ofReal ‖K‖ * eLpNorm u p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  calc (eLpNorm (fun s ↦ K (u s)) p μ).toReal
      ≤ (ENNReal.ofReal ‖K‖ * eLpNorm u p μ).toReal :=
        ENNReal.toReal_mono he_fin (he_le.trans_eq he_smul)
    _ = ‖K‖ * (eLpNorm u p μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg K)]

private lemma inputMap_comp_eq {X Y U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (T : StronglyContinuousSemigroup X) (B : Y →L[ℝ] ExtrapolationSpace T)
    (K : U →L[ℝ] Y) (t : ℝ) (u : ℝ → U) :
    inputMap T (B.comp K) t u = inputMap T B t (fun s ↦ K (u s)) := by rfl

private lemma lpNormOn_one_le_mul_lpNormOn {U : Type*} [NormedAddCommGroup U]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {τ : ℝ} (hτ : 0 ≤ τ) {u : ℝ → U} (hu : MemLpLoc p u) :
    lpNormOn 1 τ u ≤ max 1 τ * lpNormOn p τ u := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [lpNormOn_of_nonpos 1 le_rfl, lpNormOn_of_nonpos p le_rfl, mul_zero]
  have hu_p : MemLp u p (intervalMeasure τ) := hu.memLp_intervalMeasure τ
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
      linarith [div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)]
  have hexp_le_one : 1 - 1 / p.toReal ≤ 1 := by
    have : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
    linarith
  have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (Fact.out : (1 : ℝ≥0∞) ≤ p) hu_p.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, intervalMeasure_univ] at hcmp
  have hfin : eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hu_p.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn ENNReal.ofReal_ne_top)
  have hrpow_le : τ ^ (1 - 1 / p.toReal) ≤ max 1 τ := by
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · exact (Real.rpow_le_one hτ_pos.le hτ1 hexp_nn).trans (le_max_left 1 τ)
    · calc τ ^ (1 - 1 / p.toReal)
          ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1.le hexp_le_one
        _ = τ := Real.rpow_one τ
        _ ≤ max 1 τ := le_max_right 1 τ
  calc lpNormOn 1 τ u
      ≤ (eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal)).toReal :=
        ENNReal.toReal_mono hfin hcmp
    _ = lpNormOn p τ u * τ ^ (1 - 1 / p.toReal) := by
        rw [ENNReal.toReal_mul, ← lpNormOn_def, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal hτ_pos.le]
    _ ≤ lpNormOn p τ u * max 1 τ :=
        mul_le_mul_of_nonneg_left hrpow_le (lpNormOn_nonneg p τ u)
    _ = max 1 τ * lpNormOn p τ u := mul_comm _ _

end Helpers

section MainWellPosednessAndISS

variable {X Y U : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}

/-! ### 1. Coupled System Operator Identities -/

section SystemIdentities

omit [CompleteSpace U] in
/-- The generator of `hca.coupledSemigroup` equals `checkOp hca`. -/
theorem coupledSemigroup_generator_eq_checkOp
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    hca.coupledSemigroup.generator = checkOp hca :=
  hca.coupledSemigroup_generator.trans (checkOp_eq_coupledOp hca).symm

omit [CompleteSpace U] in
/-- On the domain of `checkOp hca`, embedding `checkOp hca z` into the coupled extrapolation space
agrees with applying `extrapolatedGeneratorCLM hca.coupledSemigroup`. -/
theorem embed_checkOp_eq_extrapolatedGeneratorCLM
    (hca : BoundaryCouplingAssumptions tildeA G P) (z : (checkOp hca).domain) :
    ExtrapolationSpace.embed hca.coupledSemigroup (checkOp hca z) =
      extrapolatedGeneratorCLM hca.coupledSemigroup (z : X) := by
  have hdomT : (z : X) ∈ hca.coupledSemigroup.domain := by
    rw [← hca.coupledSemigroup.generator_domain, coupledSemigroup_generator_eq_checkOp hca]
    exact z.2
  have hgen := extrapolatedGeneratorCLM_coe_domain hca.coupledSemigroup ⟨(z : X), hdomT⟩
  rw [hgen]
  congr 1
  have happly : ∀ {A B : X →ₗ.[ℝ] X}, A = B → ∀ {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain),
      A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
    rintro _ _ rfl _ _ _; rfl
  exact (happly (coupledSemigroup_generator_eq_checkOp hca) _ z.2).symm

omit [CompleteSpace U] in
/-- Boundary-control reformulation: if `z` lies in the domain of `tildeA` and satisfies the
coupled boundary condition `G z = P z + K u`, then `tildeA z` embeds into the coupled
extrapolation space as `extrapolatedGeneratorCLM` plus `(hca.coupledBoundaryControlOp.comp K) u`.
-/
theorem embed_tildeA_eq_of_boundaryEq
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    {z : tildeA.domain} {u : U} (hbc : G z = P z + K u) :
    ExtrapolationSpace.embed hca.coupledSemigroup (tildeA z) =
      extrapolatedGeneratorCLM hca.coupledSemigroup (z : X) +
        (hca.coupledBoundaryControlOp.comp K) u := by
  rw [embed_tildeA_eq_add_coupledBoundaryControlOp hca z, hbc, add_sub_cancel_left,
    ContinuousLinearMap.comp_apply]

end SystemIdentities

/-! ### 2. Positivity, Resolvent Lower Bounds, and Admissibility -/

section PositivityAndAdmissibility

omit [CompleteSpace U] in
/-- Positivity of the resolvent-coupled boundary control operator `R(μ, A_{-1}) B_A` for every
`μ` strictly above the spectral bound of `coupledOp tildeA G P`. -/
theorem resolventEquiv_coupledBoundaryControlOp_nonneg
    (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) {y : Y} (hy : 0 ≤ y) :
    0 ≤ ExtrapolationSpace.resolventEquiv hca.coupledSemigroup μ
      (hca.mem_resolventSet_coupled hμ) (hca.coupledBoundaryControlOp y) := by
  obtain ⟨hμ_A, hr_μ⟩ := (hca.spectralBound_coupledOp_lt_iff μ).mp hμ
  have hres := congrArg (fun L : Y →L[ℝ] X ↦ L y)
    (resolventEquiv_comp_coupledBoundaryControlOp hca μ hμ)
  change ExtrapolationSpace.resolventEquiv hca.coupledSemigroup μ
      (hca.mem_resolventSet_coupled hμ) (hca.coupledBoundaryControlOp y) =
    hca.dirichletCLM μ hμ_A (invOneSub (hca.pdCLM μ hμ_A) y) at hres
  rw [hres]
  exact hca.dirichletCLM_nonneg hμ_A
    (invOneSub_nonneg_of_gelfandRadius_lt_one (fun _ hv ↦ hca.pdCLM_nonneg hμ_A hv) hr_μ y hy)

omit [CompleteSpace U] in
/-- Positivity of `hca.coupledBoundaryControlOp` into the extrapolation positive cone of
`hca.coupledSemigroup`. -/
theorem coupledBoundaryControlOp_mem_nonnegCone
    (hca : BoundaryCouplingAssumptions tildeA G P) {y : Y} (hy : 0 ≤ y) :
    hca.coupledBoundaryControlOp y ∈ ExtrapolationSpace.nonnegCone hca.coupledSemigroup := by
  rw [ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg
    hca.coupledSemigroup isClosed_Ici hca.coupledSemigroup_isPositive
    hca.coupledSemigroup.canonicalGrowthBound]
  intro μ hμ
  have hω : spectralBound (coupledOp tildeA G P) < (μ : EReal) := by
    have h1 : (hca.coupledSemigroup.growthBound : EReal) ≤
        (hca.coupledSemigroup.canonicalGrowthOmega : EReal) :=
      StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound
        hca.coupledSemigroup.canonicalGrowthBound
    rw [hca.coupledSemigroup_growthBound] at h1
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hμ)
  exact resolventEquiv_coupledBoundaryControlOp_nonneg hca hω hy

omit [CompleteSpace U] in
/-- When `μ ≤ hca.lambda0` and `μ` exceeds the coupled spectral bound, the coupled resolvent
inherits the exact cone lower bound `hca.resolventLowerConst`. -/
theorem coupledResolvent_lower_bound_of_le_lambda0
    (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) (hle : μ ≤ hca.lambda0) :
    ∀ x : X, 0 ≤ x →
      hca.resolventLowerConst * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent μ x‖ := by
  intro x hx
  obtain ⟨hμ_A, hr_μ⟩ := (hca.spectralBound_coupledOp_lt_iff μ).mp hμ
  obtain ⟨h0_lam₀, hanti⟩ := hca.resolventPositive_ker.resolvent_antitone hμ_A hle hx
  have hle_coupled := (hca.resolvent_coupledOp_nonneg_and_le hμ_A hr_μ hx).2
  exact (hca.resolvent_lower_bound_lambda0 x hx).trans
    (norm_le_norm_of_nonneg_of_le h0_lam₀ (hanti.trans hle_coupled))

omit [CompleteSpace U] in
/-- Propagation of the cone resolvent lower bound from `kerOp tildeA G` to
`coupledOp tildeA G P` at every real `μ` above its spectral bound. -/
theorem exists_coupledResolvent_lower_bound
    (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) :
    ∃ c_μ : ℝ, 0 < c_μ ∧
      ∀ x : X, 0 ≤ x → c_μ * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent μ x‖ := by
  obtain ⟨hμ_A, hr_μ⟩ := (hca.spectralBound_coupledOp_lt_iff μ).mp hμ
  obtain ⟨c_μ, hc_μ, hlow⟩ := exists_resolvent_lower_bound_of_spectralBound_lt
    hca.resolventPositive_ker hca.spectralBound_lt_lambda0 hca.resolventLowerConst_pos
    hca.resolvent_lower_bound_lambda0 hμ_A
  refine ⟨c_μ, hc_μ, fun x hx ↦ ?_⟩
  have hle := hca.resolvent_coupledOp_nonneg_and_le hμ_A hr_μ hx
  exact (hlow x hx).trans (norm_le_norm_of_nonneg_of_le hle.1 hle.2)

omit [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace U] in
/-- Precomposing an admissible control operator `B` with a bounded linear operator `K` preserves
Weiss $L^p$-admissibility for every `p`. -/
theorem isLpAdmissible_comp_right {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} (hadm : IsLpAdmissible T B p)
    (K : U →L[ℝ] Y) : IsLpAdmissible T (B.comp K) p := by
  intro t ht u
  let v : Lp Y p posRayMeasure := (memLp_comp_clm K u).toLp (fun s ↦ K (u s))
  have hcongr : inputMap T (B.comp K) t u = inputMap T B t v := by
    change inputMap T B t (fun s ↦ K (u s)) = inputMap T B t v
    exact (inputMap_congr_ae_posRay T B t (MemLp.coeFn_toLp (memLp_comp_clm K u))).symm
  exact hcongr ▸ hadm t ht v

omit [CompleteSpace U] in
/-- Weiss $L^1$-admissibility of `(hca.coupledSemigroup, hca.coupledBoundaryControlOp)`. -/
theorem isLpAdmissible_one_coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    IsLpAdmissible hca.coupledSemigroup hca.coupledBoundaryControlOp 1 := by
  let s : ℝ := coupledShift hca
  have hs_C : spectralBound (coupledOp tildeA G P) < (s : EReal) :=
    spectralBound_coupledOp_lt_coupledShift hca
  obtain ⟨c_s, hc_s, hlow⟩ := exists_coupledResolvent_lower_bound hca hs_C
  have hres_lb : ∀ x : X, 0 ≤ x →
      c_s * ‖x‖ ≤ ‖hca.coupledSemigroup.generator.resolvent s x‖ := by
    intro x hx
    rw [hca.coupledSemigroup_generator]
    exact hlow x hx
  exact isLpAdmissible_one_of_resolvent_lower_bound_posSMul hca.coupledSemigroup
    hca.coupledSemigroup_isPositive hca.coupledBoundaryControlOp
    (fun _ hy ↦ coupledBoundaryControlOp_mem_nonnegCone hca hy)
    (hca.mem_resolventSet_coupled hs_C) hc_s hres_lb

omit [CompleteSpace U] in
/-- Weiss $L^p$-admissibility of `(hca.coupledSemigroup, hca.coupledBoundaryControlOp)` for every
`p` with `1 ≤ p`. -/
theorem isLpAdmissible_coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible hca.coupledSemigroup hca.coupledBoundaryControlOp p := by
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · exact isLpAdmissible_one_coupledBoundaryControlOp hca
  · exact ((isLpAdmissible_one_coupledBoundaryControlOp hca).isZeroClassLpAdmissible_of_lt
      hp1).isLpAdmissible

omit [CompleteSpace U] in
/-- Zero-class $L^p$-admissibility of `(hca.coupledSemigroup, hca.coupledBoundaryControlOp)` for
every `1 < p ≤ ∞`. -/
theorem isZeroClassLpAdmissible_coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsZeroClassLpAdmissible hca.coupledSemigroup hca.coupledBoundaryControlOp p :=
  (isLpAdmissible_one_coupledBoundaryControlOp hca).isZeroClassLpAdmissible_of_lt hp

omit [CompleteSpace U] in
/-- Weiss $L^p$-admissibility of the coupled control pair `(hca.coupledSemigroup,
hca.coupledBoundaryControlOp.comp K)` for every `p` with `1 ≤ p`. -/
theorem isLpAdmissible_coupledBoundaryControlOp_comp
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible hca.coupledSemigroup (hca.coupledBoundaryControlOp.comp K) p :=
  isLpAdmissible_comp_right (isLpAdmissible_coupledBoundaryControlOp hca p) K

/-- Zero-class $L^p$-admissibility of `(hca.coupledSemigroup, hca.coupledBoundaryControlOp.comp K)`
for every `1 < p ≤ ∞`. -/
theorem isZeroClassLpAdmissible_coupledBoundaryControlOp_comp
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsZeroClassLpAdmissible hca.coupledSemigroup (hca.coupledBoundaryControlOp.comp K) p :=
  (isLpAdmissible_coupledBoundaryControlOp_comp hca K 1).isZeroClassLpAdmissible_of_lt hp

end PositivityAndAdmissibility

/-! ### 3. Well-Posedness of the Coupled Boundary Control System -/

section WellPosedness

/-- Canonical $X$-valued mild solution of the coupled boundary control system `(3.1)` for
initial state `z₀ : X` and locally $L^p$ input `u : ℝ → U`. -/
def coupledMildSolution (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) : X :=
  mildSolution (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) z₀ hu t

theorem coupledMildSolution_def (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) :
    coupledMildSolution hca K p z₀ hu t =
      mildSolution (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) z₀ hu t := by rfl

@[simp]
theorem coupledMildSolution_zero (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    coupledMildSolution hca K p z₀ hu 0 = z₀ :=
  mildSolution_zero (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) z₀ hu

@[simp]
theorem embed_coupledMildSolution (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) :
    ExtrapolationSpace.embed hca.coupledSemigroup (coupledMildSolution hca K p z₀ hu t) =
      mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp K z₀ u t :=
  embed_mildSolution (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) z₀ hu t

/-- Continuity of `coupledMildSolution hca K p z₀ hu` on `[0, ∞)` for every `1 ≤ p ≤ ∞`. -/
theorem continuousOn_coupledMildSolution
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    ContinuousOn (coupledMildSolution hca K p z₀ hu) (Set.Ici 0) := by
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · exact (isLpAdmissible_coupledBoundaryControlOp_comp hca K 1).continuousOn_mildSolution
      ENNReal.one_ne_top z₀ hu
  · have hzc := isZeroClassLpAdmissible_coupledBoundaryControlOp_comp hca K hp1
    have heq : coupledMildSolution hca K p z₀ hu =
        mildSolution hzc.isLpAdmissible z₀ hu := by
      ext t
      apply ExtrapolationSpace.embed_injective hca.coupledSemigroup
      exact (embed_coupledMildSolution hca K p z₀ hu t).trans
        (embed_mildSolution hzc.isLpAdmissible z₀ hu t).symm
    rw [heq]
    exact hzc.continuousOn_mildSolution z₀ hu

/-- Uniqueness of mild solutions on `[0, ∞)` by injectivity of `ExtrapolationSpace.embed`. -/
theorem eqOn_coupledMildSolution
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u)
    {w : ℝ → X}
    (hw : ∀ t : ℝ, 0 ≤ t →
      ExtrapolationSpace.embed hca.coupledSemigroup (w t) =
        mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp K z₀ u t) :
    Set.EqOn w (coupledMildSolution hca K p z₀ hu) (Set.Ici 0) := fun t ht ↦
  ExtrapolationSpace.embed_injective hca.coupledSemigroup
    ((hw t ht).trans (embed_coupledMildSolution hca K p z₀ hu t).symm)

/-- Explicit finite-horizon norm estimate on `coupledMildSolution` whose constant
`max ‖T(τ)‖ (c₁(τ) * max 1 τ) + 1` is independent of `p ∈ [1, ∞]`, `z₀`, and `u`. -/
theorem norm_coupledMildSolution_le_uniform
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    {τ : ℝ} (hτ : 0 ≤ τ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    ‖coupledMildSolution hca K p z₀ hu τ‖ ≤
      (max ‖hca.coupledSemigroup.realOperator τ‖
          (admissibilityConst (isLpAdmissible_coupledBoundaryControlOp_comp hca K 1) τ *
            max 1 τ) + 1) *
        (‖z₀‖ + lpNormOn p τ u) := by
  let hadm₁ := isLpAdmissible_coupledBoundaryControlOp_comp hca K 1
  have hu₁ : MemLpLoc 1 u := fun t ht ↦ (hu t ht).mono_exponent Fact.out
  have hsol_eq : coupledMildSolution hca K p z₀ hu τ = mildSolution hadm₁ z₀ hu₁ τ :=
    ExtrapolationSpace.embed_injective hca.coupledSemigroup
      ((embed_coupledMildSolution hca K p z₀ hu τ).trans
        (embed_mildSolution hadm₁ z₀ hu₁ τ).symm)
  let C : ℝ := max ‖hca.coupledSemigroup.realOperator τ‖
    (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hT_le : ‖hca.coupledSemigroup.realOperator τ‖ ≤ C := by
    dsimp [C]; linarith [le_max_left ‖hca.coupledSemigroup.realOperator τ‖
      (admissibilityConst hadm₁ τ * max 1 τ)]
  have hc₁_le : admissibilityConst hadm₁ τ * max 1 τ ≤ C := by
    dsimp [C]; linarith [le_max_right ‖hca.coupledSemigroup.realOperator τ‖
      (admissibilityConst hadm₁ τ * max 1 τ)]
  have hnorm_in : ‖liftedInputMap hadm₁ τ hu₁‖ ≤ C * lpNormOn p τ u := by
    calc ‖liftedInputMap hadm₁ τ hu₁‖
        ≤ admissibilityConst hadm₁ τ * lpNormOn 1 τ u := norm_liftedInputMap_le hadm₁ τ hu₁
      _ ≤ admissibilityConst hadm₁ τ * (max 1 τ * lpNormOn p τ u) :=
          mul_le_mul_of_nonneg_left (lpNormOn_one_le_mul_lpNormOn hτ hu)
            (admissibilityConst_nonneg hadm₁ τ)
      _ = (admissibilityConst hadm₁ τ * max 1 τ) * lpNormOn p τ u := by ring
      _ ≤ C * lpNormOn p τ u :=
          mul_le_mul_of_nonneg_right hc₁_le (lpNormOn_nonneg p τ u)
  rw [hsol_eq, mildSolution_def]
  calc ‖hca.coupledSemigroup.realOperator τ z₀ + liftedInputMap hadm₁ τ hu₁‖
      ≤ ‖hca.coupledSemigroup.realOperator τ z₀‖ + ‖liftedInputMap hadm₁ τ hu₁‖ :=
        norm_add_le _ _
    _ ≤ ‖hca.coupledSemigroup.realOperator τ‖ * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add ((hca.coupledSemigroup.realOperator τ).le_opNorm z₀) hnorm_in
    _ ≤ C * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add_left (mul_le_mul_of_nonneg_right hT_le (norm_nonneg z₀)) _
    _ = C * (‖z₀‖ + lpNormOn p τ u) := by ring

/-- **Main Well-Posedness Theorem (Theorem 3.1)**: under `BoundaryCouplingAssumptions`,
for every `p ∈ [1, ∞]`, initial value `z₀ : X`, and locally $L^p$ control `u`, there exists a
unique mild solution `z ∈ C([0, ∞); X)` satisfying `z 0 = z₀` and the extrapolated variation of
constants formula on `[0, ∞)`. Moreover, for every `τ ≥ 0` there exists `C > 0` independent of
`z₀` and `u` such that `‖z τ‖ ≤ C * (‖z₀‖ + lpNormOn p τ u)`. -/
theorem main_wellPosedness
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ (z₀ : X) {u : ℝ → U}, MemLpLoc p u →
      ∃ z : ℝ → X,
        ContinuousOn z (Set.Ici 0) ∧
        z 0 = z₀ ∧
        (∀ t : ℝ, 0 ≤ t →
          ExtrapolationSpace.embed hca.coupledSemigroup (z t) =
            mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp
              K z₀ u t) ∧
        (∀ w : ℝ → X,
          (∀ t : ℝ, 0 ≤ t →
            ExtrapolationSpace.embed hca.coupledSemigroup (w t) =
              mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp
                K z₀ u t) →
          Set.EqOn w z (Set.Ici 0))) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (z₀ : X) {u : ℝ → U}, MemLpLoc p u → ∀ (z : ℝ → X),
        (∀ t : ℝ, 0 ≤ t →
          ExtrapolationSpace.embed hca.coupledSemigroup (z t) =
            mildTrajectoryExtrapolated hca.coupledSemigroup hca.coupledBoundaryControlOp
              K z₀ u t) →
        ‖z τ‖ ≤ C * (‖z₀‖ + lpNormOn p τ u)) := by
  refine ⟨fun z₀ u hu ↦ ⟨coupledMildSolution hca K p z₀ hu,
    continuousOn_coupledMildSolution hca K p z₀ hu,
    coupledMildSolution_zero hca K p z₀ hu,
    fun t _ ↦ embed_coupledMildSolution hca K p z₀ hu t,
    fun w hw ↦ eqOn_coupledMildSolution hca K p z₀ hu hw⟩, ?_⟩
  intro τ hτ
  let hadm₁ := isLpAdmissible_coupledBoundaryControlOp_comp hca K 1
  let C : ℝ := max ‖hca.coupledSemigroup.realOperator τ‖
    (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hC_pos : 0 < C := by
    have hnonneg : 0 ≤ max ‖hca.coupledSemigroup.realOperator τ‖
        (admissibilityConst hadm₁ τ * max 1 τ) :=
      le_max_of_le_left (norm_nonneg _)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun z₀ u hu z hz ↦ ?_⟩
  rw [eqOn_coupledMildSolution hca K p z₀ hu hz hτ]
  exact norm_coupledMildSolution_le_uniform hca K hτ p z₀ hu

/-- Uniform-in-`p` finite-horizon well-posedness bound: for every `τ ≥ 0`, there is a constant
`C > 0` independent of `p ∈ [1, ∞]`, `z₀`, and `u` such that
`‖coupledMildSolution hca K p z₀ hu τ‖ ≤ C * (‖z₀‖ + lpNormOn p τ u)`. -/
theorem main_wellPosedness_uniform
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u),
        ‖coupledMildSolution hca K p z₀ hu τ‖ ≤ C * (‖z₀‖ + lpNormOn p τ u) := by
  let hadm₁ := isLpAdmissible_coupledBoundaryControlOp_comp hca K 1
  let C : ℝ := max ‖hca.coupledSemigroup.realOperator τ‖
    (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hC_pos : 0 < C := by
    have hnonneg : 0 ≤ max ‖hca.coupledSemigroup.realOperator τ‖
        (admissibilityConst hadm₁ τ * max 1 τ) :=
      le_max_of_le_left (norm_nonneg _)
    dsimp [C]; linarith
  exact ⟨C, hC_pos, fun p _ z₀ u hu ↦ norm_coupledMildSolution_le_uniform hca K hτ p z₀ hu⟩

/-- Global $L^p$ finite-horizon bound for `u : Lp U p posRayMeasure`. -/
theorem main_wellPosedness_lp
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure),
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) τ‖ ≤ C * (‖z₀‖ + ‖u‖) := by
  obtain ⟨C, hC_pos, hbd⟩ := main_wellPosedness_uniform hca K hτ
  refine ⟨C, hC_pos, fun p _ z₀ u ↦ (hbd p z₀ (lp_memLpLoc u)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right (lpNormOn_coe_lp_le τ u) _) hC_pos.le

end WellPosedness

/-! ### 4. Spectral Small-Gain ISS Characterization, Explicit Gain Estimate, and Robustness -/

section MainISS

/-- **Main ISS Characterization (Theorem 3.2, eq. `(3.5)`)**: under
`BoundaryCouplingAssumptions`, for every `p ∈ [1, ∞]`, the coupled boundary control system is
exponentially $L^p$-ISS iff $s(A) < 0$ and $r(P D_0) < 1$. -/
theorem main_isExpLpISS_iff
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExpLpISS hca.coupledSemigroup hca.coupledBoundaryControlOp K p ↔
      ∃ h0 : spectralBound (kerOp tildeA G) < (0 : EReal),
        gelfandRadius (hca.pdCLM 0 h0) < 1 :=
  (isExpLpISS_iff_of_lpAdmissible_one hca.coupledSemigroup hca.coupledBoundaryControlOp K
    (isLpAdmissible_one_coupledBoundaryControlOp hca) p).trans
    hca.coupledSemigroup_growthBound_lt_zero_iff

/-- **Main ISS Characterization (`p = ∞` case)**: under `BoundaryCouplingAssumptions`, the
coupled boundary control system is exponentially ISS iff $s(A) < 0$ and $r(P D_0) < 1$. -/
theorem main_isExpISS_iff
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y) :
    IsExpISS hca.coupledSemigroup hca.coupledBoundaryControlOp K ↔
      ∃ h0 : spectralBound (kerOp tildeA G) < (0 : EReal),
        gelfandRadius (hca.pdCLM 0 h0) < 1 :=
  main_isExpLpISS_iff hca K ⊤

omit [CompleteSpace U] in
/-- Neumann-series norm estimate on `R(0, A_{-1}) B_A` when $s(A) < 0$ and $\|P D_0\| < 1$:
$\|R(0, \mathcal{A}_{-1}) B_{\mathcal{A}}\| \le \|D_0\| / (1 - \|P D_0\|)$. -/
theorem norm_resolventEquiv_zero_comp_coupledBoundaryControlOp_le
    (hca : BoundaryCouplingAssumptions tildeA G P)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal))
    (hPD0 : ‖hca.pdCLM 0 h0‖ < 1) :
    let hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
    let h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
      (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
    ‖(ExtrapolationSpace.resolventEquiv hca.coupledSemigroup 0
        (hca.mem_resolventSet_coupled h0_C)).toContinuousLinearMap.comp
      hca.coupledBoundaryControlOp‖ ≤
      ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖) := by
  intro hr0 h0_C
  rw [resolventEquiv_comp_coupledBoundaryControlOp hca 0 h0_C]
  calc ‖(hca.dirichletCLM 0 h0).comp (invOneSub (hca.pdCLM 0 h0))‖
      ≤ ‖hca.dirichletCLM 0 h0‖ * ‖invOneSub (hca.pdCLM 0 h0)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖hca.dirichletCLM 0 h0‖ * (1 - ‖hca.pdCLM 0 h0‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_invOneSub_le_of_norm_lt_one hPD0) (norm_nonneg _)
    _ = ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖) := (div_eq_mul_inv _ _).symm

/-- Propagated resolvent lower-bound constant at $\mu = 0$: equals `hca.resolventLowerConst`
when `0 ≤ hca.lambda0`, and the resolvent-identity propagated constant when `hca.lambda0 < 0`. -/
def zeroResolventLowerConst (hca : BoundaryCouplingAssumptions tildeA G P) : ℝ :=
  if 0 ≤ hca.lambda0 then hca.resolventLowerConst
  else hca.resolventLowerConst / (1 + (-hca.lambda0) * ‖(kerOp tildeA G).resolvent hca.lambda0‖)

omit [CompleteSpace U] in
theorem zeroResolventLowerConst_def (hca : BoundaryCouplingAssumptions tildeA G P) :
    zeroResolventLowerConst hca =
      if 0 ≤ hca.lambda0 then hca.resolventLowerConst
      else hca.resolventLowerConst /
        (1 + (-hca.lambda0) * ‖(kerOp tildeA G).resolvent hca.lambda0‖) := by rfl

omit [CompleteSpace U] in
theorem zeroResolventLowerConst_pos (hca : BoundaryCouplingAssumptions tildeA G P) :
    0 < zeroResolventLowerConst hca := by
  rw [zeroResolventLowerConst_def]
  split_ifs with hlam
  · exact hca.resolventLowerConst_pos
  · have hneg : 0 < -hca.lambda0 := by linarith
    exact div_pos hca.resolventLowerConst_pos (by positivity)

omit [CompleteSpace U] in
theorem zeroResolventLowerConst_of_nonneg_lambda0 (hca : BoundaryCouplingAssumptions tildeA G P)
    (hlam : 0 ≤ hca.lambda0) :
    zeroResolventLowerConst hca = hca.resolventLowerConst :=
  (ite_eq_left hlam : zeroResolventLowerConst hca = hca.resolventLowerConst)

omit [CompleteSpace U] in
/-- Cone resolvent lower bound for `(coupledOp tildeA G P).resolvent 0` with explicit constant
`zeroResolventLowerConst hca`. -/
theorem coupledResolvent_zero_lower_bound
    (hca : BoundaryCouplingAssumptions tildeA G P)
    (h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal)) :
    ∀ x : X, 0 ≤ x →
      zeroResolventLowerConst hca * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖ := by
  rcases le_or_gt 0 hca.lambda0 with hlam | hlam
  · rw [zeroResolventLowerConst_of_nonneg_lambda0 hca hlam]
    exact coupledResolvent_lower_bound_of_le_lambda0 hca h0_C hlam
  · rw [zeroResolventLowerConst_def, ite_eq_right (not_le.mpr hlam)]
    obtain ⟨h0_A, hr0⟩ := (hca.spectralBound_coupledOp_lt_iff 0).mp h0_C
    have hlam₀_res := hca.mem_resolventSet_kerOp hca.spectralBound_lt_lambda0
    have h0_res := hca.mem_resolventSet_kerOp h0_A
    have hsub_pos : 0 < -hca.lambda0 := by linarith
    set denom : ℝ := 1 + (-hca.lambda0) * ‖(kerOp tildeA G).resolvent hca.lambda0‖
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    intro x hx
    have hker_lb : hca.resolventLowerConst / denom * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      have hid : (kerOp tildeA G).resolvent hca.lambda0 x =
          (kerOp tildeA G).resolvent 0 x +
            (0 - hca.lambda0) • (kerOp tildeA G).resolvent hca.lambda0
              ((kerOp tildeA G).resolvent 0 x) :=
        eq_add_of_sub_eq' (LinearPMap.resolvent_sub_resolvent_apply hlam₀_res h0_res x)
      rw [zero_sub] at hid
      calc hca.resolventLowerConst * ‖x‖
          ≤ ‖(kerOp tildeA G).resolvent hca.lambda0 x‖ :=
            hca.resolvent_lower_bound_lambda0 x hx
        _ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ +
              ‖(-hca.lambda0) • (kerOp tildeA G).resolvent hca.lambda0
                ((kerOp tildeA G).resolvent 0 x)‖ := by
            rw [hid]; exact norm_add_le _ _
        _ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ +
              (-hca.lambda0) * (‖(kerOp tildeA G).resolvent hca.lambda0‖ *
                ‖(kerOp tildeA G).resolvent 0 x‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsub_pos]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left ((kerOp tildeA G).resolvent hca.lambda0 |>.le_opNorm _)
                hsub_pos.le) _
        _ = ‖(kerOp tildeA G).resolvent 0 x‖ * denom := by dsimp [denom]; ring
    have hle := hca.resolvent_coupledOp_nonneg_and_le h0_A hr0 hx
    exact hker_lb.trans (norm_le_norm_of_nonneg_of_le hle.1 hle.2)

private lemma main_iss_estimate_of_hasGrowthBound_of_zeroLowerBound
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hres_lb_coupled : ∀ x : X, 0 ≤ x → c₀ * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖)
    {N a : ℝ} (ha : 0 < a) (hb : hca.coupledSemigroup.HasGrowthBound (-a) N)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
      N * Real.exp (-a * t) * ‖z₀‖ +
        (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
          checkCp N a c₀ p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  have hres_lb : ∀ x : X, 0 ≤ x →
      c₀ * ‖x‖ ≤ ‖hca.coupledSemigroup.generator.resolvent 0 x‖ := by
    intro x hx
    rw [hca.coupledSemigroup_generator]
    exact hres_lb_coupled x hx
  obtain ⟨hinf, hinf_bd⟩ := isInfiniteTimeLpAdmissible_of_resolvent_lower_bound_posSMul
    hca.coupledSemigroup hca.coupledSemigroup_isPositive hca.coupledBoundaryControlOp
    (fun _ hy ↦ coupledBoundaryControlOp_mem_nonnegCone hca hy)
    (hca.mem_resolventSet_coupled h0_C) hc₀ hres_lb ha hb p
  let v : Lp Y p posRayMeasure := (memLp_comp_clm K u).toLp (fun s ↦ K (u s))
  have hlifted_eq :
      liftedInputMap (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) t (lp_memLpLoc u) =
        liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc v) := by
    apply ExtrapolationSpace.embed_injective hca.coupledSemigroup
    rw [embed_liftedInputMap, embed_liftedInputMap, inputMap_comp_eq]
    exact inputMap_congr_ae_posRay hca.coupledSemigroup hca.coupledBoundaryControlOp t
      (MemLp.coeFn_toLp (memLp_comp_clm K u)).symm
  have hR₀B_le := norm_resolventEquiv_zero_comp_coupledBoundaryControlOp_le hca h0 hPD0
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hb.one_le
  have hC_nn : 0 ≤ checkCp N a c₀ p := (checkCp_pos hN_pos ha hc₀).le
  have hden_pos : 0 < 1 - ‖hca.pdCLM 0 h0‖ := sub_pos.mpr hPD0
  have hbound_u :
      ‖liftedInputMap (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) t
          (lp_memLpLoc u)‖ ≤
        (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
          checkCp N a c₀ p * ‖u‖ := by
    rw [hlifted_eq]
    calc ‖liftedInputMap hinf.isLpAdmissible t (lp_memLpLoc v)‖
        ≤ checkCp N a c₀ p *
            ‖(ExtrapolationSpace.resolventEquiv hca.coupledSemigroup 0
                (hca.mem_resolventSet_coupled h0_C)).toContinuousLinearMap.comp
              hca.coupledBoundaryControlOp‖ * ‖v‖ := hinf_bd t v
      _ ≤ checkCp N a c₀ p *
            (‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) * (‖K‖ * ‖u‖) := by
          gcongr
          exact norm_toLp_comp_clm_le K u
      _ = (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
            checkCp N a c₀ p * ‖u‖ := by ring
  rw [coupledMildSolution_def, mildSolution_def]
  calc ‖hca.coupledSemigroup.realOperator t z₀ +
          liftedInputMap (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) t
            (lp_memLpLoc u)‖
      ≤ ‖hca.coupledSemigroup.realOperator t z₀‖ +
          ‖liftedInputMap (isLpAdmissible_coupledBoundaryControlOp_comp hca K p) t
            (lp_memLpLoc u)‖ := norm_add_le _ _
    _ ≤ N * Real.exp (-a * t) * ‖z₀‖ +
          (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
            checkCp N a c₀ p * ‖u‖ :=
        add_le_add (((hca.coupledSemigroup.realOperator t).le_opNorm z₀).trans
          (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z₀))) hbound_u

/-- **Explicit ISS Estimate (eq. `(3.6)`) for an arbitrary exponential decay bound**:
if $s(A) < 0$, $\|P D_0\| < 1$, and `hca.coupledSemigroup.HasGrowthBound (-a) N` with `0 < a`,
then every mild solution with `z₀ : X` and `u : Lp U p posRayMeasure` satisfies
eq. `(3.6)` with cone constant `zeroResolventLowerConst hca`. -/
theorem main_iss_estimate_of_hasGrowthBound
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {N a : ℝ} (ha : 0 < a) (hb : hca.coupledSemigroup.HasGrowthBound (-a) N)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
      N * Real.exp (-a * t) * ‖z₀‖ +
        (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
          checkCp N a (zeroResolventLowerConst hca) p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  exact main_iss_estimate_of_hasGrowthBound_of_zeroLowerBound hca K h0 hPD0
    (zeroResolventLowerConst_pos hca) (coupledResolvent_zero_lower_bound hca h0_C)
    ha hb p z₀ u ht

/-- **Verbatim eq. `(3.6)` for an explicit `(A1)` witness `(lambda0, c)` with `0 ≤ lambda0`**:
holds with the exact caller-supplied cone constant `c` at `0`. -/
theorem main_iss_estimate_of_nonneg_lambda0_of_hasGrowthBound
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {lambda0 c : ℝ} (hlam0 : 0 ≤ lambda0) (hc : 0 < c)
    (hlb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent lambda0 x‖)
    {N a : ℝ} (ha : 0 < a) (hb : hca.coupledSemigroup.HasGrowthBound (-a) N)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
      N * Real.exp (-a * t) * ‖z₀‖ +
        (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
          checkCp N a c p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  have hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖ := by
    intro x hx
    obtain ⟨h0_A, hr_0⟩ := (hca.spectralBound_coupledOp_lt_iff 0).mp h0_C
    obtain ⟨h0_lam0, hanti⟩ := hca.resolventPositive_ker.resolvent_antitone h0_A hlam0 hx
    have hle_coupled := (hca.resolvent_coupledOp_nonneg_and_le h0_A hr_0 hx).2
    exact (hlb x hx).trans (norm_le_norm_of_nonneg_of_le h0_lam0 (hanti.trans hle_coupled))
  exact main_iss_estimate_of_hasGrowthBound_of_zeroLowerBound hca K h0 hPD0 hc hres_lb
    ha hb p z₀ u ht

private lemma main_iss_estimate_of_zeroLowerBound
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hres_lb : ∀ x : X, 0 ≤ x → c₀ * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖) :
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ +
            (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
              checkCp N a c₀ p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have hω : hca.coupledSemigroup.growthBound < 0 :=
    hca.coupledSemigroup_growthBound_lt_zero_iff.mpr ⟨h0, hr0⟩
  have hstab := hca.coupledSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨a, ha, N, hb⟩ := hca.coupledSemigroup.isUniformlyExponentiallyStable_iff.mp hstab
  refine ⟨N, a, lt_of_lt_of_le zero_lt_one hb.one_le, ha, hb, fun p _ z₀ u t ht ↦ ?_⟩
  exact main_iss_estimate_of_hasGrowthBound_of_zeroLowerBound hca K h0 hPD0 hc₀ hres_lb
    ha hb p z₀ u ht

/-- **Theorem 3.2 (eq. `(3.6)` — general `lambda0`)**: under
`s(A) < 0` and `‖P D_0‖ < 1`, there exist positive constants `N, a > 0` witnessing exponential
decay of the unforced semigroup and giving the explicit ISS gain bound with
`zeroResolventLowerConst hca` across all `p ∈ [1, ∞]`. -/
theorem main_iss_estimate
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1) :
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ +
            (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
              checkCp N a (zeroResolventLowerConst hca) p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  exact main_iss_estimate_of_zeroLowerBound hca K h0 hPD0 (zeroResolventLowerConst_pos hca)
    (coupledResolvent_zero_lower_bound hca h0_C)

/-- **Theorem 3.2 (eq. `(3.6)` — explicit `(A1)` witness `(lambda0, c)`)**:
existence of `N, a > 0` yielding the ISS estimate `(3.6)` with the propagated lower-bound
constant from any caller-supplied `(A1)` witness `lambda0 > s(A)` and `c > 0`. -/
theorem main_iss_estimate_of_witness
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {lambda0 c : ℝ} (hlam0 : spectralBound (kerOp tildeA G) < (lambda0 : EReal)) (hc : 0 < c)
    (hlb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent lambda0 x‖) :
    let c₀ := if 0 ≤ lambda0 then c else c / (1 + (-lambda0) * ‖(kerOp tildeA G).resolvent lambda0‖)
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ +
            (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
              checkCp N a c₀ p * ‖u‖ := by
  intro c₀
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    split_ifs with hle
    · exact hc
    · have hneg : 0 < -lambda0 := by linarith
      exact div_pos hc (by positivity)
  have hres_lb : ∀ x : X, 0 ≤ x → c₀ * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖ := by
    obtain ⟨h0_A, hr_0⟩ := (hca.spectralBound_coupledOp_lt_iff 0).mp h0_C
    rcases le_or_gt 0 lambda0 with hle | hlt
    · dsimp [c₀]
      rw [ite_eq_left hle]
      intro x hx
      obtain ⟨h0_lam0, hanti⟩ := hca.resolventPositive_ker.resolvent_antitone h0_A hle hx
      have hle_coupled := (hca.resolvent_coupledOp_nonneg_and_le h0_A hr_0 hx).2
      exact (hlb x hx).trans (norm_le_norm_of_nonneg_of_le h0_lam0 (hanti.trans hle_coupled))
    · dsimp [c₀]
      rw [ite_eq_right (not_le.mpr hlt)]
      have hlam0_res := hca.mem_resolventSet_kerOp hlam0
      have h0_res := hca.mem_resolventSet_kerOp h0_A
      have hsub_pos : 0 < -lambda0 := by linarith
      set denom : ℝ := 1 + (-lambda0) * ‖(kerOp tildeA G).resolvent lambda0‖
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      intro x hx
      have hker_lb : c / denom * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
        have hid : (kerOp tildeA G).resolvent lambda0 x =
            (kerOp tildeA G).resolvent 0 x +
              (0 - lambda0) • (kerOp tildeA G).resolvent lambda0
                ((kerOp tildeA G).resolvent 0 x) :=
          eq_add_of_sub_eq' (LinearPMap.resolvent_sub_resolvent_apply hlam0_res h0_res x)
        rw [zero_sub] at hid
        calc c * ‖x‖
            ≤ ‖(kerOp tildeA G).resolvent lambda0 x‖ := hlb x hx
          _ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ +
                ‖(-lambda0) • (kerOp tildeA G).resolvent lambda0
                  ((kerOp tildeA G).resolvent 0 x)‖ := by
              rw [hid]; exact norm_add_le _ _
          _ ≤ ‖(kerOp tildeA G).resolvent 0 x‖ +
                (-lambda0) * (‖(kerOp tildeA G).resolvent lambda0‖ *
                  ‖(kerOp tildeA G).resolvent 0 x‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsub_pos]
              exact add_le_add_right
                (mul_le_mul_of_nonneg_left ((kerOp tildeA G).resolvent lambda0 |>.le_opNorm _)
                  hsub_pos.le) _
          _ = ‖(kerOp tildeA G).resolvent 0 x‖ * denom := by dsimp [denom]; ring
      have hle := hca.resolvent_coupledOp_nonneg_and_le h0_A hr_0 hx
      exact hker_lb.trans (norm_le_norm_of_nonneg_of_le hle.1 hle.2)
  exact main_iss_estimate_of_zeroLowerBound hca K h0 hPD0 hc₀_pos hres_lb

/-- **Theorem 3.2 (eq. `(3.6)` — exact `c` for an explicit `(A1)` witness with `0 ≤ lambda0`)**:
existence of `N, a > 0` yielding the verbatim ISS estimate `(3.6)` with the caller-supplied
cone constant `c` at `0`. -/
theorem main_iss_estimate_of_nonneg_lambda0
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (hPD0 : ‖hca.pdCLM 0 h0‖ < 1)
    {lambda0 c : ℝ} (hlam0 : 0 ≤ lambda0) (hc : 0 < c)
    (hlb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent lambda0 x‖) :
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ hca.coupledSemigroup.HasGrowthBound (-a) N ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : X) (u : Lp U p posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖coupledMildSolution hca K p z₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * ‖z₀‖ +
            (‖K‖ * ‖hca.dirichletCLM 0 h0‖ / (1 - ‖hca.pdCLM 0 h0‖)) *
              checkCp N a c p * ‖u‖ := by
  have hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1 := (gelfandRadius_le_norm _).trans_lt hPD0
  have h0_C : spectralBound (coupledOp tildeA G P) < (0 : EReal) :=
    (hca.spectralBound_coupledOp_lt_iff 0).mpr ⟨h0, hr0⟩
  have hres_lb : ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent 0 x‖ := by
    intro x hx
    obtain ⟨h0_A, hr_0⟩ := (hca.spectralBound_coupledOp_lt_iff 0).mp h0_C
    obtain ⟨h0_lam0, hanti⟩ := hca.resolventPositive_ker.resolvent_antitone h0_A hlam0 hx
    have hle_coupled := (hca.resolvent_coupledOp_nonneg_and_le h0_A hr_0 hx).2
    exact (hlb x hx).trans (norm_le_norm_of_nonneg_of_le h0_lam0 (hanti.trans hle_coupled))
  exact main_iss_estimate_of_zeroLowerBound hca K h0 hPD0 hc hres_lb

omit [CompleteSpace U] in
/-- **Remark 3.2 (Robustness of infinite-time $L^p$-admissibility)**: under `s(A) < 0` and
`r(P D_0) < 1`, the coupled pair `(hca.coupledSemigroup, hca.coupledBoundaryControlOp)` is
infinite-time $L^p$-admissible for every `p ∈ [1, ∞]`. -/
theorem isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_of_smallGain
    (hca : BoundaryCouplingAssumptions tildeA G P)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal))
    (hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible hca.coupledSemigroup hca.coupledBoundaryControlOp p :=
  (isLpAdmissible_coupledBoundaryControlOp hca p).isInfiniteTimeLpAdmissible_of_growthBound_lt_zero
    (hca.coupledSemigroup_growthBound_lt_zero_iff.mpr ⟨h0, hr0⟩)

/-- Remark 3.2 for the composed control operator `hca.coupledBoundaryControlOp.comp K`. -/
theorem isInfiniteTimeLpAdmissible_coupledBoundaryControlOp_comp_of_smallGain
    (hca : BoundaryCouplingAssumptions tildeA G P) (K : U →L[ℝ] Y)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal))
    (hr0 : gelfandRadius (hca.pdCLM 0 h0) < 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible hca.coupledSemigroup (hca.coupledBoundaryControlOp.comp K) p :=
  (isLpAdmissible_coupledBoundaryControlOp_comp hca K
    p).isInfiniteTimeLpAdmissible_of_growthBound_lt_zero
    (hca.coupledSemigroup_growthBound_lt_zero_iff.mpr ⟨h0, hr0⟩)

omit [CompleteSpace U] in
/-- Baseline uncoupled infinite-time $L^p$-admissibility of `(hca.uncoupledSemigroup,
hca.boundaryControlOp)` when `s(A) < 0`, highlighting the robustness under boundary feedback `P`
in Remark 3.2. -/
theorem isInfiniteTimeLpAdmissible_boundaryControlOp_of_spectralBound_lt_zero
    (hca : BoundaryCouplingAssumptions tildeA G P)
    (h0 : spectralBound (kerOp tildeA G) < (0 : EReal)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible hca.uncoupledSemigroup hca.boundaryControlOp p := by
  have hadm₁ : IsLpAdmissible hca.uncoupledSemigroup hca.boundaryControlOp 1 :=
    isLpAdmissible_one_of_resolvent_lower_bound_posSMul hca.uncoupledSemigroup
      hca.uncoupledSemigroup_isPositive hca.boundaryControlOp
      (fun _ hy ↦ hca.boundaryControlOp_mem_nonnegCone hy)
      (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
      hca.resolventLowerConst_pos fun x hx ↦ by
        rw [hca.uncoupledSemigroup_generator]
        exact hca.resolvent_lower_bound_lambda0 x hx
  have hadm_p : IsLpAdmissible hca.uncoupledSemigroup hca.boundaryControlOp p := by
    rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
    · exact hadm₁
    · exact (hadm₁.isZeroClassLpAdmissible_of_lt hp1).isLpAdmissible
  have hω : hca.uncoupledSemigroup.growthBound < 0 := by
    rw [hca.uncoupledSemigroup_growthBound]
    exact h0
  exact hadm_p.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero hω

end MainISS

end MainWellPosednessAndISS

end Papers.arxiv_2604_11031

end

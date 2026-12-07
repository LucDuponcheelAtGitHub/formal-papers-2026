module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18221.ConservationLaw

/-!
# Exact Global Conservation and Flux-Divergence Null Space / Range

Mathematical formalization of Section 3.1 (Proposition 3.1 and Remark 3.2) of Hao Wang, Chi-Wang
Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation Laws*
(`arXiv:2606.18221v2`):

1. **Proposition 3.1 (Exact global conservation)**: discrete spatial averages, mean-zero
   projections, and projected conservative flow maps (`gridAvg`, `projMeanZero`,
   `conservativeFlowMap`) with exact single-step and $n$-step rollout conservation, plus continuous
   measure-space counterparts (`measureAvg`, `measureProjMeanZero`,
   `continuousConservativeFlowMap`).
2. **Remark 3.2 (Flux-form parameterization null-space and range)**: linear periodic discrete
   flux-divergence operator (`periodicFluxDivLinearMap`, `periodicFluxAntideriv`) with exact
   constant-flux kernel (`mem_ker_periodicFluxDivLinearMap_iff`), infinite flux non-uniqueness
   (`exists_infinite_fluxes_of_mem_range_periodicFluxDivLinearMap`), mean-zero range equality
   (`range_periodicFluxDivLinearMap_eq_range_projMeanZero`), and anchored gauge uniqueness
   (`existsUnique_periodicFlux_of_gridAvg_eq_zero`).

## Main declarations

- `Papers.arxiv_2606_18221.gridAvg`,
  `Papers.arxiv_2606_18221.projMeanZero`,
  `Papers.arxiv_2606_18221.conservativeFlowMap`,
  `Papers.arxiv_2606_18221.gridAvg_projMeanZero`,
  `Papers.arxiv_2606_18221.projMeanZero_idem`,
  `Papers.arxiv_2606_18221.gridAvg_conservativeFlowMap`,
  `Papers.arxiv_2606_18221.sum_conservativeFlowMap`,
  `Papers.arxiv_2606_18221.gridAvg_iterate_conservativeFlowMap`,
  `Papers.arxiv_2606_18221.sum_iterate_conservativeFlowMap`,
  `Papers.arxiv_2606_18221.measureAvg`,
  `Papers.arxiv_2606_18221.measureProjMeanZero`,
  `Papers.arxiv_2606_18221.continuousConservativeFlowMap`,
  `Papers.arxiv_2606_18221.integral_continuousConservativeFlowMap`,
  `Papers.arxiv_2606_18221.measureAvg_continuousConservativeFlowMap`.
- `Papers.arxiv_2606_18221.periodicFluxDivLinearMap`,
  `Papers.arxiv_2606_18221.periodicFluxAntideriv`,
  `Papers.arxiv_2606_18221.mem_ker_periodicFluxDivLinearMap_iff`,
  `Papers.arxiv_2606_18221.not_injective_periodicFluxDivLinearMap`,
  `Papers.arxiv_2606_18221.exists_infinite_fluxes_of_mem_range_periodicFluxDivLinearMap`,
  `Papers.arxiv_2606_18221.mem_range_periodicFluxDivLinearMap_iff`,
  `Papers.arxiv_2606_18221.range_periodicFluxDivLinearMap_eq_range_projMeanZero`,
  `Papers.arxiv_2606_18221.existsUnique_periodicFlux_of_gridAvg_eq_zero`.

## Source correspondence

- `secs/methods.tex`, Section 3.1 (lines 3–35):
  - Proposition 3.1 (lines 21–30): `gridAvg`, `projMeanZero`, `conservativeFlowMap`,
    `gridAvg_conservativeFlowMap`, `sum_conservativeFlowMap`,
    `gridAvg_iterate_conservativeFlowMap`, `measureAvg`, `measureProjMeanZero`,
    `continuousConservativeFlowMap`, `measureAvg_continuousConservativeFlowMap`.
  - Remark 3.2 (lines 32–34): `periodicFluxDivLinearMap`, `periodicFluxAntideriv`,
    `mem_ker_periodicFluxDivLinearMap_iff`, `not_injective_periodicFluxDivLinearMap`,
    `exists_infinite_fluxes_of_mem_range_periodicFluxDivLinearMap`,
    `mem_range_periodicFluxDivLinearMap_iff`,
    `range_periodicFluxDivLinearMap_eq_range_projMeanZero`,
    `existsUnique_periodicFlux_of_gridAvg_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open MeasureTheory Set Filter Topology

section DiscreteGlobalConservation

/-- Discrete componentwise spatial average
$\langle v \rangle_c = |\iota|^{-1} \sum_{x \in \iota} v_c(x)$ of a vector-valued grid function
$v : \iota \to \mathrm{Fin}\,m \to \mathbb{R}$ over a finite grid $\iota$. -/
noncomputable def gridAvg {ι : Type*} [Fintype ι] {m : ℕ}
    (v : ι → Fin m → ℝ) : Fin m → ℝ :=
  fun c ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, v x c

/-- Discrete mean-zero projection $(\Pi_0 v)(x)_c = v_c(x) - \langle v \rangle_c$ subtracting the
componentwise grid average at every grid cell. -/
noncomputable def projMeanZero {ι : Type*} [Fintype ι] {m : ℕ}
    (v : ι → Fin m → ℝ) : ι → Fin m → ℝ :=
  fun x c ↦ v x c - gridAvg v c

/-- Projected conservative one-step discrete flow map
$$\mathcal{G}(u)(x) = u(x) + \Delta t \cdot (\Pi_0 \Phi(u))(x),$$
enforcing exact conservation of every component's discrete spatial average. -/
noncomputable def conservativeFlowMap {ι : Type*} [Fintype ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ))
    (u : ι → Fin m → ℝ) : ι → Fin m → ℝ :=
  fun x ↦ u x + dt • projMeanZero (Φ u) x

theorem gridAvg_def {ι : Type*} [Fintype ι] {m : ℕ} (v : ι → Fin m → ℝ) :
    gridAvg v = fun c ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, v x c := by rfl

@[grind =]
theorem gridAvg_apply {ι : Type*} [Fintype ι] {m : ℕ} (v : ι → Fin m → ℝ) (c : Fin m) :
    gridAvg v c = (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, v x c := by rfl

theorem projMeanZero_def {ι : Type*} [Fintype ι] {m : ℕ} (v : ι → Fin m → ℝ) :
    projMeanZero v = fun x c ↦ v x c - gridAvg v c := by rfl

@[simp, grind =]
theorem projMeanZero_apply {ι : Type*} [Fintype ι] {m : ℕ}
    (v : ι → Fin m → ℝ) (x : ι) (c : Fin m) :
    projMeanZero v x c = v x c - gridAvg v c := by rfl

theorem conservativeFlowMap_def {ι : Type*} [Fintype ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (u : ι → Fin m → ℝ) :
    conservativeFlowMap dt Φ u = fun x ↦ u x + dt • projMeanZero (Φ u) x := by rfl

@[grind =]
theorem conservativeFlowMap_apply {ι : Type*} [Fintype ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ))
    (u : ι → Fin m → ℝ) (x : ι) :
    conservativeFlowMap dt Φ u x = u x + dt • projMeanZero (Φ u) x := by rfl

/-- `conservativeFlowMap` is `flowMap` applied to the mean-zero projected increment
$\Pi_0 \circ \Phi$. -/
theorem conservativeFlowMap_eq_flowMap {ι : Type*} [Fintype ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (u : ι → Fin m → ℝ) :
    conservativeFlowMap dt Φ u = flowMap dt (projMeanZero ∘ Φ) u := by
  ext x c; simp [conservativeFlowMap_apply, flowMap_def]

@[simp, grind =]
theorem gridAvg_zero {ι : Type*} [Fintype ι] {m : ℕ} :
    gridAvg (0 : ι → Fin m → ℝ) = 0 := by ext c; simp [gridAvg_def]

/-- On any nonempty finite grid, the discrete spatial average of a spatially constant field equals
that constant. -/
@[simp]
theorem gridAvg_const {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (a : Fin m → ℝ) :
    gridAvg (fun _ : ι ↦ a) = a := by
  ext c
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gridAvg_apply]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

/-- Additivity of `gridAvg` across two grid fields. -/
theorem gridAvg_add {ι : Type*} [Fintype ι] {m : ℕ} (u v : ι → Fin m → ℝ) :
    gridAvg (u + v) = gridAvg u + gridAvg v := by
  ext c; simp [gridAvg_def, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `gridAvg`. -/
theorem gridAvg_smul {ι : Type*} [Fintype ι] {m : ℕ} (r : ℝ) (v : ι → Fin m → ℝ) :
    gridAvg (r • v) = r • gridAvg v := by
  ext c; simp only [gridAvg_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Subtraction compatibility of `gridAvg`. -/
theorem gridAvg_sub {ι : Type*} [Fintype ι] {m : ℕ} (u v : ι → Fin m → ℝ) :
    gridAvg (u - v) = gridAvg u - gridAvg v := by
  ext c; simp [gridAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- On a nonempty finite grid, the total grid sum of every component of `projMeanZero v` vanishes.
-/
theorem sum_projMeanZero {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) (c : Fin m) :
    ∑ x : ι, projMeanZero v x c = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [projMeanZero_apply, gridAvg_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- On a nonempty finite grid, `projMeanZero v` has exact zero spatial average. -/
@[simp, grind =]
theorem gridAvg_projMeanZero {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) :
    gridAvg (projMeanZero v) = 0 := by ext c; simp [gridAvg_def]

/-- Idempotence of the discrete mean-zero projection: $\Pi_0(\Pi_0 v) = \Pi_0 v$. -/
@[simp, grind =]
theorem projMeanZero_idem {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) :
    projMeanZero (projMeanZero v) = projMeanZero v := by
  ext x c; rw [projMeanZero_apply, gridAvg_projMeanZero, Pi.zero_apply, sub_zero]

@[simp]
theorem projMeanZero_const {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} (a : Fin m → ℝ) :
    projMeanZero (fun _ : ι ↦ a) = 0 := by
  ext x c; rw [projMeanZero_apply, gridAvg_const, Pi.zero_apply, Pi.zero_apply, sub_self]

/-- Additivity of `projMeanZero`. -/
theorem projMeanZero_add {ι : Type*} [Fintype ι] {m : ℕ} (u v : ι → Fin m → ℝ) :
    projMeanZero (u + v) = projMeanZero u + projMeanZero v := by
  ext x c; simp only [projMeanZero_apply, Pi.add_apply, gridAvg_add]; ring

/-- Scalar homogeneity of `projMeanZero`. -/
theorem projMeanZero_smul {ι : Type*} [Fintype ι] {m : ℕ} (r : ℝ) (v : ι → Fin m → ℝ) :
    projMeanZero (r • v) = r • projMeanZero v := by
  ext x c; simp only [projMeanZero_apply, Pi.smul_apply, smul_eq_mul, gridAvg_smul]; ring

/-- Null-space characterization of `projMeanZero`: on a nonempty finite grid, $\Pi_0 v = 0$ if and
only if $v$ is spatially constant across $\iota$. -/
theorem projMeanZero_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (v : ι → Fin m → ℝ) :
    projMeanZero v = 0 ↔ ∃ a : Fin m → ℝ, ∀ x : ι, v x = a := by
  constructor
  · intro h
    refine ⟨gridAvg v, fun x ↦ funext fun c ↦ ?_⟩
    have hxc : projMeanZero v x c = 0 := by rw [h]; rfl
    exact sub_eq_zero.mp (by simpa [projMeanZero_apply] using hxc)
  · rintro ⟨a, ha⟩
    have hv : v = fun _ : ι ↦ a := funext ha
    rw [hv, projMeanZero_const]

/-- Proposition 3.1 (discrete global conservation): for any nonempty finite grid $\iota$, time step
$\Delta t$, increment operator $\Phi$, and input state $u$, the projected flow map preserves the
componentwise spatial average unconditionally:
$$\langle \mathcal{G}_{\Delta t}(u) \rangle = \langle u \rangle.$$ -/
@[simp, grind =]
theorem gridAvg_conservativeFlowMap {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (u : ι → Fin m → ℝ) :
    gridAvg (conservativeFlowMap dt Φ u) = gridAvg u := by
  have heq : conservativeFlowMap dt Φ u = u + dt • projMeanZero (Φ u) := conservativeFlowMap_def ..
  rw [heq, gridAvg_add, gridAvg_smul, gridAvg_projMeanZero, smul_zero, add_zero]

/-- Exact discrete total-mass conservation: `conservativeFlowMap` preserves the sum over $\iota$ of
each conserved component $c$. -/
theorem sum_conservativeFlowMap {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (u : ι → Fin m → ℝ) (c : Fin m) :
    ∑ x : ι, conservativeFlowMap dt Φ u x c = ∑ x : ι, u x c := by
  simp only [conservativeFlowMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_projMeanZero, mul_zero, add_zero]

/-- Multi-step autoregressive rollout conservation: iterating `conservativeFlowMap` for any number
of steps $n \in \mathbb{N}$ preserves `gridAvg` exactly. -/
@[simp, grind =]
theorem gridAvg_iterate_conservativeFlowMap {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (n : ℕ) (u : ι → Fin m → ℝ) :
    gridAvg ((conservativeFlowMap dt Φ)^[n] u) = gridAvg u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', gridAvg_conservativeFlowMap, ih]

/-- Multi-step autoregressive total-sum conservation across $n \in \mathbb{N}$ rollout steps. -/
theorem sum_iterate_conservativeFlowMap {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (dt : ℝ) (Φ : (ι → Fin m → ℝ) → (ι → Fin m → ℝ)) (n : ℕ)
    (u : ι → Fin m → ℝ) (c : Fin m) :
    ∑ x : ι, ((conservativeFlowMap dt Φ)^[n] u) x c = ∑ x : ι, u x c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_conservativeFlowMap, ih]

end DiscreteGlobalConservation

section ContinuousGlobalConservation

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Continuous componentwise spatial average
$\langle v \rangle_c = \mu(\Omega)^{-1} \int_\Omega v_c(x)\,\mathrm{d}\mu(x)$ on $(\Omega, \mu)$. -/
noncomputable def measureAvg (μ : Measure Ω) (v : Ω → Fin m → ℝ) : Fin m → ℝ :=
  fun c ↦ (μ.real Set.univ)⁻¹ * ∫ x, v x c ∂μ

/-- Continuous mean-zero projection $(\Pi_0 v)(x)_c = v_c(x) - \langle v \rangle_c$ on
$(\Omega, \mu)$. -/
noncomputable def measureProjMeanZero (μ : Measure Ω)
    (v : Ω → Fin m → ℝ) : Ω → Fin m → ℝ :=
  fun x c ↦ v x c - measureAvg μ v c

/-- Continuous projected conservative one-step flow map
$\mathcal{G}(u)(x) = u(x) + \Delta t \cdot (\Pi_0 \Phi(u))(x)$ on $(\Omega, \mu)$. -/
noncomputable def continuousConservativeFlowMap (μ : Measure Ω) (dt : ℝ)
    (Φ : (Ω → Fin m → ℝ) → (Ω → Fin m → ℝ)) (u : Ω → Fin m → ℝ) : Ω → Fin m → ℝ :=
  fun x ↦ u x + dt • measureProjMeanZero μ (Φ u) x

theorem measureAvg_def (μ : Measure Ω) (v : Ω → Fin m → ℝ) :
    measureAvg μ v = fun c ↦ (μ.real Set.univ)⁻¹ * ∫ x, v x c ∂μ := by rfl

@[grind =]
theorem measureAvg_apply (μ : Measure Ω) (v : Ω → Fin m → ℝ) (c : Fin m) :
    measureAvg μ v c = (μ.real Set.univ)⁻¹ * ∫ x, v x c ∂μ := by rfl

theorem measureProjMeanZero_def (μ : Measure Ω) (v : Ω → Fin m → ℝ) :
    measureProjMeanZero μ v = fun x c ↦ v x c - measureAvg μ v c := by rfl

@[simp, grind =]
theorem measureProjMeanZero_apply (μ : Measure Ω) (v : Ω → Fin m → ℝ)
    (x : Ω) (c : Fin m) :
    measureProjMeanZero μ v x c = v x c - measureAvg μ v c := by rfl

theorem continuousConservativeFlowMap_def (μ : Measure Ω) (dt : ℝ)
    (Φ : (Ω → Fin m → ℝ) → (Ω → Fin m → ℝ)) (u : Ω → Fin m → ℝ) :
    continuousConservativeFlowMap μ dt Φ u =
      fun x ↦ u x + dt • measureProjMeanZero μ (Φ u) x := by rfl

@[grind =]
theorem continuousConservativeFlowMap_apply (μ : Measure Ω) (dt : ℝ)
    (Φ : (Ω → Fin m → ℝ) → (Ω → Fin m → ℝ)) (u : Ω → Fin m → ℝ) (x : Ω) :
    continuousConservativeFlowMap μ dt Φ u x =
      u x + dt • measureProjMeanZero μ (Φ u) x := by rfl

private lemma measureReal_univ_ne_zero (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] :
    μ.real Set.univ ≠ 0 :=
  (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
    (measure_ne_top μ Set.univ)).ne'

/-- On a nonzero finite measure space, the spatial average of a constant field equals that
constant. -/
@[simp]
theorem measureAvg_const (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (a : Fin m → ℝ) :
    measureAvg μ (fun _ : Ω ↦ a) = a := by
  ext c
  have hμ : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero μ
  rw [measureAvg_apply, integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

/-- Componentwise integrability of `measureProjMeanZero μ v` on a finite measure space whenever `v`
is componentwise integrable. -/
theorem integrable_measureProjMeanZero (μ : Measure Ω) [IsFiniteMeasure μ]
    {v : Ω → Fin m → ℝ} (hv : ∀ c : Fin m, Integrable (fun x ↦ v x c) μ) (c : Fin m) :
    Integrable (fun x ↦ measureProjMeanZero μ v x c) μ :=
  (hv c).sub (integrable_const _)

/-- On a nonzero finite measure space, the integral of every component of
`measureProjMeanZero μ v` vanishes for componentwise integrable `v`. -/
theorem integral_measureProjMeanZero (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {v : Ω → Fin m → ℝ} (hv : ∀ c : Fin m, Integrable (fun x ↦ v x c) μ) (c : Fin m) :
    ∫ x, measureProjMeanZero μ v x c ∂μ = 0 := by
  have hμ : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero μ
  simp only [measureProjMeanZero_apply]
  rw [integral_sub (hv c) (integrable_const _), integral_const, smul_eq_mul, measureAvg_apply,
    ← mul_assoc, mul_inv_cancel₀ hμ, one_mul, sub_self]

/-- On a nonzero finite measure space, `measureProjMeanZero μ v` has exact zero spatial average for
componentwise integrable `v`. -/
theorem measureAvg_measureProjMeanZero (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {v : Ω → Fin m → ℝ} (hv : ∀ c : Fin m, Integrable (fun x ↦ v x c) μ) :
    measureAvg μ (measureProjMeanZero μ v) = 0 := by
  ext c; rw [Pi.zero_apply, measureAvg_apply, integral_measureProjMeanZero μ hv c, mul_zero]

/-- Proposition 3.1 (continuous integral conservation): on a nonzero finite measure space
$(\Omega, \mu)$, for componentwise integrable $u$ and $\Phi(u)$, `continuousConservativeFlowMap`
preserves the Bochner integral of every conserved component. -/
theorem integral_continuousConservativeFlowMap (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    (dt : ℝ) (Φ : (Ω → Fin m → ℝ) → (Ω → Fin m → ℝ)) {u : Ω → Fin m → ℝ}
    (hu : ∀ c : Fin m, Integrable (fun x ↦ u x c) μ)
    (hΦ : ∀ c : Fin m, Integrable (fun x ↦ Φ u x c) μ) (c : Fin m) :
    ∫ x, continuousConservativeFlowMap μ dt Φ u x c ∂μ = ∫ x, u x c ∂μ := by
  have hproj : Integrable (fun x ↦ dt * measureProjMeanZero μ (Φ u) x c) μ :=
    (integrable_measureProjMeanZero μ hΦ c).const_mul dt
  simp only [continuousConservativeFlowMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (hu c) hproj, integral_const_mul, integral_measureProjMeanZero μ hΦ c, mul_zero,
    add_zero]

/-- Proposition 3.1 (continuous global conservation of spatial averages): on a nonzero finite
measure space $(\Omega, \mu)$, for componentwise integrable $u$ and $\Phi(u)$,
$\langle \mathcal{G}_{\Delta t}(u) \rangle_\mu = \langle u \rangle_\mu$. -/
theorem measureAvg_continuousConservativeFlowMap (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    (dt : ℝ) (Φ : (Ω → Fin m → ℝ) → (Ω → Fin m → ℝ)) {u : Ω → Fin m → ℝ}
    (hu : ∀ c : Fin m, Integrable (fun x ↦ u x c) μ)
    (hΦ : ∀ c : Fin m, Integrable (fun x ↦ Φ u x c) μ) :
    measureAvg μ (continuousConservativeFlowMap μ dt Φ u) = measureAvg μ u := by
  ext c
  rw [measureAvg_apply, measureAvg_apply, integral_continuousConservativeFlowMap μ dt Φ hu hΦ c]

end ContinuousGlobalConservation

section FluxFormNullSpaceAndRange

/-- Linear operator bundling the periodic discrete flux divergence `periodicFluxDiv dx` on
`ZMod N → Fin m → ℝ`. -/
noncomputable def periodicFluxDivLinearMap (N m : ℕ) (dx : ℝ) :
    (ZMod N → Fin m → ℝ) →ₗ[ℝ] (ZMod N → Fin m → ℝ) where
  toFun := periodicFluxDiv dx
  map_add' f₁ f₂ := by ext j c; simp only [periodicFluxDiv_def, Pi.add_apply]; ring
  map_smul' r f := by
    ext j c; simp only [periodicFluxDiv_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem periodicFluxDivLinearMap_def (N m : ℕ) (dx : ℝ) (fHat : ZMod N → Fin m → ℝ) :
    periodicFluxDivLinearMap N m dx fHat = periodicFluxDiv dx fHat := by rfl

@[simp, grind =]
theorem periodicFluxDivLinearMap_apply (N m : ℕ) (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) :
    periodicFluxDivLinearMap N m dx fHat j c = (fHat (j + 1) c - fHat j c) / dx :=
  periodicFluxDiv_def dx fHat j c

/-- Adding a spatially constant flux vector `a` does not alter `periodicFluxDivLinearMap`. -/
@[simp]
theorem periodicFluxDivLinearMap_add_const {N m : ℕ} (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (a : Fin m → ℝ) :
    periodicFluxDivLinearMap N m dx (fun j ↦ fHat j + a) =
      periodicFluxDivLinearMap N m dx fHat := by
  ext j c; simp only [periodicFluxDivLinearMap_apply, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Explicit cumulative-sum antiderivative flux
$\widehat{f}_j = \Delta x \sum_{k = 0}^{\mathrm{val}(j) - 1} w_k$ on `ZMod N`, anchored at
$\widehat{f}_0 = 0$. -/
noncomputable def periodicFluxAntideriv {N m : ℕ} (dx : ℝ)
    (w : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) : ℝ :=
  dx * ∑ k ∈ Finset.range j.val, w (k : ZMod N) c

theorem periodicFluxAntideriv_def {N m : ℕ} (dx : ℝ)
    (w : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) :
    periodicFluxAntideriv dx w j c = dx * ∑ k ∈ Finset.range j.val, w (k : ZMod N) c := by rfl

@[simp, grind =]
theorem periodicFluxAntideriv_zero_index {N m : ℕ} (dx : ℝ)
    (w : ZMod N → Fin m → ℝ) :
    periodicFluxAntideriv dx w 0 = 0 := by ext c; simp [periodicFluxAntideriv_def]

/-- Exact kernel characterization of the periodic discrete flux divergence: for $N \neq 0$ and
$\Delta x \neq 0$, $\widehat{f} \in \ker(\mathrm{periodicFluxDivLinearMap})$ iff $\widehat{f}$ is
spatially constant across `ZMod N`. -/
theorem mem_ker_periodicFluxDivLinearMap_iff {N m : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (fHat : ZMod N → Fin m → ℝ) :
    fHat ∈ LinearMap.ker (periodicFluxDivLinearMap N m dx) ↔
      ∃ a : Fin m → ℝ, ∀ j : ZMod N, fHat j = a := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hker
    have hstep : ∀ j : ZMod N, fHat (j + 1) = fHat j := fun j ↦ by
      ext c
      have hjc : (fHat (j + 1) c - fHat j c) / dx = 0 := by
        simpa [periodicFluxDivLinearMap_apply] using congrFun (congrFun hker j) c
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hjc).resolve_right hdx)
    have hnat : ∀ k : ℕ, fHat (k : ZMod N) = fHat 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
    exact ⟨fHat 0, fun j ↦ by rw [← ZMod.natCast_zmod_val j, hnat]⟩
  · rintro ⟨a, ha⟩; ext j c; simp [periodicFluxDivLinearMap_apply, ha]

/-- Non-uniqueness of flux-form parameterizations: whenever $m > 0$, `periodicFluxDivLinearMap` is
not injective because spatially constant fluxes lie in its null space. -/
theorem not_injective_periodicFluxDivLinearMap {N m : ℕ} (dx : ℝ) (hm : 0 < m) :
    ¬ Function.Injective (periodicFluxDivLinearMap N m dx) := by
  intro hinj
  let fConst : ZMod N → Fin m → ℝ := fun _ _ ↦ 1
  have heq : periodicFluxDivLinearMap N m dx fConst = periodicFluxDivLinearMap N m dx 0 := by
    ext j c; simp [fConst]
  have hzero : fConst = 0 := hinj heq
  exact one_ne_zero (congrFun (congrFun hzero 0) ⟨0, hm⟩)

/-- Explicit infinite non-uniqueness of numerical fluxes: for $m > 0$, every increment $w$ in the
range of `periodicFluxDivLinearMap N m dx` has an infinite preimage fiber containing an injective
$\mathbb{R}$-indexed family $\alpha \mapsto \widehat{f} + \alpha \mathbf{1}$. -/
theorem exists_infinite_fluxes_of_mem_range_periodicFluxDivLinearMap
    {N m : ℕ} (dx : ℝ) (hm : 0 < m) {w : ZMod N → Fin m → ℝ}
    (hw : w ∈ LinearMap.range (periodicFluxDivLinearMap N m dx)) :
    (∃ fHat : ZMod N → Fin m → ℝ,
      Function.Injective (fun α : ℝ ↦ fun j : ZMod N ↦ fHat j + fun _ : Fin m ↦ α) ∧
      ∀ α : ℝ, periodicFluxDivLinearMap N m dx (fun j ↦ fHat j + fun _ ↦ α) = w) ∧
    Set.Infinite (periodicFluxDivLinearMap N m dx ⁻¹' {w}) := by
  rcases LinearMap.mem_range.mp hw with ⟨fHat, rfl⟩
  let fam : ℝ → (ZMod N → Fin m → ℝ) := fun α j ↦ fHat j + fun _ ↦ α
  have hinj : Function.Injective fam := by
    intro α₁ α₂ hα
    simpa [fam] using congrFun (congrFun hα 0) ⟨0, hm⟩
  have hmap : ∀ α : ℝ, periodicFluxDivLinearMap N m dx (fam α) =
      periodicFluxDivLinearMap N m dx fHat :=
    fun α ↦ periodicFluxDivLinearMap_add_const dx fHat (fun _ ↦ α)
  refine ⟨⟨fHat, hinj, hmap⟩, ?_⟩
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨α, rfl⟩; exact hmap α

private lemma sum_range_natCast_zmod {N : ℕ} [NeZero N] (g : ZMod N → ℝ) :
    (∑ k ∈ Finset.range N, g (k : ZMod N)) = ∑ x : ZMod N, g x := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (k : ZMod N)) N]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun i ↦ (i.val : ZMod N)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  exact Equiv.sum_comp e g

/-- Right-inverse property of `periodicFluxAntideriv` on mean-zero increments. -/
theorem periodicFluxDivLinearMap_periodicFluxAntideriv
    {N m : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) {w : ZMod N → Fin m → ℝ}
    (hw : gridAvg w = 0) :
    periodicFluxDivLinearMap N m dx (periodicFluxAntideriv dx w) = w := by
  have hsum_zero : ∀ c : Fin m, ∑ x : ZMod N, w x c = 0 := fun c ↦ by
    have hc : (Fintype.card (ZMod N) : ℝ)⁻¹ * ∑ x : ZMod N, w x c = 0 := by
      simpa [gridAvg_apply] using congrFun hw c
    have hcard : (Fintype.card (ZMod N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hcard)
  ext j c
  rw [periodicFluxDivLinearMap_apply]
  have hj_lt : j.val < N := ZMod.val_lt j
  have hj_cast : (j.val : ZMod N) = j := ZMod.natCast_zmod_val j
  have hj_le : j.val + 1 ≤ N := hj_lt
  rcases lt_or_eq_of_le hj_le with hlt | heq
  · have hval_succ : (j + 1).val = j.val + 1 := by
      have h1 : j + 1 = ((j.val + 1 : ℕ) : ZMod N) := by
        rw [Nat.cast_add, Nat.cast_one, hj_cast]
      rw [h1, ZMod.val_natCast_of_lt hlt]
    rw [periodicFluxAntideriv_def, periodicFluxAntideriv_def, hval_succ, Finset.sum_range_succ,
      hj_cast]
    field_simp [hdx]; ring
  · have hj_succ_zero : j + 1 = 0 := by
      have h1 : j + 1 = ((j.val + 1 : ℕ) : ZMod N) := by
        rw [Nat.cast_add, Nat.cast_one, hj_cast]
      rw [h1, heq, ZMod.natCast_self]
    have htot : (∑ k ∈ Finset.range j.val, w (k : ZMod N) c) + w j c = 0 := by
      have hrange : Finset.range N = Finset.range (j.val + 1) := congrArg Finset.range heq.symm
      have h1 : (∑ k ∈ Finset.range j.val, w (k : ZMod N) c) + w j c =
          ∑ k ∈ Finset.range N, w (k : ZMod N) c := by
        rw [hrange, Finset.sum_range_succ, hj_cast]
      rw [h1, sum_range_natCast_zmod (fun x ↦ w x c), hsum_zero c]
    have hpref : (∑ k ∈ Finset.range j.val, w (k : ZMod N) c) = -w j c :=
      eq_neg_of_add_eq_zero_left htot
    rw [hj_succ_zero, periodicFluxAntideriv_def, ZMod.val_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, periodicFluxAntideriv_def, hpref]
    field_simp [hdx]; ring

/-- Exact range characterization of `periodicFluxDivLinearMap`: for $N \neq 0$ and
$\Delta x \neq 0$, $w$ lies in the range iff `gridAvg w = 0`. -/
theorem mem_range_periodicFluxDivLinearMap_iff {N m : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (w : ZMod N → Fin m → ℝ) :
    w ∈ LinearMap.range (periodicFluxDivLinearMap N m dx) ↔ gridAvg w = 0 := by
  constructor
  · rintro ⟨fHat, rfl⟩
    ext c
    rw [Pi.zero_apply, gridAvg_apply, periodicFluxDivLinearMap_def, sum_periodicFluxDiv, mul_zero]
  · intro hw
    exact ⟨periodicFluxAntideriv dx w, periodicFluxDivLinearMap_periodicFluxAntideriv hdx hw⟩

/-- Set-level equality between the range of `periodicFluxDivLinearMap N m dx` and the range of
`projMeanZero` on `ZMod N → Fin m → ℝ` for $N \neq 0$ and $\Delta x \neq 0$. -/
theorem range_periodicFluxDivLinearMap_eq_range_projMeanZero
    {N m : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    (LinearMap.range (periodicFluxDivLinearMap N m dx) : Set (ZMod N → Fin m → ℝ)) =
      Set.range (projMeanZero (ι := ZMod N) (m := m)) := by
  ext w
  rw [SetLike.mem_coe, mem_range_periodicFluxDivLinearMap_iff hdx]
  constructor
  · intro hw; refine ⟨w, ?_⟩; ext j c; simp [projMeanZero_apply, hw]
  · rintro ⟨v, rfl⟩; exact gridAvg_projMeanZero v

/-- Anchored gauge uniqueness: fixing $\widehat{f}_0 = 0$ determines a unique numerical flux for
every mean-zero increment $w$ when $N \neq 0$ and $\Delta x \neq 0$. -/
theorem existsUnique_periodicFlux_of_gridAvg_eq_zero
    {N m : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) {w : ZMod N → Fin m → ℝ}
    (hw : gridAvg w = 0) :
    ∃! fHat : ZMod N → Fin m → ℝ,
      fHat 0 = 0 ∧ periodicFluxDivLinearMap N m dx fHat = w := by
  refine ⟨periodicFluxAntideriv dx w,
    ⟨periodicFluxAntideriv_zero_index dx w,
      periodicFluxDivLinearMap_periodicFluxAntideriv hdx hw⟩, ?_⟩
  rintro fHat ⟨hf0, hfw⟩
  have hker : fHat - periodicFluxAntideriv dx w ∈
      LinearMap.ker (periodicFluxDivLinearMap N m dx) := by
    rw [LinearMap.mem_ker, map_sub, hfw, periodicFluxDivLinearMap_periodicFluxAntideriv hdx hw,
      sub_self]
  obtain ⟨a, ha⟩ := (mem_ker_periodicFluxDivLinearMap_iff hdx _).mp hker
  have ha0 : a = 0 := by simpa [hf0, eq_comm] using ha 0
  ext j c
  have hj := congrFun (ha j) c
  rw [ha0] at hj
  exact sub_eq_zero.mp hj

end FluxFormNullSpaceAndRange

end Papers.arxiv_2606_18221

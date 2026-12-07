# Stability of Individually Eventually Positive Semigroups on $L^p$-Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Loris Arnold, *Stability of Individually Eventually Positive Semigroups on $L^p$-Spaces* (`arXiv:2608.15038`).

## Source & Attribution

- **Title**: *Stability of Individually Eventually Positive Semigroups on $L^p$-Spaces*
- **Author(s)**: Loris Arnold
- **Copyright**: Copyright © 2026 Loris Arnold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15038 (`arXiv:2608.15038v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2608.15038` (submitted 2026-08-15).
- **Mathematical coverage**:
  - Every definition, lemma, theorem, corollary, and mathematical proof in Sections 1–3 — including Theorem 1.1, Theorem 2.1, Corollary 2.2, Remark 3.1 (the short operator-range proof of $\omega_0(T) = s(A)$ on complex AM-spaces), and all cited analytic prerequisites (Arora–Glück's Baire operator-range covering, Vogt's $L^p$ lattice supremum lemma, the Datko–Pazy theorem, and the Daners–Glück–Kennedy improper Laplace–resolvent integral for eventually cone-positive orbits) — is proved under standard Lean axioms.
  - Theorem 1.1 holds on arbitrary measure spaces $(\Omega, \mu)$ for all $1 < p < \infty$ without any $\sigma$-finiteness assumption on $\mu$ and without assuming that $(T_t)_{t \ge 0}$ preserves real-valued functions prior to the individual positivity threshold.
  - Question 3.2 (the concluding open question asking whether every Kreiss-bounded individually eventually positive $C_0$-semigroup on $L^p(\Omega, \mu)$, $1 < p < \infty$, satisfies $\Vert T_t \Vert = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$) is formalized as the `Prop` predicate `Papers.arxiv_2608_15038.KreissSublinearGrowthQuestion`, alongside proved special cases for uniformly bounded and uniformly exponentially stable semigroups.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`namespace Papers.arxiv_2608_15038`) |
|:--- |:--- |:--- |
| Section 1: Eventual positivity & principal ideals | `Papers/arxiv_2608_15038/OperatorRange.lean` | `IsIndividuallyEventuallyPositive`, `IsUniformlyEventuallyPositive`, `MemPrincipalIdeal`, `gaugeNorm`, `PrincipalIdeal`, `IsAMSpace` |
| Section 1 & 2: Complex Banach lattice modulus & complexified Corollary 2.2 | `Papers/arxiv_2608_15038/AMSpaceStability.lean` | `instPartialOrderComplexification`, `complexModulus`, `norm_eq_norm_complexModulus`, `corDom_complexification` |
| Section 2, Theorem 2.1 & Corollary 2.2 | `Papers/arxiv_2608_15038/OperatorRange.lean` | `exists_surjective_bound_of_countable_iUnion_range`, `uniform_operatorRange_of_individual`, `uniform_operatorRange_iff_individual`, `corDom_embedded`, `corDom_real` |
| Section 3: Datko–Pazy theorem & improper Laplace–resolvent integral | `Papers/arxiv_2608_15038/DatkoAndResolvent.lean` | `datko_growthBound_lt_zero`, `datko_iff_growthBound_lt_zero`, `tendsto_improper_laplace_resolvent_of_eventually_mem_cone`, `tendsto_tail_integral_of_eventually_mem_cone`, `tendsto_tail_integral_Lp_of_eventually_nonneg` |
| Section 3: Vector $L^p$ power-mean, Hölder bound (`\eqref{eqJf}`), & Vogt's lemma | `Papers/arxiv_2608_15038/LpVectorIntegral.lean` | `lpTimePowerMean`, `lpOrbitIntegralCLM`, `abs_lpOrbitIntegralCLM_le`, `isLUB_lpOrbitIntegralCLM_unitBall`, `integral_norm_rpow_le_of_forall_lpOrbitIntegral_le` |
| Section 3: Shifted $L^{p'}$ slices & Fubini local time average (`\eqref{eqFub}`) | `Papers/arxiv_2608_15038/LpTimeAverage.lean` | `lpZeroExtend`, `lpShiftSlice`, `norm_lpShiftSlice_le`, `orbit_weighted_integral_eq_time_average` |
| Section 1 & 3, Theorem 1.1 & real-$L^p$ corollary | `Papers/arxiv_2608_15038/MainTheorem.lean` | `ofRealLpCLM`, `reLpCLM`, `imLpCLM`, `lpComplexificationCLE`, `growthBound_lt_zero_of_complexSpectralBound_lt_zero_lp`, `growthBound_eq_complexSpectralBound_lp`, `growthBound_eq_complexSpectralBound_real_lp` |
| Section 3, Remark 3.1 (AM-spaces) & Question 3.2 (Kreiss growth) | `Papers/arxiv_2608_15038/AMSpaceStability.lean` | `hasGrowthBound_zero_of_complexSpectralBound_lt_zero`, `growthBound_eq_complexSpectralBound_amSpace`, `IsKreissBounded`, `KreissSublinearGrowthQuestion` |

## Main Formalized Statements

### Theorem 1.1 ($L^p$ Spectral-Growth Equality)

```lean
open scoped ComplexOrder in
theorem growthBound_eq_complexSpectralBound_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (T : StronglyContinuousSemigroup (Lp ℂ p μ))
    (hT : T.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive T) :
    T.growthBound = TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT)
```

### Theorem 2.1 (Uniformisation for Time-Dependent Operator Ranges)

```lean
theorem uniform_operatorRange_iff_individual
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {I : Type*} [Preorder I]
    (hI : ∃ I₀ : Set I, I₀.Countable ∧ ∀ i : I, ∃ j ∈ I₀, i ≤ j)
    (S : I → E →L[𝕜] F)
    (W : I → Type*) [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace 𝕜 (W i)]
    [∀ i, CompleteSpace (W i)]
    (ι : ∀ i, W i →L[𝕜] F) (hι : ∀ i, Function.Injective (ι i)) :
    (∃ M₀ ≥ (0 : ℝ), ∃ i₀ : I, ∀ i, i₀ ≤ i →
      ∃ T : E →L[𝕜] W i, (ι i).comp T = S i ∧ ‖T‖ ≤ M₀) ↔
    (∃ M₁ ≥ (0 : ℝ), ∀ x : E, ∃ i_x : I, ∀ i, i_x ≤ i →
      ∃ w : W i, ι i w = S i x ∧ ‖w‖ ≤ M₁ * ‖x‖)
```

### Remark 3.1 (Complex AM-Space Spectral-Growth Equality)

```lean
theorem growthBound_eq_complexSpectralBound_amSpace
    {E_ℝ : Type*} [NormedAddCommGroup E_ℝ] [NormedSpace ℝ E_ℝ]
    [Lattice E_ℝ] [IsOrderedAddMonoid E_ℝ] [HasSolidNorm E_ℝ]
    [CompleteSpace E_ℝ] [IsAMSpace E_ℝ]
    (T : StronglyContinuousSemigroup (TauCeti.Complexification E_ℝ))
    (hT : T.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive T) :
    T.growthBound = TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT)
```

## Concrete Infinite-Dimensional Witnesses

Both main stability theorems are instantiated on concrete infinite-dimensional function spaces via semigroups that fail positivity at small positive times yet become positive at large times:

- **`witnessSemigroup p`** (`MainTheorem.lean`): acts on the infinite-dimensional space $L^p([0, 1] \times \mathrm{Fin}\,3; \mathbb{C})$ ($1 < p < \infty$), fails positivity at $t = 1/20$, is individually eventually positive, and satisfies $\omega_0(T) = s(A) = -1$ (`witnessSemigroup_summary`).
- **`amSpaceWitnessSemigroup`** (`AMSpaceStability.lean`): acts on the infinite-dimensional complex AM-space $\mathrm{Complexification}((\mathbb{R} \times \mathrm{Fin}\,3) \to_b \mathbb{R})$, fails positivity at $t = 1$, is individually eventually positive, and satisfies $\omega_0(T) = s(A) = -1$.

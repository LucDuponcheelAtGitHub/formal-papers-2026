# Weighted Generalizations of Zagier's Phenomenon (`arXiv:2609.24469`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dragomir Grozev and Navid Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`), verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2609_24469`.

## Source & Attribution

- **Title**: *Weighted Generalizations of Zagier's Phenomenon*
- **Author(s)**: Dragomir Grozev, Navid Safaei
- **Copyright**: Copyright © 2026 Dragomir Grozev, Navid Safaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24469 (`arXiv:2609.24469v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every definition, lemma, theorem, remark, and application from the compiled preprint (`Weighted_Generalizations_Zagier_Phenomenon.tex`) on canonical shared carriers (`Matrix.ProjGenLinGroup (Fin 2) ℤ`, `TauCeti.BinaryQuadraticForm ℤ`, and `GenContFract`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture assumptions.

## Module Map

- `Papers/arxiv_2609_24469.lean` — Root import module exporting the full formalization.
- [`ActionDefs.lean`](Papers/arxiv_2609_24469/ActionDefs.lean) — Piecewise polynomial functions with two irrational roots (`IsPiecewisePolyDegLe`, `IsTwoRootPiecewisePoly`), `PGL₂(ℤ)` action `P^γ` (`pglAction`) extended by continuity across poles, sign normalization `ε_γ` (`epsSign`, `normTransform`), stabilizer subgroup `Γ_P` (`stabSubgroup`), right coset space `Γ_P \ Γ` (`RightCoset`), weight compatibility (`IsCompatibleWeight`, `IsCompatibleCosetWeight`), and Properties (1)–(3) / (1')–(3').
- [`ActionInvariance.lean`](Papers/arxiv_2609_24469/ActionInvariance.lean) — Asymptotic limits, associativity (`pglAction_mul`), generator actions (`genT`, `genV`, `genU`), coset independence (`cosetNormTransform`), and algebraic equivalence of the weight hypotheses.
- [`FunctionalEquations.lean`](Papers/arxiv_2609_24469/FunctionalEquations.lean) — Extension of Property (3) / (3') to all `x ∈ ℚ` (`finite_cosetNormTransform_pos_rat`), well-definedness on `ℚ`, translation/reflection/inversion functional equations (`Tsum_add_one_rat`, `Tsum_neg_rat`, `Tsum_inv_sub_rat`, and coset counterparts), and Lemma 1 (`continuous_Rsum`, `tendsto_Rsum_div_pow_atTop`, `continuous_cosetRsum`, `tendsto_cosetRsum_div_pow_atTop`).
- [`ContinuedFractionContinuity.lean`](Papers/arxiv_2609_24469/ContinuedFractionContinuity.lean) — Continued-fraction tails and recurrence (`cf_recurrence_real`), two-step contraction `1 / (y_j y_{j+1}) ≤ 2 / 3` (`two_step_contraction`), uniform boundedness on `ℚ`, rational-density extension of convergence to `ℝ`, global continuity at irrational, zero/integer, and nonzero non-integer rational points, Main Theorems (`main_thm`, `main_coset_thm`), and exponential continued-fraction convergence (`Tsum_cf_exponential_convergence`, `cosetTsum_cf_exponential_convergence`).
- [`IntegralQuadratics.lean`](Papers/arxiv_2609_24469/IntegralQuadratics.lean) — Shared bridge between `TauCeti.BinaryQuadraticForm ℤ` and `PGL₂(ℤ)` actions (`quadFun`, `isTwoRoot_quadFun`, `pglBQFAction`, `normBQF`, `normTransform_quadFun`), functoriality `normTransform_normTransform`, coset injectivity `cosetNormTransform_injective`, finiteness `finite_bqf_neg_pos`, Property (3) (`hasProp3_quadFun`), and Gauss-reduced representatives (`negGaussReps`, `exists_negGaussRep_bqf`).
- [`FiniteFamiliesAndZagier.lean`](Papers/arxiv_2609_24469/FiniteFamiliesAndZagier.lean) — Finite families of distinct orbits (`DistinctOrbits`, `familyTsum`, `familyCosetTsum`, `familyCosetTsum_eq_tsum_orbitUnion`), orbit-class quotient `ZagierOrbitClass`, bijection `zagierFormEquiv`, Zagier's sum (`zagierSum`) and constant-weighted Zagier sum (`zagierWeightedSum`), even-quadratic remainder analysis, and constancy theorems (`zagier_constancy_weighted`, `zagier_constancy`).
- [`Bengoechea.lean`](Papers/arxiv_2609_24469/Bengoechea.lean) — Bengoechea sums (`bengoecheaSum`, `A_{m+1,D}`), `bengoecheaSim` (`S_D^{Sim}`), continued-fraction Möbius set `Γ_cf` (`Γ(x)`), admissibility (`IsBengoecheaAdmissible`), Bengoechea's bijection (`bengoecheaEquiv`, `bengoecheaSum_eq_admissible_sum`), power-signed quadratics `powSign m ∘ quadFun Q` (`isTwoRoot_powSign_quadFun`, `stabSubgroup_powSign_eq`), orbit partition (`bengoecheaSum_eq_sum_cosetTsum`), and Section 4 analytic properties (`bengoecheaSum_main`).
- [`XDependentWeights.lean`](Papers/arxiv_2609_24469/XDependentWeights.lean) — Weights `λ(γ, x) = f(γ(x))` with `f(∞) = 0` (`lamOfFun`), compatibility (`isCompatibleWeight_lamOfFun`), Property (1) (`hasProp1_lamOfFun`), stabilizer decomposition `stabH0 ∪ stabH1` with finite-or-infinite-cyclic structure (`stabLogHom`, `stabH0_finite_or_cyclic`), cross-ratio contraction (`crossRatioAbs`, `crossRatioAbs_stabH0_mul`), uniform `S_x` bound, Property (2) (`hasProp2_lamOfFun`), main theorem (`xDependent_main_thm`), and non-constancy witness (`exampleQ`, `exampleF`, `xDependent_nonconstant`).

## Verification

Build, lint, module-system compliance, and axiom footprint can be checked via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_24469'
lake exe axioms --module 'Papers.arxiv_2609_24469'
```

All exported theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

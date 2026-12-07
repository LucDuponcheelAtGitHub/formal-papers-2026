# Formalization of *Pantograph Difference Equations: Stability, Multistability, and Chaos* (`arxiv-2610.21635`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Prashant M. Gade and Sachin Bhalekar,
*Pantograph Difference Equations: Stability, Multistability, and Chaos* (`arXiv:2610.21635`).

## Formalization Notes

None.

Every analytical theorem, proposition, equation, equilibrium classification, stability/instability
criterion, homogeneous plateau/stasis formula, complementary symmetry property, and all 52
explicit polynomial expansions in the Appendix of
`NewPantographRevised2.tex` (`arXiv:2610.21635`) hold as stated
under the paper's standing assumptions.

## Source & Attribution

- **Title**: *Pantograph Difference Equations: Stability, Multistability, and Chaos*
- **Authors**: Prashant M. Gade, Sachin Bhalekar
- **Copyright**: Copyright © 2026 Prashant M. Gade and Sachin Bhalekar (retained under the Creative
  Commons license; no separate copyright notice is embedded in the TeX source).
- **Source**: [arXiv:2610.21635v1](https://arxiv.org/abs/2610.21635) (`arXiv math.DS (2026)`,
  dated `2026-10-15`; staged TeX source
  `NewPantographRevised2.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [canonical license](https://creativecommons.org/licenses/by/4.0/) and
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the root umbrella
  `Papers/arxiv_2610_21635.lean`, all submodules under `Papers/arxiv_2610_21635/`, `README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and proving the mathematical definitions,
  statements, and arguments of the source preprint in Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: [`Papers/arxiv_2610_21635.lean`](Papers/arxiv_2610_21635/)
  (`module Papers.arxiv_2610_21635`, namespace `Dynamics.Pantograph`).
- **Reused foundations**: Built directly over `Mathlib` (polynomials, multivariate polynomials,
  `Filter.limsup`, `HasDerivAt`, `Real.logb`) and
  `PaperLib.Dynamics.IntervalMap.TentLogistic` (`Dynamics.logisticMap`,
  `Dynamics.fullLogisticMap`, `Dynamics.tentMapFamily`, `Dynamics.tentMap`).
- **Analytical vs. empirical scope**: Every formalizable analytical statement in the compiled
  source—including Section 2.1 solution structure and all 52 Appendix polynomials, Section 2.2.1
  theorems (`\label{thm1}`–`\label{thm5}` and Quadrant I/II/III regions), Sections 2.3–2.4
  nonlinear linearization stability and delayed logistic map criteria, and Section 3 invariant
  intervals, homogeneous plateau endpoints, accumulation-point and stability preservation,
  homogeneous linear power-law scaling, tent map surjectivity, and complementary symmetry—is proved
  unconditionally. Numerical parameter scans, multi-horizon envelope/RMS plots, and finite-time
  perturbation experiments in Sections 2.2.2 and 3 are treated by the paper itself as finite-horizon
  numerical evidence rather than proofs; their exact analytical counterparts (linearity in $x_0$,
  constant solutions on $\lambda + \delta = 1$, an analytical stability proof for
  $(\lambda, \delta, a) = (-1/2, 52/100, 1/5)$, and exact finite-time plateau identities) are
  formalized.
- **Formalization notes**: `None.` (see `## Formalization Notes`).

## Module Architecture

```
Defs (IsCausalDelay, propDelay, natDivDelay, sublinearPropDelay, sqrtDivDelay,
      nonhomogFirstOrderSeq, delayMapSeq, linearDelaySeq, coupledDelaySeq,
      IsSeqEquilibrium, IsLyapunovStable, IsLocallyAttractive,
      IsGloballyAttractive, IsAsymptoticallyStable, IsGloballyAsymptoticallyStable,
      IsUnstable)
  ├──▶ SolutionStructure (Section 2.1 eqs. (2)–(5), IsDelayChain, delayCoeffPoly,
  │                       delayMvPoly total degree, Appendix 52 polynomials)
  ├──▶ LinearStability (Section 2.2.1 thm1–thm5, Q1–Q3 instability, Fig. 2 witness,
  │                     Section 2.2.2 trichotomy & homogeneity)
  ├──▶ NonlinearStability (Section 2.3 linearization LAS, Section 2.4 logistic map LAS)
  └──▶ HomogeneousDynamics (Section 3 invariant intervals, plateau endpoints,
                            accumulation/stability transfer, linear power-law scaling,
                            tent map surjectivity, complementary symmetry)
```

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_2610_21635/Defs.lean) | 857 | Causal, proportional, and sublinear delays; difference equation sequences; equilibria and discrete stability/instability predicates. |
| [`SolutionStructure.lean`](Papers/arxiv_2610_21635/SolutionStructure.lean) | 1,457 | Variation-of-constants sum, iterated substitution, decreasing delay chains, `Polynomial ℕ` and `MvPolynomial (Fin 2) ℕ` expansions, total degree $n$, and all 52 Appendix polynomials. |
| [`LinearStability.lean`](Papers/arxiv_2610_21635/LinearStability.lean) | 1,046 | Delay-independent asymptotic stability, sharpness/non-necessity witnesses, Quadrant I/II/III instability (`\label{thm2}`–`\label{thm5}`), and trajectory trichotomy. |
| [`NonlinearStability.lean`](Papers/arxiv_2610_21635/NonlinearStability.lean) | 474 | Linearization stability for coupled nonlinear delayed maps and local asymptotic stability of $0$ and $(\mu - 1)/\mu$ for the delayed logistic map. |
| [`HomogeneousDynamics.lean`](Papers/arxiv_2610_21635/HomogeneousDynamics.lean) | 1,052 | Convex and $[0, 1]$ invariance, homogeneous plateau endpoints for $\lfloor i/k \rfloor$ and $\lfloor \sqrt{i}/c \rfloor$, stability/cluster transfer, linear power-law scaling, tent map surjectivity, and complementary symmetry. |
| [`../arxiv-2610.21635.lean`](Papers/arxiv_2610_21635/) | 69 | Pure-import root umbrella re-exporting all 5 submodules. |

## Source-to-Lean Correspondence

| Paper Item (`NewPantographRevised2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, delayed maps & causal/pantograph delays (`ll. 76–96`) | `Defs.lean` | `IsCausalDelay`, `propDelay`, `natDivDelay`, `sublinearPropDelay`, `sqrtDivDelay`, `delayMapSeq`, `linearDelaySeq`, `linearDelaySeq_smul` |
| Sec. 2.1, eq. (3) first-order solution (`ll. 98–105`) | `Defs.lean`, `SolutionStructure.lean` | `nonhomogFirstOrderSeq`, `nonhomogFirstOrderSeq_eq` |
| Sec. 2.1, eq. (4) `\label{gsol}` & iterated sum (`ll. 106–113`) | `SolutionStructure.lean` | `linearDelaySeq_eq_sum`, `linearDelaySeq_one_eq_sum`, `linearDelaySeq_one_eq_double_sum` |
| Sec. 2.1, eq. (5) decreasing chains, $P_j(\lambda)$, total degree $n$ (`ll. 114–120`) | `SolutionStructure.lean` | `IsDelayChain`, `maxDelayChainLen`, `delayCoeffPoly`, `delayMvPoly`, `linearDelaySeq_one_eq_poly_sum`, `delayMvPoly_coeff_lam_pow`, `delayMvPoly_totalDegree` |
| Sec. 2.2.1, linear equilibria (`l. 125`) | `Defs.lean` | `IsSeqEquilibrium`, `isSeqEquilibrium_linearDelaySeq_iff`, `forall_isSeqEquilibrium_linearDelaySeq_iff`, `isSeqEquilibrium_linearDelaySeq_iff_eq_zero` |
| Sec. 2.2.1, Theorem 1 (`\label{thm1}`, `ll. 128–141`) | `LinearStability.lean` | `abs_linearDelaySeq_le_init`, `isLyapunovStable_linearDelaySeq_zero_of_abs_add_le_one`, `tendsto_zero_linearDelaySeq_of_abs_add_lt_one`, `isGloballyAsymptoticallyStable_linearDelaySeq_zero`, `isAsymptoticallyStable_linearDelaySeq_zero` |
| Sec. 2.2.1, Note & Fig. `\ref{fig02}` witness (`ll. 143–150, 421`) | `LinearStability.lean` | `not_tendsto_zero_linearDelaySeq_const_zero`, `not_isAsymptoticallyStable_linearDelaySeq_const_zero`, `isGloballyAsymptoticallyStable_propDelay_one_fifth_witness` |
| Sec. 2.2.1, Theorem 2 (`\label{thm2}`, `ll. 153–161`) | `LinearStability.lean` | `init_le_linearDelaySeq_of_nonneg`, `not_isAsymptoticallyStable_linearDelaySeq_zero`, `isLyapunovStable_linearDelaySeq_const_zero_witness` |
| Sec. 2.2.1, Theorem 3 (`\label{thm5}`, `ll. 164–182`) & Quadrant I (`ll. 188, 356`) | `Defs.lean`, `LinearStability.lean` | `strictMono_linearDelaySeq_of_pos`, `tendsto_atTop_linearDelaySeq_of_nonneg_of_tendsto`, `tendsto_atTop_linearDelaySeq_propDelay`, `linearDelaySeq_eq_const_of_add_eq_one`, `quadrantOne_propDelay_trichotomy` |
| Sec. 2.2.1, Theorem 4 (`\label{thm3}`, `ll. 191–219`) | `LinearStability.lean` | `pow_mul_abs_le_linearDelaySeq`, `tendsto_atTop_abs_linearDelaySeq_of_abs_gt`, `isUnstable_linearDelaySeq_zero_of_abs_gt` |
| Sec. 2.2.1, Theorem 5 (`\label{thm4}`, `ll. 223–267`) & Quadrants II–III (`ll. 270–282`) | `LinearStability.lean` | `exists_strictMono_unbounded_subseq_propDelay`, `isUnstable_linearDelaySeq_zero_propDelay`, `isUnstable_linearDelaySeq_zero_quadII_upper`, `isUnstable_linearDelaySeq_zero_quadII_lower`, `isUnstable_linearDelaySeq_zero_quadIII_upper`, `isUnstable_linearDelaySeq_zero_quadIII_lower`, `isUnstable_linearDelaySeq_zero_quadIII_nonpos_propDelay` |
| Sec. 2.2.2, regime trichotomy & $x_0 = 1$ reduction (`ll. 331–337`) | `LinearStability.lean` | `linearDelaySeq_trichotomy`, `tendsto_zero_linearDelaySeq_iff_one`, `bddAbove_abs_linearDelaySeq_iff_one`, `linearDelaySeq_trichotomy_iff_one` |
| Sec. 2.3, nonlinear delayed map (`\label{nleq}`–`\label{sstc}`, `ll. 483–504`) | `Defs.lean`, `NonlinearStability.lean` | `coupledDelaySeq`, `abs_one_sub_mul_add_abs_mul_lt_one_iff`, `coupledDelaySeq_sub_isFixedPt_linearPart`, `isAsymptoticallyStable_coupledDelaySeq_of_linearized_cond`, `isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt` |
| Sec. 2.4, delayed logistic map (`ll. 505–522`) | `NonlinearStability.lean` | `hasDerivAt_logisticMap`, `isFixedPt_logisticMap_iff`, `isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero`, `isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero` |
| Sec. 3, invariant intervals & $\varepsilon \in \{0, 1\}$ (`ll. 529–533, 672`) | `Defs.lean`, `HomogeneousDynamics.lean` | `coupledDelaySeq_zero_eq_iterate`, `coupledDelaySeq_one_succ`, `coupledDelaySeq_mem_of_convex_mapsTo`, `coupledDelaySeq_logisticMap_mem_unitInterval`, `coupledDelaySeq_tentMapFamily_mem_unitInterval`, `coupledDelaySeq_tentMap_mem_unitInterval` |
| Sec. 3, proportional quotient plateaus & stability/cluster preservation (`ll. 536–549, 569, 575, 606–608, 675`) | `HomogeneousDynamics.lean` | `coupledDelaySeq_one_eq_iterate_of_plateau`, `propPlateauEndpoint`, `coupledDelaySeq_one_natDivDelay_eq_iterate`, `range_coupledDelaySeq_one_eq_range_iterate`, `mapClusterPt_coupledDelaySeq_one_iff`, `isAsymptoticallyStable_coupledDelaySeq_one_iff`, `coupledDelaySeq_one_natDivFour_plateau_hundred`, `coupledDelaySeq_one_natDivFour_ten_pow_five` |
| Sec. 3, homogeneous linear power-law scaling (`ll. 550–568`) | `HomogeneousDynamics.lean` | `coupledDelaySeq_mul_one_natDivFour_eq`, `abs_coupledDelaySeq_mul_one_natDivFour_bounds`, `logb_four_two`, `logb_four_four` |
| Sec. 3, sublinear square-root plateaus (`ll. 610–615, 651, 693–695`) | `HomogeneousDynamics.lean` | `sqrtPlateauEndpoint`, `coupledDelaySeq_one_sqrtDivDelay_eq_iterate`, `sqrtPlateauEndpoint_two_{one..five}`, `coupledDelaySeq_one_sqrtDivTwo_{ten_pow_three,ten_pow_five_add,ten_pow_seven,ten_pow_eight}`, `sqrtPlateauEndpoint_four_{one..four}`, `coupledDelaySeq_one_sqrtDivFour_ten_pow_eight` |
| Sec. 3, tent map & complementary symmetry (`ll. 631–632, 666–673`) | `HomogeneousDynamics.lean` | `tentMapFamily_piecewise_on_unitInterval`, `image_tentMap_unitInterval`, `coupledDelaySeq_one_sub_eq_of_symm`, `coupledDelaySeq_logisticMap_one_sub_eq`, `coupledDelaySeq_tentMap_one_sub_eq` |
| Appendix, 52 explicit terms for $h(n) = \lfloor n / m \rfloor$ (`ll. 768–938`) | `SolutionStructure.lean` | `linearDelaySeq_natDivTwo_1`..`13`, `linearDelaySeq_natDivThree_1`..`13`, `linearDelaySeq_natDivFour_1`..`13`, `linearDelaySeq_natDivFive_1`..`13`, `linearDelaySeq_propDelay_inv_natCast` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_21635'
```

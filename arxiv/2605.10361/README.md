# Formalization of arXiv:2605.10361 — *Limit shape of single-source stochastic sandpiles with $p$-topplings on $\mathbb{Z}$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: David Beck-Tiefenbach, Robin Kaiser, and Julia Überbacher, *Limit shape of single-source stochastic sandpiles with $p$-topplings on $\mathbb{Z}$* ([arXiv:2605.10361](https://arxiv.org/abs/2605.10361))
- **Source**: `single-source-paper.tex`
- **Root umbrella**: `Papers/arxiv-2605.10361.lean` (`Papers.arxiv_2605_10361`)
- **`PaperLib` prerequisites authored/extended**:
  - `PaperLib.Probability.CentralLimitTheorem.HallHeyde` (`PaperLib/Probability/CentralLimitTheorem`)
- **Reused library foundations**:
  - `PaperLib.Probability.CentralLimitTheorem.{MartingaleArray,MartingaleDifference,PolyaSlutsky}`
  - `PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime`
  - `TauCeti.Probability.Independence.{DisjointBlocks,InfinitePi}`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Limit shape of single-source stochastic sandpiles with $p$-topplings on $\mathbb{Z}$*
- **Author(s)**: David Beck-Tiefenbach, Robin Kaiser, Julia Überbacher
- **Copyright**: Copyright © 2026 David Beck-Tiefenbach, Robin Kaiser, Julia Überbacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10361v1 (`arXiv:2605.10361v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Diaconis–Fulton Stack Space & Model Observables (`Defs.lean`)**:
   - Models the four-outcome toppling rule `ToppleInstr` (`none | left | right | both`) with exact $p$-toppling weights `topplePMF` / `toppleMeasure` (Section 2, toppling probabilities) and infinite-product measure `sandpileMeasure` on `StackSpace = (ℤ × ℕ) → ToppleInstr`.
   - Formalizes leftmost-unstable stabilization `leftmostUnstable`, `stepFrom`, `sandpileConfig` ($\eta_k^{(n)}$), `sandpileOdom` ($u_k^{(n)}$), stabilization stopping time `stabTime` ($K_n$), `finalConfig` ($\eta_{K_n}^{(n)}$), boundaries `leftBoundary` ($\mathtt{l}_n$) and `rightBoundary` ($\mathtt{r}_n$) (Eq. (BDRY)), `limitShape` ($\mathcal{S}_n = [\mathtt{l}_n, \mathtt{r}_n] \cap \mathbb{Z}$), and both moment observables `centerOfMass` ($M_k^{(n)}$, Eq. (CM)) and `sqCenterOfMass` ($S_k^{(n)}$, Eq. (SCM)).
2. **Deterministic Invariants, Holes & Boundary Moment Formulas (`Invariants.lean`)**:
   - Proves deterministic single-step Abelian commutation `toppleAt_comm`, total mass conservation `sum_sandpileConfig_eq`, support confinement inside `[-n, n]` (`sandpileConfig_eq_zero_of_abs_ge`), odometer bounds `sum_sandpileOdom_le`, and one-step center-of-mass / square-center-of-mass increments.
   - Proves Lemma 3.3 (`holes_of_isStableConfig_sandpileConfig`, `finalConfig_holes`): no two adjacent vacant sites can appear during stabilization and at most one site inside `limitShape n ω` is vacant in `finalConfig n ω`. Extracts the canonical hole coordinate `holeVertex` ($\mathsf{h}_n$) and exact identities `centerOfMass_finalConfig_eq` and `sqCenterOfMass_finalConfig_eq`.
3. **Martingales, Almost-Sure Stabilization & Second-Moment Bounds (`Martingales.lean`)**:
   - Establishes finite-box measurability, the natural path filtration `sandpileFiltration`, stopping-time measurability `isStoppingTime_stabTime`, and distributional Abelian commutation `identDistrib_toppleAt_comm`.
   - Proves martingale property of `centerOfMass` (`martingale_centerOfMass`), almost-sure finiteness `ae_lt_top_stabTime`, Lemma 3.1 (`integral_toReal_stabTime_le`: $\mathbb{E}[K_n] \le n^3 / (2p)$), the conditional squared center-of-mass increment (`condExp_centerOfMass_diff_sq_ae_eq`), Lemma 3.2 (`integral_centerOfMass_finalConfig_sq_le`: $\mathbb{E}[(M_{K_n}^{(n)})^2] \le (1 - p) n^3$), and $L^2$ bounds `integral_hatSqCenterOfMass_final_sq_le` and `integral_centerOfMassQuadVarDev_sq_le`.
4. **Weak Law of Large Numbers & Symmetric Limit Shape (`LimitShape.lean`)**:
   - Proves Proposition 3.1 (`tendstoInMeasure_leftBoundary_div`, `tendstoInMeasure_rightBoundary_div`) and Theorem 1.1 in both `Measure.real` (`tendsto_measureReal_limitShape`) and `ℝ≥0∞` (`tendsto_measure_limitShape`) forms.
5. **Layer 3 Hall–Heyde CLT & Gaussian Boundary Fluctuations (`HallHeyde.lean`, `Fluctuations.lean`)**:
   - Proves the standard Lean axioms optional-quadratic-variation Hall–Heyde martingale CLT (`tendstoInDistribution_martingale_Icc_of_optQuadVar` in `PaperLib.Probability.CentralLimitTheorem.HallHeyde`), dropping the redundant $c_n \uparrow \infty$ assumption, accompanied by standardized Rademacher non-vacuity and max-negligibility sharpness witnesses.
   - Proves Lemma 4.1 (`tendstoInMeasure_sqCenterOfMass_finalConfig_div`, `tendstoInMeasure_stabTime_div`), Lemma 4.2 (`tendstoInMeasure_sum_centerOfMass_diff_sq_div`), Proposition 4.1 (`tendstoInDistribution_centerOfMass_pow_five_div`, `tendstoInDistribution_centerOfMass_finalConfig_div`), Theorem 1.2 (`tendstoInDistribution_leftBoundary_fluct`, `tendstoInDistribution_rightBoundary_fluct`) via metric Slutsky perturbation, and the joint intended-domain non-vacuity witness `exists_nondegenerate_sandpile_witness` at $p = 1/2$, $n = 2$.

## Generalizations & Notes

- **Parameter range**: While the source text states $p \in (0, 1)$, all Diaconis–Fulton distributions, Abelian symmetries, and martingales hold for $0 \le p \le 1$, and all stabilization, limit-shape, weak-law, and Gaussian fluctuation theorems hold for $0 < p \le 1$ (including the degenerate deterministic limit $\mathcal{N}(0, 0) = \delta_0$ at $p = 1$).
- **Harmless source proof-line typos (non-statement)**: In lines 292 and 294 of `single-source-paper.tex`, the sign before $\mathsf{h}_n$ in the algebraic rearrangement is printed as `-` and bounded without absolute value (`\mathsf{h}_n \le n`). Neither affects any theorem statement; `## Formalization Notes` records `None.` and `abs_boundary_fluct_sub_centerOfMass_le` uses $|\mathsf{h}_n| \le n$ directly.

## Source-to-Lean Correspondence

| Paper Item (`single-source-paper.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, Toppling Probabilities, Eq. (BDRY) (lines 68–72, 100–113) | `Defs.lean` | `ToppleInstr`, `topplePMF`, `toppleMeasure`, `sandpileMeasure`, `leftmostUnstable`, `sandpileConfig`, `sandpileOdom`, `stabTime`, `finalConfig`, `leftBoundary`, `rightBoundary`, `limitShape` |
| Sec. 1, Theorem 1.1, Sec. 3, Lines 209–215 | `LimitShape.lean` | `tendsto_measureReal_limitShape`, `tendsto_measure_limitShape` |
| Sec. 1, Theorem 1.2, Sec. 4, Lines 286–300 | `Fluctuations.lean` | `tendstoInDistribution_leftBoundary_fluct`, `tendstoInDistribution_rightBoundary_fluct`, `exists_nondegenerate_sandpile_witness` |
| Sec. 2, Abelian property (lines 113–114) | `Invariants.lean`, `Martingales.lean` | `toppleAt_comm`, `identDistrib_toppleAt_comm` |
| Sec. 2, Theorem 2.1 (Hall–Heyde Martingale CLT, lines 116–129) | `HallHeyde.lean` | `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar`, `ProbabilityTheory.tendstoInDistribution_martingale_Icc_of_optQuadVar`, `ProbabilityTheory.exists_optQuadVar_clt_witness`, `ProbabilityTheory.exists_optQuadVar_not_max_prob_counterexample` |
| Sec. 3, Eq. (CM), Eq. (ST), Eq. (SCM), Line 145 | `Defs.lean`, `Martingales.lean` | `centerOfMass`, `sqCenterOfMass`, `stabTime`, `sandpileFiltration`, `isStoppingTime_stabTime`, `condExp_centerOfMass_succ_ae_eq`, `martingale_centerOfMass`, `ae_lt_top_stabTime` |
| Sec. 3, Lemma 3.1 (lines 147–159) | `Martingales.lean` | `condExp_sqCenterOfMass_succ_ae_eq`, `hatSqCenterOfMass`, `martingale_hatSqCenterOfMass`, `lintegral_stabTime_le`, `integral_toReal_stabTime_le` |
| Sec. 3, Lemma 3.2, conditional squared CM increment (lines 161–178) | `Martingales.lean` | `condExp_centerOfMass_diff_sq_ae_eq`, `condExp_centerOfMass_sq_succ_ae_eq`, `hatSqCenterOfMassSq`, `martingale_hatSqCenterOfMassSq`, `integral_centerOfMass_finalConfig_sq_le` |
| Sec. 3, Lemma 3.3 & exact boundary formulas (lines 180–191, 200–203, 224–226) | `Invariants.lean` | `holes_of_isStableConfig_sandpileConfig`, `finalConfig_holes`, `holeVertex`, `centerOfMass_finalConfig_eq`, `sqCenterOfMass_finalConfig_eq` |
| Sec. 3, Proposition 3.1 (lines 192–208) | `LimitShape.lean` | `tendstoInMeasure_centerOfMass_finalConfig_div_sq`, `tendstoInMeasure_leftBoundary_div`, `tendstoInMeasure_rightBoundary_div` |
| Sec. 4, Lemma 4.1 (lines 219–246) | `Martingales.lean`, `Fluctuations.lean` | `integral_hatSqCenterOfMass_final_sq_le`, `tendstoInMeasure_sqCenterOfMass_finalConfig_div`, `tendstoInMeasure_stabTime_div` |
| Sec. 4, Lemma 4.2 (lines 248–265) | `Martingales.lean`, `Fluctuations.lean` | `centerOfMassQuadVarDev`, `martingale_centerOfMassQuadVarDev`, `integral_centerOfMassQuadVarDev_sq_le`, `tendstoInMeasure_sum_centerOfMass_diff_sq_div` |
| Sec. 4, Proposition 4.1 (lines 267–284) | `Fluctuations.lean` | `tendstoInDistribution_centerOfMass_pow_five_div`, `tendstoInDistribution_centerOfMass_finalConfig_div` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Probability/CentralLimitTheorem/HallHeyde.lean` | 1,015 |
| `Papers/arxiv-2605.10361/Defs.lean` | 517 |
| `Papers/arxiv-2605.10361/Invariants.lean` | 1,491 |
| `Papers/arxiv-2605.10361/Martingales.lean` | 1,497 |
| `Papers/arxiv-2605.10361/LimitShape.lean` | 397 |
| `Papers/arxiv-2605.10361/Fluctuations.lean` | 1,051 |
| `Papers/arxiv-2605.10361.lean` | 85 |
| **Total (`Papers/arxiv-2605.10361*`)** | **5,038** |
| **Total including new Layer 3 `PaperLib` module** | **6,053** |

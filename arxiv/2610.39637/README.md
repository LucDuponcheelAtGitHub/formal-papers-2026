# Solutions to Several Problems on Infinite Sumset Configurations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shisheng Li** and **Yong Su**, *Solutions to several problems on infinite sumset configurations*, `arXiv:2610.39637v1` (https://arxiv.org/abs/2610.39637).

All project declarations reside in `namespace Papers.arxiv_2610_39637` across the Lean modules in `Papers/arxiv_2610_39637/`.

## Formalization Notes

Formalization notes for Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`):

- **Section 10 (Proposition 10.7, Theorem 10.2, Corollary 10.3; `DensityRamseySums.lean`) — external theorem axiom**: Sections 2–9 and 11–14 are proved unconditionally using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 10 relies on a single external `PaperLib` theorem axiom, `PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system` (also recorded in `formalization.yaml` under `status.axioms`), which packages the Kra–Moreira–Richter–Robertson progressive dynamical system existence input cited as Proposition 10.7 in the source paper.
- **Lemma 6.6 (`lem_excess` in `ThresholdLiteralRot.lean`) and Lemma 8.6 (`lem_subadd` in `PolynomialResidueLemmas.lean`) — explicit finiteness/summability guards**: Because Mathlib's real-valued `tsum` assigns `0` to divergent series, `lem_excess` includes the explicit finiteness hypothesis `hfin : {i | 1 ≤ i ∧ 2 ^ i - w i < M}.Finite` (matching the source proof remark) and `lem_subadd` includes `Summable δ` (the divergent case of the upper-density bound is vacuous).

## Source & Attribution

- **Title**: *Solutions to several problems on infinite sumset configurations*
- **Author(s)**: Shisheng Li, Yong Su
- **Copyright**: Copyright © 2026 Shisheng Li, Yong Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.39637 (`arXiv:2610.39637v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, and proofs across Sections 1–14 of `arXiv:2610.39637v1` (resolving problems from the survey of Kra, Moreira, Richter, and Robertson and a question of Kousek and Radić), with no open-conjecture hypotheses assumed anywhere in the formalization. Sections 2–9 and 11–14 use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Section 10 (`DensityRamseySums.lean`) additionally uses the single external `PaperLib` megatheorem axiom `PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system` (matching `formalization.yaml` `status.axioms`).

## Module Map

### Shared Paper Definitions
- `Defs.lean`: positive integers `posNatSet`, prime sets `primeNatSet` and `primeIntSet`, Minkowski `sumset`, harmonic prefix sums and upper/lower harmonic logarithmic densities (`upperHarmonicLogDensity`, `lowerHarmonicLogDensity`), and natural lower Banach density (`lowerBanachDensityNat`).

### Part 1 — Sumsets in Groups
- **Section 2 — Sums of $k$ infinite sets in countable abelian groups (Question 5.14; standard Lean axioms)**:
  - `ThmKBasic.lean`: Følner growth (`lem_folner_grow`), generic points, compact dual group `DualGroup`, Bochner–Herglotz spectral measure `spectralMeasure`, spectral orthogonality, and Wiener's lemma (`lem_wiener_a`–`lem_wiener_d`).
  - `ThmKCube.lean`: dynamical Erdős cubes (`IsErdosCube`) and extraction of $k$-fold sumsets (`lem_cube_sumset`, `lem_cube_sumset_pairwiseDisjoint`).
  - `ThmKHaarDisint.lean`: Kronecker maps, Haar disintegration, and $L^2$ conditional expectations (`lem_kron_a`–`lem_kron_c`).
  - `ThmKRelativeProduct.lean`: parametrized relative product measures $J_t$ over the Kronecker factor (`lem_J_a`–`lem_J_c`).
  - `ThmKFactor.lean`: Kronecker factors of factor systems (`lem_factor_a`–`lem_factor_c`).
  - `ThmKPairsA.lean`, `ThmKPairsB.lean`: van der Corput / weighted $L^2$ ergodicity and generic-pair lifting (`lem_pairs`).
  - `ThmKSupport.lean`: re-basing (`lem_rebase`), graph-measure support (`lem_stab`), phase returns (`lem_phase_a`, `lem_phase_b`), and pointwise support (`lem_PS`, `rem_PS`).
  - `ThmKCriterion.lean`: $m$-dimensional cube data (`IsCubeDatum`) and the cube criterion (`prop_criterion`).
  - `ThmKMain.lean`: inductive cube-datum step (`prop_step`), Furstenberg correspondence (`thm_corr`), main $k$-fold sumset theorem (`thm_k_main`, `thm_k_main_pairwiseDisjoint`, `thm_k_main_finSumset`, `thm_k_nat`), and finite-group sharpness (`rem_finite_sharpness`, `rem_finite_zmod2_counterexample`).
- **Section 3 — Admissible translates for $B \oplus B + t$ in abelian groups (Questions 5.16 and §5.3(a); standard Lean axioms)**:
  - `AdmissibleTranslates.lean`: Charamaras–Mountakis input (`thm_CM`), Ackelsberg's infinite-index counterexample (`thm_Ack`), coset density and pigeonhole lemmas (`lem_density_coset`, `lem_pigeon`, `lem_move_admissibleTranslates`), and characterization of `admissibleTranslates` (`thm_translates`).
  - `AdmissibleExamples.lean`: strict inclusion examples on $\mathbb{Z}$ (`prop_strict_i`, `prop_strict_ii`, `prop_strict`).
- **Section 4 — Cartesian products in $\mathbb{N}^2$ (Question 5.10; standard Lean axioms)**:
  - `FibreDensityN2.lean`: partition criterion (`lem_criterion`), scale-$4^k$ and square-block constructions (`example4kSet`, `exampleBlocksSet`), and negative resolution (`prop_examples_4k`, `prop_examples_blocks`, `thm_q510_4k`, `thm_q510_blocks`, `thm_q510_negative`).
- **Section 5 — Corners in $G^2$ and $G^d$ (Questions 5.23 and §5.4(b); standard Lean axioms)**:
  - `GroupCorners.lean`: left Følner growth (`lem_folnergrow`), literal counterexample in arbitrary countably infinite groups (`thm_q523literal`, `question_5_23_negative`, `question_5_4b_negative`), and two-sided repaired counterexample in $\mathbb{Z}^d$ (`lem_Ztransfer`, `thm_repairA`, `repairA_int_negative`).

### Part 2 — Sumsets in the Integers
- **Section 6 — Unrestricted sums $B + B$ at the lower density threshold $3/4$ (Question §3.2(a); standard Lean axioms)**:
  - `ThresholdLiteralRot.lean`: literal infinitely-often construction (`thm_u32a_a`), parity reduction (`lem_parity`), rotation blocks (`prop_rot`), and discrepancy excess (`lem_excess`).
  - `TwistedDiscrepancy.lean`: rational dyadic perturbations and twisted discrepancy estimates (`lem_TD0`–`lem_TD4`).
  - `ThresholdUniform.lean`: uniform logarithmic discrepancy (`prop_TD`) and full threshold theorem (`thm_u32a_b`, `thm_u32a`, `rem_u32a_ii`, `rem_u32a_iii`).
- **Section 7 — Unrestricted sums $B + B$ and lower Banach density (Kousek–Radić Question 5.2; standard Lean axioms)**:
  - `LowerBanachConstruction.lean`: irrational rotation discrepancy (`lem_rot`) and logarithmic-scale sets (`krSetE`, `krSetA`, `thm_kr_main_a`).
  - `LowerBanachThresholds.lean`: sumset avoidance and exact suprema $1/2$ and $3/4$ (`thm_kr_main`, `cor_kr_main`, `question_5_2_negative`).
- **Section 8 — Ordered polynomial sumsets (Questions §3.3(a), 3.18, 3.13, and §3.3(e); standard Lean axioms)**:
  - `PolynomialResidueLemmas.lean`: integer-valued polynomial algebra (`lem_P`), vanishing density of nonlinear residue images (`lem_Rk`), and subadditive density avoidance (`lem_subadd`).
  - `PolynomialSumsets.lean`: degree-$\le 1$ classification of unavoidable ordered polynomial sumsets (`thm_u33a_pos`, `thm_u33a_neg`, `thm_u33a`, `question_3_3a_iff`, `rem_u33a_scope_i`, `rem_u33a_scope_ii`).
  - `LinearOrderedSumsets.lean`: negative resolution of Questions 3.18, 3.13, and §3.3(e) (`not_question318`, `not_question313`, `prop_u33e`, `not_question33eF1`, `not_question33eF2`, `prop_u33e_F2_sq`).
- **Section 9 — Sumsets of the form $B + mB$ (Questions 3.20, 3.23, and 3.24; standard Lean axioms)**:
  - `MonochromaticDilatedLemmas.lean`, `MonochromaticDilated.lean`: logarithmic floor colorings, Lucas/prime multiplier obstructions, and negative answer to Question 3.20 (`lem_floor`, `lem_asym`, `prop_320A`, `prop_320B`, `lem_nested`, `thm_320A`, `thm_320B`, `cor_320`, `not_question_320`).
  - `LogDensityAvoidance.lean`: block-separated sum-free residue construction with logarithmic density near $1/3$ avoiding all $B + mB + t$ (`lem_sumfree`, `lem_blocksep`, `lem_perblock`, `thm_323`, `not_question_323`, `rem_323_i`).
  - `LogEquidistLemmas.lean`, `LogEquidistKR.lean`, `LogEquidistWeyl.lean`, `LogEquidistDrift.lean`: logarithmic summation (`lem_logsum`), Kousek–Radić failure (`prop_KR`), oscillatory integral Weyl equidistribution (`lem_oscint`), and drifted logarithmic equidistribution counterexample (`thm_324`, `question_3_24_negative`).
- **Section 10 — Sums of blocks from a density Ramsey family (Questions 3.31 and §3.6(a); uses external axiom `PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system`)**:
  - `DensityRamseySums.lean`: Følner and Fatou intersection lemmas (`lem_folner`, `lem_intersect`), progressive dynamical input (`prop_dyn`, via `PaperLib.MeasureTheory.kmrr_exists_folner_progressive_system`), and positive resolution of Questions 3.31 and §3.6(a) (`thm_dR`, `cor_331`, `question_3_31`, `question_3_6a`).
- **Section 11 — Sumsets in $A_x = \{n : \{n^\gamma x\} \le 1/\log n\}$ (Question 4.13; standard Lean axioms)**:
  - `FractionalPowerThick.lean`: sumsets in thick sets (`lem_thick`) and positive integer-exponent regime (`thm_413_b`).
  - `FractionalPowerWindow.lean`, `FractionalPowerMoment.lean`: Taylor/Vandermonde frequency lower bounds (`lem_En`, `lem_freq`), bad-pair second-moment bound (`lem_bad`), and full integer-exponent characterization (`thm_413_a`, `thm_413_iff`, `thm_413`).
- **Section 12 — Sumsets in random sets (Question §4.4(a); standard Lean axioms)**:
  - `RandomSumsetsRigid.lean`: sparse powers-of-$9$ rigid sets (`lem_rigid`, `lem_R`, `cor_R`).
  - `RandomSumsetsFinite.lean`, `RandomSumsetsStrategies.lean`: Borel–Cantelli lemma (`lem_BC`), finite-configuration zero–one threshold (`thm_finite`), and countable $BC$- / $\oplus$-strategy characterizations (`thm_strategy`, `thm_strategy2`, `ex_oplus`).
  - `RandomSumsetsHierarchy.lean`: strict four-level condition hierarchy (`thm_hierarchy`, `ex_tree`, `ex_half`, `ex_rigid`).
  - `RandomSumsetsMonotone.lean`: explicit convergence/divergence criteria for monotone sequences (`thm_monotone`, `ex_gap`).
  - `RandomSumsetsAnalytic.lean`, `RandomSumsetsNonBorel.lean`: $\mathbf{\Sigma}^1_1$-completeness and Borel non-measurability of random sumset events (`thm_nonborel_a`, `thm_nonborel_b`, `thm_nonborel_c`, `thm_nonborel`).
- **Section 13 — Ordered sumsets in the primes with summands in $\mathbb{P} - 1$ (Conjecture 4.5; standard Lean axioms)**:
  - `PrimesOrderedSumsets.lean`: ordered sumsets in shifted primes (`thm_c45`, `conjecture_4_5`, `thm_c45_shifted`).

### Part 3 — Sums and Products
- **Section 14 — Sums and products in $\mathbb{N}$ and $\mathbb{Q}$ (Questions §5.1(a), 5.4, 5.2, and 5.6; standard Lean axioms)**:
  - `BohrBeattyLiouville.lean`: simultaneous sumset and product-set configurations in Bohr sets, irrational Beatty sequences, Liouville level sets, and level sets of completely multiplicative maps into finite abelian groups (`thm_bohr`, `cor_beatty`, `thm_liouville`, `question_5_1a`, `prop_finitegroup`).
  - `LogScaleSumProduct.lean`: aperiodic positive-logarithmic-density set avoiding simultaneous shifted sumsets and product sets (`prop_Aprops`, `lem_shiftphase`, `thm_q54`, `not_question_54`, `rem_q52`).
  - `RationalDoubleFolner.lean`: double Følner sequences in $\mathbb{Q}$ (`IsDoubleFolnerSeqRat`, `exists_isDoubleFolnerSeqRat`, `lem_folner_rat`, `lem_noconf`) and negative resolution of Question 5.6 (`thm_q56`, `not_question_56`, `rem_q56easy`).

## Shared Prerequisite Modules in `PaperLib`

- `PaperLib.Combinatorics.Additive.AbelianFolnerDensity`
- `Papers.arxiv_2610_39637.Prerequisites.Combinatorics.Additive.AsymmetricSumset`
- `Papers.arxiv_2610_39637.Prerequisites.Combinatorics.Additive.RestrictedSumsetTranslate`
- `PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity`
- `PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral`
- `PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor`
- `PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence`
- `PaperLib.Dynamics.Ergodic.ProgressiveCubeMeasure`
- `Papers.arxiv_2610_39637.Prerequisites.NumberTheory.BoundedPrimeGaps.PrimeProducingChain`
- `PaperLib.SetTheory.Descriptive.IllFoundedTree`

## Related formalizations

- **Companion Lean formalization (Shisheng Li, Yong Su)** ([https://github.com/daizisheng/kmrr25](https://github.com/daizisheng/kmrr25)) — Original Lean formalization referenced in arXiv:2610.39637; this Lean 4 package is an independent AI-generated formalization from the paper.

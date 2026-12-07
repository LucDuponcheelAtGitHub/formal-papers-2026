# Formalization of arXiv:2610.38135v1 — *Exponential decay of threshold correlations for symmetric periodic functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Exponential decay of threshold correlations for symmetric periodic functions*
- **Authors**: Christina Giannitsi, José Madrid
- **Copyright**: Copyright © 2026 Christina Giannitsi and José Madrid (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` file)
- **Source**: [`https://arxiv.org/abs/2610.38135`](https://arxiv.org/abs/2610.38135) (`arXiv:2610.38135v1`, `math.CA`, submitted 2026-10-28; source file `Exponential_decay_of_threshold_correlations_-_arxiv_version.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_2610_38135/` and `Papers/arxiv_2610_38135.lean`), together with `README.md`, is an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external-pillar axioms.
- **Library dependencies**: `Mathlib`, `TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus` (`UnitAddCircle = ℝ / ℤ` and `UnitAddTorus (Fin d)` with normalized Haar measure), and `PaperLib.MeasureTheory.Integral.PeriodicAveraging` (Fejér weak-$L^1_{\mathrm{loc}}(\mathbb{R})$ averaging for oscillating $1$-periodic functions).
- **Umbrella module**: `Papers/arxiv_2610_38135.lean` (`Papers.arxiv_2610_38135`).
- **Scope notes**:
  - Covers every definition, lemma, proposition, theorem, remark, and wave example in Sections 1–6 of `arXiv:2610.38135v1`.
  - **Open Question 6.2** (asking whether $F_\alpha(n) \le C_\alpha \rho_\alpha^n$ holds without a polynomial factor when $\rho_\alpha^{-1} \in \mathbb{N}$) is an open mathematical problem posed by the authors rather than a proved result, and is therefore outside the proved theorems of the formalization. Likewise, the concluding prose remark in Section 6 noting that the general exponential rate for $\rho_\alpha^{-1} \notin \mathbb{N}$ is bounded in $[\rho_\alpha, \lfloor \rho_\alpha^{-1} \rfloor^{-1}]$ without an exact formula is expository commentary.
  - Routine mathematical domain conditions left tacit in the preprint — specifically $c > 0$ for the hyperbolic-tangent wave in Table 1 and $d \ge 1$ for the cyclic multiplier sets $D_d$ — are stated explicitly in the Lean signatures.

## Mathematical Overview

1. **Antipodal waves, threshold correlations, and wave examples (`Defs.lean`)**:
   - Defines the unit-torus triangle wave $\tau(t) = 1 - 4\|t\|_{\mathbb{T}}$ (`Papers.arxiv_2610_38135.triangleWave`, `Papers.arxiv_2610_38135.triangleWaveReal`), antipodal scales `Papers.arxiv_2610_38135.IsAntipodalScale`, and antipodal waves $f = \phi \circ \tau$ (`Papers.arxiv_2610_38135.IsAntipodalWave`, Definition 1.1).
   - Proves the six-property intrinsic characterization (`Papers.arxiv_2610_38135.isAntipodalWave_iff`, `Papers.arxiv_2610_38135.isAntipodalWave_iff'`, Proposition 1.4) together with uniqueness of the scale representation on $[-1, 1]$ and canonical descent `Papers.arxiv_2610_38135.torusEval` to `UnitAddCircle`.
   - Defines the unique threshold radius $\rho_\alpha \in (0, 1/4]$ (`Papers.arxiv_2610_38135.thresholdRadius`), positive/negative/combined threshold sets (`Papers.arxiv_2610_38135.posThresholdSet`, `Papers.arxiv_2610_38135.negThresholdSet`, `Papers.arxiv_2610_38135.thresholdSet`), correlation proportions $P_\alpha(A)$ (`Papers.arxiv_2610_38135.thresholdProb`), and extremal probabilities $F_\alpha(n)$ (`Papers.arxiv_2610_38135.minThresholdProb`).
   - Instantiates all four Table 1 wave families — triangle, cosine, cubic smoothstep, and hyperbolic-tangent ($c > 0$) — with their explicit threshold-radius formulas, defines $\alpha$-isolating frequency sets (`Papers.arxiv_2610_38135.IsIsolating`, Definition 4.1), and proves odd-frequency half-turn symmetry (`Papers.arxiv_2610_38135.negThresholdSet_eq_vadd_half_of_forall_odd`, `Papers.arxiv_2610_38135.volume_posThresholdSet_eq_negThresholdSet_of_forall_odd`, Remark 4.3).
2. **Cyclic covering and torus cube packing (`CyclicCover.lean`)**:
   - Defines the cyclic moduli $q_d$ (`Papers.arxiv_2610_38135.cyclicModulusNat`, `Papers.arxiv_2610_38135.cyclicModulus`, `Papers.arxiv_2610_38135.cyclicModulusReal`) and multiplier sets $D_d$ (`Papers.arxiv_2610_38135.cyclicMultipliersNat`, `Papers.arxiv_2610_38135.cyclicMultipliers`).
   - Proves the inductive slice-integration cube-packing bound on $\mathbb{T}^d$ (Lemma 2.1, `Papers.arxiv_2610_38135.card_le_cyclicModulus_of_pairwise_disjoint_interior`) and the full optimal strict cyclic covering theorem (Theorem 1.3, `Papers.arxiv_2610_38135.main_cover`), along with the discrete boundary-gap inequality `Papers.arxiv_2610_38135.thresholdRadius_add_div_le_norm`.
3. **Universal exponential lower bound (`LowerBound.lean`)**:
   - Formalizes finite unions of open arcs on $\mathbb{T}$ (`Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs`) and proves the 1D torus difference-set inequality $m(E - E) \ge \min(1, 2m(E))$ (`Papers.arxiv_2610_38135.IsFiniteUnionOpenArcs.measureReal_sub_self_ge_min`).
   - Combines Fubini averaging over translates of antipodal open boxes $(0, \rho_\alpha)^n$ and $(1/2, 1/2 + \rho_\alpha)^n$ in $\mathbb{T}^n$ with the difference-set inequality to prove $P_\alpha(A) \ge 4\rho_\alpha^n$ and $F_\alpha(n) \ge 4\rho_\alpha^n$ (Proposition 3.1 and the lower-bound inequality in Theorem 1.2).
   - Separately establishes the generalized bound for arbitrary nonempty tuples and lists of nonzero integer frequencies with repetitions (Remark 3.2, `Papers.arxiv_2610_38135.volume_real_zsmul_threshold_ge`, `Papers.arxiv_2610_38135.volume_real_list_zsmul_threshold_ge`).
4. **Seed triple and non-integer reciprocal upper bound (`NonIntegerUpper.lean`)**:
   - Proves that the seed triple $\{1, 2, 3\}$ and every contiguous block $\{1, \dots, N\}$ ($N \ge 3$) are $\alpha$-isolating (`Papers.arxiv_2610_38135.isIsolating_one_two_three`, `Papers.arxiv_2610_38135.isIsolating_Icc`).
   - When $\rho_\alpha^{-1} \notin \mathbb{N}$, iterates the dilation step $B \mapsto \{1\} \cup \lfloor \rho_\alpha^{-1} \rfloor B$ (`Papers.arxiv_2610_38135.nonIntIsolatingSeq`) from `Papers.arxiv_2610_38135.nonIntSeedSet` to obtain $F_\alpha(n) \le C_\alpha \lfloor \rho_\alpha^{-1} \rfloor^{-n}$ for all $n \ge 1$ (Proposition 4.4).
5. **Integer reciprocal upper bound (`IntegerUpper.lean`)**:
   - Proves that the cyclic-covering step $B \mapsto D_d \cup q_d B$ ($q_{d-1} \le \max B$) preserves $\alpha$-isolation (`Papers.arxiv_2610_38135.isIsolating_cyclicMultipliers_union_image_mul`) and satisfies the exact step-loss identity `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_mul_thresholdProb_step`.
   - Builds the maximal iterative sequence `Papers.arxiv_2610_38135.intMaxSeq` ($B_j$) with maximal step `Papers.arxiv_2610_38135.intMaxStep` ($d_j$), establishes doubly exponential growth of $\max B_j$, $2L_j < L_{j+1} < 2L_j + 1$, $L_j < d_j$, and the finite step-loss product formula, and interpolates to prove $F_\alpha(n) \le C_\alpha n^{\log_2((1-\rho_\alpha)/(1-2\rho_\alpha))} \rho_\alpha^n$ (Proposition 4.2).
6. **Submultiplicativity and exponential decay rate (`Submultiplicative.lean`)**:
   - Proves asymptotic independence $m(E \cap \{t \in \mathbb{T} : K t \in F\}) \to m(E)m(F)$ as $K \to \infty$ (`Papers.arxiv_2610_38135.tendsto_measureReal_inter_preimage_nsmul`) via Fejér weak-$L^1_{\mathrm{loc}}$ averaging.
   - Deduces submultiplicativity $F_\alpha(n + m) \le F_\alpha(n) F_\alpha(m)$ (`Papers.arxiv_2610_38135.minThresholdProb_add_le`) and convergence of $F_\alpha(n)^{1/n}$ to `Papers.arxiv_2610_38135.thresholdDecayRate` (Proposition 5.1).
7. **Main theorem assembly and polynomial loss analysis (`MainResults.lean`, `Papers/arxiv_2610_38135.lean`)**:
   - Combines the lower bound, integer and non-integer reciprocal upper bounds, and submultiplicative convergence to prove Theorem 1.2 (parts (i) and (ii)) and the cosine sign-correlation rate $\lim_{n \to \infty} F_0(n)^{1/n} = 1/4$.
   - Formalizes Section 6: Proposition 6.1 giving the sharp two-sided asymptotic order $P_\alpha(B_j) \simeq |B_j|^{\log_2((1-\rho_\alpha)/(1-2\rho_\alpha))} \rho_\alpha^{|B_j|}$ along the maximal sequence, together with the cyclic-covering ratio limit $\lim_{d \to \infty} q_d \rho_\alpha^d = (1 - 2\rho_\alpha)/(1 - \rho_\alpha) < 1$.

## Source-to-Module Mapping

| Paper Item (`Exponential_decay_of_threshold_correlations_-_arxiv_version.tex`) | Lean Module | Key Declarations / Role |
|:--- |:--- |:--- |
| Sec. 1.1, $\tau$ & Def. 1.1 (lines 90–98) | `Defs.lean` | `triangleWave`, `triangleWaveReal`, `IsAntipodalScale`, `IsAntipodalWave` |
| Sec. 1.1–1.2, $\rho_\alpha$, $S_\alpha^\pm$, $S_\alpha$, $P_\alpha$, $F_\alpha$ (lines 100–111, 251–258) | `Defs.lean` | `thresholdRadius`, `posThresholdSet`, `negThresholdSet`, `thresholdSet`, `thresholdProb`, `freqSets`, `minThresholdProb` |
| Sec. 1.1, Prop. 1.4 (lines 176–193) | `Defs.lean` | `isAntipodalWave_iff`, `isAntipodalWave_iff'`, `eq_scale_of_isAntipodalWave`, `scale_eqOn_Icc` |
| Sec. 1.1, Table 1 (lines 196–229) | `Defs.lean` | `isAntipodalWave_triangleWaveReal`, `thresholdRadius_triangleWaveReal`, `cosineWave`, `thresholdRadius_cosineWave`, `cubicSmoothstepWave`, `thresholdRadius_cubicSmoothstepWave`, `tanhWave`, `thresholdRadius_tanhWave` |
| Sec. 1.1, Thm. 1.2 (lines 113–145) & cosine rate (lines 232–244) | `MainResults.lean` | `main_theorem`, `main_theorem_integer_part`, `main_theorem_noninteger_part`, `thresholdRadius_le_thresholdDecayRate`, `thresholdDecayRate_eq_thresholdRadius_of_inv_eq_natCast`, `thresholdDecayRate_le_inv_floor_of_inv_not_natCast`, `thresholdDecayRate_cosineWave_cos_div`, `thresholdDecayRate_cosineWave_zero`, `tendsto_minThresholdProb_cosineWave_zero_rpow`, `minThresholdProb_cosineWave_zero_eq_four_rpow` |
| Sec. 1.1 & Sec. 2, Thm. 1.3 (lines 151–174, 295–358) | `CyclicCover.lean` | `cyclicModulusNat`, `cyclicModulus`, `cyclicModulusReal`, `cyclicMultipliers`, `exists_mem_cyclicMultipliers`, `le_cyclicModulus_of_strict_cover`, `main_cover` |
| Sec. 2, Lemma 2.1 (lines 285–293) | `CyclicCover.lean` | `torusClosedCube`, `torusOpenCube`, `interior_torusClosedCube`, `card_le_cyclicModulus_of_pairwise_disjoint_interior`, `finset_card_le_cyclicModulus_of_pairwiseDisjoint_interior` |
| Sec. 3, Prop. 3.1 (lines 364–420) | `LowerBound.lean` | `IsFiniteUnionOpenArcs`, `IsFiniteUnionOpenArcs.measureReal_sub_self_ge_min`, `four_mul_thresholdRadius_pow_le_thresholdProb`, `four_mul_thresholdRadius_pow_le_minThresholdProb` |
| Sec. 3, Remark 3.2 (lines 422–424) | `LowerBound.lean` | `volume_real_zsmul_threshold_ge`, `volume_real_list_zsmul_threshold_ge` |
| Sec. 4, Def. 4.1 ($\alpha$-isolating, lines 432–440) | `Defs.lean` | `IsIsolating`, `thresholdProb_of_isIsolating` |
| Sec. 4, Remark 4.3 (lines 537–549) | `Defs.lean` | `negThresholdSet_eq_vadd_half_of_forall_odd`, `volume_posThresholdSet_eq_negThresholdSet_of_forall_odd` |
| Sec. 4, Prop. 4.2 seed $\{1, 2, 3\}$ (line 453) | `NonIntegerUpper.lean` | `posThresholdSet_one_two_three_eq`, `negThresholdSet_one_two_three_eq_empty`, `isIsolating_one_two_three`, `thresholdProb_one_two_three` |
| Sec. 4, Prop. 4.2 (lines 442–535) | `IntegerUpper.lean` | `isIsolating_cyclicMultipliers_union_image_mul`, `intMaxSeq`, `intMaxStep`, `isIsolating_intMaxSeq`, `exists_isIsolating_card_eq`, `exists_minThresholdProb_le_of_inv_eq_natCast`, `exists_minThresholdProb_cosineWave_zero_le` |
| Sec. 4, Prop. 4.4 (lines 551–629) | `NonIntegerUpper.lean` | `isIsolating_Icc`, `nonIntSeedMax`, `nonIntSeedSet`, `isIsolating_insert_one_image_mul`, `nonIntIsolatingSeq`, `exists_minThresholdProb_le_of_inv_not_natCast`, `exists_minThresholdProb_triangleWaveReal_two_fifths_le` |
| Sec. 5, Prop. 5.1 (lines 633–693) | `Submultiplicative.lean` | `tendsto_measureReal_inter_preimage_nsmul`, `tendsto_thresholdProb_union_image_mul`, `minThresholdProb_add_le`, `submultiplicative_minThresholdProb`, `thresholdDecayRate`, `tendsto_minThresholdProb_rpow`, `exists_tendsto_minThresholdProb_rpow` |
| Sec. 6, Prop. 6.1 (lines 705–758) & cyclic-cover ratio limit (lines 766–770) | `IntegerUpper.lean`, `MainResults.lean` | `thresholdRadius_inv_pow_mul_thresholdProb_intMaxSeq`, `thresholdProb_intMaxSeq_asymp`, `isTheta_thresholdProb_intMaxSeq`, `thresholdRadius_ratio_lt_one`, `tendsto_cyclicModulus_mul_thresholdRadius_pow`, `not_tendsto_mul_thresholdRadius_pow_one_of_strict_cover`, `not_tendsto_cyclicModulus_mul_thresholdRadius_pow_one` |
| Sec. 6, Question 6.2 (lines 762–764) | — | Open mathematical question; not formalized as a proved theorem |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2610_38135/Defs.lean` | Triangle wave, antipodal waves, intrinsic characterization, threshold radii/sets/probabilities, Table 1 examples, $\alpha$-isolating sets, odd-frequency symmetry |
| `Papers/arxiv_2610_38135/CyclicCover.lean` | Cyclic moduli $q_d$, multiplier sets $D_d$, torus cube packing, optimal strict cyclic covering theorem |
| `Papers/arxiv_2610_38135/LowerBound.lean` | Finite unions of open arcs, 1D torus difference-set bound, Fubini antipodal-box averaging, universal lower bound $4\rho_\alpha^n$ |
| `Papers/arxiv_2610_38135/NonIntegerUpper.lean` | Seed $\{1, 2, 3\}$ isolation, contiguous blocks $\{1, \dots, N\}$, non-integer reciprocal dilation bound $\lfloor \rho_\alpha^{-1} \rfloor^{-n}$ |
| `Papers/arxiv_2610_38135/IntegerUpper.lean` | Iterative cyclic-covering step, maximal sequence $B_j$, exact step-loss product, integer-reciprocal polynomial-times-exponential upper bound |
| `Papers/arxiv_2610_38135/Submultiplicative.lean` | Torus dilation mixing, submultiplicativity $F_\alpha(n + m) \le F_\alpha(n) F_\alpha(m)$, Fekete limit $\lim_{n\to\infty} F_\alpha(n)^{1/n}$ |
| `Papers/arxiv_2610_38135/MainResults.lean` | Top-level assembly of the main threshold-correlation theorem, cosine specialization, Section 6 asymptotic loss equivalence, and covering-ratio limit |
| `Papers/arxiv_2610_38135.lean` | Umbrella module re-exporting all submodules under `Papers/arxiv_2610_38135/` |

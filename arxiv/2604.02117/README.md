# Formalization of *The Bures metric and the quantum metric on the density space of a C\*-algebra: the non-unital case*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and minor typographical slips encountered in `arXiv:2604.02117v2` (`main2.tex`) during formalization in Lean 4 under standard Lean axioms.

### 1. Range of the Minimal Unitization Embedding into $C(\overline{X}, \mathcal{A})$

- **Source location**: `main2.tex`, proof of Proposition 4.5 (lines 993–1000) and opening of Section 4.1 (lines 1139–1152).
- **Compiled statement**: The preprint states that $(f, \alpha) \mapsto f_\infty + \alpha 1_{C(\overline{X}, \mathcal{A})}$ defines a $*$-isomorphism from the minimal unitization $C_0(X, \mathcal{A})^{+1}$ onto $C(\overline{X}, \mathcal{A})$ (and similarly writes $C(\overline{\mathbb{N}}, M_N(\mathbb{C})) = I_\infty \oplus \mathbb{C} 1_{C(\overline{\mathbb{N}}, M_N(\mathbb{C}))}$).
- **Discrepancy and counterexample**: When $\mathcal{A}$ is unital with $\dim_{\mathbb{C}} \mathcal{A} \ge 2$, the canonical isometric unital $*$-homomorphism `unitizationToOnePoint` has image
  $$\{g \in C(\overline{X}, \mathcal{A}) : g(\infty) \in \mathbb{C} 1_{\mathcal{A}}\}$$
  (`range_unitizationToOnePoint` in `OnePointUnitization.lean`, and `mem_range_unitizationToOnePoint_nat_iff` in `QuantizedIntervalCondExp.lean`). In particular, for $X = \mathbb{N}$ and $\mathcal{A} = M_2(\mathbb{C})$, the constant map $g(x) = \mathrm{diag}(1, 0)$ does not take a scalar multiple of $I_2$ at $\infty$ and lies outside the image of `unitizationToOnePoint ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)`, formalized in `not_surjective_unitizationToOnePoint_matrixTwo` (`OnePointUnitization.lean`).
- **Resolution**: Pulling back the extended Lip-seminorm on $C(\overline{X}, \mathcal{A})$ along the isometric embedding `unitizationToOnePoint` via `comapLip` (`isUnitalCompactQuantumMetricSpace_comapLip` in `OnePointUnitization.lean`) equips $C_0(X, \mathcal{A})^{+1}$ with the exact pullback compact quantum metric structure needed for Proposition 4.5 (`isQuantumLipschitzTriple_continuousAF` in `AFQuantumMetric.lean`) and Section 4.1 (`isQuantumLipschitzTriple_quantized` in `QuantizedIntervalCondExp.lean`).

### 2. Stage $n = 0$ of Proposition 4.13

- **Source location**: `main2.tex`, Proposition 4.13 (lines 1202–1206).
- **Compiled statement**: For each $n \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$ and $f \in C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$,
  $$E_n^N(f) = \bigl(E_n(f_{j,k})\bigr)_{j,k \in \{1, 2, \dots, N\}}.$$
- **Discrepancy and counterexample**: At $n = 0$, $C_0^N = \mathbb{C} 1_{C(\overline{\mathbb{N}}, M_N(\mathbb{C}))}$ consists of scalar-valued constant functions, so $E_0^N(f) = \omega^N(f) I_N$, whereas the matrix $(E_0(f_{j,k}))_{j,k} = (\omega(f_{j,k}))_{j,k}$ need not be a scalar multiple of $I_N$ when $N \ge 2$. Specifically, for any $N \ge 2$ and the constant function $f(x) = \mathrm{diag}(1, 0, \dots, 0)$, $(E_0^N(f))_{0,0}(0) = \frac{1}{N} \neq 1 = E_0(f_{0,0})(0)$, formalized in `not_quantizedCondExp_zero_entry_eq_of_two_le` (`QuantizedIntervalMetric.lean`).
- **Resolution**: The entrywise conditional expectation identity holds for all $n \ge 1$ (`quantizedMatrixEntry_quantizedCondExp_succ`, and also at $n = 0$ when $N = 1$ via `quantizedMatrixEntry_quantizedCondExp_zero_one` in `QuantizedIntervalMetric.lean`). Moreover, the seminorm inequality $L_\beta(f_{j,k}) \le L_\beta^N(f)$ holds unconditionally for all $n \ge 0$ (`quantizedScalarAmbientLipSeminorm_entry_le` and `quantizedScalarLipSeminorm_inr_entry_le` in `QuantizedIntervalMetric.lean`), because $E_0 = E_1$ (`quantizedScalarCondExp_zero_eq_one`) and $\beta(0) = \beta(1)$, so $\|f_{j,k} - E_0(f_{j,k})\|_\infty = \|f_{j,k} - E_1(f_{j,k})\|_\infty \le \|f - E_1^N(f)\|_\infty$.

### 3. Minor Typographical Notes

The following typographical slips in `arXiv:2604.02117v2` do not affect any theorem statements:

- `main2.tex` line 589 (proof of Theorem 3.9): writes $d_1^\tau(x_n, x) \le 2\sqrt{1 - F_\tau(x_n, x)}$, omitting the exponent $2$ on $F_\tau(x_n, x)$ from the Fuchs–van de Graaf inequality at line 562; both $2\sqrt{1 - F_\tau(x_n, x)^2}$ and $2\sqrt{2}\sqrt{1 - F_\tau(x_n, x)}$ tend to $0$ as $F_\tau(x_n, x) \to 1$ (`fuchs_van_de_graaf_bures` and `buresTopology_eq_l1Topology` in `BuresMetric.lean`).
- `main2.tex` line 687 (proof of Proposition 3.13): writes $\tau(a(x))$ for $\rho(a(x))$ inside the integral defining $\tau(a) = \int_X \rho(a(x))\,d\mu(x)$ (`integralTrace` in `BuresExamples.lean`).
- `main2.tex` line 877 (Example 3.19): writes $(f_n)_{n\in\mathbb{N}}$ for $(a_n)_{n\in\mathbb{N}}$ and $D_\lambda(C_0(\mathbb{N}))$ for $D_\omega(C_0(\mathbb{N}))$ (`dyadicBasisSeq_not_totallyBounded_not_compact` in `ConcreteBuresExamples.lean`).
- `main2.tex` line 1191 (definition of $L_\beta^N$): writes $f \in C(\overline{\mathbb{N}})$ for $f \in C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$ (`quantizedAmbientLipSeminorm` in `QuantizedIntervalCondExp.lean`).
- `main2.tex` line 1241 (proof of Proposition 4.13): writes $L_\beta(f) \le L_\beta^N(f)$ for $L_\beta(f_{j,k}) \le L_\beta^N(f)$ (`quantizedScalarAmbientLipSeminorm_entry_le` in `QuantizedIntervalMetric.lean`).
- `main2.tex` line 1269 (proof of Lemma 4.14): writes $\frac{1}{2^n}$ for $\frac{1}{2^m}$ inside the summation over $m \in \mathbb{N}$ (`densityFunctional_quantizedDiracSeq_apply` in `QuantizedIntervalMetric.lean`).

## Source & Attribution

- **Title**: *The Bures metric and the quantum metric on the density space of a C\*-algebra: the non-unital case*
- **Author(s)**: Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham, Nicole Wu, Adam M. Yassine
- **Copyright**: Copyright © 2026 Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham, Nicole Wu, Adam M. Yassine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02117 (`arXiv:2604.02117v2`); arXiv `math.OA`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 (`v4.36.0`) formalization of `arXiv:2604.02117v2` (`main2.tex`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry` placeholders. All declarations reside inside `namespace Papers.arxiv_2604_02117` and are exported through [`Papers/arxiv_2604_02117.lean`](Papers/arxiv_2604_02117/).

All cited external theorems used in the paper—including Farenick–Rahaman (2017) on the trace $L^1$-norm, fidelity, Fuchs–van de Graaf inequalities, and unital Bures metric; Davidson on units in finite-dimensional C\*-algebras; Aguilar–Behera–Omland–Wu (2025) on compactness of finite-dimensional unital Bures density spaces; Ozawa (2005) on norm-boundedness of state-centered self-adjoint Lipschitz unit balls; Aguilar–Latrémolière (2015) on AF compact quantum metric spaces; Aguilar (2019) on inductive limits of quantum metric spaces; and Aguilar–von Bornemann Hjelmborg–Latrémolière on the scalar quantized interval—are proved from first principles under standard Lean axioms.

Two statement discrepancies in the compiled preprint (`arXiv:2604.02117v2`)—the non-surjectivity of the minimal unitization embedding $C_0(X, \mathcal{A})^{+1} \to C(\overline{X}, \mathcal{A})$ when $\dim_{\mathbb{C}} \mathcal{A} \ge 2$, and the $n = 0, N \ge 2$ case of the amplified conditional expectation identity—are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

1. [`UnitizationTrace.lean`](Papers/arxiv_2604_02117/UnitizationTrace.lean): Non-unitality predicate `IsNonUnital`, faithful traces, the unitized positive linear functional `unitizePCLM` (Definition 2.2), `unitization_abs_inr` (Lemma 3.4), faithfulness of `unitizePCLM` (Proposition 3.6), `densitySpace` (Definition 3.2), and the injective density-to-state map `densityFunctional` (Proposition 4.1).
2. [`QuantumMetricBase.lean`](Papers/arxiv_2604_02117/QuantumMetricBase.lean): Lipschitz pairs (Definition 2.3), unital compact quantum metric spaces (Definition 2.4), unitization restriction/extension of extended Lip-seminorms, non-unital Monge–Kantorovich self-adjoint reduction, approximate-unit subalgebras, Lipschitz triples (Definition 2.5), quantum Lipschitz triples (Definition 4.4), quantum locally compact metric spaces (Theorem 4.6), Ozawa–Rieffel norm bounds, and infinite-dimensional domain strictness.
3. [`UnitalBures.lean`](Papers/arxiv_2604_02117/UnitalBures.lean): Trace $L^1$-norm (`l1Norm`), fidelity (`fidelity`), Bures distance (`buresDist`), unital $L^1$-norm and Bures metric axioms, Fuchs–van de Graaf inequalities, existence of a unit in finite-dimensional C\*-algebras, and compactness of finite-dimensional unital Bures density spaces.
4. [`BuresMetric.lean`](Papers/arxiv_2604_02117/BuresMetric.lean): Unitization invariance (Lemma 3.5), the Bures metric on density spaces of general C\*-algebras (Theorem 3.7), the trace $L^1$-norm topology (Theorem-Definition 3.8), Fuchs–van de Graaf homeomorphism (Theorem 3.9), C\*-norm vs. Bures topology comparison (Theorem 3.11), $*$-invariance of $\|\cdot\|_{\tau,1}$ (Proposition 3.15), the Heine–Borel theorem for Bures density spaces (Theorem 3.16), and non-compactness for non-unital C\*-algebras (Corollary 3.17).
5. [`BuresExamples.lean`](Papers/arxiv_2604_02117/BuresExamples.lean): Pointwise continuous functional calculus on $C_0(X, \mathcal{A})$, faithful integral traces `integralTrace` (Proposition 3.13), Hellinger distance formula (Remark 3.3), scalar lifts `scalarLift` (Examples 3.14 and 3.20), and a general criterion for non-total-boundedness and non-compactness from pairwise Bures distance $1$.
6. [`ConcreteBuresExamples.lean`](Papers/arxiv_2604_02117/ConcreteBuresExamples.lean): Explicit Bures vs. C\*-norm convergence counterexamples on $C_0((0, 1])$ and $C_0((0, 1], M_N(\mathbb{C}))$ (Examples 3.12 and 3.14), piecewise-linear tent sequences on $(0, 1]$ and $[0, 1]$ (Example 3.18), dyadic basis sequences on $\mathbb{N}$ and $\overline{\mathbb{N}}$ (Example 3.19), and their noncommutative matrix lifts (Example 3.20).
7. [`QuantumDensityMetric.lean`](Papers/arxiv_2604_02117/QuantumDensityMetric.lean): The quantum metric $d_L^\tau$ on `densitySpace τ` (Definition 4.2), finiteness and total boundedness for quantum Lipschitz triples (Theorem 4.9), C\*-norm Lipschitz and topology comparison (Theorem 4.10), and the unital counterpart (Remark 4.11).
8. [`QuantumMetricExamples.lean`](Papers/arxiv_2604_02117/QuantumMetricExamples.lean): Infinite Monge–Kantorovich distance on $C_0(\mathbb{R})$ (Example 4.3), the commutative quantum locally compact metric space $(C_0(\mathbb{R}), L_{d_{\mathbb{R}}}, C_0(\mathbb{R}))$ failing to be a quantum Lipschitz triple (Example 4.7), and metrizability vs. non-extension of the Euclidean metric on $\overline{\mathbb{R}}$ (discussion after Proposition 4.5, lines 1009–1014).
9. [`CompactOperatorExample.lean`](Papers/arxiv_2604_02117/CompactOperatorExample.lean): The noncommutative quantum locally compact metric space $(\mathcal{K}(\ell^2(\mathbb{N})), L, \mathcal{D})$ failing to be a quantum Lipschitz triple (Example 4.8), together with the proof that $\mathcal{K}(\ell^2(\mathbb{N}))$ admits no faithful trace.
10. [`OnePointUnitization.lean`](Papers/arxiv_2604_02117/OnePointUnitization.lean): Isometric $*$-embeddings `zeroAtInftyToOnePoint` and `unitizationToOnePoint` from $C_0(X, \mathcal{A})$ and $C_0(X, \mathcal{A})^{+1}$ into $C(\overline{X}, \mathcal{A})$, range characterization `range_unitizationToOnePoint`, counterexample `not_surjective_unitizationToOnePoint_matrixTwo` for $M_2(\mathbb{C})$, approximate unit in $C_0(X, \mathbb{C} 1_{\mathcal{A}})$, and pullback extended Lip-seminorms `comapLip`.
11. [`AFQuantumMetric.lean`](Papers/arxiv_2604_02117/AFQuantumMetric.lean): Conditional expectations `afCondExp` onto finite-dimensional C\*-subalgebras, AF compact quantum metric spaces (`afExtendedLipSeminorm`), continuous-field AF quantum Lipschitz triples $(C_0(X, \mathcal{A}), L, C_0(X, \mathbb{C} 1_{\mathcal{A}}))$ (Proposition 4.5), and the homeomorphisms $\overline{(0, 1]} \simeq_t [0, 1]$ and $\overline{\mathbb{N}} \simeq_t \{0\} \cup \{1/n : n \ge 1\}$.
12. [`QuantizedInterval.lean`](Papers/arxiv_2604_02117/QuantizedInterval.lean): Non-unitality of $C_0(\mathbb{N}, \mathcal{A})$, matrix-entry extraction maps, normalized matrix trace $\frac{1}{N}\mathrm{Tr}$, and faithful dyadic tracial states $\omega^N$ on $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$ and $C_0(\mathbb{N}, M_N(\mathbb{C}))$ (plus scalar $N = 1$ counterparts).
13. [`QuantizedIntervalCondExp.lean`](Papers/arxiv_2604_02117/QuantizedIntervalCondExp.lean): Ideal at infinity `quantizedIdealInfty`, finite-dimensional AF filtrations `quantizedFiltration` ($C_n^N$), explicit dyadic conditional expectations `quantizedCondExp` ($E_n^N$), extended Lip-seminorms $L_\beta^N$, quantum Lipschitz triple structure, and total boundedness of $(D_{\omega^N}(C_0(\mathbb{N}, M_N(\mathbb{C}))), d_{L_\beta^N}^{\omega^N})$ (Proposition 4.12).
14. [`QuantizedIntervalMetric.lean`](Papers/arxiv_2604_02117/QuantizedIntervalMetric.lean): Entrywise conditional expectation compatibility and seminorm bound $L_\beta(f_{j,k}) \le L_\beta^N(f)$ (Proposition 4.13), the Dirac density sequence $(a_n^N)$ (Lemma 4.14), quantum metric Cauchy bound (Lemma 4.15), non-uniform equivalence with the Bures metric (Theorem 4.16) and C\*-norm metric (Theorem 4.17), pointwise convergence from quantum metric convergence (Proposition 4.18), and non-compactness of $(D_{\omega^N}(C_0(\mathbb{N}, M_N(\mathbb{C}))), d_{L_\beta^N}^{\omega^N})$ (Theorem 4.19).

## Main Results

| Source Reference (`main2.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 2.2 | `unitizePCLM`, `unitizeState` |
| Lemma 3.4 | `unitization_abs_inr`, `Unitization.sqrt_inr` |
| Proposition 3.6 | `isFaithful_unitizePCLM` |
| Definition 2.3 | `IsLipschitzPair`, `restrictInrLip`, `extendUnitizationLip` |
| Definition 2.4 | `IsUnitalCompactQuantumMetricSpace` |
| Definition 2.5 | `ContainsApproximateUnit`, `IsLipschitzTriple` |
| Definition 4.4 | `IsQuantumLipschitzTriple` |
| Theorem 4.6 | `IsQuantumLocallyCompactMetricSpace`, `IsQuantumLipschitzTriple.isQuantumLocallyCompactMetricSpace` |
| Definition 3.2 | `densitySpace`, `fidelity`, `buresDist` |
| Proposition 4.1 | `densityFunctional`, `densityFunctional_mem_stateSpace`, `densityFunctional_injOn` |
| Lemma 3.5 | `fidelity_unitize_inr`, `buresDist_unitize_inr`, `l1Norm_unitize_inr` |
| Theorem 3.7 | `fidelity_comm`, `fidelity_self`, `fidelity_le_one`, `buresDist_self`, `buresDist_comm`, `buresDist_eq_zero_iff`, `buresDist_triangle`, `buresMetricSpace` |
| Theorem-Definition 3.8 | `l1Norm`, `l1NormedAddCommGroup`, `l1DensityMetricSpace` |
| Theorem 3.9 | `fuchs_van_de_graaf`, `fuchs_van_de_graaf_bures`, `buresTopology_eq_l1Topology` |
| Theorem 3.11 | `continuous_cstarNorm_to_bures`, `cstarNormTopology_le_buresTopology` |
| Examples 3.12 & 3.14 | `tendsto_buresDist_buresSeq_buresLimit`, `not_tendsto_norm_buresSeq_buresLimit`, `buresSeq_matrixLift_example` |
| Proposition 3.13 | `integralTrace`, `isFaithfulTrace_integralTrace` |
| Remark 3.3 | `buresDist_measureTrace_eq_hellinger` |
| Proposition 3.15 | `l1Norm_star` |
| Theorem 3.16 & Corollary 3.17 | `compactSpace_bures_iff_finiteDimensional`, `not_compactSpace_bures_iff_infiniteDimensional`, `not_compactSpace_bures_of_isNonUnital` |
| Examples 3.14, 3.18, 3.19, & 3.20 | `scalarLift`, `tentSeq_not_totallyBounded_not_compact`, `tentSeqIcc_not_totallyBounded_not_compact`, `dyadicBasisSeq_not_totallyBounded_not_compact`, `tentSeq_matrixLift_example`, `dyadicBasisSeq_matrixLift_example` |
| Definition 4.2 | `quantumDensityEDist`, `quantumDensityDist`, `quantumDensityEMetricSpace` |
| Theorem 4.9 | `quantumDensityEDist_lt_top`, `quantumDensityMetricSpace`, `totallyBounded_quantumDensityMetricSpace`, `isBounded_quantumDensityMetricSpace` |
| Example 4.3 | `mongeKantorovichEDist_cauchy_dirac_eq_top` |
| Example 4.7 & discussion after Proposition 4.5 (lines 1009–1014) | `isQuantumLocallyCompactMetricSpace_real_lipschitz`, `not_isQuantumLipschitzTriple_real_lipschitz`, `metrizableSpace_onePoint_real`, `not_exists_metricSpace_onePoint_extending_dist` |
| Example 4.8 | `isQuantumLocallyCompactMetricSpace_compactTrunc`, `not_isQuantumLipschitzTriple_compactTrunc`, `not_exists_faithful_trace_compact` |
| Proposition 4.5 | `isQuantumLipschitzTriple_continuousAF` |
| Theorem 4.10 & Remark 4.11 | `quantumDensityDist_le_mul_norm_sub`, `cstarNormTopology_le_quantumDensityTopology`, `cstarNormTopology_le_quantumDensityTopology_unital` |
| Section 4.1 setup & Proposition 4.12 | `quantizedTrace`, `quantizedFiltration`, `quantizedCondExp`, `quantizedLipSeminorm`, `isQuantumLipschitzTriple_quantized`, `totallyBounded_quantized_quantumDensityMetricSpace` |
| Proposition 4.13 | `quantizedMatrixEntry_quantizedCondExp_succ`, `quantizedScalarAmbientLipSeminorm_entry_le`, `quantizedScalarLipSeminorm_inr_entry_le` |
| Lemma 4.14 | `quantizedDiracSeq`, `densityFunctional_quantizedDiracSeq_apply`, `densityFunctional_dyadicBasisSeq_apply` |
| Lemma 4.15 | `quantumDensityDist_quantizedDiracSeq_le`, `cauchySeq_quantizedDiracSeq` |
| Theorem 4.16 | `buresDist_quantizedDiracSeq_eq_one`, `not_uniformContinuous_id_quantumDensity_to_bures`, `quantumDensityUniformSpace_ne_buresUniformSpace` |
| Theorem 4.17 | `not_cauchySeq_cstarNorm_quantizedDiracSeq`, `not_uniformContinuous_id_quantumDensity_to_cstarNorm`, `quantumDensityUniformSpace_ne_cstarNormUniformSpace` |
| Proposition 4.18 | `tendsto_normMatrixTrace_mul_of_isSelfAdjoint_of_tendsto_quantumDensityDist`, `tendsto_apply_of_tendsto_quantumDensityDist` |
| Theorem 4.19 | `not_compactSpace_quantized_quantumDensityMetricSpace` |

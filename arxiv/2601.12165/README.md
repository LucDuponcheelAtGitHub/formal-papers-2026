# Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Severin Schraven, Simone Warzel**, *"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"* (`arXiv:2601.12165v3`, `FQHS_as_MPS_CMP.tex`), in `namespace Papers.arxiv_2601_12165` (import concrete leaves `Papers.arxiv_2601_12165.*` directly).

## Source & Attribution

- **Title**: *Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications*
- **Author(s)**: Severin Schraven, Simone Warzel
- **Copyright**: Copyright © 2026 Severin Schraven, Simone Warzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12165 (`arXiv:2601.12165v3`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, and main theorems across Sections 1–4 and Appendices A–B of `arXiv:2601.12165v3` (`FQHS_as_MPS_CMP.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. In particular, Theorem 1.8 (`Papers.arxiv_2601_12165.exponential_clustering` and `Papers.arxiv_2601_12165.exponential_clustering_odd`) strictly strengthens the v3 statement by requiring only $C_q(\gamma) > 0$ (rather than $C_q(\gamma) > \ln 4$) and achieving decay rate $C_q(\gamma)/6$ (rather than $(C_q(\gamma) - \ln 4)/6$). Minor typographical and boundary-condition discrepancies in the source text (each accompanied by a counterexample theorem and its repaired statement) are documented in [Formalization Notes](#formalization-notes); in particular, the final Remark of Appendix B.2 asserting that the mode operators $V_{-m-h}$ fail to (anti)commute is refuted (`Papers.arxiv_2601_12165.erratum_remark_non_anticomm_disproof`) and replaced by the exact identity $V_{-m-h}V_{-k-h} = (-1)^q V_{-k-h}V_{-m-h}$ (`Papers.arxiv_2601_12165.estienneMode_mul_estienneMode`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Partitions.lean` | Ordered partitions, occupation counts, dominance order, elementary squeezing characterization (Proposition 3.6), Erdős–Lehner partition bound (Proposition 3.2), Abel summation (Proposition 3.8), and cylinder Gaussian squeezing (Lemma 3.7). |
| `PartitionsRenewal.lean` | Root partitions $\lambda_N^{(q)}(b)$ (Definition 1.1), concatenation, renewal points (Lemma 3.9), irreducible partitions, canonical segmentations (Equation (1.18)), and Gaussian weight factorization (Lemma 3.11). |
| `VirtualFock.lean` | Chiral bosonic virtual Hilbert space $\mathcal{H} = \ell^2(\mathcal{P})$, finite-occupation core $\mathcal{H}_0$, creation/annihilation modes $a_n^\pm$, momentum operator $L_0$, and momentum eigenspaces $\mathcal{H}(M)$. |
| `VirtualFockAlgebra.lean` | Normal-ordered chiral vertex modes $D_\ell^\pm$ (Definition 2.1), momentum-shift and commutation relations (Lemma 2.1), and exponential generating series. |
| `IMPSRepresentation.lean` | Intertwined virtual operators $W_m$, Laughlin and power-sum Vandermonde expansions (Lemma 2.2, Corollary 2.3), and operator-product permutation/vanishing properties (Theorem 2.4). |
| `TransitionPolynomials.lean` | Universal boundary polynomials $\mathrm{Pol}_b$ in `TauCeti.SymmetricFunction`, power-sum triangularity, and finite-alphabet evaluation/uniqueness for $N \ge |b|$. |
| `RootStates.lean` | Shifted iMPS products, root-state expansion theorem (Theorem 1.1), fermion strict-monotonicity restriction, and concatenated coefficient factorization (Theorem 3.10). |
| `KeyEstimate.lean` | Contraction bound $\|e^{-(4q+1)L_0/2} W_m e^{-(4q+1)L_0/2}\| \le 1$ (Theorem 2.5), annihilation-product estimate (Lemma 2.6), product-norm corollary (Corollary 2.7), and recursive permutation bound. |
| `IrreducibleEstimates.lean` | Irreducible segment length $D_{b,N}$, decay rate $C_q(\gamma)$ (Equation (1.26)), coefficient estimate (Lemma 3.12), and irreducible norm-square bounds (Corollary 3.13). |
| `CylinderSpace.lean` | Periodic Gaussian cylinder $L^2$ measure, Bargmann–Fock cylinder orbitals, orthonormality (Equation (1.13)), and entire periodic representatives. |
| `ManyBodyFock.lean` | Planar and cylinder $N$-body $q$-symmetric sectors (Equations (1.10), (1.14)) and Slater/symmetrized occupation Hilbert bases (Equation (1.9)). |
| `WavefunctionExpansions.lean` | Planar (Corollary 1.3, Equation (1.12)) and cylinder (Corollary 1.4) root-state wavefunction expansions and norm-square formulas. |
| `CylinderOdot.lean` | Cylinder shift-concatenation product $\odot$ (Equations (1.21)–(1.22)), irreducible cylinder wavefunctions $\widehat{\Psi}_{b,N}$ (Equation (1.24)), and shift-formula counterexample. |
| `CylinderFactorization.lean` | Factorization over segmentations (Theorem 1.5, Equations (1.23) and (1.25)), pairwise segmentation orthogonality, and canonical-segmentation basis decomposition. |
| `FactorizationAndEGap.lean` | First-renewal equation, norm super-multiplicativity (Equation (1.28)), and thin-cylinder entanglement gap theorem (Theorem 1.7). |
| `CylFockOperators.lean` | Direct-sum cylinder Fock space, dense finite-particle core, bosonic/fermionic creation and annihilation operators $c_k^*, c_k$, CAR/CCR relations, and orbital shifts. |
| `LocalObservables.lean` | Number operators $n_x$, local observable building blocks $\mathcal{O}_{\mathrm{loc}}$ (`LocalObs`), orbital supports, support distance $\mathrm{dist}(\mathrm{supp}\,A, \mathrm{supp}\,B)$, and normalized expectations $\langle O \rangle_{N,b}$. |
| `ClusteringTruncation.lean` | Truncated segmentations and wavefunctions $\Psi_{b,N}^{(I,l)}$ and exponential truncation approximation (Lemma 4.1). |
| `ClusteringSlack.lean` | Sharpened irreducible cylinder decay and universal slack for all $q \ge 1$ eliminating $(q, \gamma)$-dependence in the prefactor of Theorem 1.8 and avoiding v3's $\ln(4)$ threshold and rate loss. |
| `ObservableWordBounds.lean` | Bosonic and fermionic observable norm bounds (Lemma 4.2), tailored truncation $\Psi_{b,N}^{(AB)}$ (Corollary 4.3), and two-sided long-block isolation counterexample. |
| `ClusteringOdot.lean` | Disjoint-support inner-product factorization identities for $A$, $B$, and $A B$ across $\Psi_1 \odot \Psi_2$. |
| `ClusteringSelection.lean` | Matrix-element selection rules and common-renewal preservation (Lemma 4.4), plus one-sided long-block covariance vanishing. |
| `ClusteringSubBlock.lean` | Sub-block truncated wavefunctions $\Psi_{b[u,v)}^{(AB)}$, void-segment concatenation identities, and disjoint-boundary pair decay estimates. |
| `ClusteringSwitching.lean` | Common-renewal switching bijection and Lemma 4.5, together with the sub-block endpoint counterexample. |
| `ClusteringConditioning.lean` | Canonical-segmentation boundary characterization, cross-boundary matrix-element vanishing, and shifted sub-sum observable word bounds. |
| `ClusteringRenewalSlices.lean` | First/last renewal slice $\odot$ decompositions, desert vanishing of $f_A(n)$, and symmetric universal word-norm constants. |
| `TruncatedClustering.lean` | Exponential clustering of the truncated wavefunction (Proposition 4.6) at rate $C_q(\gamma)/3$ without $\ln(4)$ loss. |
| `ExponentialClustering.lean` | Adjoint quadratic-form perturbation identity and Headline Theorem 1.8 (`exponential_clustering` and fermionic `exponential_clustering_odd`). |
| `DiscreteRenewal.lean` | Discrete renewal equations, radius-of-convergence characterization (Lemma A.1), and complex-analytic exponential renewal convergence (Theorem A.2). |
| `CylinderNormRenewal.lean` | Cylinder Laughlin norm renewal asymptotics, Fekete pressure limit, boundary-void invariance, exponential convergence (Corollary A.3), and $q = 1$ / Gaussian-shift counterexamples. |
| `ModeComparison.lean` | Extended $\mathbb{Z}$-graded virtual space $\mathcal{G}$, Estienne–Papić–Regnault–Bernevig mode operators $V_{-m-h}$, vacuum matrix-element equivalence, and Appendix B.2 Remark analysis. |

## TeX-to-Lean Correspondence

| Source Reference (`FQHS_as_MPS_CMP.tex`, v3) | Lean 4 Declarations (`Papers.arxiv_2601_12165`) |
| :--- | :--- |
| Def. 1.1 (root partition) | `rootPart` |
| Thm. 1.1 (root-state iMPS expansion, Eqs. (1.6)–(1.7)) | `transitionPoly`, `transitionPoly_unique`, `transitionPoly_unique_of_forall`, `wCoeff`, `wCoeff_rootPart`, `monomialSymm_mul_vandermonde_eq_mps_partitions`, `thm_root_states_transitionPoly_nonunique_of_lt` |
| Cor. 1.3 (planar expansion, Eq. (1.12)) | `planarOrbital`, `planarPaperEval`, `inner_eq_integral_planarPaperEval`, `planarSlaterVec`, `planarWavefn`, `planarPaperEval_planarWavefn`, `planarWavefn_eq_sum_sectorPart` |
| Cor. 1.4 (cylinder expansion, Eqs. (1.14)–(1.16)) | `cylOrbital`, `cylSlaterRaw`, `cylCoeff`, `cylCoeff_rootPart`, `cylWavefn`, `norm_sq_cylWavefn` |
| Def. 1.2 (root segmentation, Eq. (1.18)) | `Segmentation`, `voidSegment`, `bConcat` |
| Thm. 1.5 (irreducible factorization, Eqs. (1.23)–(1.26)) | `cylOdot`, `cylIrredWavefn`, `cylSegWavefn`, `cylWavefn_eq_sum_segWavefn`, `inner_cylSegWavefn_of_ne`, `norm_sq_cylSegWavefn`, `norm_sq_cylIrredWavefn_le_of_pos`, `literal_T_shift_overlap_counterexample` |
| Thm. 1.7 (entanglement gap) | `norm_sq_cylWavefn_sub_odot_le`, `norm_normalized_cylWavefn_sub_odot_le` |
| Thm. 1.8 (exponential clustering, Eq. (1.29)) | `clusterConst`, `exponential_clustering`, `exponential_clustering_odd` |
| Def. 2.1 & Lem. 2.1 (vertex modes & commutators) | `DPlus`, `DMinus`, `WOp`, `dPlus_mem_momentumSubspace`, `dPlus_mul_dMinus`, `wOp_mem_momentumSubspace`, `wOp_mul_wOp`, `annihilMode_wOp_apply` |
| Lem. 2.2 & Cor. 2.3 (Vandermonde & power-sum iMPS) | `wListProd`, `vandermonde_eq_mps`, `wListProd_shifted_inner_eq_zero_of_exists_neg`, `prodAnnihil`, `psum_mul_vandermonde_eq_mps`, `prodAnnihil_wListProd_shifted_inner_eq_zero_of_exists_neg` |
| Thm. 2.4 (operator-product properties) | `wProd`, `wProd_perm`, `wProd_coreVac_mem_momentumSubspace`, `wProd_coreVac_eq_inner_smul`, `wProd_root_normalization`, `wProd_inner_coreVac_eq_zero_of_not_dom`, `vandermonde_eq_mps_partitions` |
| Thm. 2.5, Lem. 2.6 & Cor. 2.7 (key estimates) | `expNegMomentumOp`, `boundedWeightedWOp`, `norm_weightedWOp_core_le`, `norm_boundedWeightedWOp_le`, `modeProd_annihilMode_norm_sq_sum_le`, `summable_modeProd_annihilMode_norm_sq`, `tsum_modeProd_annihilMode_norm_sq_le`, `norm_wProd_coreVac_le`, `abs_inner_fockVac_wProd_coreVac_le`, `norm_wProd_shifted_coreVac_le_gammaWeight` |
| Sec. 3.1 & Prop. 3.2 (partitions & Erdős–Lehner bound) | `OrdPartition`, `OrdPartition.occ`, `ordPartitionEquivNatPartition`, `card_ordPartition_weight_eq_card_partition`, `card_ordPartition_weight_le_exp` |
| Lem. 3.5, Prop. 3.6, Lem. 3.7 & Prop. 3.8 (dominance, squeezing & $\Gamma_b \le \Delta_b$) | `OrdPartition.permAddSort`, `domLE_add_right`, `permAddSort_domLE_add`, `squeezeAt`, `IsAdmissibleSqueeze`, `squeezeAt_domLE`, `domLE_iff_unitSqueezeChain`, `domLE_iff_squeezeChain`, `gammaWeight`, `deltaWeight`, `gammaWeight_le_deltaWeight` |
| Sec. 3.3 & Lem. 3.9 (concatenation & renewal points) | `partConcat`, `hasRenewalAt`, `isIrreducible`, `hasRenewalAt_iff_prefixSum_eq` |
| Thm. 3.10 & Lem. 3.11 ($w_b$ and $\Delta_b$ factorization) | `wCoeff_partConcat`, `partConcat_domLE_rootPart`, `deltaWeight_partConcat`, `deltaWeight_irred_ge`, `irredSegLen` |
| Lem. 3.12 & Cor. 3.13 ($w_b$ & irreducible norm bounds) | `permSum_exp_recursive_step`, `permSum_exp_le`, `inv_occFact_sum_perm_inner_wProd_le`, `abs_wCoeff_le`, `irredCoeffSqSum`, `irredCoeffSqSum_length_one`, `sum_irred_norm_sq_coeff_le`, `sum_irred_norm_sq_coeff_le_of_pos`, `norm_sq_cylIrredWavefn_le_of_pos` |
| Sec. 4.3 & Lem. 4.1 (truncated Laughlin approximation) | `cylTruncWavefn`, `norm_sq_cylWavefn_sub_trunc_singleton_le`, `norm_cylWavefn_sub_trunc_le`, `norm_cylWavefn_sub_trunc_extra_le` |
| Lem. 4.2 & Cor. 4.3 (observable bounds & $(A,B)$ truncation) | `wordNormConst`, `norm_sq_pow_numOp_cylWavefn_le_of_two_le`, `norm_word_cylWavefn_le`, `norm_word_cylTruncWavefn_le`, `cylWavefnAB`, `norm_cylWavefn_sub_cylWavefnAB_le`, `norm_cylWavefn_sub_cylWavefnAB_extra_le` |
| Lem. 4.4 (common renewals & long elementary block) | `lemma44_common_renewals`, `hasBoundaryAt_of_isTruncSeg_long_elem`, `cylTruncWavefn_eq_cylOdot_of_forall_hasBoundaryAt`, `truncated_cov_eq_zero_of_long_elem`, `inner_eq_zero_of_kA_void_desert`, `erratum_longblockfactor_two_sided_counterexample` |
| Lem. 4.5 (switching & norm-product difference) | `voidSegment`, `cylBlockWavefnAB`, `abs_norm_sq_cylBlockWavefnAB_mul_sub_le`, `abs_norm_sq_cylBlockWavefnAB_mul_sub_paper_le`, `erratum_lemma45_literal_indices_fail` |
| Prop. 4.6 (truncated exponential clustering) | `abs_truncated_cov_cylWavefnAB_le`, `abs_truncated_cov_cylWavefnAB_le_of_odd` |
| Lem. A.1 & Thm. A.2 (discrete renewal theory) | `IsDiscreteRenewalSeq`, `renewalSeqOf`, `isDiscreteRenewalSeq_renewalSeqOf`, `seriesRadius_eq_min_of_forall_lt_one`, `seriesRadius_eq_min_of_exists_ge_one`, `seriesRadius_eq_top_of_beta_zero`, `exists_renewal_alpha_lt_one_on_closed_radius`, `renewal_mean_summable_pos`, `renewal_exp_convergence`, `renewal_exp_convergence_isBigO` |
| Cor. A.3 (cylinder Laughlin norm renewal & pressure) | `laughlinRadius`, `laughlinRadius_lt_one`, `tendsto_log_laughlinNorm_div`, `tendsto_log_rightBoundaryVoid_div`, `rightBoundary_renewal_exp_convergence`, `erratum_pressure_fermion_laughlin_counterexample`, `erratum_pressure_boson_large_gamma_counterexample` |
| App. B (Estienne–Papić–Regnault–Bernevig mode comparison) | `estienneMode`, `inner_extCoreVac_estienneProd_eq_wProd`, `inner_extCoreVac_estienneProd_perm`, `estienneMode_mul_estienneMode`, `erratum_remark_non_anticomm_disproof` |

## Formalization Notes

- **Paper**: Severin Schraven, Simone Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*, `arXiv:2601.12165v3` (`https://arxiv.org/abs/2601.12165`), `FQHS_as_MPS_CMP.tex`.

All counterexamples, disproofs, strengthenings, and repaired statements listed below are proved in `namespace Papers.arxiv_2601_12165` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None of the discrepancies below obstructs the paper's main theorems (Theorems 1.1, 1.5, 1.7, 1.8, Corollaries 1.3 and 1.4, or Theorem A.2), all of which are formalized in full.

---

### 1. Strengthened Threshold and Decay Rate in Theorem 1.8 (Exponential Clustering)

- **Source location**: Theorem 1.8, Equation (1.29), and Section 4.3 (`FQHS_as_MPS_CMP.tex`, `arXiv:2601.12165v3`).
- **Strengthening**: In v3, Theorem 1.8 assumes $C_q(\gamma) > \ln(4)$ and establishes exponential clustering at rate $(C_q(\gamma) - \ln 4)/6$. Using the sharpened irreducible slack estimate (`ClusteringSlack.lean`) and interlacing contraction (`ClusteringSubBlock.lean`), our formalization avoids the $\ln(4)$ loss in both threshold and rate: `Papers.arxiv_2601_12165.exponential_clustering` (and `Papers.arxiv_2601_12165.exponential_clustering_odd` for odd $q$) holds for all $q \ge 1$ whenever $C_q(\gamma) > 0$, at the sharper decay rate $C_q(\gamma)/6$, with a $(q, \gamma)$-independent prefactor `Papers.arxiv_2601_12165.clusterConst` depending only on the support cardinalities (reducing to $52$ for odd $q$).

---

### 2. Finite-Alphabet Non-Uniqueness of $\mathrm{Pol}_b$ When $N < |b|$

- **Source location**: Theorem 1.1 (Equations (1.4) and (1.6)–(1.7), `FQHS_as_MPS_CMP.tex`, `arXiv:2601.12165v3`).
- **Clarification**: Theorem 1.1 states that the representation of $m_b(z_1,\dots,z_N)\prod_{1 \le j < k \le N}(z_j - z_k)^q$ determines a unique symmetric polynomial $\mathrm{Pol}_b$ independent of $N$, without restricting $N \ge |b|$ when uniqueness is asserted at a single particle number $N$. For fixed $N < |b|$, distinct symmetric polynomials in infinitely many power-sum generators agree upon specialization to $N$ variables.
- **Lean verification & resolution**:
  - Counterexample for $N < |b|$ ($N = 1, b = (2)$): `Papers.arxiv_2601_12165.thm_root_states_transitionPoly_nonunique_of_lt` (`TransitionPolynomials.lean`).
  - Unique universal polynomial $\mathrm{Pol}_b$ in the ring of symmetric functions (uniqueness on $N$-variable alphabets whenever $N \ge |b|$, and unconditionally when Eq. (1.4) holds across all $M \in \mathbb{N}$): `Papers.arxiv_2601_12165.transitionPoly`, `Papers.arxiv_2601_12165.transitionPoly_unique`, `Papers.arxiv_2601_12165.transitionPoly_unique_of_forall` (`TransitionPolynomials.lean`), and `Papers.arxiv_2601_12165.monomialSymm_mul_vandermonde_eq_mps_partitions` (`RootStates.lean`).

---

### 3. Orbital Shift Formula $T_{b^{(1)}, N_1}$ in Cylinder Concatenation

- **Source location**: Section 1.3 (Equation (1.22) and the preceding display defining $T_{b^{(1)}, N_1}\lambda^{(2)}$, `FQHS_as_MPS_CMP.tex`, `arXiv:2601.12165v3`).
- **Discrepancy**: In defining the cylinder shift-concatenation product $\Psi_1 \odot \Psi_2$, the orbital shift $T_{b^{(1)}, N_1}\lambda^{(2)}$ is printed with offset $q(N_1 - 1) + |b^{(1)}|$ (using the partition weight $|b^{(1)}| = \sum_j b^{(1)}_j$) instead of the root-concatenation offset $q N_1 + b^{(1)}_{N_1}$ used in Section 3.3 and Lemma 3.11. For $q = 1, N_1 = 2, b^{(1)} = (0, 2), b^{(2)} = (0)$, the printed formula shifts orbital $0$ to $1(2 - 1) + 2 = 3$, colliding with the top orbital $3$ of $\lambda^{(1)}_2(b^{(1)}) = (0, 3)$ and violating fermionic strict monotonicity, whereas the root concatenation $\lambda^{(1)}_3(b^{(1)} \sqcup b^{(2)}) = (0, 3, 4)$ places the shifted orbital at $q N_1 + b^{(1)}_{N_1} = 4$.
- **Lean verification & resolution**:
  - Counterexample to the literal offset: `Papers.arxiv_2601_12165.literal_T_shift_overlap_counterexample` (`CylinderOdot.lean`).
  - Repaired shift-concatenation product with offset $q N_1 + b^{(1)}_{N_1}$: `Papers.arxiv_2601_12165.cylOdot` (`CylinderOdot.lean`), feeding `Papers.arxiv_2601_12165.cylWavefn_eq_sum_segWavefn` (`CylinderFactorization.lean`) and `Papers.arxiv_2601_12165.norm_normalized_cylWavefn_sub_odot_le` (`FactorizationAndEGap.lean`).

---

### 4. One-Sided vs. Two-Sided Renewal Forcing at a Long Elementary Block

- **Source location**: Lemma 4.4(2) and the subsequent long-block factorization display in Section 4.3 (`FQHS_as_MPS_CMP.tex`, `arXiv:2601.12165v3`).
- **Discrepancy**: Because the irreducible segment length $D_{b(u+1,v), v-u} = P_v - P_{u+1}$ omits the first elementary block $e_{u+1}$ of the segment, an elementary block $k$ ($1 \le k < N$) of length $P_{k+1} - P_k \ge l_{AB}$ forces every $l_{AB}$-truncated segmentation to place a renewal boundary at $k$ (immediately before the long block), so that monomer $k$ cannot merge leftward; however, monomer $k$ can still merge rightward with $k + 1$ without incurring $P_{k+1} - P_k$ in $D$, so no renewal boundary is forced at $k + 1$ and the three-factor isolation $\Psi_{b,N}^{(AB)} = \Psi_1 \odot \widehat{\Psi}_{b(k,k),1} \odot \Psi_3$ does not hold literally.
- **Lean verification & resolution**:
  - Counterexample at $q = 2, N = 3, b = (0, 100, 100)$ ($d_{AB} = 105, l_{AB} = 35$), showing $\lambda = (0, 103, 103) \in \mathcal{M}_{b,3}^{(AB)}$ has nonzero coefficient in $\Psi_{b,3}^{(AB)}$ while any state of the form $(u_1 \odot \widehat{\Psi}_{b[1,2)}) \odot u_3$ vanishes on $\lambda$: `Papers.arxiv_2601_12165.erratum_longblockfactor_two_sided_counterexample` (`ObservableWordBounds.lean`).
  - One-sided factorization $\Psi_{b,N}^{(AB)} = \Psi_{b[0,k)}^{(AB)} \odot \Psi_{b[k,N)}^{(AB)}$ at the forced renewal $k$, which separates $\mathrm{supp}\,A < P_k \le \mathrm{supp}\,B$ and yields exact vanishing of the truncated covariance: `Papers.arxiv_2601_12165.hasBoundaryAt_of_isTruncSeg_long_elem`, `Papers.arxiv_2601_12165.cylTruncWavefn_eq_cylOdot_of_forall_hasBoundaryAt`, and `Papers.arxiv_2601_12165.truncated_cov_eq_zero_of_long_elem` (`ClusteringSelection.lean`).

---

### 5. Sub-Block Endpoint Typo in Lemma 4.5 and Proposition 4.6

- **Source location**: Lemma 4.5 and the proof of Proposition 4.6 in Section 4.3 (`FQHS_as_MPS_CMP.tex`, lines 1897–1911 and 1999–2003, `arXiv:2601.12165v3`).
- **Discrepancy**: In the v1 draft, Lemma 4.5 printed the subtracted norm-square product with sub-block endpoints $(m+1, N)$ and $(1, n-1)$ (and in Proposition 4.6 with $(m+1, N)$ and $(1, n)$), whose total particle count $(N - m) + (n - 1)$ differs from the first term's particle count $(m - n + 1) + N$ by $2(m - n + 1) \ge 2$. In `FQHS_as_MPS_CMP.tex` (`v3`), the statement displays at lines 1900 and 2002 were corrected to $b(n,N)$ and $b(1,m)$ (matching the conditioning decomposition and the switching bijection swapping suffixes after a common renewal boundary $a \in [n, m]$, pairing $[n, m)$ and $[0, N)$ against $[n, N)$ and $[0, m)$), though the outer summation upper limits $\tilde{r} = 1, \dots, N-m$ and $\tilde{s} = 1, \dots, n-1$ still appear in the proof display at line 1910. In addition, using the universal slack estimate $3 e^{-6/5} < 1$ avoids any subexponential partition prefactor or $\ln(4)$ rate loss altogether.
- **Lean verification & resolution**:
  - Particle-count identity and explicit family $b_D = (0, 0, 0, D)$ at $q = 2, N = 4, n = 1, m = 3$ refuting exponential decay for the $(m+1, N)$ / $(1, n-1)$ pairing: `Papers.arxiv_2601_12165.erratum_lemma45_literal_indices_fail` (`ClusteringSwitching.lean`).
  - Repaired Lemma 4.5 for $[n, m), [0, N)$ vs. $[n, N), [0, m)$ (both the sharp subexponential-free form and the subexponential form when $P_{m+1} - P_n \ge d_{AB}/3$): `Papers.arxiv_2601_12165.abs_norm_sq_cylBlockWavefnAB_mul_sub_le` and `Papers.arxiv_2601_12165.abs_norm_sq_cylBlockWavefnAB_mul_sub_paper_le` (`ClusteringSwitching.lean`).

---

### 6. Truncated vs. Untruncated Norm Factor in Proposition 4.6 and Adjoint Perturbation in Theorem 1.8

- **Source location**: Proposition 4.6 and proof of Theorem 1.8 in Section 4.3 (`FQHS_as_MPS_CMP.tex`, lines 1984–2032, `arXiv:2601.12165v3`).
- **Discrepancy**:
  1. Proposition 4.6 writes $\|\Psi_{b,N}\|^2$ in the unnormalized covariance $\langle \Psi_{b,N}^{(AB)}, A B \Psi_{b,N}^{(AB)} \rangle \|\Psi_{b,N}\|^2 - \langle \Psi_{b,N}^{(AB)}, A \Psi_{b,N}^{(AB)} \rangle \langle \Psi_{b,N}^{(AB)}, B \Psi_{b,N}^{(AB)} \rangle$, whereas exact vanishing on a long elementary block and the conditioning identity use $\|\Psi_{b,N}^{(AB)}\|^2$. Because $\|\Psi_{b,N}\|^2 - \|\Psi_{b,N}^{(AB)}\|^2 = \|\Psi_{b,N} - \Psi_{b,N}^{(AB)}\|^2$ decays at the same exponential rate $\exp(-C_q(\gamma) d_{AB} / 3)$ by Corollary 4.3, both versions satisfy exponential decay for $d_{AB} \ge d_q(\gamma)$.
  2. In the proof of Theorem 1.8 (`FQHS_as_MPS_CMP.tex:2028`), bounding $\langle \Psi, O \Psi \rangle - \langle \Psi^{(AB)}, O \Psi^{(AB)} \rangle$ for unbounded bosonic observables ($q$ even) via $\langle \Psi - \Psi^{(AB)}, O \Psi \rangle + \langle O^* \Psi^{(AB)}, \Psi - \Psi^{(AB)} \rangle$ requires $\|O^* \Psi^{(AB)}\|$ rather than $\|O \Psi^{(AB)}\|$.
- **Lean verification & resolution**:
  - Truncated clustering (Proposition 4.6): `Papers.arxiv_2601_12165.abs_truncated_cov_cylWavefnAB_le` and `Papers.arxiv_2601_12165.abs_truncated_cov_cylWavefnAB_le_of_odd` (`TruncatedClustering.lean`).
  - Adjoint perturbation bound and Headline Theorem 1.8: `Papers.arxiv_2601_12165.inner_cylWord_self_sub_eq`, `Papers.arxiv_2601_12165.norm_endExpectation_word_sub_le`, `Papers.arxiv_2601_12165.exponential_clustering`, and `Papers.arxiv_2601_12165.exponential_clustering_odd` (`ExponentialClustering.lean`).

---

### 7. Thermodynamic Pressure Bound `> 1` vs. `> 0` and $q = 1$ Degeneracy in Corollary A.3

- **Source location**: Corollary A.3 in Appendix A.3 (`FQHS_as_MPS_CMP.tex`, lines 2164–2186, `arXiv:2601.12165v3`).
- **Discrepancy**:
  1. Corollary A.3 (`FQHS_as_MPS_CMP.tex:2169`) prints $r^{-1} \coloneqq \lim_{N\to\infty} N^{-1}\ln C_N = \sup_{N \ge M} N^{-1}\ln C_N > 1$ (conflating the renewal radius inverse $r^{-1} > 1$ with the Fekete log-norm rate $-\ln r > 0$) and does not exclude $q = 1$. For $q = 1$ and $b = 0$ (filled lowest Landau level Slater determinant), $\|\Psi_{0,N}\|^2 = 1$ for every $N \ge 1$, so $\alpha_n = 0$ for all $n \ge 2$, $r = 1$, and $-\ln r = 0$.
  2. Moreover, whenever $1 \le q$ and $C_q(\gamma) > 0$, one has $r \ge 1/2$, so $-\ln r \le \ln 2 < 1$ is always strictly less than $1$ (the quantity strictly exceeding $1$ for $q \ge 2$ is $r^{-1}$, corresponding to $-\ln r > 0$).
  3. In the finite-$N$ convergence rate bound (`FQHS_as_MPS_CMP.tex:2176`), the denominator prints $e^{-b^{(2)}_N}$ (where $b^{(2)} \in \mathbb{N}_0^M$ has length $M < N$); applying Theorem A.2 to the kernel $\alpha_n = \|\widehat{\Psi}_{0,n}\|^2 \le 1 \cdot e^{-C_q(\gamma)q(n-1)}$ uses $C = 1$ (matching $1 / (1 + 1/(1 - e^{-C_q(\gamma)q}))$).
- **Lean verification & resolution**:
  - Counterexamples at $q = 1$ ($\gamma = 4$) and $q = 2$ ($\gamma = 5$): `Papers.arxiv_2601_12165.erratum_pressure_fermion_laughlin_counterexample` and `Papers.arxiv_2601_12165.erratum_pressure_boson_large_gamma_counterexample` (`CylinderNormRenewal.lean`).
  - Strict positivity $-\ln r > 0$ (`r < 1`), boundary-void independence of $\lim_{N\to\infty} N^{-1}\ln\|\Psi_{b,N}\|^2 = -\ln r$, and exponential renewal convergence $|D_m r^m - \tilde{\beta}(r)/\mu| \le M_0 R^{-m}$ for all $q \ge 2$ with $C_q(\gamma) > 0$: `Papers.arxiv_2601_12165.laughlinRadius_lt_one`, `Papers.arxiv_2601_12165.tendsto_log_rightBoundaryVoid_div`, and `Papers.arxiv_2601_12165.rightBoundary_renewal_exp_convergence` (`CylinderNormRenewal.lean`).

---

### 8. Permutation Sign Typo and Mode-(Anti)commutation Remark in Appendix B.2

- **Source location**: Appendix B.2 (`FQHS_as_MPS_CMP.tex`, lines 2282–2296, `arXiv:2601.12165v3`).
- **Discrepancy**:
  1. The right-hand side of the mode-product permutation identity in Appendix B.2 (`FQHS_as_MPS_CMP.tex:2284`) prints $V_{k_1 - h}\cdots V_{k_N - h}$ instead of $V_{-k_1 - h}\cdots V_{-k_N - h}$ (omitting the minus signs on $k_1,\dots,k_N$).
  2. The final Remark of Appendix B.2 (`FQHS_as_MPS_CMP.tex:2289-2296`) states that the Estienne–Papić–Regnault–Bernevig mode operators $V_{-m-h}$ fail to (anti)commute, based on an intermediate calculation that drops $-\ell$ from the subscript of $W_{k-\ell}$ (writing $W_{m-q-\ell} W_k |2q+\ell\rangle$ instead of $W_{m-q-\ell} W_{k-\ell} |2q+\ell\rangle$) and prints $|0\rangle$ for $|-2q\rangle$. Under the paper's definition $V_{-m-h} = \sum_{N \in \mathbb{Z}} W_{m-N} T P_N$, keeping $W_{k-\ell}$ restores exact (anti)commutation $V_{-m-h} V_{-k-h} = (-1)^q V_{-k-h} V_{-m-h}$ on the entire dense core.
- **Lean verification & resolution**:
  - Disproof of the un-negated permutation formula and proof of the negated identity: `Papers.arxiv_2601_12165.erratum_permutation_sign_disproof` and `Papers.arxiv_2601_12165.inner_extCoreVac_estienneProd_perm` (`ModeComparison.lean`).
  - Disproofs of the intermediate Remark steps and proof of exact $(-1)^q$-(anti)commutation on `ExtFockCore`: `Papers.arxiv_2601_12165.erratum_remark_L2290_disproof`, `Papers.arxiv_2601_12165.erratum_remark_L2293_at_zero`, `Papers.arxiv_2601_12165.erratum_remark_L2293_at_neg_two_q`, `Papers.arxiv_2601_12165.erratum_remark_non_anticomm_disproof`, `Papers.arxiv_2601_12165.estienneMode_mul_estienneMode`, `Papers.arxiv_2601_12165.estienneMode_comm_of_even`, and `Papers.arxiv_2601_12165.estienneMode_anticomm_of_odd` (`ModeComparison.lean`).

---

### 9. Non-Trivial Source Requirement and Boundary Split in Lemma A.1

- **Source location**: Lemma A.1 in Appendix A.1 (`FQHS_as_MPS_CMP.tex`, lines 2060–2066, `arXiv:2601.12165v3`).
- **Clarification**: Lemma A.1 states that for $R_\alpha > 0$ and $\alpha_1 > 0$, the convergence radius $r$ of $C(z) = \sum_{n=1}^\infty C_n z^n$ satisfies $r = \min\{R_\beta, \min\{t \in [0, R_\alpha] : \alpha(t) = 1\}\} \le \min\{R_\beta, \alpha_1^{-1}\}$. Two boundary conditions are implicit:
  1. If $\beta_n = 0$ for all $n \ge 1$, then $C_n = 0$ for all $n \ge 1$ and $r = \infty$, independent of $\alpha$; hence nontriviality ($\exists n \ge 1,\, \beta_n > 0$) is required for $r \le R_\alpha$ and for the $\alpha(t) = 1$ cutoff.
  2. When $\alpha(t) < 1$ on $[0, R_\alpha]$ (for example, $\alpha_n = 1/(10 n^2)$ and $\beta_1 = 1, \beta_{\ge 2} = 0$, giving $R_\alpha = r = 1$ with $\alpha(t) \le \pi^2/60 < 1$ on $[0, 1]$), the set $\{t \in [0, R_\alpha] : \alpha(t) = 1\}$ is empty and $r = \min\{R_\beta, R_\alpha\}$.
- **Lean verification & resolution**:
  - Boundary counterexamples: `Papers.arxiv_2601_12165.seriesRadius_eq_top_of_beta_zero` ($\beta \equiv 0$) and `Papers.arxiv_2601_12165.exists_renewal_alpha_lt_one_on_closed_radius` ($\alpha_n = 1/(10 n^2)$) (`DiscreteRenewal.lean`).
  - Both positive branches under $\exists n \ge 1,\, 0 < \beta_n$: the crossing branch (`1 ≤ α(t)` for some $t < R_\alpha$, including the sufficient criterion $\alpha_1^{-1} < R_\alpha$) in `Papers.arxiv_2601_12165.seriesRadius_eq_min_of_exists_ge_one` and `Papers.arxiv_2601_12165.seriesRadius_eq_min_of_inv_lt_radius`, and the subcritical-interior branch (`α(t) < 1` on $[0, R_\alpha)$) in `Papers.arxiv_2601_12165.seriesRadius_eq_min_of_forall_lt_one` (`DiscreteRenewal.lean`).

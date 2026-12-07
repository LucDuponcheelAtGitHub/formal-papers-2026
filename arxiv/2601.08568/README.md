# Asymptotically good CSS codes that realize the logical transversal Clifford group fault-tolerantly

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2601.08568v2** by K. Sai Mineesh Reddy and Navin Kashyap.

## Source & Attribution

- **Title:** Asymptotically good CSS codes that realize the logical transversal Clifford group fault-tolerantly
- **Authors:** K. Sai Mineesh Reddy, Navin Kashyap
- **Source:** [arXiv:2601.08568](https://arxiv.org/abs/2601.08568) (`arXiv:2601.08568v2`, submitted 2026-04-07, updated 2026-04-08)
- **Original Copyright & License:** Copyright (c) 2026 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty Disclaimer (§5):** The original work and this adaptation are provided on an "as-is" basis without warranties or representations of any kind, express or implied (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Non-Endorsement:** Adapted (AI-generated Lean 4 formalization) from the original LaTeX source (`main.tex`). All mathematical definitions, statements, and proofs have been translated and machine-checked in Lean 4. No endorsement of this adaptation by the original authors is implied.

## Formalization Notes

All statements and proofs in `main.tex` (`arXiv:2601.08568v2`) are formalized faithfully under standard Lean axioms. Two auxiliary declarations are included alongside the main results to expose exact normalization and asymptotic rate details:

1. **Normalization of the CSS code projector (Section 2, Eq. (4)):**
   In Section 2 of `main.tex` (`arXiv:2601.08568v2`), the orthogonal code projector $P_{\mathcal{S}} = \frac{1}{|C_2|} \bigl(\sum_{x \in C_2} (-1)^{w_H(s_X * x)} E(x, 0)\bigr) \frac{1}{|C_1^{\perp}|} \bigl(\sum_{z \in C_1^{\perp}} (-1)^{w_H(s_Z * z)} E(0, z)\bigr)$ is formalized as `Papers.arxiv_2601_08568.signedCSSProj` (proved idempotent in `signedCSSProj_idempotent` and self-adjoint in `signedCSSProj_selfAdjoint` with range $\mathcal{Q}_{\mathcal{S}}$ in `range_signedCSSProj`). The $\sqrt{|C_2|}$-rescaled map $\sqrt{|C_2|}\, P_{\mathcal{S}}$ appearing in Eq. (4) ($|0^k\rangle_L := \sqrt{|C_2|}\, P_{\mathcal{S}} |s_Z\rangle$) is also formalized as `Papers.arxiv_2601_08568.signedCSSMap` (satisfying `signedCSSMap_ket_sZ`, `signedCSSMap_comp_self`, and `signedCSSMap_not_idempotent` whenever $|C_2| > 1$, illustrated on a $[2, 1]$ CSS code in `signedCSSMap_not_idempotent_witness`).

2. **Asymptotic rate and relative distance bound in Lemma 8 (Section 3.3):**
   In the proof of Lemma 8 in `main.tex` (`arXiv:2601.08568v2`), starting from $[n_i, k_i = n_i / 2, d_i]_2$ self-dual doubly-even codes with asymptotic rate $1/2$ and relative distance $0 < \delta < 1/2$ and setting $t_i = \lfloor \frac{\min\{k_i, d_i\}}{2} \rfloor$, the $2^p$-fold repetition Step-2 CSS codes $\mathrm{CSS}(C_{1,i}^{(p)}, C_{2,i}^{(p)})$ of length $N_i = 2^p (n_i - t_i)$ achieve asymptotic rate and relative distance at least $\frac{\delta/2}{2^p (1 - \delta/2)} = \frac{\delta}{2^p (2 - \delta)} > 0$. `Papers.arxiv_2601_08568.lemma_8_sharp_asymptotic_bound` proves that this exact limit $\frac{\delta}{2^p (2 - \delta)}$ is strictly smaller than $\frac{\delta}{2^p (1 - \delta)}$ for every $0 < \delta < 1/2$ (with an explicit Type II Gilbert–Varshamov witness family in `Papers.arxiv_2601_08568.lemma_8_proof_rate_bound_false`).

## Module Architecture

- `Papers/arxiv_2601_08568.lean` — Umbrella module exporting `Papers.arxiv_2601_08568`.
- `Papers/arxiv_2601_08568/Preliminaries.lean` — Section 2: $n$-qubit Pauli operators $E(a,b)$, Clifford hierarchy $\mathcal{C}^{(l)}$, standard gates ($H, S, \mathrm{CNOT}, \mathrm{CZ}, R_Z(\pi / 2^m), T$), Schur products, inclusion-exclusion (Eq. (1)), and $2^m$-divisibility (Eq. (2)).
- `Papers/arxiv_2601_08568/SignedCSS.lean` — Section 2 and Appendix B: signed CSS stabilizer group $\mathcal{S}$, code subspace $\mathcal{Q}_{\mathcal{S}}$, CSS distances (Eq. (3)), projector $P_{\mathcal{S}}$ (`signedCSSProj`) and rescaled map (`signedCSSMap`), logical basis states (Eq. (4), Eq. (5)), single- and two-block logical unitary realization, and two-block transversal $\mathrm{CZ}$.
- `Papers/arxiv_2601_08568/DivisibleCSS.lean` — Section 3.1 (Step 1) and Appendix A: systematic form $[I_k \mid A]$ (Eq. (6), Eq. (7)), Proposition 21, Proposition 22, Lemma 1, Remark 2, and Lemma 3.
- `Papers/arxiv_2601_08568/DivisibleRepetition.lean` — Section 3.1 (Step 2), Section 3.2, and Appendix A: $2^p$-fold repetition codes $C_1^{(p)}, C_2^{(p)}$, Lemma 4, Remark 5, Lemma 6, and Lemma 7.
- `Papers/arxiv_2601_08568/CliffordGenerators.lean` — Section 2 and Section 3.3: constructive generation of the 1-qubit Clifford group $\mathcal{C}_1$ by $\{H, S\}$ and the 2-qubit Clifford group $\mathcal{C}_2$ by $\{H \otimes I, I \otimes H, S \otimes I, I \otimes S, \mathrm{CZ}\}$ (and $\mathrm{CNOT}$) up to global $U(1)$ phase, and two-block transversal gate lifting.
- `Papers/arxiv_2601_08568/AsymptoticCSS.lean` — Section 3.3: asymptotic code parameters, Lemma 8, sharp rate/distance analysis, and Remark 9 (linear stabilizer weights).
- `Papers/arxiv_2601_08568/TransversalClifford.lean` — Section 3.3 and Appendix B: transversal $H$ on self-dual CSS codes, logical transversal $Z$ and $S = S^{\dagger} Z$, two-block transversal $\mathrm{CZ}$, and full single- and two-qubit Clifford group realization.
- `Papers/arxiv_2601_08568/AsymptoticClifford.lean` — Section 3.3: Theorem 10 (Main Theorem) on asymptotically good self-dual CSS codes realizing the logical transversal Clifford group, and Theorem 11 on asymptotically good CSS-T codes realizing logical transversal $S^{\dagger}$.
- `Papers/arxiv_2601_08568/CSSTCharacterization.lean` — Section 4 and Appendix C: CSS-T definition, Theorem 12, Remark 13 ($s_X$-independence), Corollary 23, Lemma 14, Corollary 15, and Example 16 ($n = 36$ counterexample).
- `Papers/arxiv_2601_08568/CSSTLogicalAction.lean` — Sections 4.1–4.3 and Appendix D: Lemma 24, $[[24, 2]]$ counterexample to the unsigned RCNP2020 characterization, Theorem 17, Theorem 18, Lemma 19, and Remark 20 ($s_Z$-contrast).

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) in `Papers.arxiv_2601_08568` |
|---|---|---|
| §2 | $n$-qubit Paulis $E(a, b)$, Hermiticity, involution, commutation | `pauliE`, `pauliE_isHermitian`, `pauliE_mul_self`, `pauliE_mul_comm`, `commute_pauliE_iff` |
| §2 | Clifford hierarchy $\mathcal{C}^{(l)}$, $\mathcal{C}^{(2)} = \mathcal{C}_n$, gates $H, S, \mathrm{CNOT}, \mathrm{CZ}$ | `cliffordHierarchy`, `cliffordGroup`, `coe_cliffordGroup`, `hadamardU`, `phaseSU`, `cnotU`, `czU`, `tensor_one_hadamardU_mul_cnotU_mul_tensor_one_hadamardU`, `twoQubitClifford_cnot_eq_cz`, `exists_oneQubitCliffordGen_smul`, `exists_twoQubitCliffordGen_smul` |
| §2 | $Z$-rotations $R_Z(\pi/2^m) \in \mathcal{C}^{(m+1)}$ and $T = R_Z(\pi/4) \in \mathcal{C}^{(3)}$ | `rzPowTwoU`, `rzPowTwoU_mem_cliffordHierarchy`, `tGateU`, `tGateU_mem_cliffordHierarchy_three` |
| §2, Eq. (1), Eq. (2) | Schur product $C_1 * C_2$, inclusion-exclusion, $2^m$-divisibility | `schurCode`, `hammingNorm_sum_inclusionExclusion_card`, `isDivisible_pow_two_prod_dvd` |
| §2, Eq. (3) | Signed CSS group $\mathcal{S}$, code space $\mathcal{Q}_{\mathcal{S}}$, CSS distances $d_X, d_Z, d_{\min}$ | `signedCSSStabilizerGroup`, `signedCSSCodeSpace`, `finrank_signedCSSCodeSpace`, `cssXDist`, `cssZDist`, `cssMinDist` |
| §2, Eq. (4), Eq. (5) | Projector $P_{\mathcal{S}}$, rescaled map $\sqrt{|C_2|} P_{\mathcal{S}}$, encoded kets $|0^k\rangle_L, |a\rangle_L$ | `signedCSSProj`, `signedCSSMap`, `signedCSSMap_not_idempotent`, `signedCSSMap_ket_sZ`, `encodedZeroKet`, `encodedKet`, `encodedKet_eq_sum`, `RealizesLogicalUnitary`, `RealizesLogicalTwoBlockUnitary` |
| §3.1, Eq. (6), Eq. (7) | Systematic form $G_C = [I_k \mid A]$ and Step 1 codes $C_1, C_2$ | `systematicGenMatrix`, `systematicCode`, `exists_isPermutationEquivalent_systematic`, `step1Code₁`, `step1Code₂`, `step1CosetBasis`, `step1Code₂_le_step1Code₁` |
| App. A, Proposition 21 | Divisibility of row products of $A$, $w_H(r) \equiv -1 \pmod{2^m}$, full row rank | `proposition_6_part1`, `proposition_6_part2`, `proposition_6_part3` |
| App. A, Proposition 22 | $2^m$-divisibility of $C_2$, $2^{m-1} \mid w_H(x * y)$, $w_H(y_a) \equiv -w_H(a) \pmod{2^m}$ | `proposition_22_part1`, `proposition_22_part2`, `proposition_22_part3` |
| §3.1, Lemma 1 | Dimensions of $C_1, C_2$, minimum distances $\ge t$, self-duality $C_2 = C_1^{\perp}$ | `lemma_7_dim`, `lemma_7_dist`, `lemma_7_selfDual` |
| §3.1, Remark 2 | Non-trivial stabilizers of $\mathrm{CSS}(C_1, C_2)$ have weight $\ge t$ | `remark_10` |
| §3.1, Lemma 3 | $\mathrm{CSS}(C_1, C_2)$ is an $[[n - t, t, \ge t]]_2$ CSS code | `lemma_9a` |
| §3.1, Lemma 4 | Repetition dimensions and distances $d_X^{(p)} = 2^p d_X$, $d_Z^{(p)} = d_Z$ | `repPowTwoCode`, `lemma_11_dim`, `lemma_11_dist` |
| §3.1, Remark 5 | Stabilizer weights in $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ | `remark_13_stabilizers` |
| §3.1, Lemma 6 | $\mathrm{CSS}(C_1^{(p)}, C_2^{(p)})$ is a $[[2^p(n - t), t, \ge t]]_2$ CSS code | `lemma_13_params` |
| §3.2, Lemma 7 | Transversal $R_Z(\pi/2^l)$ realizes logical $(R_Z(\pi/2^{l-p}))^{\dagger}$ or $I$ | `lemma_16_action_ket`, `lemma_16_rotation`, `lemma_16_identity` |
| §3.3 | Asymptotic rate, relative distance, asymptotic goodness, self-dual CSS | `codeRate`, `codeRelDist`, `IsAsymptoticallyGoodParams`, `IsAsymptoticallyGoodCSSFamily`, `IsSelfDualCSS` |
| §3.3, Lemma 8 | Asymptotically good CSS codes realizing logical $S^{\dagger}$ via $R_Z(\pi/2^l)$ + sharp rate | `lemma_8`, `lemma_8_sharp_asymptotic_bound`, `lemma_8_proof_rate_bound_false` |
| §3.3, Remark 9 | Linear stabilizer weights (non-LDPC) in the Lemma 8 family | `linear_stabilizer_weights_remark` |
| §3.3 & App. B | Transversal $H$, $S = S^{\dagger} Z$, two-block $\mathrm{CZ}$, and 1-/2-qubit Cliffords | `selfDualCSS_transversal_hadamard`, `step1_selfDualCSS_transversal_hadamard`, `step1_selfDualCSS_transversal_S_via_Z`, `step1_transversal_cz`, `step1_selfDualCSS_realizes_oneQubitClifford`, `step1_selfDualCSS_realizes_twoQubitClifford` |
| §3.3, Theorem 10 | Asymptotically good self-dual CSS codes realizing logical transversal Clifford group | `main_theorem_asymptotic_clifford` |
| §3.3, Theorem 11 | Asymptotically good CSS-T codes realizing logical transversal $S^{\dagger}$ | `theorem_11` |
| §4, Theorem 12 & Remark 13 | CSS-T characterization mod $8$ and $s_X$-independence | `IsCSST`, `theorem_3_cssT_iff`, `isCSST_sX_independent` |
| App. C, Corollary 23 | CSS-T characterization over coset representatives $C_1 / C_2$ | `corollary_4_cssT_cosetSet_iff`, `corollary_4_cssT_cosetRep_iff` |
| §4, Lemma 14 | Finite basis-level CSS-T characterization mod $8, 4, 2$ | `lemma_21_span_iff`, `lemma_21_basis_iff` |
| §4, Corollary 15 | Necessary condition $C_2 * C_1 \subseteq C_1^{\perp}$ | `corollary_22_schurCode_le_euclideanDual` |
| §4, Example 16 | $[36, 6] / [36, 5]$ counterexample with $C_2 * C_1 \subseteq C_1^{\perp}$ and no CSS-T $s_Z$ | `ceC₁`, `ceC₂`, `schurCode_ceC₂_ceC₁_le_euclideanDual`, `ce_x5_mul_y1_eq`, `hammingNorm_ce_prod_eq_five`, `ex_counterexample_not_cssT` |
| §4.1 | $[[24, 2]]$ counterexample to unsigned RCNP2020 identity condition | `rcnp2020_gap_counterexample` |
| App. D, Lemma 24 | Action of transversal $T^{\otimes n}$ on encoded states $|a\rangle_L$ | `lemma_6` |
| §4.1, Theorem 17 | Revised CSS-T logical-identity characterization | `theorem_19`, `theorem_19_quotient` |
| §4.2, Theorem 18 | Revised CSS-T logical transversal-$T$ characterization | `theorem_20` |
| §4.3, Lemma 19 & Remark 20 | Doubled CSS codes with $s_Z = (1, 0)$ vs. $s_Z = 0$ | `lemma_19`, `sZ_contrast_remark` |

# Heterogeneous Demand-Private Coded Caching: Exact Characterization for Two Users and Two Files

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eswar and Ravi, *"Heterogeneous Demand-Private Coded Caching: Exact Characterization for Two Users and Two Files"* (`arXiv:2610.13914v1`).

## Formalization Notes

The notes below record statement and proof-step discrepancies identified while formalizing Tati V D N Eswar and Jithin Ravi, *"Heterogeneous Demand-Private Coded Caching: Exact Characterization for Two Users and Two Files"*, `arXiv:2610.13914v1` (compiled source in the source archive).

---

### 1. Shared-Randomness Alphabet Budget in One-Shot vs. Blocklength-Normalized Achievability

- **Source location (`arXiv:2610.13914v1`)**:
  - `model.tex`, Section II, lines 27, 40–51, 105–122, and 171 (compiled equations `(6)`–`(7)`, `(19)`–`(20)`, and the achievability definition at line 171),
  - `results.tex`, Section III-B, Theorem 2,
  - `converse.tex`, Section IV-B, compiled equation `(59)` at `converse.tex` line 34 (see also equations `(60)`, `(63)`, `(79)`, and `(87)`).
- **Note**:
  In `model.tex` equations `(6)`–`(7)` (lines 40–51), the local cache encoding function is $C_k : \mathcal{S}_k \times \prod_{i=0}^{N-1} [2^{F_i}] \to [2^{M_k}]$ and the cache content available to user $k$ is defined as the pair $Z_k = (C_k(S_k, \overline{W}), S_k)$, where $\mathcal{S}_k$ is an arbitrary finite alphabet with no cardinality or entropy budget constraint. The achievability definition (`model.tex` line 171) defines a rate $R$ to be achievable with demand privacy whenever a single-shot scheme exists for $(N, K, \mathbf{M}, \mathbf{F}, R)$, and Theorem 2 (`results.tex`, Section III-B) asserts that for $N = K = 2$ and $F_0 \ge F_1$, such a tuple exists if and only if `(DP1)`–`(DP8)` hold. However, the converse proof in `converse.tex` equation `(59)` (line 34) bounds
  $$H(Z_0 \mid D_0 = 0, D_1 = 1) \le M_0,$$
  which does not hold in the literal one-shot model when $|\mathcal{S}_0| > 1$ because $Z_0$ includes the uncharged secret key $S_0$.
- **Lean counterexample**:
  `Papers.arxiv_2610_13914.exists_oneShot_violating_dp1` in [`Papers/arxiv_2610_13914/Model.lean`](Papers/arxiv_2610_13914/Model.lean) constructs an explicit one-shot `DemandPrivateScheme 2 2 ![0, 2] ![1, 1] pD` (for any independent demand distribution `pD`) with $F_0 = F_1 = 1$, $M_0 = 0$, $M_1 = 2$, and $\mathcal{S}_0 = \{0, 1\}$ (a 1-bit uniform secret key shared between the server and User 0). User 1 caches both files $(W_0, W_1)$, and the server broadcasts $X_{\overline{D}} = W_{D_0} \oplus S_0 \bmod 2$. Both zero-error decodability and information-theoretic demand privacy hold identically, while $R_{\max} = 1 < 2 = F_0 + F_1 - 2 M_0$, violating `(DP1)`.
- **Amended formal statement**:
  Following standard information-theoretic coded caching conventions (and matching the paper's own achievability constructions, which use constant-size secret keys $|\mathcal{S}_k| = 2$ across arbitrarily large file splits), `IsAchievablePrivateTuple` in [`Papers/arxiv_2610_13914/Model.lean`](Papers/arxiv_2610_13914/Model.lean) formalizes normalized blocklength-$n$ achievability with vanishing shared-randomness rate $\frac{1}{n_m}\log_2 |\mathcal{S}_k^{(m)}| \to 0$ as $n_m \to \infty$. Under this formulation, Theorem 2 (`exact_tradeoff_iff` in [`Papers/arxiv_2610_13914/MainTheorem.lean`](Papers/arxiv_2610_13914/MainTheorem.lean)) holds as an exact equivalence.

---

### 2. One-Shot Broadcast Overhead in the Virtual-User Reduction Proof

- **Source location (`arXiv:2610.13914v1`)**:
  - `apdx.tex`, Appendix A, line 17 (prose immediately following compiled equation `(92)` in the proof of Theorem 1).
- **Note**:
  In `apdx.tex` line 17, given an $(N, NK, \mathbf{M}_{\mathrm{exp}}, \mathbf{F}, R)$ $\mathcal{D}_{\mathcal{RS}}$-non-private scheme with delivery encoder $E^{(np)}$, the proof constructs the demand-private broadcast
  $$X_{\overline{D}} = \bigl(E^{(np)}(\overline{W}, \overline{D}^{(np)}),\; \overline{S} \ominus \overline{D}\bigr)$$
  and states that it achieves *"the identical transmission rate $R$"*. Because $\overline{S} \ominus \overline{D}$ ranges over $[N]^K$, encoding the pair $(E^{(np)}(\overline{W}, \overline{D}^{(np)}), \overline{S} \ominus \overline{D})$ in a single shot requires $R + K\lceil\log_2 N\rceil$ bits rather than $R$ bits whenever $N \ge 2$ and $K \ge 1$.
- **Lean witness**:
  `Papers.arxiv_2610_13914.oneShot_drs_overhead_example` in [`Papers/arxiv_2610_13914/MainTheorem.lean`](Papers/arxiv_2610_13914/MainTheorem.lean) evaluates the one-shot virtual-user reduction `RestrictedDemandNonPrivateScheme.toDemandPrivateScheme` on the zero-rate $(2, 4, (2, 2, 2, 2), (1, 1), 0)$ $\mathcal{D}_{\mathcal{RS}}$-non-private scheme (where every user caches both 1-bit files), showing that the resulting one-shot demand-private scheme transmits `maxRate = 2 > 0` bits to convey $\overline{S} \ominus \overline{D} \in \{0, 1\}^2$.
- **Amended formal statement**:
  `RestrictedDemandNonPrivateScheme.toDemandPrivateScheme` in [`Papers/arxiv_2610_13914/RestrictedDemand.lean`](Papers/arxiv_2610_13914/RestrictedDemand.lean) establishes the exact single-shot transmission rate $R + K\lceil\log_2 N\rceil$ (`toDemandPrivateScheme_maxRate`), and `IsAchievablePrivateTuple.of_restrictedDemand_seq` together with the single-scheme corollary `IsAchievablePrivateTuple.of_restrictedDemand` prove that in the normalized blocklength-$n$ limit the $O(1)/n_m$ overhead vanishes, achieving the exact normalized rate $R$ stated in Theorem 1.

---

### 3. Implicit Domain Hypotheses Made Explicit

- **Source location (`arXiv:2610.13914v1`)**:
  - `model.tex`, Section II, Remark 1 (lines 141–167, compiled equations `(23)`–`(24)`),
  - `results.tex`, Section III-B, Theorem 2 and Corollary 1,
  - `apdx2.tex`, Appendix C, line 741 ($0 < F_1 \le F_0$).
- **Note**:
  1. **Remark 1 ($K \ge 2$ and positive demand probabilities)**: Equation `(23)` in `model.tex` uses a second user $i \ne k$ to deduce $I(\overline{D}; X_{\overline{D}}) = 0$, which fails when $K = 1$ because `(DP)` demand privacy $I(\overline{D}_{-0}; Z_0, X_{\overline{D}}, D_0) = 0$ holds vacuously for a single user. Similarly, equality of conditional entropies $H(X_{\overline{D}} \mid \overline{D} = \overline{d}_1) = H(X_{\overline{D}} \mid \overline{D} = \overline{d}_2)$ requires the conditioning events $\overline{D} = \overline{d}_1$ and $\overline{D} = \overline{d}_2$ to have positive probability (which holds everywhere for the uniform demand distribution of `model.tex` line 166).
  2. **Nonnegativity of physical bit-lengths**: File sizes $F_0, F_1$, cache capacities $M_0, M_1$, and broadcast rate $R$ are physically nonnegative quantities, whereas the affine inequalities `(DP1)`–`(DP8)` remain algebraically defined on all of $\mathbb{R}$. Additionally, `apdx2.tex` line 741 assumes $0 < F_1 \le F_0$, whereas the polyhedral partition and achievability proof hold on $0 \le F_1 \le F_0$.
- **Lean witness & formalized statements**:
  - `Papers.arxiv_2610_13914.exists_oneUser_violating_remark1` in [`Papers/arxiv_2610_13914/Model.lean`](Papers/arxiv_2610_13914/Model.lean) constructs a valid $1$-user ($K = 1$) demand-private scheme under uniform demands whose conditional broadcast entropies differ ($1 \ne 0$) and for which $I(\overline{D}; X_{\overline{D}}) \ne 0$, proving $2 \le K$ is sharp. `DemandPrivateScheme.mutualInfoBitsRV_demand_tx_eq_zero` and `DemandPrivateScheme.cond_tx_entropy_eq` make `2 ≤ K` and `demandMeasure N K pD {d₁} ≠ 0`, `demandMeasure N K pD {d₂} ≠ 0` explicit.
  - Theorem 2 (`exact_tradeoff_iff` and `exact_tradeoff_iff_nonneg`, witnessed by the strictly heterogeneous example `exact_tradeoff_heterogeneous_witness`) and Corollary 1 (`exact_tradeoff_swap_files_iff`, `exact_tradeoff_swap_files_iff_nonneg`, `exact_tradeoff_general_iff`, `exact_tradeoff_general_iff_nonneg`) in [`Papers/arxiv_2610_13914/MainTheorem.lean`](Papers/arxiv_2610_13914/MainTheorem.lean) make $0 \le F_1 \le F_0$ (resp. $0 \le F_0 \le F_1$, $0 \le F_0, F_1$) and $0 \le M_0, M_1, R$ explicit.

## Source & Attribution

- **Title**: *Heterogeneous Demand-Private Coded Caching: Exact Characterization for Two Users and Two Files*
- **Author(s)**: Tati V D N Eswar, Jithin Ravi
- **Copyright**: Copyright © 2026 Tati V D N Eswar, Jithin Ravi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13914 (`arXiv:2610.13914v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All formalizable definitions, remarks, lemmas, claims, theorems, and corollaries in the compiled LaTeX source (`main.tex` through `\end{document}`):
  1. System model (`model.tex`, Section II): finite product probability spaces for independent files, per-user shared randomness, and independent user demands; bit-level Shannon and conditional entropy calculus; one-shot $(N, K, \mathbf{M}, \mathbf{F})$ demand-private coded caching schemes (eqs. `(6)`–`(22)`); Remark 1 (eqs. `(23)`–`(24)`) on demand-independence of the broadcast transmission; and normalized blocklength-$n$ achievability (`IsAchievablePrivateTuple`).
  2. General virtual-user reduction (`results.tex`, Section III-A & `apdx.tex`, Appendix A): Definition 1 (eqs. `(25)`–`(27)`) of $\mathcal{D}_{\mathcal{RS}}$-non-private heterogeneous schemes, Theorem 1 in both one-shot and normalized blocklength-$n$ forms (`toDemandPrivateScheme`, `of_restrictedDemand_seq`, `of_restrictedDemand`), and the stronger library-leakage secrecy property $I(\overline{D}_{-k}; Z_k, X_{\overline{D}}, D_k, \overline{W}) = 0$ (`discussion.tex`, eq. `(90)`).
  3. Exact trade-off for $N = K = 2$ (`results.tex`, Section III-B): Theorem 2 characterizing the normalized demand-private memory–rate region via `(DP1)`–`(DP8)` for $0 \le F_1 \le F_0$, and Corollary 1 extending the characterization to $0 \le F_0 \le F_1$ (and arbitrary $F_0, F_1 \ge 0$) via file-relabeling symmetry.
  4. Achievability & polyhedral geometry (`results.tex`, Section IV-A; `plots.tex`, Table III; `apdx2.tex`, Appendices B–C): explicit $\mathcal{D}_{\mathcal{RS}}$-non-private schemes for all 14 corner vertices $V_1, \dots, V_9'$ (including the four non-trivial schemes at $V_2, V_3, V_4, V_5$), Claim 1 proving complete coverage of $[0, F_0 + F_1]^2$ and pairwise disjoint interiors of $\mathcal{R}_1, \dots, \mathcal{R}_8$, and convex-hull memory-sharing synthesis.
  5. Information-theoretic converse (`results.tex`, Section IV-B / `converse.tex`): Lemma 1 (eqs. `(55)`–`(56)`) on conditional distributional equivalences under demand privacy, one-shot entropy lower bounds for `(DP1)`–`(DP8)` (eqs. `(57)`–`(89)`), and the asymptotic normalized converse.
  6. Operational properties (`discussion.tex`, Section V): non-monotonic piecewise-linear cache saturation threshold $M_1^{\mathrm{sat}}(M_0)$, rate invariance above saturation, and zero privacy rate penalty in regions $\mathcal{R}_7 \cup \mathcal{R}_8$.
- **Standing conventions & source discrepancies**: Implicit domain hypotheses (`2 ≤ K` and positive demand probabilities in Remark 1, and nonnegativity `0 ≤ F₀, F₁, M₀, M₁, R`) are made explicit in theorem signatures, while `0 < F₁ ≤ F₀` in `apdx2.tex` line 741 is generalized to `0 ≤ F₁ ≤ F₀`. See `## Formalization Notes` for full details and compiling Lean witnesses (`exists_oneShot_violating_dp1`, `oneShot_drs_overhead_example`, `exists_oneUser_violating_remark1`).

## Module Structure

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2610_13914/Model.lean`](Papers/arxiv_2610_13914/Model.lean) | `model.tex` (Section II, eqs. `(1)`–`(24)`, Remark 1) | Canonical product probability space, bit-entropy calculus, `DemandPrivateScheme`, Remark 1 (`cond_tx_entropy_eq`), `IsAchievablePrivateTuple`, `exists_oneShot_violating_dp1`, and `exists_oneUser_violating_remark1`. |
| [`Papers/arxiv_2610_13914/RestrictedDemand.lean`](Papers/arxiv_2610_13914/RestrictedDemand.lean) | `results.tex` (Section III-A, Def. 1, Table I, Thm. 1), `apdx.tex`, `discussion.tex` eq. `(90)` | `RestrictedDemandNonPrivateScheme`, virtual-user reduction (`toDemandPrivateScheme`, `toDemandPrivateScheme_maxRate`, `of_restrictedDemand_seq`, `of_restrictedDemand`), `stronger_secrecy`, and block-concatenation algebra. |
| [`Papers/arxiv_2610_13914/Polytope.lean`](Papers/arxiv_2610_13914/Polytope.lean) | `results.tex` (`(DP1)`–`(DP8)`, Table II, Claim 1), `plots.tex` (Table III), `apdx2.tex` (App. C), `discussion.tex` | Eight linear bounds `dpBound`, 14 vertices `dpVertex`, regions `dpRegion`, partition theorems (`iUnion_dpRegion_eq_square`, `disjoint_interior_dpRegion`), convex-hull decomposition, and `satThreshold`. |
| [`Papers/arxiv_2610_13914/VertexSchemes.lean`](Papers/arxiv_2610_13914/VertexSchemes.lean) | `results.tex` (Section IV-A), `apdx2.tex` (App. B) | Explicit $\mathcal{D}_{\mathcal{RS}}$-non-private schemes `schemeV1`–`schemeV6` and `exists_vertex_drs_scheme` realizing all 14 corner vertices for $F_0 = 6q + r, F_1 = 6q$. |
| [`Papers/arxiv_2610_13914/Achievability.lean`](Papers/arxiv_2610_13914/Achievability.lean) | `results.tex` (Section IV-A, Thm. 2 achievability, Cor. 1) | Convex-hull memory-sharing achievability `isAchievablePrivateTuple_of_satisfiesDPBounds` and file-swap symmetry `DemandPrivateScheme.swapFiles`. |
| [`Papers/arxiv_2610_13914/Converse.lean`](Papers/arxiv_2610_13914/Converse.lean) | `converse.tex` (Section IV-B, Lemma 1, `(DP1)`–`(DP8)` converse) | User-exchange symmetry `DemandPrivateScheme.swapUsers`, Lemma 1 (`cond_law_priv_user0`, `cond_law_priv_user1`), one-shot bounds `oneShot_dp1`–`oneShot_dp8`, and normalized converse `isAchievablePrivateTuple_imp_satisfiesDPBounds`. |
| [`Papers/arxiv_2610_13914/MainTheorem.lean`](Papers/arxiv_2610_13914/MainTheorem.lean) | `results.tex` (Thm. 2, Cor. 1), `discussion.tex` | Exact trade-off equivalences `exact_tradeoff_iff`, `exact_tradeoff_swap_files_iff`, `exact_tradeoff_general_iff`, `exact_tradeoff_general_iff_nonneg`, optimal rate `optPrivateRate` saturation/penalty theorems, `oneShot_drs_overhead_example`, and `exact_tradeoff_heterogeneous_witness`. |

# Stability Analysis of Generalized Multi-Source Weber Problems (`arXiv:2609.16703v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of *Stability Analysis of Generalized Multi-Source Weber
Problems* by N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen (`arXiv:2609.16703v1`).

## Formalization Notes

**Paper**: N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized
Multi-Source Weber Problems*, `arXiv:2609.16703v1` (15 Sep 2026), compiled from
`HLNY-GMWP-260915.tex`.

All main theorems, propositions, and lemmas of `arXiv:2609.16703v1` hold as stated. During the
formalization of the illustrative examples and intermediate proof steps, three minor
discrepancies were identified in `HLNY-GMWP-260915.tex` (`arXiv:2609.16703v1`), none of which
affect the paper's main stability conclusions. Each note below cites the compiled source location,
points to a compiling Lean counterexample on canonical Euclidean carriers satisfying all standing
assumptions of the paper ($n \ge 1$, $1 \le k \le m$, and compact convex $F \subseteq \mathbb{R}^n$
with $0 \in \mathrm{int}(F)$), and records the repaired Lean statement.

---

### 1. Coordinate-Permutation Branches in Example 4.4

- **Source location**: Section 4, Example 4.4 (`HLNY-GMWP-260915.tex`, lines 600–609,
  `arXiv:2609.16703v1`).
- **Statement note**: For $n = 1$, $m = 3$, $k = 2$, $F = \mathbb{B}[0; 1]$, $\bar{a} = (0, 1, 2)$,
  and $a_\ell = (0, 1, 2 + 1/\ell)$ ($\ell \ge 1$), the displayed expressions write
  $$S(\bar{a}) = ([0, 1] \times \{2\}) \cup (\{0\} \times [1, 2]), \qquad
    S(a_\ell) = [0, 1] \times \{2 + 1/\ell\}.$$
  Because $S(a) \subseteq \mathbb{R}^{nk} = \mathbb{R}^2$ consists of ordered facility pairs
  $x = (x_1, x_2)$ (Eq. (4), lines 323–325, and Definition 4.3, lines 592–596) and the objective
  $f((x_1, x_2), a) = \sum_{i=1}^3 \min\{|x_1 - a^i|, |x_2 - a^i|\}$ is symmetric in $(x_1, x_2)$,
  the global optimal solution sets in $\mathbb{R}^2$ are invariant under swapping the two
  coordinates and therefore also contain the reflected branches
  $(\{2\} \times [0, 1]) \cup ([1, 2] \times \{0\})$ at $\bar{a}$ and
  $\{2 + 1/\ell\} \times [0, 1]$ at $a_\ell$.
- **Lean counterexamples**:
  - `Papers.arxiv_2609_16703.MultiSourceWeber.ex44_swapped_mem_and_notMem_unswapped`
    (`GlobalStability.lean`): proves that $(2, 0) \in S(\bar{a})$ while
    $(2, 0) \notin ([0, 1] \times \{2\}) \cup (\{0\} \times [1, 2])$.
  - `Papers.arxiv_2609_16703.MultiSourceWeber.ex44_perturbed_swapped_mem_and_notMem_unswapped`
    (`GlobalStability.lean`): proves that $(3, 0) \in S(a_1)$ while
    $(3, 0) \notin [0, 1] \times \{3\}$.
- **Amended statements & impact**:
  - `Papers.arxiv_2609_16703.MultiSourceWeber.gmwpGlobalSol_ex44BaseData_eq` and
    `Papers.arxiv_2609_16703.MultiSourceWeber.gmwpGlobalSol_ex44PerturbedData_eq`
    (`GlobalStability.lean`) establish the exact symmetric characterizations of $S(\bar{a})$ and
    $S(a_\ell)$.
  - Every point $(x_1, x_2) \in \{2 + 1/\ell\} \times [0, 1]$ satisfies $x_1 = 2 + 1/\ell > 1/2$,
    so the coordinate-swapped branch is likewise disjoint from
    $V = (-1/2, 1/2) \times (1, 3/2)$
    (`Papers.arxiv_2609_16703.MultiSourceWeber.gmwpGlobalSol_ex44PerturbedData_inter_eq_empty`).
    Consequently, both non-semicontinuity conclusions of Example 4.4 and Remark 4.5 hold unchanged
    (`Papers.arxiv_2609_16703.MultiSourceWeber.not_isLowerSemicontinuousAt_gmwpGlobalSol_ex44` and
    `Papers.arxiv_2609_16703.MultiSourceWeber.not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44`).

---

### 2. Inactive Facilities in the Proof of Theorem 5.7

- **Source location**: Section 5, proof of Theorem 5.7 (`HLNY-GMWP-260915.tex`, lines 820–830,
  `arXiv:2609.16703v1`).
- **Proof-step note**: Letting $\widehat{J} = \{j \in J \mid \bar{A}[\bar{x}^j] \neq \emptyset\}$,
  lines 820–829 deduce from the local decomposition
  $f(x, \bar{a}) = \sum_{j \in \widehat{J}} \phi_j(x^j)$ on $\mathbb{B}(\bar{x}; \varepsilon_2)$
  and strict convexity of each $\phi_j$ ($j \in \widehat{J}$) that $f(\cdot, \bar{a})$ is strictly
  convex on $\mathbb{B}(\bar{x}; \varepsilon)$ and hence that $\bar{x}$ is a strict local optimal
  solution at $\bar{a}$. When $J \setminus \widehat{J} \neq \emptyset$ (a regime explicitly
  permitted by Theorem 5.7 and treated in Eq. (32), lines 809–813), the local expression
  $\sum_{j \in \widehat{J}} \phi_j(x^j)$ is independent of the inactive facility coordinates $x^j$
  ($j \in J \setminus \widehat{J}$), so small perturbations of $\bar{x}^j$ for $j \notin
  \widehat{J}$ leave $f(x, \bar{a})$ constant in dimension $n \ge 1$.
- **Lean counterexample to the intermediate strict-optimality claim**:
  - `Papers.arxiv_2609_16703.MultiSourceWeber.ex57UnattractiveData` and
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex57UnattractiveWitness` (`FermatTorricelli.lean`):
    with $n = 2$, $m = 3$, $k = 2$ ($1 \le k \le m$),
    $F = \mathbb{B}[0; 1] \subseteq \mathbb{R}^2$ strictly convex, pairwise distinct demand points
    $\bar{a} = ((-1, 0), (1, 0), (0, \sqrt{3}))$, and $\bar{x} = ((0, \sqrt{3}/3), (100, 0))$, all
    hypotheses of Theorem 5.7 hold
    (`Papers.arxiv_2609_16703.MultiSourceWeber.injective_ex57UnattractiveData`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex57Unattractive_mem_graph_gmwpLocalSol`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.pairwise_disjoint_attractionSet_ex57Unattractive`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.not_collinear_active_attractionSet_ex57Unattractive`),
    while $\bar{x}$ is not a strict local optimal solution
    (`Papers.arxiv_2609_16703.MultiSourceWeber.not_isGMWPStrictLocalMin_ex57Unattractive`).
- **Amended proof & statements**:
  - **Theorem 5.7 holds as stated without extra hypotheses**:
    `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear`
    (`LocalStability.lean`) proves Theorem 5.7 with exact 1-to-1 hypotheses by noting that the
    strict attraction inequalities persist on a joint neighborhood of $(\bar{x}, \bar{a})$, applying
    parametric Weierstrass perturbation independently to each active cluster objective ($j \in
    \widehat{J}$), and holding inactive facilities fixed at $x^j = \bar{x}^j$ ($j \notin
    \widehat{J}$).
  - **Strict local optimality when $\widehat{J} = J$**:
    `Papers.arxiv_2609_16703.MultiSourceWeber.isGMWPStrictLocalMin_of_disjoint_nonCollinear_of_forall_isAttractive`
    (`LocalStability.lean`) establishes the intermediate strict local optimality claim whenever all
    facilities are attractive.

---

### 3. Singleton Attraction Set in Example 5.9

- **Source location**: Section 5, Example 5.9 (Eq. (33), `HLNY-GMWP-260915.tex`, lines 844–851,
  `arXiv:2609.16703v1`).
- **Statement note**: For $n = 2$, $m = 4$, $k = 2$, Euclidean norm $\rho_F = \|\cdot\|$,
  $\bar{A} = \{(-1, 0), (1, 0), (0, \sqrt{3}), (100, 0)\}$, and
  $\bar{x} = ((0, \sqrt{3}/3), (100, 0))$, line 850 states that conditions (i) and (ii) of
  Theorem 5.7 are satisfied and invokes Theorem 5.7 to deduce inner semicontinuity of
  $S_{\mathrm{loc}}$ at $(\bar{a}, \bar{x})$. Here the attraction set of $\bar{x}^2 = (100, 0)$ is
  the nonempty singleton $\bar{A}[\bar{x}^2] = \{(100, 0)\}$
  (`Papers.arxiv_2609_16703.MultiSourceWeber.attractionSet_ex59_one`), so $2 \in \widehat{J}$.
  Under standard affine collinearity — matching the single-line condition
  $\bar{A}[\bar{x}^j] \subseteq \mathcal{L}(u, v)$ used in the proof of Lemma 5.6 (lines 782–783)
  — any singleton set is collinear, and the single-point term $z \mapsto \|z - (100, 0)\|$ is
  affine along rays from $(100, 0)$ rather than strictly convex on $\mathbb{B}((100, 0); 1/100)$.
- **Lean counterexamples to literal condition (ii) at $j = 2$**:
  - `Papers.arxiv_2609_16703.MultiSourceWeber.nonempty_and_collinear_attractionSet_ex59_one`
    (`FermatTorricelli.lean`): proves $\bar{A}[\bar{x}^2] \neq \emptyset$ and
    `Collinear ℝ (attractionSet ... 1)`.
  - `Papers.arxiv_2609_16703.MultiSourceWeber.not_strictConvexOn_ball_norm_sub_ex59_three`
    (`FermatTorricelli.lean`): proves that $z \mapsto \|z - \bar{a}^4\|$ is not strictly convex on
    $\mathbb{B}(\bar{x}^2; 1/100)$.
- **Amended statements & impact**:
  - **Example 5.9's conclusions hold directly**: Because $\bar{x}^2 = \bar{a}^4 = (100, 0)$ is the
    unique strict minimizer of $z \mapsto \|z - \bar{a}^4\|$, $\bar{x}$ is a strict local optimal
    solution on $\mathbb{B}(\bar{x}; 1/100)$
    (`Papers.arxiv_2609_16703.MultiSourceWeber.gmwpObj_ex59_lt_of_mem_ball_one_div_100`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.isGMWPStrictLocalMin_ex59`). Applying Theorem 5.2
    yields inner semicontinuity of $S_{\mathrm{loc}}$ at $(\bar{a}, \bar{x})$ while
    $\bar{x}^2 \in \bar{A}$
    (`Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex59Witness_one_mem_range_ex59BaseData`).
  - **Sharpened clustering theorem & $7$-point repair**:
    `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear_or_singleton`
    (`LocalStability.lean`) relaxes condition (ii) of Theorem 5.7 to allow each active attraction
    set $\bar{A}[\bar{x}^j]$ ($j \in \widehat{J}$) to be either non-collinear or equal to
    $\{\bar{x}^j\}$, covering Example 5.9 directly; additionally, the $7$-point planar configuration
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex59RepairedData` with witness
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex59RepairedWitness` (`FermatTorricelli.lean`)
    satisfies literal conditions (i) and (ii) of Theorem 5.7 on every active facility while
    maintaining $\bar{x}_{\mathrm{rep}}^2 \in \bar{A}_{\mathrm{rep}}$
    (`Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59Repaired`,
    `Papers.arxiv_2609_16703.MultiSourceWeber.ex59RepairedWitness_one_mem_range_ex59RepairedData`).

## Source & Attribution

- **Title**: *Stability Analysis of Generalized Multi-Source Weber Problems*
- **Authors**: N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen
- **Copyright**: Copyright © 2026 N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen (retained
  under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2609.16703v1 — formalized from `arXiv:2609.16703v1`
  (`HLNY-GMWP-260915.tex`, 15 Sep 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2609.16703.lean` and
  `Papers/arxiv-2609.16703/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2609.16703v1`, translating and
  formalizing its mathematical definitions, theorems, proofs, and illustrative examples in Lean 4.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, remark, and illustrative example in the
compiled source (`Sections 2–5` of `HLNY-GMWP-260915.tex`; `Sections 1` and `6` consist of
introductory motivation and concluding remarks) is formalized unconditionally in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external megatheorem
pillars, or unproven conjecture hypotheses are used; cited background properties — including
closedness and nonemptiness of the global optimal solution set $S(a)$ (`[LNTV, Theorem 3.2]`) and
positive-ray alignment under Minkowski gauge additivity on strictly convex bodies
(`[Mordukhovich & Nam, Proposition 8.13]`) — are proved directly from `Mathlib` and `TauCeti`.

### Canonical Mathematical Carriers

- **Ambient Euclidean and product spaces**: Demand points and facilities live in
  `EuclideanSpace ℝ (Fin n)` ($\mathbb{R}^n$), with $k$-facility and $m$-demand tuples modeled on
  the $\ell_2$ Euclidean product spaces `PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))`
  ($\mathbb{R}^{nk}$) and `PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))` ($\mathbb{R}^{nm}$),
  and joint arguments on `WithLp 2 (... × ...)` ($\mathbb{R}^{nk} \times \mathbb{R}^{nm}$).
- **Minkowski functional, polar set, and strict convexity**: Modeled directly via Mathlib's `gauge F`
  ($\rho_F$), `InnerProductSpace.oneSidedPolar F` ($F^\circ$), `StrictConvex ℝ F`,
  `StrictConvexOn ℝ Ω φ`, and `Collinear ℝ S`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2: Auxiliary results and problem settings | `Papers/arxiv_2609_16703/Preliminaries.lean` | Minkowski gauge & polar identities (Definition 2.1, Eq. (1), Lemma 2.2), compactness of generalized closed balls $\mathbb{B}_F[c; r]$ and $Q^k$ (Eq. (2), Lemma 2.3, Remark 2.4), set-valued semicontinuity & sequential closedness (Definition 2.5), parametric global solution upper semicontinuity (Eq. (3), Lemma 2.6), GMWP formulation, DC decomposition, and global/local/strict-local optimality (Eq. (4), Definition 2.9, Eq. (6)). |
| Section 3: Lipschitz stability for GMWPs | `Papers/arxiv_2609_16703/LipschitzStability.lean` | $m\sqrt{2}\|F^\circ\|$-Lipschitz continuity of the joint GMWP objective $f$ (Proposition 3.1), nonemptiness and closedness of $S(a)$ and attainment of $\mathcal{V}(a)$ (Definition 3.2), and $\sqrt{m}\|F^\circ\|$-Lipschitz continuity of the optimal value function $\mathcal{V}$ (Theorem 3.3). |
| Section 4: Stability analysis of global solution mappings | `Papers/arxiv_2609_16703/Preliminaries.lean`, `Papers/arxiv_2609_16703/GlobalStability.lean` | Natural clustering $\{A^1, \dots, A^k\}$, attraction sets $A[x^j]$, and facility removal (Eq. (11), Definition 4.1); generalized-ball localization $x^j \in \bigcap_{i \in I} \mathbb{B}_F[a^i; r^i]$ and compactness of $S(a)$ under pairwise distinct demand points (Theorem 4.2); $1\text{D}$ counterexample to lower and inner semicontinuity (Example 4.4, Remark 4.5); and upper semicontinuity of $S$ at pairwise distinct demand configurations (Theorem 4.6). |
| Section 5: Stability analysis of local solution mappings | `Papers/arxiv_2609_16703/LocalStability.lean`, `Papers/arxiv_2609_16703/FermatTorricelli.lean` | Inner semicontinuity of $S_{\mathrm{loc}}$ at strict local optimal solutions (Theorem 5.2); $1\text{D}$ interval example showing strict local optimality is not necessary (Example 5.3); strict convexity of $\sum_{i=1}^q \rho_F(z - a^i)$ for strictly convex $F$ and non-collinear demand points (Lemma 5.6); clustering inner semicontinuity of $S_{\mathrm{loc}}$ under disjoint attraction sets and non-collinear active clusters (Theorem 5.7); and $2\text{D}$ Euclidean Fermat–Torricelli benchmarks with $\bar{x}^2 \in \bar{A}$ (Example 5.9, Eq. (33)). |
| Umbrella export | `Papers/arxiv_2609_16703.lean` | Re-exports all five modules of the formalization. |

## Principal Formalized Theorems

- **Lemma 2.2**: `Papers.arxiv_2609_16703.MultiSourceWeber.gauge_smul_nonneg`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.gauge_add_le_of_zero_mem_interior`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.gauge_eq_zero_iff_of_isCompact`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.lipschitzWith_gauge_of_isCompact`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.mem_frontier_iff_gauge_eq_one`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isGreatest_inner_eq_gauge_oneSidedPolar`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.gauge_div_setNorm_polar_le_norm_and_norm_le`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.gauge_le_setNorm_mul_polar_mul_gauge_neg`.
- **Lemma 2.3 & Lemma 2.6**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.isCompact_genClosedBall`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isUpperSemicontinuousAt_paramGlobalSol`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isUpperSemicontinuousAt_paramGlobalSol_of_continuous_optVal`.
- **Proposition 3.1 & Theorem 3.3**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.lipschitzWith_gmwpJointObj`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.abs_gmwpObj_sub_le`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.lipschitzWith_gmwpOptVal`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.abs_gmwpOptVal_sub_le`.
- **Theorem 4.2 & Theorem 4.6**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.mem_iInter_genClosedBall_of_mem_gmwpGlobalSol`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isCompact_gmwpGlobalSol`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isUpperSemicontinuousAt_gmwpGlobalSol`.
- **Example 4.4 & Remark 4.5**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.not_isLowerSemicontinuousAt_gmwpGlobalSol_ex44`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.not_isInnerSemicontinuousAt_gmwpGlobalSol_ex44`.
- **Theorem 5.2, Example 5.3, Lemma 5.6 & Theorem 5.7**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_isGMWPStrictLocalMin`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex53`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.strictConvexOn_sum_gauge_sub`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear`.
- **Example 5.9 (Eq. (33))**:
  `Papers.arxiv_2609_16703.MultiSourceWeber.isGMWPStrictLocalMin_ex59`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.ex59Witness_one_mem_range_ex59BaseData`,
  `Papers.arxiv_2609_16703.MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59Repaired`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_16703'
lake exe module-system PaperLib Papers
```

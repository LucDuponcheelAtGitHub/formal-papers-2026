# The Sandpile Group of a Cone Over a Bi-Coconut Tree (`arXiv:2602.18621v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of Dorian Smith's paper *"The Sandpile Group of a Cone Over a Bi-Coconut Tree"*
(`arXiv:2602.18621v1`).

## Formalization Notes

The notes below record three minor statement and display discrepancies encountered while formalizing
Dorian Smith, *"The Sandpile Group of a Cone Over a Bi-Coconut Tree"*, `arXiv:2602.18621v1`
(`main.tex`). Each item cites its exact location in `arXiv:2602.18621v1`
and points to both the compiling counterexample and the amended statement in
`Papers/arxiv_2602_18621/`.

---

### 1. Prefactor Power of Two in Theorem 1.2

- **Compiled source location (`arXiv:2602.18621v1`)**: Section 1.2, Theorem 1.2
  (`main.tex` lines 235–244) and its restatement in Section 3
  (`main.tex` lines 877–886), compared with equation (27) (`main.tex` line 920)
  at the end of the proof of Theorem 1.2.
- **Note**: In the proof of Theorem 1.2, equation (27) (`main.tex`
  line 920) derives the ordinary generating function
  $$\sum_{p=1}^{\infty} t(p, s_1, s_2) x^{p-1}
    = 2^{s_1 + s_2 - 2} \cdot \frac{4 + 2(s_1 + s_2)(1 - x) + s_1 s_2 x}{1 - 3x + x^2},$$
  whereas the theorem statement (`main.tex` lines 241 and 883) writes the prefactor as
  $2^{s_1 + s_2 - 1}$ (twice as large). For instance, at $s_1 = s_2 = 1$ and $p = 1$,
  $t(1, 1, 1) = 8$, which matches the constant term $2^{1+1-2}(4 + 4) = 8$ of equation (27) rather
  than $2^{1+1-1}(4 + 4) = 16$.
- **Lean counterexamples**:
  - `Papers.arxiv_2602_18621.tGenSeries_ne_stated_prefactor` (for all $s_1, s_2 \in \mathbb{N}$ in
    `PowerSeries ℚ`) and `Papers.arxiv_2602_18621.tGenSeries_ne_stated_prefactor_one_one` (at
    $s_1 = s_2 = 1$, satisfying $s_1, s_2 \ge 1$) in
    `Papers/arxiv_2602_18621/SequencesAndGeneratingFunction.lean`.
  - `Papers.arxiv_2602_18621.tsum_tCount_pow_ne_stated_prefactor_one_one_quarter` (analytic real
    power series at $s_1 = s_2 = 1$ and $x = 1/4$, inside $|x| < (3 - \sqrt{5})/2$) in
    `Papers/arxiv_2602_18621/SequencesAndGeneratingFunction.lean`.
- **Amended statements**:
  `Papers.arxiv_2602_18621.tGenSeries_mul_denom`, `Papers.arxiv_2602_18621.tGenSeries_eq`,
  `Papers.arxiv_2602_18621.hasSum_tCount_pow`, and `Papers.arxiv_2602_18621.tsum_tCount_pow` in
  `Papers/arxiv_2602_18621/SequencesAndGeneratingFunction.lean`.

---

### 2. Boundary Case $(s_1, s_2) = (1, 1)$, $p \not\equiv 1 \pmod 3$ in Theorem 1.3

- **Compiled source location (`arXiv:2602.18621v1`)**: Section 1.2, Theorem 1.3
  (`main.tex` lines 249–270) and its restatement in Section 4
  (`main.tex` lines 948–972).
- **Note**: For $p \not\equiv 1 \pmod 3$ with $s_1$ or $s_2$ odd, the second branch of the
  displayed classification writes
  $$K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 3} \oplus \mathbb{Z}_{2a}.$$
  When $(s_1, s_2) = (1, 1)$ (so $T(p, 1, 1) \cong P_{p+2}$ is a path on $p + 2$ vertices), the
  exponent $s_1 + s_2 - 3 = -1$ is negative; in the Step 5 reduction (`main.tex` lines 1817–1885),
  splitting off two copies of $1$ requires $s_1 + s_2 \ge 3$. At $(p, s_1, s_2) = (2, 1, 1)$
  ($p = 2 \not\equiv 1 \pmod 3$, $s_1 = s_2 = 1$ odd), the invariant parameter is
  $a(2, 1, 1) = F_8 = 21$ and the spanning-tree count is
  $|K(\mathrm{Cone}(T(2, 1, 1)))| = t(2, 1, 1) = 21 = a$, so no direct summand isomorphic to
  $\mathbb{Z}_{2a} = \mathbb{Z}_{42}$ can occur. For $(s_1, s_2) = (1, 1)$ and all $p \ge 1$, the
  sandpile group is cyclic of order $a(p, 1, 1) = F_{2p+4}$, while the three-branch formula holds
  verbatim whenever $s_1 + s_2 \ge 3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2602_18621.biCoconut_sandpile_group_two_one_one_not_two_a` and
    `Papers.arxiv_2602_18621.biCoconut_sandpile_group_two_one_one_not_prod_two_a` (certifying on
    the concrete graph `SimpleGraph.coneGraph (biCoconutTree 2 1 1)`, satisfying $p \ge 2$ and
    $s_1, s_2 \ge 1$, that $K(\mathrm{Cone}(T(2, 1, 1)))$ is not isomorphic to $\mathbb{Z}_{2a}$ or
    $H \oplus \mathbb{Z}_{2a}$ for any abelian group $H$) in
    `Papers/arxiv_2602_18621/BiCoconutSNF.lean`.
- **Amended statements**:
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_one_one`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_odd_sum`,
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_odd_odd`, and
  `Papers.arxiv_2602_18621.biCoconut_sandpile_group_classification` in
  `Papers/arxiv_2602_18621/BiCoconutSNF.lean`.

---

### 3. Right-Hand Side Sign in Intermediate Equation (41)

- **Compiled source location (`arXiv:2602.18621v1`)**: Section 4.2 (Step 1), equation (41)
  (`main.tex` lines 1228–1233), compared with the preceding equation on
  lines 1222–1225 and column 1 of $M$ in equation (43) (`main.tex` lines
  1250–1265).
- **Note**: Rearranging
  $$(s_1 + 2)\bigl(F_{2p-2}\bar{e}_{\pi_{p-1}} - F_{2p-4}\bar{e}_{\pi_p}\bigr)
    = \sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1, j)}}
      + \bigl(F_{2p-4}\bar{e}_{\pi_{p-1}} - F_{2p-6}\bar{e}_{\pi_p}\bigr)$$
  by subtracting $F_{2p-4}\bar{e}_{\pi_{p-1}} - F_{2p-6}\bar{e}_{\pi_p}$ from both sides leaves
  $+\sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1, j)}}$ on the right-hand side rather than
  $-\sum_{j=1}^{s_1} \bar{e}_{\sigma_{(1, j)}}$ as printed in equation (41). Column 1 of the
  immediately following relation matrix $M$ in equation (43) (`main.tex` lines 1254–1259)
  uses the intended entries $(d, e, -1, \dots, -1, 0, \dots, 0)^T$, corresponding to
  $d\bar{e}_{\pi_{p-1}} + e\bar{e}_{\pi_p} - \sum_{j=1}^{s_1}\bar{e}_{\sigma_{(1, j)}} = 0$, so all
  subsequent steps in Section 4 are unaffected.
- **Lean counterexample**:
  `Papers.arxiv_2602_18621.endPath_rel_leftLeaves_ne_neg_two_one_one` (at $(p, s_1, s_2) =
  (2, 1, 1)$ in `coneSandpileGroup (biCoconutTree 2 1 1)`) in
  `Papers/arxiv_2602_18621/BiCoconutPresentation.lean`.
- **Formalized statement**:
  `Papers.arxiv_2602_18621.endPath_rel_leftLeaves` and
  `Papers.arxiv_2602_18621.sum_extendedRelMatrix_smul_eq_zero` in
  `Papers/arxiv_2602_18621/BiCoconutPresentation.lean`.

## Source & Attribution

- **Title**: *The Sandpile Group of a Cone Over a Bi-Coconut Tree*
- **Author(s)**: Dorian Smith
- **Copyright**: Copyright © 2026 Dorian Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18621 (`arXiv:2602.18621v1`, `arXiv:2602.18621`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For positive integers $p, s_1, s_2$, the **bi-coconut tree** $T(p, s_1, s_2)$ is formed from a path
$\pi_1, \dots, \pi_p$ on $p$ vertices by attaching $s_1$ leaves to $\pi_1$ and $s_2$ leaves to
$\pi_p$, generalizing the coconut tree $\mathrm{CT}(p, s) \cong T(p - 1, 1, s)$ studied by Reiner
and Smith. Adding an apex vertex $v_0$ adjacent to every vertex of $G$ produces the cone graph
$\mathrm{Cone}(G)$, whose **sandpile group** $K(\mathrm{Cone}(G))$ is the torsion subgroup of the
integer Laplacian cokernel (canonically isomorphic to $\mathbb{Z}^V / \mathrm{im}(\overline{L})$,
with cardinality equal to the spanning-tree number $\tau(\mathrm{Cone}(G))$ by Kirchhoff's
Matrix-Tree Theorem).

Every section and formalizable result of `arXiv:2602.18621v1` is formalized in Lean under standard
Lean axioms inside `namespace Papers.arxiv_2602_18621` (with zero custom axioms or external
megatheorems):

1. **Spanning-Tree Formula for $\mathrm{Cone}(T(p, s_1, s_2))$ (Section 1.2 & Section 2)**:
   For $p, s_1, s_2 \ge 1$, defining $b_n^{(s_1)} = b_{n-1}^{(s_1)} + b_{n-2}^{(s_1)}$ with
   $b_{-2}^{(s_1)} = 2^{s_1}$ and $b_{-1}^{(s_1)} = 2^{s_1 - 1}(s_1 + 2)$, the cone over
   $T(p, s_1, s_2)$ has spanning-tree count
   $$\tau(\mathrm{Cone}(T(p, s_1, s_2))) = t(p, s_1, s_2)
     := 2^{s_2 - 1}\bigl(2 b_{2p-3}^{(s_1)} + s_2 b_{2p-4}^{(s_1)}\bigr).$$
   Both the leaf deletion-contraction lemmas for cones and parallel-edge augmented cones
   $\mathrm{Cone}^{(+v)}(T)$ and the coconut-tree Fibonacci formulas for
   $\tau(\mathrm{Cone}(\mathrm{CT}(p, s)))$ and
   $\tau(\mathrm{Cone}^{(+\pi_1)}(\mathrm{CT}(p, s)))$ are proved from first principles via
   Kirchhoff's Matrix-Tree Theorem.
2. **Ordinary Generating Function & $(s_1, s_2)$-Symmetry (Section 1.2 & Section 3)**:
   Both in formal power series $\mathbb{Q}\llbracket X \rrbracket$ and as a convergent real series
   for $|x| < (3 - \sqrt{5})/2$,
   $$\sum_{p=1}^{\infty} t(p, s_1, s_2) x^{p-1}
     = 2^{s_1 + s_2 - 2} \cdot \frac{4 + 2(s_1 + s_2)(1 - x) + s_1 s_2 x}{1 - 3x + x^2},$$
   establishing symmetry $t(p, s_1, s_2) = t(p, s_2, s_1)$ and $a(p, s_1, s_2) = a(p, s_2, s_1)$
   for $a(p, s_1, s_2) := t(p, s_1, s_2) / 2^{s_1 + s_2 - 2}$.
3. **Sandpile Group Structure of $\mathrm{Cone}(T(p, s_1, s_2))$ (Section 1.2 & Section 4)**:
   Using leaf generation of $K(\mathrm{Cone}(T))$ (`closure_leaf_basisCosets_eq_top`), Fibonacci
   elimination along the path trunk, construction of the $(s_1 + s_2) \times (s_1 + s_2)$ leaf
   relation matrix $M'$ with $|\det(M')| = t(p, s_1, s_2)$, and explicit unimodular Smith normal
   form reductions across all residue classes of $p \bmod 3$ and parities of $(s_1, s_2)$ (plus a
   direct reduction for the star case $p = 1$), the sandpile group is completely classified for all
   $p, s_1, s_2 \ge 1$:
   - If $p \equiv 1 \pmod 3$:
     $K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 2} \oplus \mathbb{Z}_a$.
   - If $p \not\equiv 1 \pmod 3$ and $(s_1, s_2) = (1, 1)$:
     $K(\mathrm{Cone}(T(p, 1, 1))) \cong \mathbb{Z}_a$.
   - If $p \not\equiv 1 \pmod 3$, $s_1 + s_2 \ge 3$, and $s_1$ or $s_2$ is odd:
     $K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 3} \oplus \mathbb{Z}_{2a}$.
   - If $p \not\equiv 1 \pmod 3$ and $s_1, s_2$ are both even:
     $K(\mathrm{Cone}(T(p, s_1, s_2))) \cong \mathbb{Z}_2^{s_1 + s_2 - 4} \oplus \mathbb{Z}_4 \oplus
     \mathbb{Z}_a$.
4. **Left Comb Trees Answering Reiner–Smith Question 2.2 (Section 1.2 & Section 5)**:
   For every $p \ge 2$, the left comb tree $T_p$ on $2p - 1$ vertices has $\ell(T_p) = p$ leaves,
   while two $(2p - 2) \times (2p - 2)$ cofactors of $\overline{L}_{\mathrm{Cone}(T_p)}$ have odd
   determinant and determinant $\pm 2^{p-2}$, respectively. Their coprimality forces unit adjugate
   content, so $K(\mathrm{Cone}(T_p))$ is nontrivial cyclic and its minimum generator rank satisfies
   $\mu(\mathrm{Cone}(T_p)) = 1$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2602.18621v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.1–1.2 Preliminaries, Laplacians, Lemma 1.5, Theorem 1.6, tree families | `Papers/arxiv_2602_18621/GraphsAndPreliminaries.lean` | `IsSimpleLeaf`, `leafCount`, `lapMatrixInt`, `sandpileGroup`, `sandpileRank`, `coneReducedLaplacian`, `coneSandpileGroup`, `conePlusMultigraph`, `spanningTreeCount_cone_tree_leaf`, `spanningTreeCount_conePlus_tree_leaf`, `closure_leaf_basisCosets_eq_top`, `sandpileRank_coneGraph_le_leafCount_sub_one`, `coconutTree`, `biCoconutTree`, `leftCombTree` |
| §1.2 Recurrences & §3 Proof of Theorem 1.2 | `Papers/arxiv_2602_18621/SequencesAndGeneratingFunction.lean` | `bSeq`, `bSeq_even_step`, `bSeq_odd_step`, `tCount`, `aParam`, `even_aParam_iff`, `xVal`, `xVal_eq_aParam_div_two`, `bGenSeries_eq`, `tGenSeries_eq`, `hasSum_tCount_pow`, `tsum_tCount_pow`, `tCount_symm`, `aParam_symm` |
| §1.2 Theorem 1.4, §2 Proof of Theorem 1.1, & §5 Proof of Theorem 1.7 | `Papers/arxiv_2602_18621/SpanningTreesAndCombTree.lean` | `spanningTreeCount_cone_coconutTree`, `spanningTreeCount_conePlus_coconutTree`, `spanningTreeCount_cone_biCoconutTree`, `card_spanningTree_cone_biCoconutTree`, `natCard_sandpileGroup_cone_biCoconutTree`, `odd_adjugate_coneReducedLaplacian_leftCombTree_first`, `natAbs_adjugate_coneReducedLaplacian_leftCombTree_first_last`, `isAddCyclic_sandpileGroup_cone_leftCombTree`, `comb_tree_theorem` |
| §4.1–4.3 Proof of Theorem 1.3 (Steps 1–3 & Lemma 4.1) | `Papers/arxiv_2602_18621/BiCoconutPresentation.lean` | `basisCoset_biCoconutPath_zero_eq`, `basisCoset_biCoconutPath_one_eq`, `endPath_rel_leftLeaves`, `extendedRelMatrix`, `leafRelMatrix`, `leafCokernelSurj_surjective`, `lowerTriRelMatrix`, `natAbs_det_leafRelMatrix` |
| §4.4–4.5 Proof of Theorem 1.3 (Steps 4–5) & Coconut Specialization | `Papers/arxiv_2602_18621/BiCoconutSNF.lean` | `intCokernelLeafRelMatrixEquivConeSandpileGroup`, `coneSandpileGroup_biCoconutTree_one`, `biCoconut_sandpile_group_mod_three_eq_one`, `biCoconut_sandpile_group_one_one`, `biCoconut_sandpile_group_odd_sum`, `biCoconut_sandpile_group_odd_odd`, `biCoconut_sandpile_group_even_even`, `biCoconut_sandpile_group_classification`, `coconut_sandpile_group_classification` |
| Umbrella export | `Papers/arxiv_2602_18621.lean` | Publicly re-exports all five modules above |

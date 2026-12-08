# Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Coxeter-group, moment-graph, combinatorial curve neighborhood, and
executable `Finset` constructions of `arXiv:2604.23211v1`.

## Formalization Notes

All mathematical definitions, lemmas, and theorems in `main.tex`
(`arXiv:2604.23211v1`) hold as stated without modification. We note one minor discrepancy in an
inline `#eval` output comment in Section 4.2:

1. **Section 4.2 (`main.tex`, lines 223–224)**:
   - **Source listing**:
     ```lean
     -- Output: {sr(-3)}
     #eval CurveNeighborhood_computable s0 ⟨2, 3⟩
     ```
   - **Note**: For any vertex $v$ reachable from $s_0$ by a moment-graph chain of degree
     $d' \le (2, 3)$, Lemma 1 implies $\varphi(s_0^{-1} v) \le (2, 3)$, so
     $\ell(s_0^{-1} v) \le 2 + 3 = 5$ and hence $\ell(v) \le \ell(s_0) + \ell(s_0^{-1} v) \le 6$.
     By the paper's `explicit_length` formula (`main.tex`, lines 130–132), $\mathrm{sr}(-3)$ has
     odd Coxeter length $2 \cdot |-3| + 1 = 7$, so $\mathrm{sr}(-3) \notin \Gamma_{(2, 3)}(s_0)$.
     Indeed, the unique maximal element of $\mathcal{A}_{(2, 3)}(s_0)$ is
     $w = s_1 s_0 s_1 s_0 s_1$ (of degree $(2, 3)$ and length $5$), giving the even-length
     rotation $s_0 w = (s_0 s_1)^3 = \mathrm{r}(3)$ (of length $6$); the singleton
     $\{\mathrm{sr}(-3)\}$ instead equals $\Gamma_{(3, 3)}(s_0)$.
   - **Lean verification** (`Papers/arxiv_2604_23211/CurveNeighborhood.lean`):
     - Counterexamples:
       `Papers.arxiv_2604_23211.sr_neg_three_notMem_curveNeighborhoodComputable_s0_two_three` and
       `Papers.arxiv_2604_23211.sr_neg_three_notMem_curveNeighborhood_s0_two_three`.
     - Exact evaluations:
       `Papers.arxiv_2604_23211.curveNeighborhoodComputable_s0_two_three`,
       `Papers.arxiv_2604_23211.curveNeighborhood_s0_two_three` (`= {.r 3}`), and
       `Papers.arxiv_2604_23211.curveNeighborhoodComputable_s0_three_three` (`= {.sr (-3)}`).

## Source & Attribution

- **Title**: *Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4*
- **Author(s)**: Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian Zhang
- **Copyright**: Copyright © 2026 Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23211v1 (`arXiv:2604.23211v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate lemmas, main theorems, and computable `Finset`
extractions in `main.tex` (`arXiv:2604.23211v1`) are formalized in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero additional axioms. All declarations live inside
`namespace Papers.arxiv_2604_23211`.

## Module Structure & Source Correspondence

- [`Papers/arxiv_2604_23211.lean`](Papers/arxiv_2604_23211/): root umbrella module re-exporting all
  project submodules.
- [`Papers/arxiv_2604_23211/CoxeterSystem.lean`](Papers/arxiv_2604_23211/CoxeterSystem.lean) (Sections 2.1, 3.1–3.2, 4.1):
  - Simple reflections `s0`, `s1` of `DihedralGroup 0`, explicit group isomorphism
    `infiniteCoxeterMulEquiv : DihedralGroup 0 ≃* CoxeterMatrix.infiniteDihedral.Group`, and
    computable `CoxeterSystem` structure `infiniteCoxeterSystem`.
  - Closed-form length `explicitLength`, canonical alternating reduced words `reducedWord`,
    equivalence with abstract Coxeter length (`length_infiniteCoxeterSystem_eq_length_reducedWord`,
    `length_infiniteCoxeterSystem_eq_explicitLength`), even/odd length classification of rotations
    and reflections (`even_length_infiniteCoxeterSystem_iff`,
    `odd_length_infiniteCoxeterSystem_iff`), reduced-word uniqueness (`eq_reducedWord_of_isReduced`),
    and left/right descent characterizations (`isLeftDescent_iff_head_reducedWord`,
    `isRightDescent_iff_getLast_reducedWord`, `isLeftDescent_unique`, `isRightDescent_unique`,
    `length_mul_eq_add_iff_disjoint_descents`).
- [`Papers/arxiv_2604_23211/WordDegree.lean`](Papers/arxiv_2604_23211/WordDegree.lean) (Sections 2.1, 3.3, 4.0):
  - Componentwise ordered bidegree monoid `Degree`, word degree map `wordDegree` (`φ`),
    reduced-word independence (`wordDegree_of_isReduced`), length-sum identity
    (`length_eq_wordDegree_sum`), additivity on length-additive products
    (`wordDegree_mul_of_length_add`), parity preservation under group multiplication
    (`wordDegree_mul_parity`), and descent monotonicity (`wordDegree_simple_mul_le_of_isLeftDescent`).
- [`Papers/arxiv_2604_23211/MomentGraph.lean`](Papers/arxiv_2604_23211/MomentGraph.lean) (Sections 2.1, 2.2 Lemma 1, 3.3, 4.0):
  - Positive real roots `PositiveRealRoot` (`|a - b| = 1`), associated root reflections
    `rootReflection`, length and degree formulas (`length_rootReflection`,
    `wordDegree_rootReflection`), and bijection `rootReflectionEquiv` with Coxeter reflections.
  - Moment-graph edges `IsMomentEdge`, general and length-increasing chains (`HasMomentChain`,
    `HasIncreasingChain`), equivalence of increasing chains with the Bruhat order
    (`exists_hasIncreasingChain_iff_bruhatLE`, `bruhatLE_iff_eq_or_length_lt`,
    `bruhatLT_iff_length_lt`, `exists_hasIncreasingChain_and_ne_iff_bruhatLT`), and chain parity
    (`hasMomentChain_parity`, `wordDegree_inv_mul_le_of_hasMomentChain`).
- [`Papers/arxiv_2604_23211/CurveNeighborhood.lean`](Papers/arxiv_2604_23211/CurveNeighborhood.lean) (Sections 2.2, 4.1–4.2):
  - Algebraic candidate set `Ad` (`𝒜_d(u)`), explicit length bounds (`length_le_of_mem_Ad`,
    `length_lt_limit_of_mem_Ad`), and existence of Bruhat-maximal elements (`exists_max_in_Ad`).
  - Combinatorial curve neighborhood `CurveNeighborhood` (`Γ_d(u)`), descent-reduction dichotomy
    (`mem_Ad_or_exists_mem_Ad_length_lt`), Mihalcea--Norton's main characterization theorem
    (`main_theorem`), invariance under general vs. length-increasing moment-graph chains
    (`curveNeighborhood_eq_generalChain`), and nonemptiness (`curveNeighborhood_nonempty`).
  - Verified executable `Finset` extraction (`cLength`, `enumerateDList`, `enumerateD`, `adFinset`,
    `curveNeighborhoodComputable`, `coe_curveNeighborhoodComputable`) and concrete evaluation
    identities (`curveNeighborhoodComputable_one_two_two`,
    `curveNeighborhoodComputable_s0_two_three`,
    `sr_neg_three_notMem_curveNeighborhood_s0_two_three`,
    `curveNeighborhoodComputable_s0_three_three`).
- `## Formalization Notes`: formalization notes on source statement
  discrepancies.

## Related formalizations

- **Original Lean formalization (Yihe Huang, Sizhe Cui, Jiaqi Wang et al.)** — Original Lean formalization described in arXiv:2604.23211; this Lean 4 package is an independent AI-generated formalization from the paper.

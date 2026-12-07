# On Three Conjectures of Kimberling Concerning the Array $\lfloor k\varphi^n\rfloor$ (`arXiv:2610.05776`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the results and proofs in Alex Ashburn's paper *On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$* (`arXiv:2610.05776`).

## Formalization Notes

**Paper**: Alex Ashburn, *On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*, `arXiv:2610.05776` (https://arxiv.org/abs/2610.05776).

None.

## Source & Attribution

- **Title**: *On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
- **Author(s)**: Alex Ashburn
- **Copyright**: Copyright © 2026 Alex Ashburn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05776 (`arXiv:2610.05776v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems, propositions, lemmas, corollaries, and remarks proved in `arXiv:2610.05776` are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external or custom axioms:

- **Skolem–Bang and Bang's criteria**: Proved from first principles in `PaperLib.NumberTheory.Beatty.SkolemBang` (`Beatty.disjoint_posSet_iff`, `Beatty.posSet_subset_posSet_iff`) using simultaneous Kronecker approximation on the torus.
- **Row disjointness, merged ranks, and quadratic units (Section 3)**: Full proofs of the row-pair disjointness criterion $R_i \cap R_j = \emptyset \iff \text{Odd}(j - i) \wedge (j - i) \mid i$ (`disjoint_row_iff`), consecutive-row disjointness and merged-rank invariance (`disjoint_row_succ`, `arrayEntry_lt_arrayEntry_succ_iff`, `mergedPos_arrayEntry`, `mergedPos_arrayEntry_succ`), Kimberling's first two conjectures (`conjecture_disjoint`, `conjecture_strong`), and the extension to quadratic units $x = (c + \sqrt{c^2 + 4})/2$ of norm $-1$ (`disjoint_posSet_quadUnit_pow_iff`, `disjoint_posSet_quadUnit_pow_succ`).
- **Odd-indexed Lucas numbers, Lucas shift, and infinite occurrences (Section 4)**: Full proofs of the logarithmic upper bound on $a(N)$ (`occCount_le_ceil_logb`), exact row sets and occurrence counts for odd-indexed Lucas numbers (`rowSet_lucas_odd`, `occCount_lucas_odd`, `occCount_lucas_four_mul_sub_five`), the Lucas shift lemma (`rowSet_add_lucas_eq`, `occCount_add_lucas_eq`), the exceptional $N + 1 = L_{2e}$ shift formula (`rowSet_add_lucas_of_succ_eq_lucas`), and Kimberling's third conjecture that every $v \ge 1$ occurs infinitely often (`infinite_occCount_eq`, `conjecture_occ`).
- **Natural densities and open minimality question (Section 5)**: Full proofs of the exact integer arithmetic floor formula $\lfloor k\varphi^m \rfloor = \lfloor (k L_m + \lfloor \sqrt{5 k^2 F_m^2} \rfloor)/2 \rfloor$ (`arrayEntry_eq_lucas_add_sqrt_div_two`), the open-interval decomposition, Lebesgue measure $\varphi^{-m}$, and $1/F_m$-periodicity modulo $1$ of the slices $S_m$, and existence and strict positivity $d_v > 0$ of the natural density of $\{N : a(N) = v\}$ for every $v \ge 1$ (`hasAsymptoticDensity_occCount_eq`, `occDensity_pos`, `occCount_hasAsymptoticDensity_and_pos`). The author's open question that $L_{4v-5}$ is the least $N$ with $a(N) = v$ for all $v \ge 2$ is stated as the `Prop` definition `leastOccurrenceConjecture`, accompanied by its reduction to minimality (`leastOccurrenceConjecture_iff_forall_lt_ne`) and unconditional verification for $v = 1$ (`isLeast_occCount_eq_one`) and $v = 2$ (`isLeast_occCount_eq_two`); the empirical census up to $N \le 10^8$ in Table 1 is a numerical tabulation outside theorem scope.

## Module Structure

- `Papers/arxiv_2610_05776.lean`: Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2610_05776/Basic.lean`: Definitions of `arrayEntry`, `row`, `rowSet`, and `occCount`, Wythoff partition of $R_1$ and $R_2$, golden-ratio/Fibonacci/Lucas identities, fractional-part membership criterion, and Diophantine lower bounds.
- `Papers/arxiv_2610_05776/Disjointness.lean`: Row-pair disjointness, merged-rank identities, Kimberling's first two conjectures, and norm-($-1$) quadratic-unit generalizations.
- `Papers/arxiv_2610_05776/Occurrence.lean`: Logarithmic upper bound, odd-indexed Lucas number row sets, the Lucas shift lemma (regular and exceptional cases), and Kimberling's third conjecture.
- `Papers/arxiv_2610_05776/Density.lean`: Open-arc slices $S_m$, slice counts $A_M(x)$ and $A(x)$, Weyl equidistribution on truncated slices, and existence of the natural density $d_v$.
- `Papers/arxiv_2610_05776/DensityPositivity.lean`: Exact integer floor identity, strict positivity $d_v > 0$ of natural densities, and the open minimality conjecture `leastOccurrenceConjecture` with small-$v$ verifications.
- `PaperLib/NumberTheory/Beatty/SkolemBang.lean`: Paper-independent theory of positive Beatty sets `Beatty.posSet`, prefix counting, fractional-part membership, the Skolem–Bang disjointness theorem, and Bang's inclusion theorem.

## Source-to-Lean Correspondence

| Paper item (`kimberling_golden_array.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2610_05776`) |
|:--- |:--- |
| Array $T(n,k)$, rows $R_n$, row set $\mathcal{M}(N)$, count $a(N)$ | `arrayEntry`, `row`, `rowSet`, `occCount` |
| Equations `(1)`–`(4)` (`eq:phipow`–`eq:lucas2`) | `goldenRatio_pow_eq_fib`, `goldenRatio_pow_add_goldenConj_pow`, `goldenRatio_inv_pow_eq_fib`, `goldenRatio_pow_eq_lucas_sub` |
| Lemma 4 (`lem:member`) & Equation `(5)` (`eq:rowcrit`) | `Beatty.mem_posSet_iff_fract`, `Beatty.notMem_posSet_of_le`, `mem_beatty_iff_fract`, `notMem_beatty_of_add_one_le`, `mem_row_iff_fract`, `notMem_row_of_add_one_le_pow` |
| Lemma 5 (`lem:dioph`) | `one_div_three_mul_lt_distInt_mul_goldenRatio`, `one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow` |
| Theorem 6 (`thm:SB`, Skolem–Bang) | `Beatty.disjoint_posSet_iff`, `Beatty.posSet_subset_posSet_iff`, `skolem_bang` |
| Theorem 7 (`thm:pairs`) & concrete examples | `disjoint_row_iff`, `disjoint_row_three_six`, `thirteen_mem_row_two_inter_row_four` |
| Corollary 8 (`cor:kimberling`), Conjectures 1 & 2 (`conj:disjoint`, `conj:strong`) | `disjoint_row_succ`, `conjecture_disjoint`, `arrayEntry_lt_arrayEntry_succ_iff`, `mergedPos`, `mergedPos_arrayEntry`, `mergedPos_arrayEntry_succ`, `image_mergedPos_row`, `image_mergedPos_row_succ`, `conjecture_strong` |
| Theorem 9 (`thm:units`) | `quadUnit`, `metallicSeq`, `disjoint_posSet_quadUnit_pow_iff`, `disjoint_posSet_quadUnit_pow_succ` |
| Logarithmic bound $1 \le a(N) \le \lceil \log_\varphi(N+1)/2 \rceil$ | `one_le_occCount`, `occCount_le_ceil_logb` |
| Proposition 10 (`prop:lucas`) | `rowSet_lucas_odd`, `occCount_lucas_odd`, `occCount_lucas_four_mul_sub_five` |
| Lemma 11 (`lem:shift`) & Remark 12 | `rowSet_add_lucas_eq`, `occCount_add_lucas_eq`, `rowSet_add_lucas_of_succ_eq_lucas` |
| Theorem 13 (`thm:occ`), Conjecture 3 (`conj:occ`), examples | `infinite_occCount_eq`, `conjecture_occ`, `occCount_four_add_lucas`, `occCount_twentyNine_add_lucas` |
| Integer floor formula & Slice geometry (Section 5) | `arrayEntry_eq_lucas_add_sqrt_div_two`, `densitySlice`, `densitySlice_eq_biUnion`, `volume_real_densitySlice`, `fract_add_one_div_fib_mem_densitySlice_iff` |
| Proposition 14 (`prop:density`) | `hasAsymptoticDensity_occCount_eq`, `occDensity_pos`, `hasAsymptoticDensity_setOf_occCount_eq`, `occCount_hasAsymptoticDensity_and_pos` |
| Open Conjecture 15 (Section 5) | `leastOccurrenceConjecture`, `leastOccurrenceConjecture_iff_forall_lt_ne`, `isLeast_occCount_eq_one`, `isLeast_occCount_eq_two` |

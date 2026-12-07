# Algebraic Capsets (`arXiv:2602.05254`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cassie Grace and José Felipe Voloch, *Algebraic capsets*
(`arXiv:2602.05254`).

## Formalization Notes

Source formalized: Cassie Grace and José Felipe Voloch, *Algebraic capsets*, `arXiv:2602.05254`
(dated `2026-03-09` in `SOURCE_LICENSE.txt`; compiled LaTeX source
`merged.tex`).

All numbered theorems, lemmas, and corollaries of the paper hold as stated. Below we record two
minor discrepancies encountered while formalizing Section 2, together with their Lean
counterexamples and verified counterparts.

### 1. Sign Identification in the Iterative Step of the Proof of Corollary 2.2

- **Source location**: `arXiv:2602.05254` (`2026-03-09`), Section 2, proof of Corollary 2.2
  (, `merged.tex`, line 521).
- **Description**: Corollary 2.2 states that for every $n$, there exists a complete capset in
  $\mathbb{F}_3^n$ of size $O(\sqrt{3^n})$. For $n = 2m$ with $m$ even, line 521 first observes that
  any capset extending the two-parabola capset $C$ of Theorem 2.1 in
  $\mathbb{F}_{3^m}^2$ can only add points $(0, b)$ with $b$ a non-square in $\mathbb{F}_{3^m}$.
  That observation already bounds every complete capset extending $C$ by
  $2(3^m - 1) + (3^m - 1)/2 = \frac{5}{2}(3^m - 1) = O(\sqrt{3^{2m}})$, establishing Corollary 2.2
  as stated. Later on line 521, to exhibit an iterative subset of non-squares in
  $\mathbb{F}_{3^m} = \mathbb{F}_{3^{m/2}}(\sqrt{d})$ for a non-square $\lambda \in \mathbb{F}_{3^m}$,
  the text suggests taking elements of the form $\lambda(\pm 1 + x\sqrt{d})^2$ for
  $x \in \mathbb{F}_{3^{m/2}}^*$. Because $(-1 + x\sqrt{d})^2 = (-(1 - x\sqrt{d}))^2 = (1 + (-x)\sqrt{d})^2$,
  as $x$ ranges over $\mathbb{F}_{3^{m/2}}^*$ both sign choices trace the same single punctured
  parabola $(1 + dx^2) + 2x\sqrt{d}$ of size $3^{m/2} - 1$ rather than two opposite parabolas of
  size $2(3^{m/2} - 1)$, and do not yield a complete capset among the non-squares.
- **Lean verification and counterexample**:
  - `GaloisField.exists_nonsquare_sqrt_and_nonsquare_two` and
    `GaloisField.not_isCompleteCapset_nonsquareScaledSqUnion`
    (`Papers/arxiv_2602_05254/TwoConics.lean`): for $m = 2$, for every non-square
    $d \in \mathbb{F}_3$, every root $s \in \mathbb{F}_9$ of $s^2 = d$, and every non-square
    $\lambda \in \mathbb{F}_9$, the set
    $S = \{\lambda(1 + xs)^2 \mid x \in \mathbb{F}_3^*\} \cup \{\lambda(-1 + xs)^2 \mid x \in \mathbb{F}_3^*\}$
    equals $\{\lambda s, -\lambda s\}$ of cardinality $2$, is not a complete capset in
    $\mathbb{F}_9$, and leaves `twoConicsCapset 2 ∪ ({0} ×ˢ S)` incomplete in $\mathbb{F}_9^2$
    (since $(0, \lambda)$ can still be adjoined).
  - `GaloisField.subset_twoConicsCapset_union_of_isCapset`,
    `GaloisField.ncard_le_five_mul_div_two_of_isCapset_of_twoConicsCapset_subset`,
    `Finset.smallCompleteCapSet`, `Finset.isCompleteCapSet_smallCompleteCapSet`,
    `Finset.card_smallCompleteCapSet_le`, and
    `Finset.exists_isCompleteCapSet_card_isBigO_sqrt_three_pow`
    (`Papers/arxiv_2602_05254/TwoConics.lean`): prove Corollary 2.2 unconditionally with explicit
    bound $\lvert C_n \rvert \le 3\sqrt{3^n}$ for all $n \in \mathbb{N}$.

### 2. Punctured vs. Unpunctured Domain $x \in \mathbb{F}_{3^m}^*$ in Multi-Parabola Unions and Tables 1–2

- **Source location**: `arXiv:2602.05254` (`2026-03-09`), Section 2, Remark 2.5 and Tables 1–2 (,
  , `merged.tex`, lines 580, 590, 627,
  633–691).
- **Description**: Whereas Theorem 2.1, Lemma 2.3, and line 563 restrict the planar parabola unions to nonzero first
  coordinates $x \in \mathbb{F}_{3^m}^*$, lines 580, 590, 627, and 660 write $x \in \mathbb{F}_{3^m}$
  without the `$^*$` superscript while Table 1 and Table 2 report cardinalities $K(3^m - 1)$
  (`16` at $m = 2, K = 2$; `320` at $m = 4, K = 4$; etc.), and Table 2 lists `16` as the exhaustive
  maximum at $m = 2$ for sets of the form
  $\{(x, c_i x^2) \mid c_i, x \in \mathbb{F}_{3^m},\; 1 \le i \le K\}$. Under the literal unpunctured
  domain $x \in \mathbb{F}_{3^m}$, every nonempty coefficient set $S$ of size $K$ includes the
  origin $(0, 0)$ once and therefore gives cardinality $K(3^m - 1) + 1$; moreover, $(0, 0)$
  preserves the capset property whenever $c_1 + c_2 \ne 0$ for all $c_1, c_2 \in S$. In particular,
  for $m = 2$ ($K = 2$), a Frobenius orbit $\{a, a^3\} \subset \mathbb{F}_9$ with $a^4 = -1$
  satisfies $a + a^3 \ne 0$ and yields an unpunctured capset of size $17$ (and $321$ at $m = 4$),
  whereas under the punctured convention $x \in \mathbb{F}_{3^m}^*$ the size is $16$ and $16$ is
  indeed the exhaustive maximum for $m = 2$.
- **Lean verification and counterexample**:
  - `Set.parabolaUnion_eq_insert_zero`, `GaloisField.ncard_puncturedParabolaUnion`,
    `GaloisField.ncard_parabolaUnion`, and `Set.isCapset_parabolaUnion_iff`
    (`Papers/arxiv_2602_05254/ParabolaUnions.lean`): establish the exact relationship between
    `Set.puncturedParabolaUnion S` (cardinality $K(3^m - 1)$) and `Set.parabolaUnion S`
    (cardinality $K(3^m - 1) + 1$ for $S \ne \emptyset$, a capset iff the punctured union is a
    capset and $\forall c_1, c_2 \in S,\; c_1 + c_2 \ne 0$).
  - `GaloisField.exists_frobeniusOrbit_capset_two` and
    `GaloisField.exists_frobeniusOrbit_capset_four`
    (`Papers/arxiv_2602_05254/ParabolaUnions.lean`): exhibit Frobenius-orbit capsets of punctured
    sizes `16` ($m = 2$) and `320` ($m = 4$) and unpunctured sizes `17` ($m = 2$) and `321`
    ($m = 4$).
  - `GaloisField.ncard_le_two_and_sixteen_of_isCapset_puncturedParabolaUnion` and
    `GaloisField.ncard_le_two_and_seventeen_of_isCapset_parabolaUnion`
    (`Papers/arxiv_2602_05254/ParabolaUnions.lean`): prove the sharp exhaustive upper bounds
    $K \le 2$ with maximum size `16` (punctured) and `17` (unpunctured) over `GaloisField 3 2`.

## Source & Attribution

- **Title**: *Algebraic capsets*
- **Authors**: Cassie Grace and José Felipe Voloch
- **Copyright**: Copyright © 2026 Cassie Grace and José Felipe Voloch (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2602.05254 (`arXiv:2602.05254v2`, `arXiv math.CO`, dated `2026-03-09` in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adaptation are provided as-is, without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2602_05254.lean` and `Papers/arxiv_2602_05254/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`merged.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, lemmas, theorems, and corollaries of the compiled manuscript, together with
the odd-$m$ three-parabola impossibility claim, the general multi-orbit Frobenius formulation, and
the $m = 2$ and $m = 4$ regimes of the computational remarks and tables (including exhaustive
optimality at $m = 2$), are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero imported megatheorems and zero open-conjecture hypotheses:

1. **Affine Caps, Capsets, Scalar Restriction, and Lower Bound** ([`Defs.lean`](Papers/arxiv_2602_05254/Defs.lean)):
   - Defines affine caps (`Set.IsAffineCap`) and complete affine caps (`Set.IsCompleteAffineCap`)
     over any field $K$, specializes to capsets and complete capsets over `ZMod 3` (`Set.IsCapset`,
     `Set.IsCompleteCapset`, `Finset.IsCompleteCapSet`), and proves equivalences with affine lines,
     zero-sum triples, and `ThreeAPFree`.
   - Formalizes scalar restriction from extensions of `ZMod 3` (`Set.IsAffineCap.isCapset`), an
     explicit `4`-point capset in $\mathbb{F}_9^2$ that is not an $\mathbb{F}_9$-cap
     (`GaloisField.exists_isCapset_not_isAffineCap`), and explicit $\mathbb{F}_3$-basis linear
     equivalences $\mathbb{F}_{3^m}^d \simeq_{\mathbb{F}_3} \mathbb{F}_3^{dm}$
      (`Basis.piFinEquiv`, `GaloisField.zmodThreeBasis`, `GaloisField.piToFinset`).
   - Proves Lemma 1.2: every complete capset of size $N$ in $\mathbb{F}_3^n$
     satisfies $N(N+1)/2 \ge 3^n$ (`Finset.IsCompleteCapSet.three_pow_le_card_mul_succ_div_two`),
     and shows that for $m \ge 2$ the planar parabola $\{(x, x^2) \mid x \in \mathbb{F}_{3^m}\}$ is
     a complete affine cap over $\mathbb{F}_{3^m}$ that is not a complete capset over $\mathbb{F}_3$
     (`GaloisField.isCompleteAffineCap_and_not_isCompleteCapset_parabola`).
2. **Two-Conic Capsets and Complete Capsets of Size $O(\sqrt{3^n})$** ([`TwoConics.lean`](Papers/arxiv_2602_05254/TwoConics.lean)):
   - Proves Theorem 2.1: in $\mathbb{F}_{3^m}^2$, the union of two
     punctured opposite parabolas `GaloisField.twoConicsCapset m` is a capset of size $2(3^m - 1)$,
     complete when $m$ is odd (`GaloisField.isCompleteCapset_twoConicsCapset`) and incomplete when
     $m \ne 0$ is even (`GaloisField.not_isCompleteCapset_twoConicsCapset`).
   - Proves product doubling $C \times \{0, 1\}$ (`Set.IsCompleteCapset.prod_zero_one`,
     `Finset.IsCompleteCapSet.snocZeroOne`), bounds any capset extending `twoConicsCapset m` by
     $\frac{5}{2}(3^m - 1)$, and establishes Corollary 2.2 with explicit
     bound $\lvert C_n \rvert \le 3\sqrt{3^n}$ for all $n \in \mathbb{N}$
     (`Finset.smallCompleteCapSet`, `Finset.card_smallCompleteCapSet_le`,
     `Finset.exists_isCompleteCapSet_card_isBigO_sqrt_three_pow`).
3. **Multi-Parabola Unions and Frobenius-Orbit Conditions** ([`ParabolaUnions.lean`](Papers/arxiv_2602_05254/ParabolaUnions.lean)):
   - Formalizes both punctured (`Set.puncturedParabolaUnion`) and unpunctured (`Set.parabolaUnion`)
     unions of scaled parabolas and characterizes when $(0, 0)$ preserves the capset property
     (`Set.isCapset_parabolaUnion_iff`).
   - Proves Lemma 2.3 (, `GaloisField.isSquare_neg_symm_of_parabola_add_eq_zero`),
     converse square and opposite-pair obstructions, and the impossibility of three-parabola
     capsets for odd $m$ (`GaloisField.not_isCapset_puncturedParabolaUnion_triple_of_odd`).
   - Proves Lemma 2.4: for even $m$ and
     $a \in \mathbb{F}_{3^m}$ with $m$ distinct Frobenius conjugates, all non-diagonal discriminant
     conditions reduce up to nonzero squares in $\mathbb{F}_{3^m}^\times$ to at most
     $\lceil (m^2 + 2) / 6 \rceil$ representatives (`GaloisField.exists_repFinset_frobeniusTripleDisc`),
     bounding both the number of distinct non-square condition vectors and the $\mathbb{F}_2$-dimension
     of their span by $\lceil (m^2 + 2) / 6 \rceil$ (`GaloisField.ncard_frobeniusConditionVec_le`,
     `GaloisField.finrank_frobeniusConditionSpan_le`).
   - Formalizes multi-orbit Frobenius cardinalities,
     verifies tightness of Lemma 2.4 and constructs explicit Frobenius-orbit capsets for $m = 2$
     (punctured size `16`, unpunctured size `17`, rank `1`) and $m = 4$ (punctured size `320`,
     unpunctured size `321`, rank `3`), and proves exhaustive optimality at $m = 2$
     (`GaloisField.ncard_le_two_and_sixteen_of_isCapset_puncturedParabolaUnion`).
4. **Elliptic Paraboloids in Three-Space** ([`Quadric.lean`](Papers/arxiv_2602_05254/Quadric.lean)):
   - Proves Theorem 2.6: for any non-square $\lambda \in \mathbb{F}_{3^m}$,
     the elliptic paraboloid $Q = \{(x, y, x^2 - \lambda y^2) \mid x, y \in \mathbb{F}_{3^m}\}$ is a
     complete capset (and complete affine cap), together with the exact converse characterization
     `¬ IsSquare c` (`Set.isCompleteCapset_ellipticParaboloid_iff`,
     `GaloisField.isCompleteCapset_ellipticParaboloid`).

### Scope Boundary on External Computational Searches

External computer-search results reported in prose (line 605) for even degrees $6 \le m \le 20$ and
in Remark 2.5 / Tables 1–2 for even degrees
$6 \le m \le 14$ (referencing an external repository without explicit field generators in
`merged.tex`, up to capset size $736{,}577{,}072$), together with introductory literature survey
citations in line 378, are not re-executed in Lean.

## Module Structure

All declarations below reside in `namespace Papers.arxiv_2602_05254`:

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Top-level umbrella | [`../arxiv-2602.05254.lean`](Papers/arxiv_2602_05254/) | Re-exports all four modules |
| Sec. 1 (Def. 1.1, basis transport, , parabola remark) | [`Defs.lean`](Papers/arxiv_2602_05254/Defs.lean) | `Set.IsAffineCap`, `Set.IsCompleteAffineCap`, `Set.IsCapset`, `Set.IsCompleteCapset`, `Finset.IsCompleteCapSet`, `Basis.piFinEquiv`, `Finset.IsCompleteCapSet.three_pow_le_card_mul_succ_div_two`, `GaloisField.isCompleteAffineCap_and_not_isCompleteCapset_parabola` |
| Sec. 2 | [`TwoConics.lean`](Papers/arxiv_2602_05254/TwoConics.lean) | `GaloisField.twoConicsCapset`, `GaloisField.isCapset_twoConicsCapset`, `GaloisField.isCompleteCapset_twoConicsCapset`, `Finset.IsCompleteCapSet.snocZeroOne`, `Finset.smallCompleteCapSet`, `Finset.exists_isCompleteCapSet_card_isBigO_sqrt_three_pow` |
| Sec. 2 (, odd-$m$ triple, , , Tables 1–2 at $m = 2, 4$) | [`ParabolaUnions.lean`](Papers/arxiv_2602_05254/ParabolaUnions.lean) | `Set.puncturedParabolaUnion`, `Set.parabolaUnion`, `GaloisField.isSquare_neg_symm_of_parabola_add_eq_zero`, `GaloisField.not_isCapset_puncturedParabolaUnion_triple_of_odd`, `GaloisField.exists_repFinset_frobeniusTripleDisc`, `GaloisField.finrank_frobeniusConditionSpan_le`, `GaloisField.exists_frobeniusOrbit_capset_two`, `GaloisField.exists_frobeniusOrbit_capset_four` |
| Sec. 2 | [`Quadric.lean`](Papers/arxiv_2602_05254/Quadric.lean) | `Set.ellipticParaboloid`, `Set.exists_mem_ellipticParaboloid_neg_sub_mem`, `GaloisField.isCompleteCapset_ellipticParaboloid`, `Set.isCompleteCapset_ellipticParaboloid_iff` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2602_05254'
```

# Criteria for Existence of Semigroup Homomorphisms and Projective Rank Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George M. Bergman, *Criteria for existence of semigroup homomorphisms and
projective rank functions* (`arXiv:2603.20628`).

## Formalization Notes

Source: George M. Bergman, *Criteria for existence of semigroup homomorphisms and projective rank
functions*, `arXiv:2603.20628` (`smgp_map.tex`).

All main theorem and corollary statements of the preprint (Theorem 1.2, Theorem 2.1,
Corollary 3.1, and the Section 3 results) hold unconditionally as stated. During
formalization, two intermediate proof steps were found not to hold literally under the standing
assumptions and were repaired as follows.

### 1. Two-equation reduction in the proof of Theorem 1.2 (`smgp_map.tex`, lines 277–339)

#### Note

In the proof of Theorem 1.2 (equations (1.13)–(1.15), lines 277–339), the preprint asserts that for any two equations $g(p) = u$ and $g(p') = u'$ in
$\Sigma$, there exists a nonnegative integer $d$ such that the single equation
$$g(p^d p') = u^d u'$$
has the same solution set in $T^X$ as the pair $\{g(p) = u,\, g(p') = u'\}$.

Two issues arise:

1. For $d = 0$, the equation $g(p') = u'$ imposes no constraint on $u$, so $u(\eta)$ need not be a
   weak divisor of $\{g(p), g(p) g(p')\}$.
2. Even for positive $d \ge 1$, the argument on lines 309–329 shows that a fixed assignment $\eta$
   (fixing *both* $u(\eta)$ and $u'(\eta)$) with $u(\eta) \neq g(p)$ can solve $g(p)^d g(p') =
   u(\eta)^d u'(\eta)$ for at most one $d$, but $u'(\eta)$ is not bounded independently of $d$ and
   may vary with $d$ while $u(\eta)$ remains fixed.

#### Counterexample

Take $P = S = \mathrm{FreeCommSemigroup}(\mathrm{Bool})$ with $f = \mathrm{id}$, minimal generating
set $X = \{\mathrm{of\ false}, \mathrm{of\ true}\}$, $T = (\mathbb{N}_{>0}, +)$ (`Multiplicative
ℕ+`), and $g : S \to T$ sending $\mathrm{of\ false} \mapsto 2$ and $\mathrm{of\ true} \mapsto 1$.
All standing hypotheses of Theorem 1.2 (as well as the stronger ordering condition
(3.3)) hold. For the two equations $\eta(\mathrm{of\ false}) = 2$ and
$\eta(\mathrm{of\ true}) = 1$:

- for $d = 0$, the assignment $\eta(\mathrm{of\ false}) = 1,\ \eta(\mathrm{of\ true}) = 1$ solves
  $\eta(\mathrm{of\ true}) = 1$ while $\eta(\mathrm{of\ false}) \neq 2$;
- for every positive integer $d \ge 1$, the assignment $\eta(\mathrm{of\ false}) = 1,\
  \eta(\mathrm{of\ true}) = d + 1$ solves $2d + 1 = d \cdot \eta(\mathrm{of\ false}) +
  \eta(\mathrm{of\ true})$ while $\eta(\mathrm{of\ false}) = 1 \neq 2$.

Formalized in `Papers.arxiv_2603_20628.counterexample_single_power_combination`
(`Papers/arxiv-2603.20628/MainTheorem.lean`).

#### Formalization

Combine the two equations using two exponents $(d, e)$:
$$g(p^d (p')^e) = u^d (u')^e$$
with $6 \le d \le e \le 2d$. Letting $A = \{g(p)^k,\, g(p')^k \mid 1 \le k \le 4\} \subseteq g(P)$,
the condition $6 \le d \le e \le 2d$ guarantees that $g(p)^d g(p')^e$ lies in both $A^d$ and $A^e$,
so in any solution $\eta$ *both* $u(\eta)$ and $u'(\eta)$ belong to the finite set $W$ of weak
divisors of $A$. Fixing $d = \max(6, |W|^2 + 1)$, cancellativity and power cancellativity imply
that each pair $(v, v') \in W \times W \setminus \{(g(p), g(p'))\}$ satisfies $v^d (v')^e =
g(p)^d g(p')^e$ for at most one $e \ge 1$. By the pigeonhole principle, some $e \in [d, 2d]$
admits no extraneous solutions in $W \times W$, so $g(p^d (p')^e) = u^d (u')^e$ has the exact same
solution set in $T^X$ as $\{g(p) = u,\, g(p') = u'\}$.

Formalized in `Papers.arxiv_2603_20628.exists_combined_relation_same_solutions`
(`Papers/arxiv-2603.20628/MainTheorem.lean`), proving Theorem 1.2 (`exists_mulHom_comp_eq_iff`)
without additional hypotheses.

### 2. Domain semigroup `P` in the proof of Theorem 2.1 (`smgp_map.tex`, lines 460–469)

#### Note

In the first paragraph of the proof of Theorem 2.1 (lines 460–469), the preprint
takes both $P$ and $T$ to be the additive semigroup $\mathbb{N}$ of nonnegative integers (including
$0$), $S$ to be the semigroup of isomorphism classes of *nonzero* finitely generated projective
left $R$-modules, and $f : P \to S$ to send $1$ to $[R]$. Because $0 \in \mathbb{N}$ satisfies
$0 + 1 = 1$, any semigroup homomorphism $f : (\mathbb{N}, +) \to S$ with $f(1) = [R]$ would require
a nonzero finitely generated projective module $M$ with $M \oplus R \cong R$.

#### Counterexample

Over $R = \mathbb{Q}$, comparing $\mathbb{Q}$-vector-space dimensions shows that $M \oplus \mathbb{Q}
\cong \mathbb{Q}$ implies $\dim_{\mathbb{Q}}(M) = 0$, so no semigroup homomorphism
$f : (\mathbb{N}, +) \to S$ sending $1 \mapsto [\mathbb{Q}]$ exists.

Formalized in `Papers.arxiv_2603_20628.no_mulHom_nat_to_nonzeroFgProj_rat`
(`Papers/arxiv-2603.20628/ProjectiveRank.lean`).

#### Formalization

For any nontrivial ring $R$, take $P = (\mathbb{N}_{>0}, +)$ (`Multiplicative ℕ+`), $S$ the
semigroup of isomorphism classes of nonzero finitely generated projective left $R$-modules,
$f(c) = [R^c]$, and $T = (\mathbb{N}, +)$ with inclusion $g: \mathbb{N}_{>0} \hookrightarrow
\mathbb{N}$ for the first paragraph (and $T = (\mathbb{N}_{>0}, +)$ with $g = \mathrm{id}$ for
the nondegenerate second paragraph), extending the resulting homomorphism $S \to T$ by sending
$[0] \mapsto 0$. The zero ring $R = 0$ is handled directly (neither a rank function nor the
criterion at $n = 0, c = 1$ holds).

Formalized in `Papers.arxiv_2603_20628.exists_projectiveRankFunction_iff` and
`Papers.arxiv_2603_20628.exists_nondegenerate_projectiveRankFunction_iff`
(`Papers/arxiv-2603.20628/ProjectiveRank.lean`).

## Source & Attribution

- **Title**: *Criteria for existence of semigroup homomorphisms and projective rank functions*
- **Author(s)**: George M. Bergman
- **Copyright**: Copyright © 2026 George M. Bergman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20628 (`arXiv:2603.20628v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, variant conditions, and examples
in `smgp_map.tex` (`arXiv:2603.20628`, Sections 1–3), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two
proof-step discrepancies in the preprint are documented with compiling counterexamples and repairs
in `## Formalization Notes`; all theorem and corollary statements of the paper hold as stated.

## Module Map

All declarations live in `namespace Papers.arxiv_2603_20628` and are exported via
[`Papers/arxiv-2603.20628.lean`](Papers/arxiv_2603_20628/):

- [`Defs.lean`](Papers/arxiv_2603_20628/Defs.lean): positive semigroup powers (`semigroupPow`), divisors
  (`IsSemigroupDivisor`, `semigroupDivisors`), set powers (`semigroupPowSet`), weak divisors
  (`IsWeakDivisor`, `weakDivisors`), cancellativity via `WithOne`, power cancellativity
  (`IsPowerCancellative`), finiteness hypotheses (`HasFiniteWeakDivisorsOn`, `HasFiniteDivisorsOn`),
  and strict semigroup orderings of order-type `ℕ` (`HasNatOrderedSemigroupStructure`).
- [`MainTheorem.lean`](Papers/arxiv_2603_20628/MainTheorem.lean): single-relation and finite-system realizability
  (`IsSingleRelationRealizable`, `IsFiniteSystemRealizable`), homomorphism extension
  (`exists_mulHom_of_solves_all`), Tychonoff compactness (`exists_solution_all_of_finite`),
  Corollary 3.1 (`exists_mulHom_comp_eq_iff_finite_realizable`), the repaired two-exponent
  reduction (`exists_combined_relation_same_solutions`), Theorem 1.2
  (`exists_mulHom_comp_eq_iff`), its `(3.2)` corollary, the counterexample to the single-exponent
  intermediate claim (`counterexample_single_power_combination`), and joint non-vacuity
  (`nonvacuity_exists_mulHom_comp_eq`).
- [`ProjectiveRank.lean`](Papers/arxiv_2603_20628/ProjectiveRank.lean): `ℕ`-valued and `(1/n)ℕ`-valued projective rank
  functions (`ProjectiveRankFunction`, `ScaledProjectiveRankFunction`) on the commutative monoid
  of isomorphism classes of finitely generated projective left `R`-modules
  (`TauCeti.ObjectCode (TauCeti.finiteProjectiveModules R).FullSubcategory`), Theorem 2.1 for
  general and nondegenerate rank functions (`exists_projectiveRankFunction_iff`,
  `exists_nondegenerate_projectiveRankFunction_iff`), the `(1/n)ℕ`-valued generalizations
  (`exists_scaledProjectiveRankFunction_iff`,
  `exists_nondegenerate_scaledProjectiveRankFunction_iff`), the `P = ℕ` note over `ℚ`
  (`no_mulHom_nat_to_nonzeroFgProj_rat`), and a non-vacuity witness over `ℚ`.
- [`OrderedAndVarieties.lean`](Papers/arxiv_2603_20628/OrderedAndVarieties.lean): derivation of cancellativity, power
  cancellativity, and universal finite weak divisors from strict `ℕ`-orderings
  (`hasNatOrderedSemigroupStructure_implies`,
  `exists_mulHom_comp_eq_iff_of_hasNatOrderedSemigroupStructure`), real subsemigroup examples
  including `{n + 2 + (n + 2)⁻¹}` (`bergmanSeq`), `FreeCommSemigroup α` and `FreeSemigroup α`
  orderings, finitely-many-to-one transfer (`hasFiniteWeakDivisorsOn_of_finite_fibers`,
  `hasFiniteWeakDivisorsOn_univ_of_finite_fibers`), countable subsemigroup reduction
  (`hasFiniteWeakDivisorsOn_univ_iff_countable_subsemigroups`), and free semigroups in equational
  varieties avoiding `x^m = x^n` (`SatisfiesNoPowerCollapse`,
  `satisfiesNoPowerCollapse_iff_freeAlgebra_punit_mulEquiv`,
  `hasFiniteWeakDivisorsOn_freeAlgebra_of_satisfiesNoPowerCollapse`), including the `xyz = zxy`
  counterexample (`centralPairVariety`).
- [`WeakDivisorExamples.lean`](Papers/arxiv_2603_20628/WeakDivisorExamples.lean): well-orderedness of additive
  subsemigroups of `ℝ` generated by well-ordered sets of positive reals
  (`isWellOrder_addSubsemigroup_closure_of_pos`), the `{n / (n + 1)}` counterexample
  (`harmonicSubsemigroup`, `isWeakDivisor_of_le_harmonicSubsemigroup`,
  `infinite_weakDivisors_one_harmonicSubsemigroup`), non-idempotence of `weakDivisors` in
  `⟨x², x³, y⟩ ≤ FreeSemigroup Bool` (`noIsolatedXSubsemigroup`,
  `mem_noIsolatedXSubsemigroup_iff`, `weakDivisors_idem_counterexample`), and idempotence of
  `weakDivisors` in commutative and free semigroups (`weakDivisors_idem_of_comm`,
  `weakDivisors_freeSemigroup_eq_biUnion`, `weakDivisors_idem_freeSemigroup`).

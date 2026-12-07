# On the $S$-Version of Some Special Elements in Commutative Rings (`arXiv:2603.18890v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Bennis, A. Bouziri, S. D. Kumar, and T. Singh,
*On the $S$-version of some special elements in commutative rings* (`arXiv:2603.18890v1`,
2026-03-19).

## Formalization Notes

All references below are to the compiled LaTeX source
`S-version_of_some_special_element.tex` (`arXiv:2603.18890v1`,
2026-03-19). Each discrepancy below is accompanied by a compiling Lean 4 counterexample on
genuine commutative rings (with multiplicative subsets satisfying $1 \in S$ and $0 \notin S$) and
the corresponding sharp theorem proved under standard Lean axioms.

### 1. Theorem 2.7, part (5) (lines 373, 404--415)

- **Source statement**: Part (5) states that there exist $s \in S$ and $b \in R$ with $sab = 0$
  and $sa + b \in U(R)$, while the proofs of $(4) \Rightarrow (5)$ and $(5) \Rightarrow (1)$
  actually treat $sa + b$ as an element of $\mathrm{S\text{-}u}(R)$.
- **Counterexample**: Over $R = \mathbb{Z}$ with $S = \langle 1, 2 \rangle$ ($1 \in S$,
  $0 \notin S$), $a = 2$ is $S$-von Neumann regular, yet $2s b = 0$ forces $b = 0$ and
  $2s + b = 2s \notin \mathbb{Z}^\times = \{\pm 1\}$
  (`Papers.arxiv_2603_18890.exists_isSVNR_not_exists_add_isUnit_with_one`, and
  `exists_isSVNR_not_exists_add_isUnit` for $S = \langle 2 \rangle$).
- **Formalization**: Replacing $U(R)$ by $\mathrm{S\text{-}u}(R)$ yields the five-way
  equivalence `Papers.arxiv_2603_18890.isSVNR_tfae` (assuming `[Nontrivial R]` so
  $\mathrm{S\text{-}vnr}(R) \setminus \{a\}$ in part (4) is nonempty when $0 \in S$, since (1)
  holds and (4) fails in the zero ring $R = \{0\}$ with $S = \{0\}$).

### 2. Section 2 remark and Definition 2.10 on reducedness (lines 482--486)

- **Source statement**: Section 2 (line 482) states that every reduced ring is both uniformly
  $S$-reduced and $S$-reduced, and Definition 2.10 (line 485) writes that $R$ is weakly
  $S$-reduced if "$\mathrm{nil}(R) = 0$ is $S$-torsion".
- **Counterexample**: The reduced ring $R = \mathbb{Z}/6\mathbb{Z}$ with $S = \{1, 3\}$
  ($1 \in S$, $0 \notin S$) is not $S$-reduced, since $3 \cdot 2 = 0$ with $2 \neq 0$
  (`Papers.arxiv_2603_18890.exists_isReduced_not_isSReduced`).
- **Formalization**: Every reduced ring with nonempty $S$ is uniformly and weakly $S$-reduced
  (`isUniformlySReduced_of_isReduced`, `isWeaklySReduced_of_isReduced`), and a reduced ring is
  $S$-reduced whenever $S \subseteq \mathrm{nonZeroDivisors}(R)$
  (`isSReduced_of_isReduced_of_subset_nonZeroDivisors`). Definition 2.10's typographical slip
  "$\mathrm{nil}(R) = 0$ is $S$-torsion" is formalized as "$\mathrm{nil}(R)$ is $S$-torsion"
  (`IsWeaklySReduced R S := IsSTorsionSet S (nilpotentSet R)`), matching the subsequent remark,
  Example 2.11, and Proposition 2.12.

### 3. Propositions 2.17 and 2.18 (lines 622, 637)

- **Source statement**: Both propositions assert that if $f : R \to R'$ is surjective, then all
  four set inclusions (and their fixed-$s$ versions) are equalities.
- **Counterexample**: Along the canonical surjection $f: \mathbb{Z} \twoheadrightarrow
  \mathbb{Z}/5\mathbb{Z}$ with $S = \{1\}$, $\bar{2}$ belongs to
  $f(S)\text{-}\mathrm{u}(\mathbb{Z}/5\mathbb{Z})$ (and hence to $f(S)\text{-}\mathrm{vnr}$ and
  $f(S)\text{-}\pi\text{-}\mathrm{reg}$), while no element of $\pi\text{-}\mathrm{reg}(\mathbb{Z})
  = \{0, \pm 1\}$ maps to $\bar{2}$ (`surjective_zmod_five_counterexamples`). Similarly, along
  $\mathbb{Z} \twoheadrightarrow \mathbb{Z}/6\mathbb{Z}$ with $S = \{1\}$, $\bar{3}$ is
  idempotent in $\mathbb{Z}/6\mathbb{Z}$ while $\mathrm{idem}(\mathbb{Z}) = \{0, 1\}$
  (`surjective_zmod_six_idempotent_counterexample`).
- **Formalization**: All eight equalities hold for bijective ring homomorphisms
  (`image_sInvertibleSet_eq_of_bijective`, `image_sIdempotentSet_eq_of_bijective`,
  `image_sVNRSet_eq_of_bijective`, `image_sPiRegularSet_eq_of_bijective`, and their
  `fixedS*` counterparts).

### 4. Proposition 2.19, parts (1)--(5) (lines 645--649)

- **Source statement**: Parts (1)--(3) state without restriction on $I$ or $S$ that
  $\mathrm{S\text{-}u}(\prod R_i) = \prod e_i \mathrm{S\text{-}u}(R_i)$,
  $\mathrm{S\text{-}idem}(\prod R_i) = \prod e_i \mathrm{S\text{-}idem}(R_i)$, and
  $\mathrm{S\text{-}vnr}(\prod R_i) = \prod e_i \mathrm{S\text{-}vnr}(R_i)$.
- **Counterexamples**:
  - Over $I = \mathbb{N}$ with $R_i = \mathbb{Z}$ and $S = \{s: \mathbb{N} \to \mathbb{Z} \mid
    (\forall i, \exists k, s_i = 2^k) \land \{i \mid s_i \neq 1\}\ \text{finite}\}$ ($1 \in S$,
    $0 \notin S$), the constant sequence $a_i = 2$ belongs to every coordinatewise $S_i$-set, yet
    $a$ is not $S$-von Neumann regular (hence neither $S$-invertible nor $S$-idempotent)
    (`not_product_eq_nat_int_pow_two`).
  - Even for finite $I = \mathrm{Fin}\ 2$ with $R_0 = R_1 = \mathbb{Z}$ and $S = \{(2^k, 3^k)
    \mid k \in \mathbb{N}\}$ ($1 \in S$, $0 \notin S$), $(2, 9)$ is componentwise
    $S_i$-idempotent yet not $S$-idempotent (`not_sIdempotentSet_pi_eq_finTwo`).
  - Over $I = \mathbb{N}$ with $R_i = \mathbb{Z}/12\mathbb{Z}$ and
    $S = \{s \mid (\forall i, s_i \in \{1, 4\}) \land \{i \mid s_i \neq 1\}\ \text{finite}\}$,
    every factor is uniformly $S_i$-reduced while the product is neither weakly nor uniformly
    $S$-reduced (`not_weakly_or_uniformly_sReduced_nat_zmod_twelve`).
- **Formalization**: Parts (1)--(3) hold for arbitrary $I$ when $S = \prod_{i \in I} S_i$
  (`sInvertibleSet_piSubsemigroup_eq`, `sIdempotentSet_piSubsemigroup_eq`,
  `sVNRSet_piSubsemigroup_eq`, and for finite $I$ also `sPiRegularSet_piSubsemigroup_eq`,
  `sNilpotentSet_piSubsemigroup_eq`), and parts (1), (3), (4), (5) hold for general nonempty $S$
  when $I$ is finite (`sInvertibleSet_pi_eq_of_finite`, `sVNRSet_pi_eq_of_finite`,
  `sPiRegularSet_pi_eq_of_finite`, `sNilpotentSet_pi_eq_of_finite`,
  `isWeaklySReduced_pi_iff_of_finite`, `isUniformlySReduced_pi_iff_of_finite`; `isSReduced_pi_iff`
  holds for arbitrary $I$ and $S$).

### 5. Proposition 2.20, part (4) (line 663)

- **Source statement**: Part (4) states that if $I$ is finite, then
  $s\text{-}\pi\text{-}\mathrm{reg}(\prod R_i) = \prod s_i\text{-}\pi\text{-}\mathrm{reg}(R_i)$.
- **Counterexample**: Over $I = \mathrm{Bool}$ with $R_{\mathrm{false}} = \mathbb{Z}$,
  $R_{\mathrm{true}} = \mathbb{Z}/4\mathbb{Z}$, and $s = (2, 1)$ (so $1 \in \langle s \rangle$,
  $0 \notin \langle s \rangle$), the element $a = (2, 2)$ satisfies $2 \cdot 2^1 = 2^2 \cdot 1$
  in $\mathbb{Z}$ (exclusively at exponent $n = 1$) and $1 \cdot 2^2 = 2^4 \cdot 0$ in
  $\mathbb{Z}/4\mathbb{Z}$ (requiring $n \ge 2$), so no common exponent $N \ge 1$ witnesses
  $(2, 1)\text{-}\pi\text{-}\mathrm{reg}$ in $\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$
  (`not_fixedSPiRegularSet_pi_eq_bool`).
- **Formalization**: The finite-product equality holds whenever every coordinate $s_i$ is von
  Neumann regular in $R_i$ (`fixedSPiRegularSet_pi_eq_of_finite_of_vnr`).

### 6. Introductory sentence to Example 3.4 (line 723)

- **Source statement**: The sentence preceding Example 3.4 announces a "uniformly $S$-Boolean
  ring which is not an $S$-Boolean ring", whereas Example 3.4 itself proves that
  $R = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ with
  $S = (\mathbb{Z}/3\mathbb{Z})^\times \times (\mathbb{Z}/3\mathbb{Z})^\times$ is $S$-Boolean
  and not uniformly $S$-Boolean.
- **Formalization note**: Whenever $1 \in S$, every uniformly $S$-Boolean ring is $S$-Boolean
  (`IsUniformlySBoolean.isSBoolean`), so the literal prose inversion cannot occur with $1 \in S$
  (compare `exists_isUniformlySBoolean_not_isSBoolean_without_one` when $1 \notin S$). Both
  properties proved inside Example 3.4 hold as stated (`example34_isSBoolean`,
  `example34_not_isUniformlySBoolean`).

### 7. Example 3.5 (line 767)

- **Source statement**: The concluding remark states that for
  $R = (\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})[x]/\langle (1, 0)x, x^2 \rangle$
  and $S = \{1, (1, 0)\}$, $R_S = R$ is not Boolean, illustrating an $S$-Boolean ring whose
  localization is not Boolean.
- **Counterexample**: Inverting $s = (1, 0) \in S$ kills $(0, 1)$ and $\bar{x}$, yielding a
  canonical ring isomorphism $R_S \simeq \mathbb{Z}/2\mathbb{Z}$ (`localizationExample35EquivZModTwo`);
  hence $R_S$ is Boolean and not isomorphic to $R$ (`isBooleanRing_localization_example35`), and
  $R$ itself is not $S$-Boolean (`example35_not_isSBoolean`).
- **Note on the preceding remark (line 683)**: As noted before Definitions 3.1,
  Example 3.3 ($R = \mathbb{Z}/6\mathbb{Z}$, $S = \{\bar{1}, \bar{5}\}$) does
  give an $S$-Boolean ring whose localization $R_S$ is not Boolean
  (`example33_isSBoolean`, `example33_not_isBooleanRing_localization`).

### 8. Proposition 3.6, parts (1) and (2) (lines 776--778)

- **Source statements & counterexamples**:
  - Part (1) fails for uniform $S$-Booleanity even for a two-factor product submonoid: each
    factor $\mathbb{Z}/3\mathbb{Z}$ is uniformly $(\mathbb{Z}/3\mathbb{Z})^\times$-Boolean, yet
    $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is not uniformly $S$-Boolean
    (`exists_forall_isUniformlySBoolean_not_prod`). For non-uniform $S$-Booleanity, part (1) also
    fails for a non-product submonoid such as the diagonal $S = \{(1, 1), (2, 2)\}$ on
    $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$
    (`exists_forall_isSBoolean_not_prod_general_S`).
  - Part (2) fails on infinite products for general submonoids: over $\mathbb{N} \to \mathbb{Z}/4\mathbb{Z}$
    with $S = \{s \mid \{i \mid s_i \neq 1\}\ \text{finite}\}$ ($1 \in S$, $0 \notin S$), every
    projection factor is uniformly $S_i$-von Neumann regular while the product is not
    (`exists_forall_isUniformlySVNR_not_pi_infinite`).
- **Adjusted formulations**:
  - For $S = \prod S_i$, $S$-Booleanity splits coordinatewise (`isSBoolean_pi_iff`), and uniform
    $S$-Booleanity (with $1 \in S_i$) holds iff either every factor is Boolean or a unique factor
    is uniformly $S_{i_0}$-Boolean and all other factors are Boolean
    (`isUniformlySBoolean_pi_iff`, `isUniformlySBoolean_pi_iff_general`).
  - Uniform $S$-von Neumann regularity splits coordinatewise for $S = \prod S_i$
    (`isUniformlySVNR_pi_iff`) and for general nonempty $S$ over finite index types
    (`isUniformlySVNR_pi_iff_of_finite`), and uniform $S$-$\pi$-regularity splits
    coordinatewise for general nonempty $S$ over finite index types
    (`isUniformlySPiRegular_pi_iff_of_finite`).

### 9. Theorem 3.13 proof step (lines 939--947)

- **Source proof step**: Let $M$ be a maximal element of $\mathcal{F} = \{K \subseteq R \mid
  I \subseteq K,\; sx \notin K,\; K \cap S = \emptyset\}$. To show $M$ is $S$-prime with respect
  to $s$, the proof argues that if $sa \notin M$ and $sb \notin M$, then by maximality of $M$ in
  $\mathcal{F}$ one must have $sx \in M + Rsa$ and $sx \in M + Rsb$. This omits the check that
  $(M + Rsa) \cap S = \emptyset$.
- **Counterexample**: On the Boolean ring $R = \mathrm{Fin}\ 3 \to \mathbb{Z}/2\mathbb{Z}$ with
  $s = (1, 1, 0)$, $t = (1, 0, 1)$, $st = (1, 0, 0)$, $S = \{1, s, t, st\}$ ($1 \in S$,
  $0 \notin S$), $I = (0)$, and $x = (0, 1, 0)$, the ideal $M = \{f \mid f(0) = 0 \land f(1) = 0\}$
  is maximal in $\mathcal{F}$ yet fails to be $S$-prime with respect to $s$
  (`not_isSPrime_with_s_maximal_avoiding_fin3_zmod2`).
- **Valid proof**: The statement of Theorem 3.13 itself holds unconditionally and is
  proved in `s_mul_mem_of_mem_iInf_isSMaximal` and `ideal_inter_sMaximal_sandwich` via the
  Boolean quotient $R / \langle 1 - s \rangle$ and an $S$-primary intersection $P_1 \cap K$.

## Source & Attribution

- **Title**: *On the $S$-version of some special elements in commutative rings*
- **Author(s)**: D. Bennis, A. Bouziri, S. D. Kumar, T. Singh
- **Copyright**: Copyright © 2026 D. Bennis, A. Bouziri, S. D. Kumar, T. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18890 (`arXiv:2603.18890`, version `v1`, 2026-03-19); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, remarks, and concrete
examples in Sections 2 and 3 of `S-version_of_some_special_element.tex`
(Section 1 is introductory background, and the paper's two open research questions — Problem 2.9
on additive closure of $\mathrm{S\text{-}vnr}(R)$ and the post-Proposition 3.10 question on
replacing $\mathrm{nil}(R)$ by $\mathrm{S\text{-}nil}(R)$ — are not claimed as theorems).

All declarations are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms. Multiplicative subsets $S \subseteq R$
are modeled uniformly via `Subsemigroup R` (capturing both submonoids $1 \in S$ and subsemigroups
such as $S' \times \{0\}$ in Example 3.7), supplying explicit $(1 \in S)$, $S$-nonemptiness, or
$(0 \notin S)$ hypotheses where needed. Several unqualified statements and one proof step in the
source preprint admit counterexamples under the standing hypotheses; each is documented with a
compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

- [ExampleRings.lean](Papers/arxiv_2603_18890/ExampleRings.lean) — concrete rings, submonoids/subsemigroups, and
  trivial square-zero extensions (`ℤ ⋉ ⨁ ZMod (2^(n+1))`, `ZMod 6`, `ZMod 3 × ZMod 3`,
  `(ZMod 2 × ZMod 2)[X] / ⟨(1, 0)X, X^2⟩`, product subsemigroups).
- [SpecialElements.lean](Papers/arxiv_2603_18890/SpecialElements.lean) — definitions and basic properties of
  $S$-invertible, $S$-idempotent, $S$-von Neumann regular, $S$-$\pi$-regular, $S$-zero, and
  $S$-nilpotent elements, $\mathrm{Max}(R)$ intersections, $S$-prime/$S$-maximal ideals,
  $S$-fields, multiplicative closure, the five-way characterization `isSVNR_tfae`, and
  reflexive decomposition `exists_sVNR_decomp`.
- [ReducedAndClosure.lean](Papers/arxiv_2603_18890/ReducedAndClosure.lean) — $S$-reduced, uniformly $S$-reduced, and
  weakly $S$-reduced rings, subring criteria for $\mathrm{S\text{-}vnr}(R)$, and homomorphism and
  direct-product transfer results and counterexamples.
- [SBooleanAndPiRegular.lean](Papers/arxiv_2603_18890/SBooleanAndPiRegular.lean) — localization characterizations of
  $S$-von Neumann regularity and $S$-$\pi$-regularity, (uniformly) $S$-Boolean, uniformly
  $S$-$\pi$-regular, and (uniformly) $S$-Artinian rings, product characterizations, and
  separating examples.
- [SBooleanIdeals.lean](Papers/arxiv_2603_18890/SBooleanIdeals.lean) — idempotent-nilpotent characterization of
  $S$-Boolean rings, zero-divisors in $s\text{-}\mathrm{idem}(R)$, $S$-primary ideals being
  $S$-maximal, and the $S$-maximal ideal intersection sandwich theorem (plus the proof-step
  counterexample on `Fin 3 → ZMod 2`).
- `## Formalization Notes` — formalization notes, counterexamples, and adjusted formulations.

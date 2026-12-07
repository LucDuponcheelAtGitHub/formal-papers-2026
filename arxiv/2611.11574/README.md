# Formalization of *On the $\Delta$-primitive squares conjecture* (`arXiv:2611.11574v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the $\Delta$-primitive squares conjecture*
- **Author(s)**: Franco Golfieri and Victor N. Schvöllner
- **Copyright**: Copyright © 2026 Franco Golfieri and Victor N. Schvöllner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11574 (`arXiv:2611.11574v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Verification Scope

This directory contains a Lean 4 formalization of every definition, lemma, proposition, theorem,
corollary, open problem/conjecture statement, and small-range verified calculation from Franco
Golfieri and Victor N. Schvöllner, *On the $\Delta$-primitive squares conjecture*
(`arXiv:2611.11574v1`, primary source
[`arXiv:2611.11574`](https://arxiv.org/abs/2611.11574)).

All proofs in `Papers.arxiv_2611_11574` and the supporting `PaperLib` modules are `sorry`-free
and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axiomatized megatheorems. All open conjectures and problems from the paper (`conj:unique`,
`prob:prime-index`, `prob:double`) are represented as `Prop` definitions, and the main conjecture
(`tool:conj-squares`) is proved unconditionally (`deltaPrimitiveSquaresConjecture_holds` and
`infinite_deltaPrimitive_squares_avoiding`).

**Scope note on large external computer searches**: While the small exhaustive classifications
(`< 1500` in `ex:min-S` and `< 60` in Section 4), the general composite-index criterion of
`obs:not-identified` (including $585 \mid N_9$), and the concrete witnesses ($30, 84, 455, 585,
F_1(683)$) are verified in Lean, the large-integer external computational remarks—namely the check
that $N_p \in \mathrm{Min}(\mathcal{S})$ for primes $p \le 71$ and $p \in \{79, \dots, 139\}$
(`obs:not-identified`), the triple counts / unique-triple searches for those $N_p^2$ and for
$N_9^2, N_{15}^2$ (`obs:evidence`), and the Section 4 searches up to $20\,000$ and $N_p \notin
\mathbb{N}(\Delta)$ for $5 \le p \le 31$—are cited remarks from the paper outside Lean's
verification scope.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib.NumberTheory.LucasSequence.StrongDivisibility`:
  strong divisibility $\gcd(U_m(P, Q), U_n(P, Q)) = |U_{\gcd(m, n)}(P, Q)|$ for coprime $(P, Q)$.
- `PaperLib.NumberTheory.Diophantine.FourTermProgression`:
  Euler's theorem (`Nat.not_isSquare_four_ap_prod`, `Int.not_isSquare_four_ap_prod`) that the
  product of four distinct positive integers in coprime arithmetic progression is never a square.

### Paper Modules (`Papers.arxiv_2611_11574`)

- [`Papers/arxiv-2611.11574.lean`](Papers/arxiv_2611_11574/): root umbrella module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2611_11574/Defs.lean): core sets and predicates ($D^*_n$, $\mathbb{N}(\Delta)$, $\Delta$-triples,
  $\Delta$-primitivity, $F_1$, $n_1$, $\mathcal{S}$, $\mathrm{Min}(\mathcal{S})$, $(u_k, v_k)$,
  $t_k$, $N_k$, $(\rho_k, \sigma_k)$, and conjecture `Prop` definitions).
- [`Preliminaries.lean`](Papers/arxiv_2611_11574/Preliminaries.lean): Section 1 (`eq:fermat`) and Section 2 (`sec:tools`),
  including $\Delta$-triple characterizations, rescaling, Pell/Lucas theory, `thm:no-dup-squares`,
  and `thm:F1`.
- [`MainSquares.lean`](Papers/arxiv_2611_11574/MainSquares.lean): Section 1 (`thm:intro-main`) and Section 3 (`lem:S-up`
  through `obs:not-identified`), including `ex:min-S` (`< 1500`), `thm:criterion`, `thm:main`,
  `thm:avoid`, and `obs:not-identified`.
- [`UniqueAndPowers.lean`](Papers/arxiv_2611_11574/UniqueAndPowers.lean): Section 3 (`lem:rho-sigma` through `conj:unique`)
  and Section 4 (`sec:n-and-square`), including `prop:common-factor`, `cor:unique-primitive`,
  `thm:n-and-square`, `rem:why-455`, and concrete doubly-$\Delta$-primitive witnesses ($84$, $585$).

## Item-by-Item Correspondence (`arXiv:2611.11574v1`)

| Paper Label / Location | Description | Lean Declaration(s) in `Papers.arxiv_2611_11574` |
| --- | --- | --- |
| `sec:intro` (L86–112) | $D^*_n$, $\mathbb{N}(\Delta)$, Fermat criterion (`eq:fermat`), $\Delta$-primitivity | `factorDiffSet`, `factorDiffSumSet`, `HasDeltaProperty`, `IsDeltaPrimitive`, `mem_factorDiffSet_iff_isSquare`, `hasDeltaProperty_iff_exists_sq`, `zero_mem_factorDiffSet_iff` |
| `thm:intro-main` (L114–117) | Infinitely many $\Delta$-primitive squares avoiding any finite set $\Pi$ of primes ($\neq 3$) | `infinite_deltaPrimitive_squares_avoiding` |
| `tool:caracterizacion`, `eq:tool-delta`, `eq:tool-delta2` (L142–154) | $\Delta$-triple characterization of $\mathbb{N}(\Delta)$ | `IsDeltaTriple`, `isDeltaTriple_eq_iff`, `HasDeltaProperty.of_isDeltaTriple`, `hasDeltaProperty_iff_exists_isDeltaTriple` |
| `tool:rescaling` (L156–159) | Rescaling $\alpha^2 n \in \mathbb{N}(\Delta)$ and $F_1(x)$ | `HasDeltaProperty.mul_sq`, `exists_isDeltaPrimitive_mul_sq`, `F1`, `isDeltaTriple_F1`, `hasDeltaProperty_F1` |
| `tool:conj-squares` (L161–164) | $\Delta$-primitive squares conjecture (`Prop` and proof) | `DeltaPrimitiveSquaresConjecture`, `deltaPrimitiveSquaresConjecture_holds` |
| `tool:y/x` (L186–189) | Duplicated/generic $\Delta$-triples and $x < y < 2x$ | `IsDuplicatedDeltaTriple`, `IsGenericDeltaTriple`, `lt_and_lt_two_mul_of_isDeltaTriple` |
| `tool:euler` (L191–194) | Euler's theorem on four-term arithmetic progressions | `Nat.not_isSquare_four_ap_prod`, `Int.not_isSquare_four_ap_prod` (`PaperLib`) |
| `thm:no-dup-squares` (L198–213) | Perfect squares have no duplicated $\Delta$-triples | `no_duplicatedDeltaTriple_of_isSquare` |
| `sec:tools` (L217) | Equivalent criterion for duplicated $\Delta$-triples | `exists_duplicatedDeltaTriple_iff_sq_add` |
| `thm:F1` (L221–235) | $n_1(t)$ $\Delta$-triple and square criterion via $2t = u_k$ ($k$ odd) | `n1`, `pellU`, `pellV`, `pell_eq_iff_exists`, `isDeltaTriple_n1`, `n1_eq_sq_of_pellU`, `isSquare_n1_iff` |
| `def:S` (L242–249) | $\mathcal{S} = \{N \ge 1 : N^2 \in \mathbb{N}(\Delta)\}$ and $\mathrm{Min}(\mathcal{S})$ | `deltaSquareSet`, `IsMinimalInS`, `minDeltaSquareSet` |
| `lem:S-up` (L253–260) | Upward divisibility closure of $\mathcal{S}$ | `deltaSquareSet_dvd` |
| `prop:min-S` (L264–275) | $N^2$ $\Delta$-primitive $\iff N \in \mathrm{Min}(\mathcal{S})$ | `isDeltaPrimitive_sq_iff`, `sq_bijOn_minDeltaSquareSet`, `deltaPrimitiveSquaresConjecture_iff_minDeltaSquareSet_infinite` |
| `cor:min-test` (L279–286) | Prime-division criterion for $N \in \mathrm{Min}(\mathcal{S})$ | `mem_minDeltaSquareSet_iff_prime_dvd` |
| `ex:min-S` (L288–297) | Elements of $\mathrm{Min}(\mathcal{S})$ below $1500$, smallest squares $30^2, 84^2$, smallest square $n_1(13) = 585^2$ | `isDeltaSquareBool`, `isDeltaSquareBool_eq_true_iff`, `minDeltaSquareSet_lt_1500`, `smallest_two_deltaPrimitive_squares`, `smallest_square_n1` |
| `lem:below-min` (L300–307) | Every $N \in \mathcal{S}$ is divisible by some $\mu \in \mathrm{Min}(\mathcal{S})$ | `exists_minDeltaSquareSet_dvd` |
| `thm:criterion` (L309–316) | Pairwise-gcd-not-in-$\mathcal{S}$ infinitude criterion | `card_le_minDeltaSquareSet_of_pairwise_gcd_not_mem`, `infinite_minDeltaSquareSet_of_infinite`, `deltaPrimitiveSquaresConjecture_of_criterion` |
| `lem:Nk` (L327–348) | Properties of $t_k = u_k / 2$ and $N_k = 3 t_k v_k$ for odd $k$ | `pellT`, `pellN`, `pellN_one`, `pellN_three`, `pellN_five`, `pellN_seven`, `pellN_sq_eq_n1`, `four_mul_pellN_eq`, `pellN_mem_deltaSquareSet`, `pellN_strictMono_odd` |
| `lem:gcd-Nk` (L350–367) | Strong divisibility $\gcd(N_m, N_k) = N_{\gcd(m, k)}$ for odd $m, k$ | `gcd_pellN`, `gcd_pellN_eq_three`, `pellN_dvd_pellN` |
| `thm:main` (L378–389) | Infinitely many $\Delta$-primitive squares | `deltaPrimitiveSquaresConjecture_holds` |
| `thm:avoid` (L393–409) | Prime divisors $\ell \neq 3$ of $\mu_p \mid N_p$ satisfy $\ell \equiv \pm 1 \pmod p$ and $\ell \ge 2p - 1$ | `pellN_odd`, `three_dvd_pellN_not_nine`, `prime_dvd_of_dvd_pellN_prime` |
| `obs:not-identified` (L411–414) | $N_k \notin \mathrm{Min}(\mathcal{S})$ for composite odd $k$ (e.g., $585 \mid N_9$) | `not_mem_minDeltaSquareSet_pellN_of_dvd`, `pellN_nine_not_minimal` |
| `prob:prime-index` (L416–419) | Open problem on $\Delta$-primitivity of $N_p^2$ for odd primes $p$ | `PrimeIndexPrimitiveAllConjecture`, `PrimeIndexPrimitiveInfiniteConjecture` |
| `lem:rho-sigma` (L425–441) | $(\rho_k, \sigma_k)$ parametrization, triple $(t_k, \rho_k^2, 3\sigma_k^2)$, coprimality | `rhoK`, `sigmaK`, `rhoK_sq_sub_three_mul_sigmaK_sq`, `rho_sigma_eq_iff_exists`, `two_mul_pellT_sub_one_eq_rhoK_sq`, `two_mul_pellT_add_one_eq_three_mul_sigmaK_sq`, `pellV_eq_rhoK_mul_sigmaK`, `pellN_eq_three_mul_pellT_mul_rhoK_mul_sigmaK`, `isDeltaTriple_pellN_sq`, `coprime_pellT_rhoK_sigmaK` |
| `prop:common-factor` (L443–454) | Absence of common prime factor across all $\Delta$-triples for $N^2$ implies primitivity | `isDeltaPrimitive_sq_of_no_common_prime_factor` |
| `cor:unique-primitive` (L456–463) | Coprime-component / unique-triple criterion for primitivity of $N_k^2$ | `isDeltaPrimitive_pellN_sq_of_coprime_triples`, `isDeltaPrimitive_pellN_sq_of_unique_triple` |
| `obs:evidence`, `conj:unique` (L470–485) | Unique-triple conjecture for $N_p^2$ and implications for `prob:prime-index` | `UniqueTriplePrimeIndexConjecture`, `primeIndexPrimitiveAllConjecture_of_uniqueTriple`, `primeIndexPrimitiveInfiniteConjecture_of_uniqueTriple` |
| `sec:n-and-square` (L486–490) | Power closure $n^k \in \mathbb{N}(\Delta)$ from $n, n^2 \in \mathbb{N}(\Delta)$; minimality of $60$ | `hasDeltaProperty_pow_of_sq`, `hasDeltaProperty_iff_forall_pow`, `sixty_hasDeltaProperty_and_sq`, `least_hasDeltaProperty_and_sq` |
| `tool:dirichlet` (L491–494) | Dirichlet's theorem on primes in arithmetic progressions | `dirichlet_primes_modEq` |
| `thm:n-and-square` (L496–506) | Infinitely many $\Delta$-primitive $n$ with $n^2 \in \mathbb{N}(\Delta)$; $F_1(683)$ witness | `infinite_deltaPrimitive_with_sq`, `F1_683_spec` |
| `rem:why-455` (L508–511) | $455$ as least odd squarefree element of $\mathcal{S}$ and modular criterion for $228 \pmod{455}$ | `least_odd_squarefree_in_deltaSquareSet`, `why_455_mod` |
| `prob:double` (L513–522) | Doubly-$\Delta$-primitive witnesses ($84$, $585$) and open problem | `DoubleDeltaPrimitiveInfiniteConjecture`, `isDeltaPrimitive_84_and_sq`, `isDeltaPrimitive_585_and_sq` |

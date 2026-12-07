# Locally Prime Modules (`arXiv:2602.18804v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sholastica Luambano and David Ssevviiri**, *"Locally prime modules"* (`arXiv:2602.18804v1`, 21 February 2026).

## Formalization Notes

The notes below record the statement discrepancy and minor convention clarifications encountered while formalizing Sholastica Luambano and David Ssevviiri, *"Locally prime modules"* (`arXiv:2602.18804v1`, `main.tex`).

---

### 1. Proposition 5.3 (`main.tex` lines 719–726) — Finite Generation in Localization of $I$-Prime and $(I, J)$-Prime Modules

#### Source Statement (`arXiv:2602.18804v1`)

> **Proposition 5.3.** *If $M$ is an $I$-prime (resp. $(I, J)$-prime, $I$-coprime and $(I, J)$-coprime), then for all prime ideals $\mathcal{P}$ of $R$, the $R_{\mathcal{P}}$-module $M_{\mathcal{P}}$ is also $I_{\mathcal{P}}$-prime (resp. $(I_{\mathcal{P}}, J_{\mathcal{P}})$-prime, $I_{\mathcal{P}}$-coprime and $(I_{\mathcal{P}}, J_{\mathcal{P}})$-coprime).*

#### Mathematical Discussion

The $I$-coprime and $(I, J)$-coprime halves of Proposition 5.3 hold unconditionally for every commutative ring $R$, ideals $I, J \subseteq R$, $R$-module $M$, and prime ideal $\mathcal{P}$ (indeed for every multiplicative submonoid $S \subseteq R$), because tensor products commute with arbitrary colimits and localizations (Rotman, *An Introduction to Homological Algebra*, 2nd ed., 2009, Proposition 4.84).

For the $I$-prime and $(I, J)$-prime halves, lines 723–724 of the proof invoke Lemma 4.87 of Rotman (2009) to identify
$$\mathrm{Hom}_R(R/I, M)_{\mathcal{P}} \cong \mathrm{Hom}_{R_{\mathcal{P}}}(R_{\mathcal{P}}/I_{\mathcal{P}}, M_{\mathcal{P}}).$$
In Rotman (2009, Lemma 4.87), the left-hand module $A$ in $\mathrm{Hom}_R(A, M)_S \cong \mathrm{Hom}_{R_S}(A_S, M_S)$ is assumed to be finitely presented; for a cyclic quotient $A = R/I$, finite presentation over $R$ is equivalent to $I$ being a finitely generated ideal of $R$. When $I$ is not finitely generated, an element of $M_{\mathcal{P}}$ can be annihilated locally by every generator of $I_{\mathcal{P}}$ via distinct denominators $s_n \notin \mathcal{P}$ without arising from an $I$-torsion element of $M$.

Notably, Corollary 5.1(3) (`main.tex` line 750) — which states that globally prime, globally weakly prime, globally coprime, and globally weakly coprime modules remain so after localizing at any prime ideal $\mathcal{P}$ — **still holds unconditionally** without any finite-generation or Noetherian hypothesis on $R$, because global primality and global weak primality quantify over all principal (hence finitely generated) ideals $(t a) \subseteq R$.

#### Counterexample on Genuine Carriers (`Papers.arxiv_2602_18804.PrimeLocalizationCounterexample`)

In [`Papers/arxiv_2602_18804/Localization.lean`](Papers/arxiv_2602_18804/Localization.lean), `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample` constructs an explicit counterexample satisfying all standing assumptions of `arXiv:2602.18804v1` ($R$ is a commutative unital ring — in fact a polynomial domain over $\mathbb{Q}$ — and $\mathcal{P} = I$ is a prime ideal of $R$):

- Let $R = \mathbb{Q}[y, x_0, x_1, \dots]$ (`MvPolynomial (Option ℕ) ℚ`, where `none` represents $y$ and `some n` represents $x_n$) and let $I = (x_0, x_1, \dots)$, which is the prime kernel of evaluation $x_n \mapsto 0 : R \to \mathbb{Q}[y]$ (`instIsPrimePrimeIdeal`) and is not finitely generated (`not_fg_primeIdeal`).
- For each $k \in \mathbb{N}$, equip the dual numbers $V_k = \mathbb{Q}[\varepsilon]/(\varepsilon^2)$ (`FactorModule k`, backed by `TrivSqZeroExt ℚ ℚ`) with the $R$-algebra action sending $y \mapsto k$, $x_n \mapsto \varepsilon$ for $n < k$, and $x_n \mapsto 1$ for $n \ge k$, and set $M = \prod_{k \in \mathbb{N}} V_k$ (`CounterexampleModule`).
- **Before localization**: if $f \in M$ is annihilated by $I$, then for every $k \in \mathbb{N}$ the generator $x_k \in I$ acts as $1$ on the $k$-th coordinate $V_k$, forcing $f_k = 0$. Hence $(0 :_M I) = 0$, so $M$ is both $I$-prime (`counterexample_isIdealPrime`) and $(I, I)$-prime (`counterexample_isIdealPairPrime`).
- **After localizing at the prime ideal $\mathcal{P} = I$**: let $\bar{m}_0 \in M_I$ denote the image of $(1, 1, \dots) \in M$. For every pair $n, m \in \mathbb{N}$, the polynomial $s = \prod_{j=0}^{\max(n,m)} (y - j) \notin I$ annihilates $(x_n x_m) \cdot (1, 1, \dots)$ in $M$ (vanishing on coordinates $k \le \max(n, m)$ via $y \mapsto k$ and on $k > \max(n, m)$ via $\varepsilon^2 = 0$), so $(I_I \cdot I_I)\bar{m}_0 = 0$. On the other hand, $x_0 \bar{m}_0 \ne 0$ in $M_I$ because any $t \in R \setminus I$ maps to a nonzero polynomial in $\mathbb{Q}[y]$, which has only finitely many rational roots and therefore cannot annihilate $x_0 \cdot (1, 1, \dots)$ on all coordinates $k \ge 1$.
- Consequently, $x_0 \bar{m}_0$ is a nonzero element of $M_I$ annihilated by $I_I$ while $I_I M_I \ne 0$, and $\bar{m}_0$ is annihilated by $I_I^2$ while $I_I \bar{m}_0 \ne 0$:
  - `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample.not_isIdealPrime_localized_counterexample`: $M_I$ is **not** $I_I$-prime;
  - `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample.not_isIdealPairPrime_localized_counterexample`: $M_I$ is **not** $(I_I, I_I)$-prime.

#### Amended Statements & Unconditional Results

In [`Papers/arxiv_2602_18804/Localization.lean`](Papers/arxiv_2602_18804/Localization.lean):

1. **Unconditional coprime localizations**: `Papers.arxiv_2602_18804.IsIdealCoprime.localized` and `Papers.arxiv_2602_18804.IsIdealPairCoprime.localized` (and `localizedAtPrime` at any prime ideal $P$).
2. **Finitely generated prime localizations**: `Papers.arxiv_2602_18804.IsIdealPrime.localized` / `localizedAtPrime` (assuming `hI : I.FG`) and `Papers.arxiv_2602_18804.IsIdealPairPrime.localized` / `localizedAtPrime` (assuming `hI : I.FG` and `hJ : J.FG`).
3. **Unconditional global localizations (Corollary 5.1(3))**: `Papers.arxiv_2602_18804.IsPrimeModule.localizedAtPrime`, `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localizedAtPrime`, `Papers.arxiv_2602_18804.IsCoprimeModule.localizedAtPrime`, and `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localizedAtPrime` (all proved under standard Lean axioms with zero finite-generation or Noetherian hypotheses).

---

### 2. Section 1.1 and Chart 1 (`main.tex` lines 173, 177, 378–417) — Zero-Ring and Proper-Submodule Conventions

1. **Integral domains vs. self-primality (`main.tex` line 177)**: In Section 1.1, $R$ is said to be an integral domain if and only if ${}_R R$ is a prime (resp. weakly prime) $R$-module. Because Mathlib's `CommRing R` permits the zero ring ($0 = 1$), over which ${}_R R$ is vacuously prime and weakly prime whereas `IsDomain R` requires `Nontrivial R`, [`Defs.lean`](Papers/arxiv_2602_18804/Defs.lean) proves both the unconditional equivalences (`isDomain_iff_nontrivial_and_isPrimeModule_self`, `isDomain_iff_nontrivial_and_isWeaklyPrimeModule_self`) and the standard nonzero-ring equivalences (`isPrimeModule_self_iff_isDomain`, `isWeaklyPrimeModule_self_iff_isDomain` with `[Nontrivial R]`), while `isPrimeModule_self_iff_isWeaklyPrimeModule_self` holds unconditionally.
2. **Prime submodules vs. prime ideals (`main.tex` lines 173, 378–417)**: Section 1.1 defines a submodule $P \le M$ to be prime when $M/P$ is prime without explicitly requiring $P \ne M$. [`Defs.lean`](Papers/arxiv_2602_18804/Defs.lean) and [`PrimeModules.lean`](Papers/arxiv_2602_18804/PrimeModules.lean) formalize this literal definition (`IsPrimeSubmodule`, `IsWeaklyPrimeSubmodule`) and all 14 implications of Chart 1 unconditionally (including `IsWeaklyPrimeSubmodule.isPrimeSubmodule_colon_univ` and `IsPrimeSubmodule.isRadical_colon_univ`), alongside the Mathlib proper-submodule/prime-ideal bridges (`isPrimeSubmodule_and_ne_top_iff` and `IsWeaklyPrimeSubmodule.isPrime_colon_univ`) under `P ≠ ⊤`.

## Source & Attribution

- **Title**: *Locally prime modules*
- **Authors**: Sholastica Luambano (University of Dodoma) and David Ssevviiri (Makerere University)
- **Copyright**: Copyright © 2026 Sholastica Luambano and David Ssevviiri (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2602.18804> (formalized version: `arXiv:2602.18804v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_18804/` (together with `formalization.yaml` and `README.md`) constitute an AI-generated formalization adapted from `arXiv:2602.18804v1`, translating its definitions, propositions, theorems, corollaries, implication charts, and examples into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, corollary, implication chart, and concrete example in Sections 1–5 of `arXiv:2602.18804v1` is formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorem axioms, and zero unproved conjecture hypotheses.

One statement discrepancy and two standard convention clarifications are documented in `## Formalization Notes`: in Proposition 5.3, localization of `I`-prime and `(I, J)`-prime modules cites Lemma 4.87 of Rotman (*An Introduction to Homological Algebra*, 2009), which requires finite generation of the ideal. In [`Localization.lean`](Papers/arxiv_2602_18804/Localization.lean), the coprime halves of Proposition 5.3 are proved unconditionally, the `I`-prime and `(I, J)`-prime halves are proved under the sharp hypotheses `I.FG` and `J.FG`, a counterexample (`Papers.arxiv_2602_18804.PrimeLocalizationCounterexample`) is proved over $\mathbb{Q}[y, x_0, x_1, \dots]$ for a non-finitely-generated prime ideal, and all four global localizations in Corollary 5.1(3) are proved unconditionally without any Noetherian or finite-generation assumption.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2602_18804` across the six modules under [`Papers/arxiv_2602_18804/`](Papers/arxiv_2602_18804/):

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 1.1–1.2, 2.2, 3.1–3.2 | [`Defs.lean`](Papers/arxiv_2602_18804/Defs.lean) | Global and local primality and coprimality classes (`IsPrimeModule`, `IsWeaklyPrimeModule`, `IsIdealPrime`, `IsIdealPairPrime`, `IsCoprimeModule`, `IsWeaklyCoprimeModule`, `IsIdealCoprime`, `IsIdealPairCoprime`), submodule and ideal counterparts, integral-domain characterizations of self-primality, local-to-global equivalences, and linear-equivalence transfers. |
| Section 2 | [`PrimeModules.lean`](Papers/arxiv_2602_18804/PrimeModules.lean) | Four-way `List.TFAE` for `I`-prime modules (`isIdealPrime_tfae`), three-way `List.TFAE` for `(I, J)`-prime modules (`isIdealPairPrime_tfae`), annihilator and colon-quotient primality, simple and `I`-torsionfree examples, all fourteen implication arrows of Chart 1, submodule closure, and separating counterexamples over $k[X]/(X^2)$ and $\mathbb{Z}/6\mathbb{Z}$. |
| Section 3 | [`CoprimeModules.lean`](Papers/arxiv_2602_18804/CoprimeModules.lean) | Elementwise-vs-idealwise equivalence for globally coprime modules (`isCoprimeModule_iff_forall_isIdealCoprime`), three-way `List.TFAE` characterizations of `I`-coprime and `(I, J)`-coprime modules via quotients and tensor products, canonical examples, all arrows of Chart 2, quotient closure, and separating counterexamples over $\mathbb{Z}$ and $\mathbb{Z}/6\mathbb{Z}$. |
| Sections 1.5 & 4 | [`GreenleesMayDuality.lean`](Papers/arxiv_2602_18804/GreenleesMayDuality.lean) | Full subcategories of `I`-prime and `I`-coprime modules, preservation under $I$-power torsion $\Gamma_I$ and $I$-adic completion $\Lambda_I$ (`powerTorsionFunctorToCoprime`, `adicCompletionFunctorToPrime`), module-level and categorical Greenlees–May duality (`adicCompletionCoprimeAdjunctionPowerTorsionPrime`) and Chart 3 compatibility, five-way Matlis–Greenlees–May `List.TFAE` (`mgm_locally_prime_tfae`), and full-subcategory equivalence (`mgmCoprimeCompleteEquivPrimeTorsion`). |
| Section 5 (Proposition 5.3 & Corollary 5.1(3)) | [`Localization.lean`](Papers/arxiv_2602_18804/Localization.lean) | Unconditional localization of `I`-coprime and `(I, J)`-coprime modules, sharp localization of finitely generated `I`-prime and `(I, J)`-prime modules, `PrimeLocalizationCounterexample` over $\mathbb{Q}[y, x_0, x_1, \dots]$ without finite generation, and unconditional localization of all four global module classes. |
| Section 5 (Propositions 5.1–5.2, 5.4–5.5 & Corollary 5.1(1)–(2),(4)–(5)) | [`FunctorialProperties.lean`](Papers/arxiv_2602_18804/FunctorialProperties.lean) | Contravariant $\mathrm{Hom}_R(-, N)$ dualities between locally prime and locally coprime modules, cogenerator and generator/progenerator transfers, Yassemi's global $\mathrm{Hom}$ duality, and concrete non-vacuity witnesses over $\mathbb{Z}$. |

## Reusable Ring-Theoretic Prerequisites (`PaperLib`)

General commutative-algebraic and categorical results cited in the paper are formalized at natural generality in `PaperLib`:

- [`PaperLib/RingTheory/AdicCompletion/ReducedModule.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/AdicCompletion/ReducedModule.lean) & [`TorsionAdjunction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/AdicCompletion/TorsionAdjunction.lean): five-way characterizations of $I$-reduced and $I$-coreduced modules (`Module.isIdealReduced_tfae`, `Module.isIdealCoreduced_tfae`), the unconditional Greenlees–May adjunction $\Lambda_I^{\mathrm{cor}} \dashv \Gamma_I^{\mathrm{red}}$ (`Ideal.adicCompletionCoreducedAdjunctionPowerTorsionReduced`), full-subcategory restriction (`Ideal.restrictAdicCompletionCoreducedAdjunction`), and the reduced/coreduced Matlis–Greenlees–May equivalence (`Ideal.mgmCoreducedCompleteEquivReducedTorsion`), following Ssevviiri (2024, 2025).
- [`PaperLib/RingTheory/Morita/Cogenerator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Morita/Cogenerator.lean), [`PaperLib/RingTheory/MatlisDuality/TorsionDual.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MatlisDuality/TorsionDual.lean), & [`PaperLib/RingTheory/Localization/QuotientHom.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Localization/QuotientHom.lean): universe-polymorphic cogenerators (`Module.IsCogenerator`), categorical coseparators, isomorphism and submodule-kernel reflection, Schenzel–Simon's torsion-dual tensor isomorphism (`Ideal.quotTensorDualEquivQuotientHomDual`, Schenzel–Simon 2018, Lemma 1.46), and Rotman's quotient-tensor and cyclic-quotient $\mathrm{Hom}$ localization isomorphisms (`LocalizedModule.quotTensorEquivAtPrime`, `LocalizedModule.quotientHomEquivAtPrime`, Rotman 2009, Proposition 4.84 and Lemma 4.87).

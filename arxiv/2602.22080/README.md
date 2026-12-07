# On a Cauchy Theorem for Finite Skew Braces (`arXiv:2602.22080v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external megatheorems of **Marco Damele and Vicent
Pérez-Calabuig**, *"On a Cauchy theorem for finite skew braces"* (`arXiv:2602.22080v2`, 2026).

## Source & Attribution

- **Title**: *On a Cauchy theorem for finite skew braces*
- **Author(s)**: Marco Damele and Vicent Pérez-Calabuig
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2602.22080 (`arXiv:2602.22080v2`, 2026-02-26); arXiv math.GR
  (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2602_22080/`, the
  umbrella `Papers/arxiv_2602_22080.lean`, and the companion `README.md` is
  an AI-generated mathematical formalization adapted from the source preprint `arXiv:2602.22080v2`.
  No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

Every definition, remark, equation, lemma, and main theorem in `arXiv:2602.22080v2` is formalized
following the paper's structural arguments on genuine skew left brace carriers (`SkewLeftBrace`,
`SkewLeftBrace.Subbrace`, `SkewLeftBrace.Ideal`, `SkewLeftBrace.Opposite`, `BiSkewBrace`,
`BiSkewBrace.Swap`, `SkewLeftBrace.IsSolvable`, `SkewLeftBrace.IsTwoSided`):

- **Question 1**: Formalized via the Cauchy property predicate
  `Papers.arxiv_2602_22080.HasCauchyProperty` in `Papers/arxiv_2602_22080/Preliminaries.lean`.
- **Theorem A**: Every finite two-sided skew brace $B$ contains a
  subbrace of order $p$ for every prime divisor $p \mid |B|$
  (`Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isTwoSided`,
  `Papers.arxiv_2602_22080.hasCauchyProperty_of_isTwoSided`), proved unconditionally in Lean with
  standard axioms via Section 3's minimal-ideal, mutual-centralization, and multiplicative-center
  reduction to soluble skew braces with nilpotent multiplicative group.
- **Theorem B**: Every finite bi-skew brace $B$ contains a subbrace of
  order $p$ for every prime divisor $p \mid |B|$
  (`Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_biSkewBrace`,
  `Papers.arxiv_2602_22080.hasCauchyProperty_of_biSkewBrace`), proved unconditionally in Lean with
  standard axioms via Section 4's $\lambda$-kernel ideal $\ker \lambda$ and quotient $p$-group
  action on $\mathrm{Syl}_p(B, +)$.
- **Supporting structural results**: Almost trivial skew braces and universal commutator ideals
  $B^2$ and $(B^{\mathrm{opp}})^2$, minimal ideals of finite soluble skew braces, Jacobson radical
  nilpotency of finite additively commutative two-sided skew braces, and the almost-trivial quotient
  $B / \ker \lambda$ of bi-skew braces are proved unconditionally under standard Lean axioms in
  `PaperLib.Algebra.SkewBrace.{Simple,Solvable,TwoSided,BiSkew}`.

## Section-to-Module Mapping

| Paper section & labels (`main2.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §1 Question 1 (`que:Cauchy`) & §2 Preliminaries (`sec:prelim`: `easyLemma`, `eq:lambdaopp`, `Note:trivialSemitrivial`, `nilptype`, `eq:ast-prod`, `nota:B2-Bopp2`, `SolvSB`) | `Papers/arxiv_2602_22080/Preliminaries.lean` (+ `PaperLib/Algebra/SkewBrace/{Simple,Solvable}.lean`) | `Papers.arxiv_2602_22080.HasCauchyProperty`, `Papers.arxiv_2602_22080.zmultiplesSubbrace`, `Papers.arxiv_2602_22080.isTrivial_zmultiplesSubbrace`, `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isTrivial_or_isAlmostTrivial`, `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isNilpotent_addGroup`, `Papers.arxiv_2602_22080.lambdaFun_star`, `Papers.arxiv_2602_22080.squareIdeal_le_and_oppSquareIdeal_le_of_prime_natCard_quotient`, `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isSolvable_of_isNilpotent` |
| §1 Theorem A (`teo:two-sided`) & §3 (`lema:centralsubbrace`, `eq:int-aut-mult`, `eq:dist1`, `eq:dist2`, `lema:simplicity`, `Lemma: M*M`) | `Papers/arxiv_2602_22080/TwoSided.lean` (+ `PaperLib/Algebra/SkewBrace/TwoSided.lean`) | `Papers.arxiv_2602_22080.centralizerSubbrace`, `Papers.arxiv_2602_22080.add_comm_of_mem_squareIdeal_of_mem_oppSquareIdeal`, `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_isTwoSided`, `Papers.arxiv_2602_22080.interSquareStarIdeal`, `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_isTwoSided`, `Papers.arxiv_2602_22080.hasCauchyProperty_of_isTwoSided` |
| §1 Theorem B (`teo:bi-skew`) & §4 (`simpleBiSkewBrace`, $\lambda$-homomorphism identities) | `Papers/arxiv_2602_22080/BiSkew.lean` (+ `PaperLib/Algebra/SkewBrace/BiSkew.lean`) | `BiSkewBrace.lambdaHom`, `BiSkewBrace.lambdaKer`, `BiSkewBrace.oppSquareIdeal_le_lambdaKer`, `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_biSkewBrace`, `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_biSkewBrace`, `Papers.arxiv_2602_22080.hasCauchyProperty_of_biSkewBrace` |
| Paper umbrella | `Papers/arxiv_2602_22080.lean` | Re-exports `Preliminaries`, `TwoSided`, and `BiSkew` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Algebra.SkewBrace 'Papers.arxiv_2602_22080'
lake exe runLinter --no-build PaperLib.Algebra.SkewBrace 'Papers.arxiv_2602_22080'
lake exe axioms --module 'Papers.arxiv_2602_22080'
lake exe module-system PaperLib.Algebra.SkewBrace 'Papers.arxiv_2602_22080'
```

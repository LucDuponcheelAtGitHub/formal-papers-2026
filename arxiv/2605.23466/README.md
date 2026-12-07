# Definability via the Tilting Correspondence (`arXiv:2605.23466v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Arithmetic Definability of Henselian Valuations: Definability via the
tilting correspondence* (`arXiv:2605.23466v1`) by Gessica Alecci, Ihsane Hadeg, Franziska Jahnke,
Margarete Ketelsen, and Isabella Negrini.

## Formalization Notes

The notes below record two minor clarifications encountered while formalizing
*Definability via the tilting correspondence* (`arXiv:2605.23466v1`).

### 1. Prime Divisibility Condition in Example 5.4

- **Paper statement (Section 5, Example 5.4)**: For $(K, v) = \widehat{(\mathbb{Q}_p(\mu_\infty), v_p)}$,
  the argument begins: *"Let $q \neq p$ be a prime. As $q \nmid v_p(p)$, the valuation $v_p$ is
  $\forall$-$p$-definable by Theorem 3.1..."*
- **Boundary condition**: Because $\mathbb{Q}_p(\mu_\infty)$ contains a primitive $p$-th root of
  unity $\zeta_p$, the element $\zeta_p - 1 \in \mathbb{Q}_p(\mu_p) \subseteq \mathbb{Q}_p(\mu_\infty)$
  has valuation $v_p(\zeta_p - 1) = v_p(p) / (p - 1)$. Consequently, whenever a prime $q \neq p$
  divides $p - 1$ (for example $p = 3$ and $q = 2$), $v_p(p) = (p - 1) v_p(\zeta_p - 1)$ *is*
  $q$-divisible in the value group of $\widehat{\mathbb{Q}_p(\mu_\infty)}$.
- **Lean formalization**:
  - **Boundary witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
    `Papers.arxiv_2605_23466.counterexample_example_5_4_raw` (in
    `Papers/arxiv_2605_23466/QuantifierAndClassical.lean`, wrapping
    `PerfectoidField.PadicCyclotomic.exists_sq_eq_valNatP_three`) exhibits $p = 3, q = 2$ with
    $q \neq p$ such that `PadicCyclotomic.valNatP 3` is a square in
    `(valuationSubring (PadicCyclotomic 3)).ValueGroupˣ`.
  - **Adjusted formulation and downstream conclusion**: `PerfectoidField.PadicCyclotomic.not_exists_pow_eq_valNatP`
    establishes under standard Lean axioms that $q \nmid v_p(p)$ holds for every prime $q$
    satisfying $q \neq p$ and $q \nmid p - 1$. Choosing any prime $q > p$ automatically satisfies
    both $q \neq p$ and $q \nmid p - 1$ for every prime $p$ (including $p = 2$). Using such a prime
    $q > p$, `Papers.arxiv_2605_23466.padicCyclotomic_universalZeroDefinable_and_not_tilt` proves
    for *every* prime $p$ that `valuationSubring (PadicCyclotomic p)` is
    $\forall$-$\emptyset$-definable while `valuationSubring (Tilt p (PadicCyclotomic p))` is not,
    confirming the conclusion of Example 5.4 in full generality.

### 2. Explicit Nontriviality Hypothesis in Proposition 3.12

- **Paper statement (Section 3, Proposition 3.12)**: For a tame valued field $(K, v)$ with divisible
  value group whose residue field $Kv$ is $t$-henselian of divisible-tame type, $v$ is not
  $\mathcal{L}_{\mathrm{ring}}$-definable (even with parameters).
- **Clarification**: In Lean, a `ValuationSubring K` includes the trivial valuation subring
  `⊤ : ValuationSubring K` (which is trivially definable by `x = x`). Proposition 3.12 implicitly
  assumes that $v$ is nontrivial, so `Papers.arxiv_2605_23466.not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame`
  makes this explicit via `hA_ne : A ≠ ⊤`. Every perfectoid valuation satisfies `A ≠ ⊤`
  automatically.

## Source & Attribution

- **Title**: *Definability via the tilting correspondence*
- **Author(s)**: Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini
- **Copyright**: Copyright © 2026 Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23466 (`arXiv:2605.23466`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

This directory formalizes Sections 1–6 of `arXiv:2605.23466v1` inside `namespace Papers.arxiv_2605_23466`,
organized across six Lean modules under `Papers/arxiv_2605_23466/`:

- **Main Classification Theorem (`main_theorem_tfae`, Theorem 3.15 & unnumbered Introduction Theorem)**: for
  every perfectoid field $(K, v)$ of residue characteristic $p > 0$, $\mathcal{L}_{\mathrm{ring}}$-definability
  of $\mathcal{O}_v$ (possibly with parameters), parameter-free $\emptyset$-definability of
  $\mathcal{O}_v$, and the disjunction that $(K, v)$ has defect, $vK$ is not divisible, or $Kv$ is
  not $t$-henselian of divisible-tame type are pairwise equivalent.
- **Tilting Preservation of Arithmetic Definability (`tilt_definable_tfae`, Corollary 3.16 & unnumbered Introduction Corollary)**:
  four-way equivalence between parameter-definability and $\emptyset$-definability of
  $\mathcal{O}_v \subseteq K$ and of $\mathcal{O}_{v^\flat} \subseteq K^\flat$.
- **Results Proved Under Standard Lean Axioms Alone**:
  - Hong's uniform universal and parameter-free definability theorem for non-discrete rank-one
    Henselian valuations (`hong_universal`, `hong_universal_at_nat`, `hong_zero_definable`,
    Theorem 3.1);
  - Valuation composition/decomposition stability of tameness and divisibility
    (`isTame_and_isDivisibleValueGroup_comapResidue_iff'`, `isTame_and_isDivisibleValueGroup_of_le_iff`,
    Lemma 3.5), Engler–Prestel comparability of Henselian valuations, and first-order Beth
    definability (`beth_definability_valuedField_iff`, Fact 3.6);
  - Parameter elimination for Section 3.3 via uniform first-order interpretation of finite
    extensions (`PaperLib.ModelTheory.Algebra.FiniteExtensionInterpretation`) together with
    Hensel–Rychlík Artin–Schreier / Kummer lifting and weak approximation under standard Lean
    axioms;
  - Characterization of $t$-henselian algebraic extensions of $\mathbb{F}_p$ via Lang–Weil bounds on
    Artin–Schreier curves (`isTHenselian_tfae_of_isAlgebraic_zmod`, Lemma 6.1);
  - Construction of the completed $p$-adic cyclotomic perfectoid field
    `PerfectoidField.PadicCyclotomic p` ($\widehat{\mathbb{Q}_p(\mu_\infty)}$), the $p = 3, q = 2$
    boundary witness `counterexample_example_5_4_raw` (see `## Formalization Notes`), and the dyadic tower
    subfield $\bigcup_k \mathbb{F}_{p^{2^k}}$ (`dyadicFpSubfield`);
  - The Keisler–Shelah ultrapower isomorphism theorem
    (`keisler_shelah_ultrapower_equiv`, Theorem 2.8; proved via Shelah's $<\mu$-consistent
    function-family method in `PaperLib.ModelTheory.Saturation.KeislerShelah`) and
    tilting transfer of defectlessness / characteristic-zero untilting
    (`PaperLib.RingTheory.Perfectoid.TiltDefectless`).
- **Imported Literature Megatheorems**: all remaining external dependencies reduce to two atomic
  `PaperLib` megatheorem axioms—Kuhlmann's (2016) embedding lemma for saturated tame valued fields
  (`PaperLib.FirstOrder.ValuedField.exists_valEmbedding_of_isTame_saturated`) and Anscombe–Fehm's
  (2016) existential Ax–Kochen–Ershov transfer for equal-characteristic Henselian valued fields
  (`PaperLib.FirstOrder.ValuedField.realize_existential_of_henselian_equalChar`)—as recorded in
  `formalization.yaml` (`status.axioms`). In Section 3.4, Example 3.14's existence of a
  mixed-characteristic perfectoid field with non-algebraically-closed residue field and
  non-definable valuation is formalized via Scholze's characteristic-zero untilting theorem
  (`exists_charZero_perfectoid_not_isRingDefinable_not_isAlgClosed`) rather than
  Kuhlmann–Pank–Roquette ramification-group complements.

## Module Structure & Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2605.23466v1`) | Lean Module | Primary Declarations (`Papers.arxiv_2605_23466.*`) |
|:--- |:--- |:--- |
| §2.1 Fact 2.1 (Fundamental inequality), Example 2.3 (Hahn series) & perfectoid examples | `Defs.lean` | `fundamental_inequality`, `isTame_hahnSeries`, `isPerfectoidField_rankOneHahn` |
| §2.1 Fact 2.6 | `Defs.lean` | `tilt_ringEquiv_of_charP`, `tilt_valueGroupOrderIso`, `tilt_exists_pseudouniformizer_quotientEquiv`, `tilt_residueFieldEquiv`, `tilt_isDefectless_iff`, `tilt_isDivisibleValueGroup_iff` |
| §2.2 Theorem 2.7 (Łoś) & Theorem 2.8 (Keisler–Shelah) | `Defs.lean` | `los_diagonal_elementaryEmbedding`, `los_elementarilyEquivalent`, `los_valElemEquiv_ultrapower`, `keisler_shelah_ultrapower_equiv`, `exists_valElemEquiv_and_henselian_of_isZeroDefinable` |
| §3.1 Theorem 3.1 (Hong) | `NonDivisible.lean` | `hongUniversalFormula`, `hong_universal`, `hongUniversalAtNatFormula`, `hong_universal_at_nat`, `hongZeroFormula`, `hong_zero_definable`, `isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup` |
| §3.2 Definition 3.2 | `Defs.lean` | `IsTHenselianDivisibleTame`, `IsTHenselianDivisibleTame.isTHenselian`, `tilt_isTHenselianDivisibleTame_residueField_iff` |
| §3.2 Example 3.3, Remark 3.4, Lemma 3.5, Fact 3.6, Proposition 3.7 | `ResidueField.lean` | `isTHenselianDivisibleTame_of_isAlgClosed`, `exists_ultrapowerField_tame_divisible_of_isTHenselianDivisibleTame`, `isTame_and_isDivisibleValueGroup_comapResidue_iff'`, `isTame_and_isDivisibleValueGroup_of_le_iff`, `beth_definability_valuedField_iff`, `isZeroDefinable_of_isTame_divisible_not_isTHenselianDivisibleTame` |
| §3.3 Corollary 3.8, Theorem 3.9, Theorem 3.10 (and Claim 1) | `Defect.lean` | `isRingDefinable_of_perfectoid_not_isDefectless`, `exists_coarsening_of_isIndependentDefect`, `canonicalPHenselian_le_of_rank_le_one'`, `isZeroDefinable_of_not_isDefectless_rankOne`, `isZeroDefinable_of_perfectoid_not_isDefectless` |
| §3.4 Fact 3.11, Proposition 3.12, Examples 3.13 & 3.14 | `MainTheorem.lean` | `not_isValDefinable_proper_coarsening`, `not_isRingDefinable_proper_coarsening`, `not_isRingDefinable_of_isTame_divisible_isTHenselianDivisibleTame`, `ringElemEquiv_hahnSeries_rat_of_divisible`, `not_isRingDefinable_rankOneHahn_rat_hahnSeries`, `exists_charZero_perfectoid_not_isRingDefinable_not_isAlgClosed` |
| §3.5 Theorem 3.15 & Corollary 3.16 | `MainTheorem.lean` | `main_theorem_tfae`, `isRingDefinable_perfectoid_iff_isZeroDefinable`, `isZeroDefinable_perfectoid_iff`, `tilt_definable_tfae`, `isRingDefinable_tilt_iff`, `isZeroDefinable_tilt_iff` |
| §4 Proposition 4.1 | `MainTheorem.lean` | `exists_formula_definable_not_tilt`, `exists_formula_tilt_definable_not_untilt`, `exists_common_formula_definable_and_tilt`, `uniformity_separation_and_combination` |
| §5 Definition 5.1, Fact 5.2, Corollary 5.3, Example 5.4 | `QuantifierAndClassical.lean` | `hasEmbeddedResidue_iff`, `isZLarge_iff`, `anscombe_fehm_existential_tfae`, `anscombe_fehm_universal_tfae`, `isExistentialZeroDefinable_of_tilt`, `isUniversalZeroDefinable_of_tilt`, `counterexample_example_5_4_raw`, `padicCyclotomic_universalZeroDefinable_and_not_tilt` |
| §6 Lemma 6.1, Proposition 6.2, Fact 6.3, Example 6.4 | `QuantifierAndClassical.lean` | `isTHenselian_tfae_of_isAlgebraic_zmod`, `isZeroDefinable_of_perfectoid_isAlgebraic_zmod_not_isAlgClosed`, `isRingDefinable_perfectoid_iff_not_isAlgClosed_of_isAlgebraic_zmod`, `not_isRingDefinable_padicComplex`, `isExistentialZeroDefinable_of_isAlgebraic_zmod_not_isAlgClosed`, `rankOneHahn_zInvP_not_universal_and_untilt_universal`, `dyadicFpSubfield`, `exists_infinite_not_isAlgClosed_algebraic_zmod_not_tilt` |

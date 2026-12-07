# Local structure of étale algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thierry Coquand's *"Local structure of étale algebra"* (`arXiv:2601.04143v1`).

## Source & Attribution

- **Title**: *Local structure of étale algebra*
- **Author(s)**: Thierry Coquand
- **Copyright**: Copyright © 2026 Thierry Coquand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04143v1 (`arXiv:2601.04143v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all sections, lemmas, theorems, and examples of
`zmt3.tex` (`arXiv:2601.04143v1`, submitted 2026-01-07) inside
`namespace Papers.arxiv_2601_04143`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without external axioms or open-conjecture hypotheses.

All results are stated directly on canonical `Mathlib` carriers (`IsLocalRing`, `Algebra.Etale`,
`Algebra.FormallyUnramified`, `Algebra.FinitePresentation`, `Algebra.IsStandardEtale`,
`StandardEtalePair`, `StandardEtalePresentation`, `Module.Flat`, `Localization.Away`,
`Localization.AtPrime`, and `AdjoinRoot`). Two notes on mathematical details:

1. **Finite subalgebra step (Section 1)**: Rather than axiomatizing Zariski's Main Theorem, the
   formalization proves the existence of a finite $R$-subalgebra $B \subseteq E$ realizing the
   residue-field decomposition (`exists_finite_subalgebra_away_bijective`) directly from `Mathlib`
   finiteness and unramifiedness results over a local ring.
2. **Nakayama step over localized candidate algebras (Sections 5 and 8)**: The compiled source
   applies Nakayama's lemma over the non-finite localized algebra $S = (R[X]/(Q))[1/G]$ as though
   $\mathfrak{m}S$ lay in the Jacobson radical of $S$. As documented with compiling counterexamples
   in [Formalization Notes](#formalization-notes) and [`ErrataWitnesses.lean`](Papers/arxiv_2601_04143/ErrataWitnesses.lean), those
   intermediate deductions do not hold as stated; replacing them with the unlocalized determinant
   form of Nakayama's lemma over $S$ recovers all local and global structure theorems intact.

## Module Map

- [`Papers/arxiv_2601_04143.lean`](Papers/arxiv_2601_04143/): Root umbrella module exporting the
  entire formalization.
- [`ResidueSplitting.lean`](Papers/arxiv_2601_04143/ResidueSplitting.lean) *(Sections 1–2)*: Finite subalgebra realization
  (`exists_finite_subalgebra_away_bijective`), residue-field monogenic separable splitting
  (`exists_finite_subalgebra_residue_field_splitting`), idempotent lifting modulo $\mathfrak{m}$
  (`exists_idempotent_away_equiv_of_finite`, Lemma 1), constant-term adjustment
  (`exists_monic_separable_coeff_zero_ne_zero`), and monogenic containment
  (`exists_adjoin_generator_lift_of_idempotent_away_algEquiv`).
- [`Presentation.lean`](Papers/arxiv_2601_04143/Presentation.lean) *(Sections 3–4)*: Determinant Nakayama lifting via
  Cramer's rule (`exists_determinant_mul_adjoin_mem`, Footnote 1), monogenic local reductions
  (`exists_residually_comaximal_away_algEquiv_adjoin`), degree-stabilization construction
  (`exists_monic_dvd_residue_pow_mul`), and candidate standard étale surjections
  (`candidateSurjection`, `candidateSurjection_surjective_and_residue_bijective`,
  `exists_candidate_surjection_of_unramified`).
- [`LocalStructure.lean`](Papers/arxiv_2601_04143/LocalStructure.lean) *(Section 5 & Theorem 1)*: Derivative invertibility
  criterion (`isUnit_derivative_away_adjoinRoot_of_formallyUnramified`,
  `isStandardEtale_away_adjoinRoot_of_formallyUnramified`), square-zero lifting
  (`exists_section_quotient_ker_sq_of_formallySmooth`), repaired Nakayama step
  (`ker_le_ker_sq_add_smul_of_split_residue`,
  `exists_away_algEquiv_standardEtale_of_etale_surjection`), and **Theorem 1**
  (`local_structure_etale`).
- [`GlobalSpreading.lean`](Papers/arxiv_2601_04143/GlobalSpreading.lean) *(Section 6, part 1)*: Spreading out standard
  étale presentations from `Localization.AtPrime p` to `Localization.Away f`
  (`exists_notMem_isStandardEtale_localizationAway_tensorProduct`), affine open patching over
  `PrimeSpectrum E` (`global_standardEtale_of_local_atPrime`), **Theorem 2**
  (`global_structure_etale_away`), and Raynaud's flatness deduction for étale algebras
  (`flat_of_isStandardEtale`, `flat_of_etale_via_global_structure`).
- [`FlatUnramified.lean`](Papers/arxiv_2601_04143/FlatUnramified.lean) *(Section 8, local)*: **Lemma 2**
  (`quotient_map_injective_of_exact_of_flat`), repaired Nakayama step for flat unramified
  surjections (`exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection`), and local
  structure of flat, finitely presented, formally unramified algebras over a local ring
  (`local_structure_of_flat_of_formallyUnramified`).
- [`GlobalStructure.lean`](Papers/arxiv_2601_04143/GlobalStructure.lean) *(Section 6 part 2, Section 7, Section 8 global)*:
  Gabber's restriction-of-scalars lemma (`isStandardEtale_restrictScalars_of_localizationAway`),
  **Theorem 3** (`global_structure_etale`), the Section 7 example $R[X]/(1 - Xt)$
  (`adjoinRootOneSubXMulCEquivAway`, `isStandardEtale_adjoinRoot_one_sub_X_mul_C`,
  `subsingleton_quotient_maximalIdeal_adjoinRoot_one_sub_X_mul_C`, `basic_example_global_cover`),
  and the global flat-unramified theorem (`global_structure_of_flat_of_formallyUnramified`,
  `etale_of_flat_of_formallyUnramified`).
- [`ErrataWitnesses.lean`](Papers/arxiv_2601_04143/ErrataWitnesses.lean) *(Sections 5 & 8 counterexample & repair witnesses)*: Explicit
  counterexample $R_0 = \mathbb{Z}_{(2)}$, $E_0 = R_0 \times R_0[1/2]$,
  $S_0 = (R_0[X]/((X-1)(X-2)^2))[1/X^2]$ refuting the unguarded Nakayama deductions
  (`I₀_sq_ne_I₀`, `not_exists_idempotent_span_I₀`, `not_exists_unit_image_annihilates_I₀`,
  `not_algEquiv_S₀_E₀`, `I₀_ne_bot`) together with the positive determinant-Nakayama repair
  (`localizationAwayF₀EquivU₀F₀`, `isStandardEtale_localization_away_u₀_f₀`).

## Building

```bash
lake build
```

## Formalization Notes

This document records two statement discrepancies in the compiled LaTeX source
`zmt3.tex` of Thierry Coquand's *"Local structure of étale algebra"*
(`arXiv:2601.04143v1`), together with compiling counterexamples and sharp repairs formalized in
Lean 4 under standard Lean axioms.

### 1. Unguarded Nakayama Step over the Localized Candidate Algebra $S$ (Section 5)

- **Compiled source location**: `zmt3.tex`, Section 5, lines 140–142.
- **Compiled claim**: Let $(R, \mathfrak{m})$ be a local ring, $E$ a finitely presented étale
  $R$-algebra, $S = (R[X]/(Q))[1/G]$ with $Q \in R[X]$ monic, and $u : S \to E$ a surjective
  $R$-algebra homomorphism with finitely generated kernel $I = \ker u$ inducing an isomorphism
  $S/\mathfrak{m}S \xrightarrow{\sim} E/\mathfrak{m}E$. From $I/I^2 \equiv 0 \pmod{\mathfrak{m}}$,
  the text invokes Nakayama's lemma to deduce $I = I^2$, and concludes that $I$ is generated by an
  idempotent $e = 1 - f \in S$ satisfying $u(f) = 1$, $I[1/f] = 0$, and $S[1/f] \cong E$.
- **Discrepancy**: Nakayama's lemma over $S$ requires $\mathfrak{m}S$ to lie in the Jacobson
  radical of $S$. Because $S = (R[X]/(Q))[1/G]$ is localized away from $G$, $S$ is not finite over
  $R$ in general, and $\mathfrak{m}S$ need not lie in the Jacobson radical of $S$.
- **Compiling counterexample (`Papers/arxiv_2601_04143/ErrataWitnesses.lean`)**:
  Let $R_0 = \mathbb{Z}_{(2)}$ (`R₀`, local with maximal ideal $\mathfrak{m}_0 = (2)$ generated by
  `π₀ = 2`), $E_0 = R_0 \times R_0[1/2]$ (`E₀`, a finitely presented étale $R_0$-algebra),
  $Q_0(X) = (X - 1)(X - 2)^2 \in R_0[X]$ (`Q₀`, monic), and $G_0(X) = X^2 \in R_0[X]$ (`G₀`).
  Let $S_0 = (R_0[X]/(Q_0))[1/G_0]$ (`S₀`) and let $u_0 : S_0 \to E_0$ (`u₀`) be the $R_0$-algebra
  homomorphism sending $X \mapsto (1, 2)$ (`y₀`). Via the Chinese Remainder decomposition
  `S₀Equiv : S₀ ≃ₐ[R₀] R₀ × DualNumber (Localization.Away π₀)`, all standing and pre-Nakayama
  hypotheses hold:
  - `u₀_surjective`: $u_0$ is surjective;
  - `u₀_residue_bijective`: $u_0$ induces an isomorphism
    $S_0/\mathfrak{m}_0 S_0 \xrightarrow{\sim} E_0/\mathfrak{m}_0 E_0$;
  - `I₀_fg`: $I_0 = \ker u_0$ is finitely generated;
  - `I₀_cotangent_mod_maximalIdeal_subsingleton` and
    `I₀_cotangent_mod_map_maximalIdeal_subsingleton`: $(I_0/I_0^2)/\mathfrak{m}_0(I_0/I_0^2) = 0$
    and $(I_0/I_0^2)/(\mathfrak{m}_0 S_0)(I_0/I_0^2) = 0$.

  However, the unguarded Nakayama conclusions fail on $(R_0, E_0, S_0, u_0)$:
  - `I₀_sq_eq_bot` and `I₀_sq_ne_I₀`: $I_0^2 = 0 \neq I_0$;
  - `not_exists_idempotent_span_I₀`: no idempotent in $S_0$ generates $I_0$;
  - `not_exists_unit_image_annihilates_I₀`: every $f \in S_0$ with $u_0(f) = 1$ is already a unit
    in $S_0$ (`isUnit_of_u₀_eq_one`), so no such $f$ annihilates $I_0$ upon localization;
  - `not_algEquiv_S₀_E₀`: $S_0$ is non-reduced (`not_isReduced_S₀`) while $E_0$ is reduced
    (`isReduced_E₀`), so $S_0 \not\cong_{R_0} E_0$.
- **Sharp repair (`Papers/arxiv_2601_04143/LocalStructure.lean` & `ErrataWitnesses.lean`)**:
  Combining the square-zero section of $S/I^2 \to E$ (`exists_section_quotient_ker_sq_of_formallySmooth`)
  with injectivity of $S/\mathfrak{m}S \to E/\mathfrak{m}E$ gives $I \subseteq (I + \mathfrak{m}S)I$
  (`ker_le_ker_sq_add_smul_of_split_residue`). Applying the unlocalized determinant form of
  Nakayama's lemma (`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`) over $S$
  produces $f \in S$ satisfying $f - 1 \in I + \mathfrak{m}S$ (hence $u(f) - 1 \in \mathfrak{m}E$)
  and $f \cdot I = 0$, so that $S[1/f] \simeq_{R} E[1/u(f)]$ is standard étale over $R$
  (`exists_away_algEquiv_standardEtale_of_etale_surjection`). Because $u(f) \equiv 1 \pmod{\mathfrak{m}E}$
  is invertible modulo $\mathfrak{m}E$, replacing each local generator $t_i$ by $t_i v$ (where
  $u(f) = v / t_i^k$ in $E[1/t_i]$) preserves residual comaximality and yields Theorem 1
  (`local_structure_etale`). On the witness $(R_0, E_0, S_0, u_0)$, the idempotent `f₀`
  corresponding to $(1, 0)$ satisfies `one_sub_f₀_mem_map_maximalIdeal`, `f₀_smul_I₀_eq_bot`,
  and `localizationAwayF₀EquivU₀F₀ : Localization.Away f₀ ≃ₐ[R₀] Localization.Away (u₀ f₀)`
  (`isStandardEtale_localization_away_u₀_f₀`).

### 2. Unguarded Nakayama Step for Flat Unramified Algebras (Section 8)

- **Compiled source location**: `zmt3.tex`, Section 8, lines 192–195.
- **Compiled claim**: Under the same setup with $E$ flat and finitely presented unramified over
  $R$, the text applies Lemma 2 to $0 \to I \to S \to E \to 0$ with $J = \mathfrak{m}$ to obtain
  $I/\mathfrak{m}I = 0$, and invokes Nakayama's lemma to deduce $I = 0$ (and hence $S \cong E$).
- **Discrepancy**: As in Section 5, $\mathfrak{m}S$ need not lie in the Jacobson radical of $S$, so
  $I/\mathfrak{m}I = 0$ does not imply $I = 0$ or $S \cong E$.
- **Compiling counterexample (`Papers/arxiv_2601_04143/ErrataWitnesses.lean`)**:
  On the same witness $(R_0, E_0, S_0, u_0)$ (where $E_0 = R_0 \times R_0[1/2]$ is flat and
  finitely presented étale, hence formally unramified, over $R_0$), we verify
  `I₀_mod_maximalIdeal_subsingleton` ($I_0/\mathfrak{m}_0 I_0 = 0$) and
  `I₀_mod_map_maximalIdeal_subsingleton` ($I_0/(\mathfrak{m}_0 S_0)I_0 = 0$), while
  `I₀_ne_bot` ($I_0 \neq 0$) and `not_algEquiv_S₀_E₀` ($S_0 \not\cong_{R_0} E_0$).
- **Sharp repair (`Papers/arxiv_2601_04143/FlatUnramified.lean`)**:
  Applying Lemma 2 (`quotient_map_injective_of_exact_of_flat`) to $0 \to I \to S \to E \to 0$ with
  $J = \mathfrak{m}$ gives $I \subseteq \mathfrak{m}S \cdot I$. Since $I$ is finitely generated
  (`Algebra.FinitePresentation.ker_fG_of_surjective`), the unlocalized determinant Nakayama lemma
  yields $f \in S$ with $f - 1 \in \mathfrak{m}S$ (so $u(f) - 1 \in \mathfrak{m}E$) and
  $f \cdot I = 0$, giving $S[1/f] \simeq_R E[1/u(f)]$ standard étale over $R$
  (`exists_away_algEquiv_standardEtale_of_flat_of_unramified_surjection`). As in Section 5, this
  preserves residual comaximality and establishes both the local and global structure theorems for
  flat, finitely presented, formally unramified algebras
  (`local_structure_of_flat_of_formallyUnramified`,
  `global_structure_of_flat_of_formallyUnramified`, and `etale_of_flat_of_formallyUnramified`).

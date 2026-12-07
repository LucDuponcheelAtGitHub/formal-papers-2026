# A Note on Inverse Limits of Injective Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chencheng Zhang, *A note on inverse limits of injective modules*
(`arXiv:2609.36089v1`, `math.AC`).

## Source & Attribution

- **Title**: *A note on inverse limits of injective modules*
- **Author(s)**: Chencheng Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.36089 (`arXiv:2609.36089v1`); arXiv math.AC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Bergman proved that every left module over an associative ring is an inverse limit of injective
modules with monomorphic connecting maps, and asked (Questions 5, 6, and 7) whether:
1. every module is an inverse limit of injective modules with epimorphic connecting maps without
   Noetherian hypotheses, even over $\omega_1$;
2. every module is a countably indexed ($\omega$-indexed) inverse limit of injective modules with
   monomorphic connecting maps without Noetherian hypotheses; and
3. which modules arise from countable inverse systems of injective modules with surjective
   connecting maps.

Zhang resolves Questions 5 and 6 affirmatively over arbitrary associative rings (**Theorems A**
and **B**) and characterizes when the direct-summand closure $\mathcal{C}_R$ of countable
surjective inverse limits $\mathcal{L}_R$ of injective modules coincides with the class
$\operatorname{Cot}(R)$ of Enochs cotorsion modules over a nontrivial commutative Noetherian ring
(**Theorem C**):

$$\mathcal{C}_R = \operatorname{Cot}(R) \iff \operatorname{gldim} R \le 1 \text{ and } |\operatorname{Spec} R| \le \aleph_0.$$

Every definition, construction, lemma, proposition, theorem, remark, and concrete specialization
in `inverse_limits_note.tex` is proved from first principles in Lean 4 on top of `Mathlib`,
`TauCeti`, and `PaperLib` over standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Module Architecture

All formalization declarations live in the namespace `Papers.arxiv_2609_36089`.

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2609_36089.lean` | Root umbrella module re-exporting all formalization files |
| `Papers/arxiv_2609_36089/Defs.lean` | Classes $\mathcal{L}_R$, $\mathcal{C}_R$, `towerLimitSubmodule`, `Ext¹` cotorsion criteria, Lemma 2.1, Eq. (1) copresentations, `towerDifference` short exact sequence |
| `Papers/arxiv_2609_36089/SplitPresentations.lean` | `OmegaOneIndex`, Theorem A ($\omega_1$-indexed split-epimorphic injective inverse system), Remark 2.2, Theorem B (Eq. (2)) |
| `Papers/arxiv_2609_36089/HomologicalObstruction.lean` | Lemma 3.1 and Lemma 3.2 |
| `Papers/arxiv_2609_36089/DedekindStabilization.lean` | Divisibility/injectivity over Dedekind domains, Lemma 3.3 (Eq. (3)), Lemma 3.4, Proposition 3.5 (Eq. (4)) |
| `Papers/arxiv_2609_36089/DedekindSpectrum.lean` | `eventualIntegerSubmodule`, Proposition 3.6 (Eqs. (5)–(6)), Proposition 3.7 |
| `Papers/arxiv_2609_36089/RingProductTransport.lean` | Peirce componentwise invariance of modules, ideals, flatness, cotorsion, $\mathcal{L}_R$, $\mathcal{C}_R$, and `PrimeSpectrum` over $R_1 \times R_2$ |
| `Papers/arxiv_2609_36089/CotorsionCriterion.lean` | Finite Dedekind-domain product decomposition of commutative Noetherian hereditary rings and Theorem C (`theorem_c`, `theorem_c_stabilization`) |
| `Papers/arxiv_2609_36089/Examples.lean` | DVR specialization, $\mathbb{Z}/p\mathbb{Z} \in \mathcal{C}_{\mathbb{Z}} \setminus \mathcal{L}_{\mathbb{Z}}$, non-domain witness $\mathbb{Z} \times \mathbb{Z}$, and uncountable-spectrum Dedekind polynomial witness |

## Source-to-Lean Correspondence

All declarations below are in `Papers.arxiv_2609_36089`.

| Paper Item (`inverse_limits_note.tex`) | Section / Lines | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Classes $\mathcal{L}_R$, $\mathcal{C}_R$, $\operatorname{Cot}(R)$ | Section 1 (L75–85) | `IsCountableSurjectiveInjectiveLimit`, `IsSummandOfCountableSurjectiveInjectiveLimit`, `isCotorsion_iff_ext_one_subsingleton`, `isCotorsion_iff_flat_ext_one_subsingleton` | `Defs.lean` |
| **Theorem A** | Section 1 (L63–66), Section 2.1 (L129–204) | `exists_omega1_splitEpi_injective_system`, `theorem_a` | `SplitPresentations.lean` |
| **Theorem B** | Section 1 (L68–71), Section 2.2 & Eq. (2) (L217–235) | `exists_stationary_splitMono_injective_tower`, `theorem_b` | `SplitPresentations.lean` |
| **Theorem C** | Section 1 (L87–97), Section 3.3 (L520–538) | `theorem_c`, `theorem_c_stabilization`, `exists_ringEquiv_pi_dedekindDomain_of_globalDimension_le_one` | `CotorsionCriterion.lean` |
| DVR specialization | Section 1 (L99–101) | `dvr_card_primeSpectrum_le_aleph0`, `dvr_classC_eq_cotorsion`, `dvr_cotorsion_stabilization` | `Examples.lean` |
| $\mathbb{Z}/p\mathbb{Z} \in \mathcal{C}_{\mathbb{Z}} \setminus \mathcal{L}_{\mathbb{Z}}$ | Section 1 (L105–106) | `isCotorsion_int_zmod_prime`, `zmod_prime_mem_classC_and_not_mem_classL` | `Examples.lean` |
| **Lemma 2.1** | Section 2 (L113–121) | `injective_coextendScalars_int_of_divisible`, `module_injective_coextendScalars_int_of_divisible` | `Defs.lean` |
| **Eq. (1)** (injective copresentation) | Section 2 (L123–128) | `exists_injective_copresentation` | `Defs.lean` |
| **Remark 2.2** | Section 2.1 (L206–215) | `injective_limit_of_countable_splitEpi_system`, `hasInjectiveDimensionLE_one_limit_of_countable_epi_system` | `SplitPresentations.lean` |
| **Lemma 3.1** | Section 3.1 (L243–277) | `hasInjectiveDimensionLE_one_of_mem_classL`, `hasInjectiveDimensionLE_one_of_mem_classC`, `submodule_isFlat_of_cotorsion_subset_classC`, `submodule_flat_of_cotorsion_subset_classC`, `weakGlobalDimension_le_one_of_cotorsion_subset_classC` | `HomologicalObstruction.lean` |
| **Lemma 3.2** | Section 3.2 (L283–321) | `ext_one_subsingleton_of_countable_projective_iSup`, `ext_one_subsingleton_of_countable_projective_iSup_mem_classC`, `ext_one_subsingleton_of_countable_mono_colimit_projective` | `HomologicalObstruction.lean` |
| **Lemma 3.3** | Section 3.2, Eq. (3) (L323–346) | `isCotorsion_iff_ext_one_fractionRing_subsingleton` | `DedekindStabilization.lean` |
| **Lemma 3.4** | Section 3.2 (L348–375) | `card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing` | `DedekindStabilization.lean` |
| **Proposition 3.5** | Section 3.2, Eq. (4) (L377–420) | `exists_injective_prod_mem_classL_of_isCotorsion`, `isCotorsion_subset_classC_of_isDedekindDomain` | `DedekindStabilization.lean` |
| **Proposition 3.6** | Section 3.2, Eqs. (5)–(6) (L424–484) | `eventualIntegerSubmodule`, `eventualIntegerSubmodule_mem_classL`, `not_subsingleton_ext_one_fractionRing_eventualIntegerSubmodule`, `exists_mem_classC_and_not_isCotorsion_of_uncountable_primeSpectrum` | `DedekindSpectrum.lean` |
| **Proposition 3.7** | Section 3.2 (L486–518) | `dedekind_classC_eq_cotorsion_tfae`, `dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0`, `dedekind_classC_eq_cotorsion_iff_countable_span_fractionRing` | `DedekindSpectrum.lean` |

## Formalization Notes

### Universe-Polymorphic Carriers and Inverse Systems

All rings $R$ and modules $M$ in Sections 1–3 are formalized universe-polymorphically in `Type u`
over standard `Mathlib` / `TauCeti` / `PaperLib` carriers (`Ring R`, `CommRing R`, `Module R M`,
`Module.Injective`, `Module.Flat`, `Module.IsFlat`, `Module.IsCotorsion`, `PrimeSpectrum R`,
`Abelian.Ext.{u}`, `Ring.weakGlobalDimension` from `PaperLib.RingTheory.Flat.WeakGlobalDimension`,
and `TauCeti.globalDimension.{u}`).
For Theorem A, the $\omega_1$-indexed split-epimorphic system is indexed by
`OmegaOneIndex : Type u := (Ordinal.omega 1 : Ordinal.{u}).ToType`, which realizes $\omega_1$ in
`Type u` while providing both categorical `IsLimit` presentations in `ModuleCat` and concrete
thread-submodule presentations (`omega1LimitSubmodule`).

### Direct Constructions in Proposition 3.6 and Theorem C

- In **Proposition 3.6** (`DedekindSpectrum.lean`), membership of $B = R^\omega + K^{(\omega)}$ in
  $\mathcal{L}_R$ is established directly via the explicit countable surjective injective tower
  $I_n = K^n \times \bigoplus_{m \ge n} (K / R)$ rather than invoking Bergman's external Corollary
  11(c), and nontriviality of $\operatorname{Ext}^1_R(K, B)$ is proved via the Mayer–Vietoris short
  exact sequence $0 \to R \to T_{\mathfrak{p}_0} \oplus R_{(\mathfrak{p}_0)} \to K \to 0$ together
  with Zhang's colon-ideal argument (Eq. (5)) and uncountable pigeonhole.
- In **Theorem C** (`CotorsionCriterion.lean` and `RingProductTransport.lean`), the decomposition
  of a nontrivial commutative Noetherian hereditary ring into a finite product of Dedekind domains
  (`exists_ringEquiv_pi_dedekindDomain_of_globalDimension_le_one`, cited from Göbel–Trlifaj
  Section 16.5 in the text) is proved in full from first principles by constructing nontrivial
  idempotents on non-domain quotients via projective lifting on principal ideals and applying
  Noetherian induction on `Ideal R`.

### Source Faithfulness Audit

All mathematical statements and proofs in `inverse_limits_note.tex`
hold as stated without any errata; every theorem, proposition, lemma, and remark is formalized
directly as stated.

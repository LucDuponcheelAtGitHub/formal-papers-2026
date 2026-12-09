# A Disproof of the Uniform Witness Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zixiang Xu, *A disproof of the uniform witness conjecture* (`arXiv:2606.24776`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization of Zixiang Xu, *A disproof of the uniform witness conjecture* (`arXiv:2606.24776`).

None.

## Source & Attribution

- **Title**: *A disproof of the uniform witness conjecture*
- **Author(s)**: Zixiang Xu
- **Copyright**: Copyright © 2026 Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24776 (`arXiv:2606.24776v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all definitions, lemmas, claims, and theorems in `uniform_witness_disproof.tex` (`arXiv:2606.24776`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on the canonical set-family, missing-trace, and Erdős–Ko–Rado definitions `Finset.HasForbiddenSubsetAt`, `Finset.UniformErdosFranklPachConjecture`, `Finset.UniformErdosFranklPachConjectureAt`, `Finset.starFamily`, `Finset.efpExtremal`, `Finset.Shatters`, and `Finset.vcDim`:

- **Section 1 (Introduction & Uniform Witness Conjecture)**: formalizes the extremal function `W_{d,s}(α)` (`uniformWitnessExtremalOn`) and `W_{d,s}(n)` (`uniformWitnessExtremal`), the VC-dimension missing-trace characterization (`vcDim_le_iff_forall_exists_hasForbiddenSubset`), the star-family lower bound (`choose_pred_le_uniformWitnessExtremal`), the `s = 0` Erdős–Ko–Rado evaluation (`uniformWitnessExtremal_zero_eq_choose_pred`), and the equivalence between `Finset.UniformErdosFranklPachConjectureAt n d s` (`Conjecture 1.1`) and `uniformWitnessExtremal d s n ≤ (n - 1).choose d`.
- **Section 2 (Extension Criterion & Counterexample Construction)**: formalizes the extension operator `extensionFamily d 𝒜 U` (`ℱ(𝒫, U)`), proves the missing-trace extension criterion (`Lemma 2.1`, `hasForbiddenSubsetAt_extensionFamily`), constructs the modified star-extension pattern family (`disproofPattern`, `disproofFamily`, and the explicit `Fin n` realization `finDisproofFamily`), proves the exact cardinality identity (`Claim 2.2`, `card_disproofFamily`), and verifies all five cases of the missing-trace certificate (`Claim 2.3`, `disproofPattern_criterion`).
- **Main Theorem & Disproof**: establishes for every `d ≥ 4`, `⌈(d + 2) / 2⌉ ≤ s ≤ d - 1`, and `n ≥ 2(d + 1)` that
  `W_{d,s}(n) ≥ (n - 1).choose d + (n - 2(d + 1 - s) - 2).choose (2s - d - 2)` (`Theorem 1.2`, `uniformWitnessExtremal_ge_add_choose`), proves positivity of the second term (`excess_choose_pos`), and derives both the pointwise and global refutations of the uniform witness conjecture (`not_uniformErdosFranklPachConjectureAt` and `not_uniformErdosFranklPachConjecture`), together with a concrete `Fin 10` counterexample witness (`exists_nontrivial_disproof_witness_fin_ten`).

## Module Structure

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_24776.lean` | Public root export module | Full paper |
| `Papers/arxiv_2606_24776/Defs.lean` | `uniformWitnessExtremal`, EKR/VC/EFP bridges, `extensionFamily` | Section 1 (`conj:witness`), Section 2 (`ℱ(𝒫, U)`) |
| `Papers/arxiv_2606_24776/Criterion.lean` | Missing-trace extension criterion | Section 2 (`lem:criterion`) |
| `Papers/arxiv_2606_24776/Construction.lean` | `disproofPattern`, `disproofFamily`, cardinality formula | Section 2 (`claim:main-count`) |
| `Papers/arxiv_2606_24776/Certificate.lean` | Five-case missing-trace certificate, `finDisproofFamily` | Section 2 (`claim:main-certificate`) |
| `Papers/arxiv_2606_24776/MainTheorem.lean` | Lower bound, conjecture refutation, `Fin 10` witness | Section 1 (`thm:main`, `conj:witness`), Section 2 |
| `## Formalization Notes` | Formalization notes and formalization notes | — |

## Related formalizations

- [https://github.com/iiis-lean/UniformMissingTraceFamily](https://github.com/iiis-lean/UniformMissingTraceFamily) — Independent Lean 4 formalization referencing arXiv:2606.24776.

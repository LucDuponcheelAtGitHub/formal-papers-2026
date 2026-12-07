# On some Open Problems for Finite Automata with Translucent Input Letters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Martin Kutrib, Andreas Malcher, and
Matthias Wendlandt, *On some Open Problems for Finite Automata with Translucent Input Letters*
(`arXiv:2606.26683`).

## Source & Attribution

- **Title**: *On some Open Problems for Finite Automata with Translucent Input Letters*
- **Author(s)**: Martin Kutrib, Andreas Malcher, Matthias Wendlandt
- **Copyright**: Copyright © 2026 Martin Kutrib, Andreas Malcher, Matthias Wendlandt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26683 (`arXiv:2606.26683v1`); DOI: https://doi.org/10.4204/EPTCS.446.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All 12 numbered statements in `main.tex` are formalized under
`namespace Papers.arxiv_2606_26683` and exported via `Papers/arxiv_2606_26683.lean`:

| Paper Item | LaTeX Label | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Corollary 1 | `cor:nrnfawtl-not-closed-compl` | `nrnfawtl_not_closed_compl` | `Complementation.lean` |
| Lemma 2 | `lem:lc-not-nrnfawtl` | `langC_not_isNRNFAwtlLanguage` | `Concat.lean` |
| Theorem 3 | `theo:nr-not-closed-concat` | `nrdfawtl_not_closed_concat`, `nrnfawtl_not_closed_concat` | `Concat.lean` |
| Theorem 4 | `theo:nr-not-closed-star` | `nrdfawtl_not_closed_kstar`, `nrnfawtl_not_closed_kstar` | `StarReversal.lean` |
| Lemma 5 | `lem:lcr-accepted-nrndawtl` | `langC_reverse_isNRDFAwtlLanguage` | `StarReversal.lean` |
| Corollary 6 | `cor:nrnfa-not-closed-rev` | `nrdfawtl_not_closed_reverse`, `nrnfawtl_not_closed_reverse` | `StarReversal.lean` |
| Lemma 7 | `lem:invhom1:pos` | `langCD_isDFAwtlLanguage` | `InverseHomReturning.lean` |
| Theorem 8 | `thm:invhom1:neg` | `dfawtl_not_closed_inv_nonerasing_hom`, `nfawtl_not_closed_inv_nonerasing_hom` | `InverseHomReturning.lean` |
| Lemma 9 | `lem:invhom2:pos` | `langAC_isNRDFAwtlLanguage` | `InverseHomNonReturning.lean` |
| Theorem 10 | `lem:invhom2:neg` | `nrdfawtl_not_closed_inv_nonerasing_hom`, `nrnfawtl_not_closed_inv_nonerasing_hom` | `InverseHomNonReturning.lean` |
| Proposition 11 | `prop:it-trans` | `TranslucentNFA.exists_niufst_of_nrnfawtl_bounded_sweeps`, `TranslucentNFA.exists_diufst_of_nrdfawtl_bounded_sweeps` | `Transducer.lean` |
| Theorem 12 | `theo:empty-dec` | `TranslucentNFA.nrIsEmpty_eq_true_iff`, `TranslucentNFA.decidableNrLanguageEmpty` | `Emptiness.lean` |

### Upstream Library Reuse

- `Mathlib.Computability.Language` (`Language`, `KStar.kstar`, `Language.reverse`, `*`, `+`, `⊓`)
- `Mathlib.Computability.DFA`, `Mathlib.Computability.NFA` (`DFA`, `NFA`, `Language.IsRegular`,
  `NFA.toDFA`, `NFA.toDFA_correct`)
- `Cslib.Computability.Languages.LanguageHom` (`Language.Hom`, `Language.Hom.lift`,
  `Language.preimage`)
- `CslibFrontier.Foundations.Relation.FiniteClosure` (`Relation.reflTransGenFinset`,
  `Relation.mem_reflTransGenFinset`) for the computable emptiness decision procedure in Theorem 12.

## Module Structure

- `Papers/arxiv_2606_26683.lean`: package entry point re-exporting all submodules.
- `Papers/arxiv_2606_26683/Defs.lean`: `TranslucentNFA`, returning/non-returning configurations and
  step relations, language families, sweep bounds, inclusions, and union closure of `ℒ(nrNFAwtl)`.
- `Papers/arxiv_2606_26683/Pumping.lean`: step-counted non-returning runs, pure-letter chains, and
  left-block pumping lemmas.
- `Papers/arxiv_2606_26683/Complementation.lean`: Corollary 1 (`cor:nrnfawtl-not-closed-compl`) plus
  unconditional proofs of `L_eq ∈ ℒ(DFAwtl)` and `L_dab ∉ ℒ(nrNFAwtl)`.
- `Papers/arxiv_2606_26683/LangC.lean`: unified non-acceptance theorem for `LcSpec` (`L_c`,
  `(L'_c)*`).
- `Papers/arxiv_2606_26683/Concat.lean`: Lemma 2 (`lem:lc-not-nrnfawtl`) and Theorem 3
  (`theo:nr-not-closed-concat`).
- `Papers/arxiv_2606_26683/StarReversal.lean`: Theorem 4 (`theo:nr-not-closed-star`), Lemma 5
  (`lem:lcr-accepted-nrndawtl`), and Corollary 6 (`cor:nrnfa-not-closed-rev`).
- `Papers/arxiv_2606_26683/InverseHomReturning.lean`: Lemma 7 (`lem:invhom1:pos`) and Theorem 8
  (`thm:invhom1:neg`).
- `Papers/arxiv_2606_26683/InverseHomNonReturning.lean`: Lemma 9 (`lem:invhom2:pos`) and Theorem 10
  (`lem:invhom2:neg`).
- `Papers/arxiv_2606_26683/Transducer.lean`: `NIUFST`/`DIUFST`, Proposition 11 (`prop:it-trans`),
  and unconditional regularity of `k`-sweep `NIUFST` (`niufst_bounded_sweeps_isRegular`,
  `nrnfawtl_bounded_sweeps_isRegular`).
- `Papers/arxiv_2606_26683/Emptiness.lean`: sweep-loop elimination, `TranslucentNFA.restrictSweeps`,
  computable `nfaIsEmpty` / `TranslucentNFA.nrIsEmpty`, Theorem 12 (`theo:empty-dec`), and concrete
  non-vacuity witnesses (`witness_empty_nrDFAwtl`, `witness_nonempty_nrDFAwtl`).

## Formalization Notes

All 12 numbered statements in `main.tex` (`arXiv:2606.26683`) hold
as stated and are proved unconditionally without external axioms. Two minor proof-level details in
the source text were refined during formalization:

1. **Nonempty prefix guard in Lemma 5's transition table (`main.tex:632-655`, `arXiv:2606.26683`)**:
   Because `L_{c,2} = { # v | v ∈ {a, b}^+, |v|_a = |v|_b }` requires `v` to be nonempty, the
   single-letter word `#` does not belong to `L_c^R` (witnessed by `hash_not_mem_langC_reverse`).
   In the explicit 8-state transition table printed in the proof of Lemma 5, transition `(3)`
   `δ(q_0, #) = p_0` together with `(11)` `δ(p_0, ◁) = accept` allows immediate acceptance of `#`
   (and `# a^n #^n a^n`). In `StarReversal.lean`, we split the initial state `qInit` (having only
   `a` and `b` transitions) from the loop state `q0` (which also accepts `# → p0`), yielding a
   9-state `nrDFAwtl` that accepts `L_c^R` exactly.

2. **Empty-block case `n = 0` in the preimage characterization in Theorem 10 (`main.tex:813`, `arXiv:2606.26683`)**:
   In the proof of Theorem 10 (`lem:invhom2:neg`), the prose writes
   `h⁻¹(L_{ac}) = { b^n # b^n | n ≥ 1 }`, whereas `h(#) = # = λ # λ ∈ L_{ac}` (witnessed by
   `hash_mem_langAC_preimage_homAC`), so the exact preimage is `{ b^n # b^n | n ≥ 0 }`
   (`langAC_preimage_homAC`). The non-acceptance argument on `b^n # b^n` for large `n` applies
   unchanged, so Theorem 10 itself holds unconditionally as stated.

3. **Unconditional proofs of cited background facts**:
   Rather than introducing external axioms, the formalization proves all cited auxiliary results
   directly from first principles: `L_eq ∈ ℒ(DFAwtl)` and `L_dab ∉ ℒ(nrNFAwtl)` in
   `Complementation.lean`, `{ a^n # b^n | n ≥ 0 } ∉ ℒ(NFAwtl)` in `InverseHomReturning.lean`, and
   the regularity of `k`-sweep `NIUFST` via explicit finite `NFA` simulation in `Transducer.lean`.

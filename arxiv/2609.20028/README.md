# Magma Automorphisms and Quasi-Linear Cycle Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and Quasi-Linear
Cycle Sets* (`arXiv:2609.20028`).

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and explicit examples in the
compiled LaTeX source (`Magma_automs_QLCS.tex`) are formalized
and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no additional axioms.

- **Canonical carriers**: Built directly on `Mathlib` additive abelian groups (`AddCommGroup`),
  permutation groups (`Equiv.Perm`, `Equiv.Perm.Centralizer`), additive automorphism groups
  (`AddAut`), cyclic groups (`ZMod n`, `IsAddCyclic`), `TauCeti.WreathProduct`
  (`TauCeti.GroupTheory.Perm.WreathProduct.Basic`), and `YangBaxter.CycleSet`
  (`PaperLib.Algebra.LeftBrace.CycleSet`).
- **Formalization note repaired**: Proposition 2.11 (`inv-tau`, `Magma_automs_QLCS.tex:469-472`) contains a
  minor sign/exponent slip in its statement ($\tau^{-1}(\mathrm{Soc}(A, \tau))$ instead of
  $\tau(\mathrm{Soc}(A, \tau))$). A concrete counterexample on $C_3 \times C_3$ and the sharp
  repair are proved in `BasicProps.lean` and documented in `## Formalization Notes`.
- **Computational section (Section 6)**: Section 6 reports external Python exhaustive searches
  (Tables 7 and 10–13, up to $|A| \le 14$ and $C_{17}, C_{19}$, taking up to 11 days in Python). The
  Lean formalization proves the mathematical soundness and completeness reduction theorems
  justifying Algorithms 6.1–6.4, the worked $C_{10}$ generation-table example, and direct
  verifications of Conjecture 1.2 for $|A| \in \{2, 3\}$, $C_2 \times C_2$, $C_4$, and $C_5$;
  the large-scale external Python runtime tables are not re-executed inside the Lean kernel.

## Module Map

| Module | Source correspondence |
|:--- |:--- |
| `Papers/arxiv_2609_20028.lean` | Umbrella re-export of all modules |
| `Papers/arxiv_2609_20028/Defs.lean` | Section 1 (Eqs. 1.5–1.8, Question 1.1, Conjecture 1.2, Definition 1.3, `YangBaxter.CycleSet` bridge), Section 2.1–2.2 (Definition 2.1), Section 4 (Definition 4.3), Section 5.2 (Definition 5.4) |
| `Papers/arxiv_2609_20028/BasicProps.lean` | Sections 2.4–2.7: Propositions 2.5 (`tilde-comm`), 2.6 (`autom`), 2.7 (`recip`), 2.8 (`conjug`), 2.11 (`inv-tau`, counterexample + repair), 2.12 (`Soc-k-prop`), 2.14 (prime order); Corollaries 2.9 (`conj-orbits`), 2.13 (`cyclic-powers`) |
| `Papers/arxiv_2609_20028/Transpositions.lean` | Section 3: Proposition 3.1 (`S-lem`) and Theorem 3.2 (`trans-thm`, `transp-aut`) |
| `Papers/arxiv_2609_20028/Submagmas.lean` | Section 4: Lemma 4.1 (`submags`, parts (i)–(v)), cyclicity from absence of proper nontrivial submagmas, and generator-determination / orbit-representative criteria |
| `Papers/arxiv_2609_20028/CycleStructure.lean` | Sections 5.1–5.2: Proposition 5.1 (`perm-comm`, wreath-product centralizer decomposition), Lemma 5.2 (`long-cycle`), Propositions 5.3 (`compose-soc`), 5.5 (`reduce-to-pp`), 5.6 (`prime-special`), 5.8 (`special-p`), Corollary 5.7 (`special_or_smallprime`) |
| `Papers/arxiv_2609_20028/AdHocPrimes.lean` | Section 5.3: Lemma 5.9 (`ad hoc`) for $A = C_{17}$ and $A = C_{19}$ |
| `Papers/arxiv_2609_20028/ComputationalReductions.lean` | Section 6: soundness/completeness reduction theorems for Algorithms 6.1–6.4 and direct verifications for $|A| \in \{2, 3\}$, $C_2 \times C_2$, $C_4$, $C_5$ |
| `Papers/arxiv_2609_20028/Examples.lean` | Examples 2.2 (`C6-ex`), 2.3 (`C6-ex2`), 2.4 (`no-automs`), 2.10 (`soc-not-submag`), 4.5 (`7-submag`), 4.6 (`non-cyclic-mag`), Remark 4.2 (`no-Lagrange`), and Section 6.2 worked example $(C_{10}, (6\,8))$ |

## Formalization Notes

Source: Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and Quasi-Linear Cycle Sets*,
`arXiv:2609.20028` (`Magma_automs_QLCS.tex`).

### 1. Proposition 2.11 (`inv-tau`, `Magma_automs_QLCS.tex:469-472`)

- **Compiled statement**: For any $\tau \in \mathrm{Sym}_0(A)$,
  $$\mathrm{Soc}(A, \tau^{-1}) = \tau^{-1}(\mathrm{Soc}(A, \tau)).$$
- **Note**: The proof given in `Magma_automs_QLCS.tex:473-481` shows the equivalence
  $\tau(a) \in \mathrm{Soc}(A, \tau^{-1}) \iff a \in \mathrm{Soc}(A, \tau)$, which implies
  $\mathrm{Soc}(A, \tau^{-1}) = \tau(\mathrm{Soc}(A, \tau))$ rather than
  $\tau^{-1}(\mathrm{Soc}(A, \tau))$. The literal equality with $\tau^{-1}$ on the right-hand
  side does not hold in general.
- **Formal counterexample**: `Papers.arxiv_2609_20028.prop_inv_tau_literal_counterexample` in
  `Papers/arxiv_2609_20028/BasicProps.lean` (proved under standard Lean axioms) exhibits the
  permutation $\tau = (01, 10)(02, 20, 12, 21, 22)$ on $C_3 \times C_3$ from Example 2.10
  (`example210Tau`). Here $\mathrm{Soc}(A, \tau) = \{(0, 0), (0, 1), (0, 2)\}$ and
  $\mathrm{Soc}(A, \tau^{-1}) = \tau(\mathrm{Soc}(A, \tau)) = \{(0, 0), (1, 0), (2, 0)\}$,
  whereas $\tau^{-1}(0, 2) = (2, 2) \in \tau^{-1}(\mathrm{Soc}(A, \tau)) \setminus
  \mathrm{Soc}(A, \tau^{-1})$.
- **Formalization**: `Papers.arxiv_2609_20028.mem_socle_inv_iff` and
  `Papers.arxiv_2609_20028.socle_inv_eq_image` establish the exact identity
  $\mathrm{Soc}(A, \tau^{-1}) = \tau(\mathrm{Soc}(A, \tau))$ for every abelian group $A$ and
  every $\tau \in \mathrm{Sym}_0(A)$. No downstream result in the paper is affected.

### 2. Minor typographical notes

- **Remark 4.2 (`no-Lagrange`, `Magma_automs_QLCS.tex:669-671`)**: The remark writes "the magma
  of cardinality $7$ in Example 2.3 has a submagma $\{0, 1, 2, 3, 5\}$ of cardinality $5$."
  Example 2.3 is the pointed magma $(C_6, (1\,3\,5))$ of cardinality $6$, not $7$; its subset
  $\{0, 1, 2, 3, 5\}$ is indeed a pointed submagma of cardinality $5$, and $5 \nmid 6$, so the
  intended conclusion that Lagrange's theorem fails holds verbatim. Formally verified in
  `Papers.arxiv_2609_20028.submagma_ex23_card_five` (`Papers/arxiv_2609_20028/Examples.lean`).
- **Example 2.4, Table 3 (`Magma_automs_QLCS.tex:331`)**: In the display table for
  $(C_7, (2\,5\,4\,6\,3))$, the right-hand cycle-notation column lists $\pi_2$ as $(1\,3\,5)$,
  whereas row $a = 2$ of the same table (`0 6 3 4 1 5 2`) is the $5$-cycle $(1\,6\,2\,3\,4)$ of
  order $5$ (`Papers.arxiv_2609_20028.orderOf_tauLeftPerm_tauEx24_two`). The conclusion
  $\mathrm{Aut}_{\mathrm{mag}}(C_7, (2\,5\,4\,6\,3)) = \{\mathrm{id}\}$ holds as stated
  (`Papers.arxiv_2609_20028.autMag_tauEx24`).

## Source & Attribution

- **Title**: *Magma Automorphisms and Quasi-Linear Cycle Sets*
- **Author(s)**: Nigel P. Byott, Edgar Jasko
- **Copyright**: Copyright © 2026 Nigel P. Byott, Edgar Jasko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20028 (`arXiv:2609.20028v2`); arXiv math.QA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# On Zappa's Question in the Case of Alternating Groups (`arXiv:2603.09369`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ru Zhang and Rulin Shen, *On Zappa's question in the case of alternating groups* (`arXiv:2603.09369`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every numbered definition, notation, lemma, proposition, theorem, corollary, internal claim, and conjecture statement in the compiled source `sn12.05.tex` is formalized in `namespace Papers.arxiv_2603_09369` on Mathlib's canonical permutation-group and Sylow-subgroup carriers (`Equiv.Perm`, `alternatingGroup`, `Sylow`, `IsPGroup`, `MulAction.orbit`, `SemidirectProduct`), with no `sorry`s and no additional axioms beyond standard Lean axioms.

## Module Map

- [`Papers/arxiv_2603_09369.lean`](Papers/arxiv_2603_09369/): top-level import umbrella exporting all formalization modules.
- [`Papers/arxiv_2603_09369/Defs.lean`](Papers/arxiv_2603_09369/Defs.lean): canonical blocks and wreath subgroups `Ω`, `Ω_{k, i}`, `Ω_k`, `σ_k`, `P_k`, `P_k^{σ_{k+1}^i}`, `Q_k` (Section 2, Notation 2.1), Legendre's base-`p` formula for `n!` (Lemma 2.3), Sylow conjugacy reduction (Lemma 2.8), and the power-sum inequality (Lemma 2.9), importing `Group.IsPElement` and Conder's conjecture (`Group.ConderConjecture`, `Group.ConderConjectureFor`, Section 1, Conjecture 1.2) from `PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset`.
- [`Papers/arxiv_2603_09369/SylowConstruction.lean`](Papers/arxiv_2603_09369/SylowConstruction.lean): block partition and order of `σ_k` (Lemma 2.2), inductive semidirect-product construction of `P_k` and Claim (Lemma 2.4), block Sylow subgroups `P_{k-1}^{σ_k^i}` (Corollary 2.5), point-stabilizer Sylow subgroups `Q_k` (Lemma 2.6), direct-product Sylow subgroups `P × Q` of `S_n` (Lemma 2.7), and transitivity of Sylow `p`-subgroups of `S_{p^k}` (Section 3, Lemma 3.1).
- [`Papers/arxiv_2603_09369/OrbitDecomposition.lean`](Papers/arxiv_2603_09369/OrbitDecomposition.lean): cyclic permutation orbits `IsPermOrbit`, power-orbit decomposition (Lemma 3.2), orbit absorption (Lemma 3.3), Sylow-orbit intersection dichotomy (Lemma 3.4), `p`-cycle coset corollary (Corollary 3.5), and the orbit characterization for Sylow-invariant `p^k`-subsets (Theorem 3.6).
- [`Papers/arxiv_2603_09369/SymmetricGroup.lean`](Papers/arxiv_2603_09369/SymmetricGroup.lean): block-escape lemma (Lemma 3.7), subset orbit absorption with Claims 1–2 (Lemma 3.8), and Zappa's question for symmetric groups (Theorem 3.9).
- [`Papers/arxiv_2603_09369/AlternatingCoset.lean`](Papers/arxiv_2603_09369/AlternatingCoset.lean): `p`-cycles in Sylow subgroups moving prescribed points with Claim `(*R)` (Section 4, Lemma 4.1), the `p = 2` extension to `P_2 α` across Cases 1–5 and Claim `(*C)` (Lemma 4.2), and the full coset extension from `(P ∩ A_n) α` to `P α` (Lemma 4.3).
- [`Papers/arxiv_2603_09369/MainTheorems.lean`](Papers/arxiv_2603_09369/MainTheorems.lean): Zappa's question for alternating groups (Theorem 4.4), combined headline result for symmetric and alternating groups (Theorem 1.1), verification of Conder's conjecture (Conjecture 1.2) for all finite alternating groups, and concrete benchmarks on `S_5` and `A_5`.

## Key Results

- **Theorem 1.1**: `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_perm_and_alternating`
- **Conjecture 1.2**: `Group.ConderConjecture` and `Group.ConderConjectureFor` (`PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset`), verified for alternating groups by `Papers.arxiv_2603_09369.conderConjectureFor_alternatingGroup`
- **Theorem 3.6**: `Papers.arxiv_2603_09369.subset_orbit_sylow_isPermOrbit_pow`
- **Theorem 3.9**: `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_perm`
- **Theorem 4.4**: `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_alternating`

## Formalization Notes

Source: Ru Zhang and Rulin Shen, *On Zappa's question in the case of alternating groups*, `arXiv:2603.09369` (`sn12.05.tex`).

None.

## Source & Attribution

- **Title**: *On Zappa's question in the case of alternating groups*
- **Author(s)**: Ru Zhang, Rulin Shen
- **Copyright**: Copyright © 2026 Ru Zhang, Rulin Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09369 (`arXiv:2603.09369v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

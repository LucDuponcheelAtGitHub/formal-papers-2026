# Local derivations is a Lie algebra (`arXiv:2609.09198`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra*
(`arXiv:2609.09198`, Israel J. Math., 2026).

## Source & Attribution

- **Title**: *Local derivations is a Lie algebra*
- **Author(s)**: Zeyu Hao, Liangyun Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.09198 (`arXiv:2609.09198v1`); Israel J. Math., 2026
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

All compiled definitions, lemmas, theorems, and algebraic remarks in
`Local_derivations_is_a_Lie_algebra_final.tex` are formalized and
proved completely with zero `sorry`s.

All declarations live in `namespace Papers.arxiv_2609_09198` and are stated on canonical shared
algebraic structures (`Module.End`, `LieSubalgebra`, `LieIdeal`, `LieDerivation`,
`LieAlgebra.derLieSubalgebra`, `LieAlgebra.innLieSubalgebra`, `LieAlgebra.gderLieSubalgebra`,
`LieAlgebra.qderLieSubalgebra`, `LieAlgebra.IsGeneralizedDerivation`,
`LieAlgebra.IsQuasiDerivation`, `TauCeti.derivationLieAlgebra`,
`NonAssocRing.localDerivationSubmodule`, `NonAssocRing.deltaDerivationSubmodule`,
`LieAlgebra.deltaDerivationSubmodule`, `LeftAlia.IsLieTripleSystem`, `NonAssocRing.BracketTree`,
`NonAssocRing.BracketArrangement`, `NonAssocRing.IsFLeibnizDer`, `NonAssocRing.IsMinusOneOne`,
`MultilinearMap`, `NormedSpace.exp`, `TauCeti.heisenberg`, and `EvolutionAlgebra.OfMatrix`).

## Module Structure

- [`Papers/arxiv_2609_09198/Defs.lean`](Papers/arxiv_2609_09198/Defs.lean) — Algebraic reflexive hulls $\mathrm{Ref}_a(E)$,
  normalizers $N(E)$, derivations and local derivations for families of multilinear operations,
  generalized, quasi-, and pre-derivations of Lie algebras, and almost inner derivations of Lie
  algebras and of arbitrary nonassociative algebras in the sense of Schafer.
- [`Papers/arxiv_2609_09198/LeibnizDefs.lean`](Papers/arxiv_2609_09198/LeibnizDefs.lean) — Bracket trees, bracket
  arrangements $\mathcal{F}_n$, $f$-Leibniz, order-$n$ Leibniz, left/right Leibniz derivations,
  and their local counterparts.
- [`Papers/arxiv_2609_09198/ReflexiveHull.lean`](Papers/arxiv_2609_09198/ReflexiveHull.lean) — Section 2.1: conjugation
  invariance of $\mathrm{Ref}_a(E)$, the adjoint exponential identity
  $e^{tX} Y e^{-tX} = e^{t\,\mathrm{ad}_X}(Y)$ and its derivative at $t = 0$, and the normalizer
  inclusion $N(E) \subseteq N(\mathrm{Ref}_a(E))$ for finite-dimensional complex vector spaces.
- [`Papers/arxiv_2609_09198/LocalDerivations.lean`](Papers/arxiv_2609_09198/LocalDerivations.lean) — Section 2.2:
  $\mathrm{Ref}_a(E)$ is a Lie subalgebra whenever $E \subseteq \mathrm{End}(V)$ is a Lie
  subalgebra; $\mathrm{LocDer}(A)$ is a Lie algebra for every finite-dimensional complex algebra
  and for vector spaces with arbitrary families of multilinear operations; and Remark 2.9 local
  generalized and quasi-derivations.
- [`Papers/arxiv_2609_09198/DeltaDerivations.lean`](Papers/arxiv_2609_09198/DeltaDerivations.lean) — Remark 2.9:
  $\delta$-derivation commutator inclusions and the Lie subalgebras
  $\mathrm{Der}(A) + \mathrm{Der}_{-1}(A)$ and $\sum_{\delta \in R} \mathrm{Der}_\delta(A)$.
- [`Papers/arxiv_2609_09198/LocalDeltaDerivations.lean`](Papers/arxiv_2609_09198/LocalDeltaDerivations.lean) —
  Remark 2.9: local Lie subalgebras
  $\mathrm{Ref}_a(\mathrm{Der}(A) + \mathrm{Der}_{-1}(A))$ and
  $\mathrm{Ref}_a\bigl(\sum_{\delta \in \mathbb{C}} \mathrm{Der}_\delta(A)\bigr)$.
- [`Papers/arxiv_2609_09198/AntiDerivationTriple.lean`](Papers/arxiv_2609_09198/AntiDerivationTriple.lean) —
  Remark 2.9: the Lie triple subsystem structure on antiderivations $\mathrm{Der}_{-1}(A)$ under
  $[[D_1, D_2], D_3]$.
- [`Papers/arxiv_2609_09198/LeibnizLocalDerivations.lean`](Papers/arxiv_2609_09198/LeibnizLocalDerivations.lean) —
  Remark 2.9: prederivations and $N$-derivations of Lie algebras (including the equivalence of
  prederivations with $3$-derivations), together with local $f$-, order-$n$, left, and right
  Leibniz derivations.
- [`Papers/arxiv_2609_09198/Counterexample.lean`](Papers/arxiv_2609_09198/Counterexample.lean) — Remark 2.9: the
  four-dimensional Lie algebra counterexample showing that local antiderivations need not form a
  Lie triple system, together with non-vacuity witnesses for Sections 2.1 and 2.3.
- [`Papers/arxiv_2609_09198/AlmostInner.lean`](Papers/arxiv_2609_09198/AlmostInner.lean) — Section 2.3:
  $F \cap \mathrm{Ref}_a(E)$ is a Lie ideal of $F$ whenever $[F, E] \subseteq E$; $\mathrm{AID}(L)$
  is a Lie ideal of $\mathrm{Der}(L)$ for every finite-dimensional complex Lie algebra $L$;
  Schafer's theorem that $\mathrm{InnDer}(A)$ is a Lie ideal of $\mathrm{Der}(A)$; and
  $\mathrm{AID}(A)$ is a Lie ideal of $\mathrm{Der}(A)$ for every finite-dimensional complex
  algebra $A$.
- [`Papers/arxiv_2609_09198/InvertibleMappings.lean`](Papers/arxiv_2609_09198/InvertibleMappings.lean) — Section 2.4:
  every subspace $E \subseteq \mathrm{End}(V)$ over an infinite field with
  $\mathrm{id}_V \in \mathrm{Ref}_a(E)$ (or $\mathrm{Ref}_a(E) \cap \mathrm{GL}(V) \neq
  \varnothing$) contains an invertible operator; local-to-global invertibility for derivations,
  $f$-Leibniz derivations, left/right Leibniz derivations, and Leibniz derivations (both with a
  fixed order $n \ge 2$ and without prescribed order); and the order-two reduction to ordinary
  derivations.
- [`Papers/arxiv_2609_09198/NilpotencyCriteria.lean`](Papers/arxiv_2609_09198/NilpotencyCriteria.lean) — Remark 2.23:
  Jacobson (1955), Moens (2013), and Kaygorodov–Popov (2016) nilpotency criteria for invertible
  derivations, Leibniz derivations, and local Leibniz derivations, plus characteristic-$2$
  sharpness recalls.
- [`Papers/arxiv_2609_09198/Witnesses.lean`](Papers/arxiv_2609_09198/Witnesses.lean) — Unconditional complex
  intended-domain non-vacuity witnesses for Section 2.4 and Remark 2.23 (`TauCeti.heisenberg ℂ`
  and `EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)`).

## Formalization Notes

None.

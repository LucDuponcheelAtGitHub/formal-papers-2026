# Formalization of `arXiv:2610.25573v1`: *Goldbach and Alexandroff Shake Hands*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Goldbach and Alexandroff Shake Hands*
- **Authors**: Lourival Lima, Jorge Vielma
- **Copyright**: Copyright © 2026 Lourival Lima, Jorge Vielma (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2610.25573 (`arXiv:2610.25573v1`, published 2026-10-18;paper.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_25573.lean` and `Papers/arxiv_2610_25573/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2610.25573v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero `megatheorem` axioms:

- **Formalized under standard Lean axioms**:
  - General relational Alexandroff topologies $\tau_R = \{U \subseteq X : R^*(U) \subseteq U\}$ induced by arbitrary binary relations $R$ on $X$, characterization of closed sets via forward $R$-invariance, and coincidence of singleton closures $\overline{\{x\}}^{\tau_R}$ with $R$-reachable sets $\{y \in X : x \leadsto_R y\}$ (Section 2, building on `PaperLib.Topology.Relational`).
  - The global relational core $K_R(X) = \bigcap_{x \in X} \overline{\{x\}}$, Di Maio's $wR_0$ separation axiom, the three-way equivalence between $K_R(X) \neq \varnothing$, existence of a globally reachable point, and failure of $wR_0$, and mutual reachability and forward reachability invariance of $K_R(X)$ (Section 3).
  - The Goldbach prime set $S(m)$, multivalued Goldbach map $F_G(m) = \{p + 3 : p \in S(m)\}$, odd-prime parity closure $F_G(m) \subseteq E_6$ on $E_6 = \{6, 8, 10, \dots\}$, explicit benchmark $S(10) = \{3, 5, 7\}$ and $F_G(10) = \{6, 8, 10\}$, the Goldbach relational Alexandroff space $(E_6, \tau_G)$, two-step reachability $m \leadsto_{\mathcal{R}_G} 6$ whenever $S(m) \neq \varnothing$, singleton closure $\overline{\{6\}} = \{6\}$, and singleton isolation $\overline{\{m\}} = \{m\}$ whenever $S(m) = \varnothing$ (Section 4, building on `PaperLib.NumberTheory.Goldbach`).
  - Logical equivalences between the strong Goldbach conjecture (`GoldbachConjecture` in `PaperLib.NumberTheory.Goldbach`), nonemptiness of $\bigcap_{m \in E_6} \overline{\{m\}}$, the exact core identity $\bigcap_{m \in E_6} \overline{\{m\}} = \{6\}$, failure of $wR_0$ on $(E_6, \tau_G)$, nonemptiness of $K_{\mathcal{R}_G}(E_6)$, and connectedness of $(E_6, \tau_G)$, together with the equivalence between compactness of $(E_6, \tau_G)$, supercompactness of $(E_6, \tau_G)$ (`TopologicalSpace.SupercompactSpace` in `PaperLib.Topology.Compactness.Supercompact`), and finiteness of the Goldbach exception set $\mathcal{E}_G = \{m \in E_6 : S(m) = \varnothing\}$, plus conditional compactness and supercompactness corollaries under `(h : GoldbachConjecture)` and unconditional supercompactness, connectedness, and infinitude of the admissible subspace $E_6 \setminus \mathcal{E}_G$ (Section 5).
- **Open-conjecture & prose boundary**: `GoldbachConjecture` is defined purely as a `Prop` predicate in `PaperLib.NumberTheory.Goldbach` (never assumed as an axiom); theorems in Section 5 either prove unconditional equivalences with `GoldbachConjecture` or take `(h : GoldbachConjecture)` explicitly when the paper assumes the conjecture. Section 6 (*Conclusions and future directions*) outlines open semiring and prime-spectrum questions for future investigation and contains no formal theorem statements.

## Module Mapping

| Source Section (`paper.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2 (`\label{prop:relational-topology}`, lines 189–359) & §3 (`\label{thm:global-core}`, lines 361–474) | Relational predecessor operator $R^*$, Alexandroff topology $\tau_R$, finite-chain & reflexive-transitive reachability $\leadsto_R$, forward-invariant closed sets, singleton closures, global core $K_R(X)$, and $wR_0$ characterization | [`RelationalCore.lean`](Papers/arxiv_2610_25573/RelationalCore.lean) |
| §4 (`\label{lem:goldbach-to-six}`, lines 477–687) | Even carrier $E_6$ (`EvenGeSix`), Goldbach prime set $S(m)$, multivalued map $F_G$, Goldbach relation $\mathcal{R}_G$, space $(E_6, \tau_G)$, two-step path to $6$, $\overline{\{6\}} = \{6\}$, and isolated exceptions | [`GoldbachTopology.lean`](Papers/arxiv_2610_25573/GoldbachTopology.lean) |
| §5 (`\label{thm:main-goldbach}`, lines 690–841) | Four-way main characterization (`GoldbachConjecture`, nonempty intersection, core $\{6\}$, non-$wR_0$), global core corollary, two-step path remarks, and connectedness equivalence | [`CoreCharacterization.lean`](Papers/arxiv_2610_25573/CoreCharacterization.lean) |
| §5 (`\label{thm:goldbach-compact}`, lines 847–996) | Exception set $\mathcal{E}_G$, clopen decomposition $E_6 = (E_6 \setminus \mathcal{E}_G) \sqcup \mathcal{E}_G$, compactness & supercompactness equivalences with finiteness of $\mathcal{E}_G$, conditional corollaries, and infinite admissible subspace $E_6 \setminus \mathcal{E}_G$ | [`ExceptionCompactness.lean`](Papers/arxiv_2610_25573/ExceptionCompactness.lean) |
| Umbrella re-export | Re-exports all four paper modules under `namespace GoldbachAlexandroff` | [`Papers/arxiv_2610_25573.lean`](Papers/arxiv_2610_25573/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_25573'
lake exe module-system PaperLib Papers
```

# Shadowing Property and Transitivity of a Set-Valued Map and Its Inverse Limit (`arXiv:2607.17325`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems, corollaries, concrete unit-interval examples, and counterexamples from `arXiv:2607.17325`.

## Formalization Notes

**Paper**: *Shadowing property and transitivity of a set-valued map and its inverse limit*
**Authors**: Yingcui Zhao, Lidong Wang
**Source version**: `arXiv:2607.17325` (`arxiv.tex`)

Two statement/proof-step discrepancies in `arXiv:2607.17325` are documented below under the paper's standing assumptions ($X$ a compact metric space, $F : X \to 2^X$ upper hemicontinuous with nonempty closed values):

### 1. Finite-Chain Shadowing with Fixed Initial Point (Section 3, Lemma 3.1)

- **Source claim (`arxiv.tex`, lines 142–144)**: For an upper semi-continuous set-valued map $F : X \to 2^X$ on a compact metric space $X$, every $\varepsilon > 0$, and every $k \in \mathbb{Z}^+$, there exists $\delta > 0$ such that every $\delta$-chain $(x_i)_{i=0}^k$ of $F$ can be $\varepsilon$-shadowed by an orbit of $x_0$ (that is, a finite orbit $(z_i)_{i=0}^k$ with $z_0 = x_0$).
- **Counterexample (`Papers/arxiv_2607_17325/Errata.lean`, `errataLemma31Map`)**: Let $X = [0, 1]$ and define $F : X \to 2^X$ by $F(0) = [0, 1]$ and $F(x) = \{x\}$ for $x \in (0, 1]$. Then $F$ has closed graph (hence is upper hemicontinuous) and satisfies $F(X) = X$. Take $\varepsilon = 1/2$ and $k = 2$. For any $\delta > 0$, choose $0 < t < \min(\delta/2, 1/4)$ and consider the $\delta$-chain $(x_0, x_1, x_2) = (t, 0, 1)$ (since $d(0, F(t)) = t < \delta$ and $d(1, F(0)) = 0 < \delta$). The unique finite orbit of $F$ starting at $z_0 = t$ is $(z_0, z_1, z_2) = (t, t, t)$, which satisfies $d(z_2, x_2) = 1 - t > 3/4 > \varepsilon$. Formally proved in `not_fixedStart_finiteChainShadowing_errataLemma31Map`.
- **Formalized repair (`Papers/arxiv_2607_17325/Shadowing.lean`, `exists_delta_chain_shadowed_of_upperHemicontinuous`)**: Dropping the fixed-endpoint requirement $z_0 = x_0$ (allowing $z_0$ to vary within $\varepsilon$ of $x_0$) holds unconditionally for all nonempty closed-valued upper hemicontinuous maps on compact metric spaces, and suffices unchanged in the proof of Theorem 3.2 (`setValuedHasShadowing_of_mahavierShift_inv`).

### 2. Uniform Metric Upper Inclusion and Chain-Reversal Proof Steps (Section 4, Equation (1), Proposition 4.3(4)–(5), and Theorem 4.5)

- **Source proof claims (`arxiv.tex`, lines 379–389 and 417–427)**:
  - In the proof of Proposition 4.3(4)–(5), Equation (1) asserts that for a surjective upper semi-continuous map $F : X \to 2^X$ on a compact metric space $X$ and any $\delta > 0$, there exists $\delta' > 0$ independent of $u \in X$ such that $\underleftarrow{F}(t) \subset B(\underleftarrow{F}(u), \delta)$ whenever $d(t, u) < \delta'$, and uses this to reverse $\delta'$-chains of $F$ into $\delta$-chains of $\underleftarrow{F}$.
  - In the proof of Theorem 4.5 (lines 417–427), the same uniform upper semi-continuity estimate is applied to conclude $d(F(z^{i+1}_0), z^i_0) < \delta / 2$ from $d(z^{i+1}_0, z^i_1) < \delta_1$ and $z^i_0 \in F(z^i_1)$, and then to reverse $(z^0_0, \dots, z^n_0)$ into a $\delta$-chain of $F$.
- **Counterexamples (`Papers/arxiv_2607_17325/Errata.lean`, `exUscMap` and `invSetValued exUscMap`)**:
  - Let $X = [0, 1]$ and $F = \text{exUscMap}$ ($F(x) = \{0\}$ for $x < 1$ and $F(1) = [0, 1]$), which is surjective and upper hemicontinuous, with inverse $G = \underleftarrow{F}$ ($G(0) = [0, 1]$ and $G(x) = \{1\}$ for $x > 0$). For $\delta = 1/2$ and any $\delta' > 0$, taking $u = \min(\delta'/2, 1/2) > 0$ and $t = 0$ gives $d(t, u) < \delta'$ and $0 \in G(0)$, whereas $d(0, G(u)) = d(0, \{1\}) = 1 > 1/2$, giving a counterexample to Equation (1) (`not_uniform_upper_inclusion_invSetValued_exUscMap`, and symmetrically `not_uniform_upper_inclusion_exUscMap` for $F$ at $t = 1$, $u = 1 - \min(\delta'/2, 1/2)$).
  - Similarly, for any $\delta_1 > 0$, taking $s = \min(\delta_1/2, 1/8) > 0$ and $t = 1 - s$, the points $z^0 = (1, 1, 1, \dots) \in \underleftarrow{\lim}\,F$ and $z^1 = (t, 1, 1, \dots) \in \underleftarrow{\lim}\,F$ satisfy $\rho(\sigma(z^0), z^1) = s < \delta_1$, whereas $d(F(z^1_0), z^0_0) = d(\{0\}, 1) = 1 > 1/2$, giving a counterexample to the chain-reversal step in the proof of Theorem 4.5 (`not_reversed_mahavierChain_is_deltaChain_exUscMap`).
- **Formalized proof (`Papers/arxiv_2607_17325/ChainDuality.lean` and `Papers/arxiv_2607_17325/InverseLimitMixing.lean`)**:
  - Although the direct chain-reversal proof steps fail without lower hemicontinuity, the theorem statements of Proposition 4.3(4)–(5) and Theorem 4.5 **do** hold unconditionally as stated in `arXiv:2607.17325`. `ChainDuality.lean` proves `setValuedIsChainTransitive_iff_invSetValued` and `setValuedIsChainMixing_iff_invSetValued` unconditionally via open reachable sets, compact separation, and cyclic residue partitions of $X$, and `InverseLimitMixing.lean` deduces `setValuedIsChainTransitive_of_mahavierShift` and `setValuedIsChainMixing_of_mahavierShift` unconditionally by projecting chains of $(\underleftarrow{\lim}\,F, \sigma)$ to $\underleftarrow{F}$ and applying `ChainDuality`.

## Source & Attribution

- **Title**: *Shadowing property and transitivity of a set-valued map and its inverse limit*
- **Author(s)**: Yingcui Zhao, Lidong Wang
- **Copyright**: Copyright © 2026 Yingcui Zhao, Lidong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17325 (`arXiv:2607.17325v1`); arXiv math.DS (2026), submitted 2026-07-19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_17325.lean` and `Papers/arxiv_2607_17325/*.lean`) together with companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating its mathematical definitions, statements, and proofs into formal Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples in this formalization are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external megatheorems or conditional hypotheses:

1. **Set-Valued Maps & Mahavier Generalized Inverse Limits (Sections 1–2, Definition 1.1)**:
   - Hyperspace regularity (`IsNonemptyClosedValued`), closed graph (`HasClosedGraph`), and equivalences with Mathlib's `UpperHemicontinuous` on compact metric spaces (`hasClosedGraph_of_upperHemicontinuous`, `upperHemicontinuous_of_hasClosedGraph`).
   - Forward iterates $F^n$ (`setValuedIter`) and $F^n(U)$ (`setValuedImageIter`), inverse set-valued map $\underleftarrow{F}(x) = \{y \in X \mid x \in F(y)\}$ (`invSetValued`), and iterate duality $x \in (\underleftarrow{F})^n(y) \iff y \in F^n(x)$ (`mem_setValuedIter_invSetValued_iff`).
   - Generalized (Mahavier) inverse limit space $\underleftarrow{\lim}\,F = \{(x_i)_{i \in \mathbb{N}} \in X^{\mathbb{N}} \mid x_i \in F(x_{i+1})\}$ (`MahavierLimit`), left shift $\sigma$ (`mahavierShift`), and discounted sup-metric $\rho(x, y) = \sup_{i \in \mathbb{N}} d(x_i, y_i) / (i + 1)$ (`mahavierDist`, `instMetricSpaceMahavierLimit`).
   - Set-valued dynamical properties: orbits (`IsSetValuedOrbit`, `IsSetValuedFiniteOrbit`), $\delta$-pseudo-orbits (`IsSetValuedDeltaPseudoOrbit`), $\delta$-chains (`IsSetValuedDeltaChain`), shadowing (`SetValuedHasShadowing`), topological transitivity (`SetValuedIsTopologicallyTransitive`), chain transitivity (`SetValuedIsChainTransitive`), chain mixing (`SetValuedIsChainMixing`), weak mixing (`SetValuedIsWeaklyMixing`), topological mixing (`SetValuedIsTopologicallyMixing`), total transitivity (`SetValuedIsTotallyTransitive`), and specification (`SetValuedHasSpecification`).

2. **Shadowing Equivalences Between $F$, $\underleftarrow{F}$, and Generalized Inverse Limits (Section 3)**:
   - Finite-chain shadowing for upper hemicontinuous closed-valued maps on compact metric spaces (`exists_delta_chain_shadowed_of_upperHemicontinuous`, repaired from Lemma 3.1 by dropping the fixed initial condition $z_0 = x_0$; see `## Formalization Notes`).
   - Equivalence of shadowing for $F$ and the shift $\sigma$ on $\underleftarrow{\lim}\,\underleftarrow{F}$ when $\mathrm{diam}(X) \le 1$ (`setValuedHasShadowing_of_mahavierShift_inv` for Theorem 3.2, `mahavierShift_inv_hasShadowing` for Theorem 3.3, and `setValuedHasShadowing_iff_mahavierShift_inv` for Corollary 3.4).
   - Dual equivalence of shadowing for $\underleftarrow{F}$ and the shift $\sigma$ on $\underleftarrow{\lim}\,F$ (`invSetValued_hasShadowing_iff_mahavierShift` for Corollary 3.5).
   - Assumption-free equivalence of shadowing for $F$ and $\underleftarrow{F}$ on any compact metric space (`setValuedHasShadowing_iff_invSetValued` for Theorem 3.6), together with the four-way equivalence among $F$, $\underleftarrow{F}$, $(\underleftarrow{\lim}\,\underleftarrow{F}, \sigma)$, and $(\underleftarrow{\lim}\,F, \sigma)$ (`shadowing_tfae` for Corollary 3.7).
   - Concrete unit-interval examples on $[0, 1]$ (`Papers/arxiv_2607_17325/Examples.lean`): upper hemicontinuous non-lower-hemicontinuous map with shadowing (`exUscMap`, Example 1), continuous lower-interval drift map $x \mapsto [0, x]$ failing shadowing (`exDriftMap`, Example 2), and the set-valued doubling map and its two-valued contracting inverse (`exDoublingMap` and `exMahavierDoublingMap`, Example 3), together with joint instantiations of `shadowing_tfae` and `mixing_equivalence_tfae`.

3. **Transitivity, Mixing, Specification & Inverse-Limit Duality (Section 4)**:
   - Equivalence of topological mixing and chain mixing for nonempty closed-valued set-valued maps with shadowing (`setValuedIsTopologicallyMixing_iff_chainMixing` for Lemma 4.1).
   - Five-way equivalence of total transitivity, weak mixing, topological mixing, specification, and chain mixing under shadowing (`mixing_equivalence_tfae` for Corollary 4.2).
   - Unconditional duality between $F$ and $\underleftarrow{F}$ for topological transitivity, weak mixing, topological mixing, chain transitivity, and chain mixing (`setValuedIsTopologicallyTransitive_iff_invSetValued`, `setValuedIsWeaklyMixing_iff_invSetValued`, `setValuedIsTopologicallyMixing_iff_invSetValued`, `setValuedIsChainTransitive_iff_invSetValued`, and `setValuedIsChainMixing_iff_invSetValued` for Proposition 4.3(1)–(5)).
   - Downward transfer of topological transitivity, weak mixing, topological mixing, chain transitivity, and chain mixing from $(\underleftarrow{\lim}\,F, \sigma)$ to $\underleftarrow{F}$ and $F$ (`setValuedIsTopologicallyTransitive_of_mahavierShift`, `setValuedIsWeaklyMixing_of_mahavierShift`, `setValuedIsWeaklyMixing_of_dynamics_isTopologicallyWeaklyMixing`, `setValuedIsTopologicallyMixing_of_mahavierShift` for Theorem 4.4, and `invSetValued_isChainTransitive_of_mahavierShift`, `setValuedIsChainTransitive_of_mahavierShift`, `invSetValued_isChainMixing_of_mahavierShift`, `setValuedIsChainMixing_of_mahavierShift` for Theorem 4.5).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Sections 1–2 (Definition 1.1, Preliminaries) | `Papers/arxiv_2607_17325/Defs.lean` | `IsNonemptyClosedValued`, `HasClosedGraph`, `setValuedIter`, `invSetValued`, `MahavierLimit`, `mahavierShift`, `mahavierDist`, `SetValuedHasShadowing`, `SetValuedIsTopologicallyTransitive`, `SetValuedIsChainTransitive`, `SetValuedIsChainMixing`, `SetValuedIsWeaklyMixing`, `SetValuedIsTopologicallyMixing`, `SetValuedIsTotallyTransitive`, `SetValuedHasSpecification` |
| Section 3 (Lemma 3.1, Theorems 3.2–3.3, 3.6, Corollaries 3.4–3.5, 3.7) | `Papers/arxiv_2607_17325/Shadowing.lean` | `exists_delta_chain_shadowed_of_upperHemicontinuous` (Lemma 3.1), `setValuedHasShadowing_of_mahavierShift_inv` (Theorem 3.2), `mahavierShift_inv_hasShadowing` (Theorem 3.3), `setValuedHasShadowing_iff_mahavierShift_inv` (Corollary 3.4), `invSetValued_hasShadowing_iff_mahavierShift` (Corollary 3.5), `setValuedHasShadowing_iff_invSetValued` (Theorem 3.6), `shadowing_tfae` (Corollary 3.7) |
| Section 3 (Examples 1–3) | `Papers/arxiv_2607_17325/Examples.lean` | `exUscMap`, `exDriftMap`, `exDoublingMap`, `exMahavierDoublingMap`, regularity/mixing proofs, and joint `shadowing_tfae` / `mixing_equivalence_tfae` instantiations |
| Section 4 (Lemma 4.1 & Corollary 4.2) | `Papers/arxiv_2607_17325/MixingEquivalence.lean` | `setValuedIsTopologicallyMixing_iff_chainMixing` (Lemma 4.1), `mixing_equivalence_tfae` (Corollary 4.2) |
| Section 4 (Proposition 4.3(4)–(5)) | `Papers/arxiv_2607_17325/ChainDuality.lean` | Unconditional chain transitivity and chain mixing duality between $F$ and $\underleftarrow{F}$ (`setValuedIsChainTransitive_iff_invSetValued`, `setValuedIsChainMixing_iff_invSetValued`) |
| Section 4 (Proposition 4.3 & Theorems 4.4–4.5) | `Papers/arxiv_2607_17325/InverseLimitMixing.lean` | Duality between $F$ and $\underleftarrow{F}$ (Proposition 4.3(1)–(3)), Furstenberg weak-mixing bridge, and downward transfer from $\underleftarrow{\lim}\,F$ (Theorems 4.4–4.5) |
| Sections 3–4 Counterexamples | `Papers/arxiv_2607_17325/Errata.lean` | `errataLemma31Map` (Lemma 3.1), `exUscMap` / `invSetValued exUscMap` (Equation (1), proof of Theorem 4.5) |
| Paper Umbrella | `Papers/arxiv_2607_17325.lean` | Public re-export of all modules for `arXiv:2607.17325` |

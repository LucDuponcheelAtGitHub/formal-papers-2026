# Formalization of *Quasicontinuity of $N^{1,\infty}$ functions and the Vitali–Carathéodory property on general metric spaces* (`arXiv:2605.22674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered theorems, propositions, definitions, and examples in Anders Björn and Jana Björn,
*Quasicontinuity of $N^{1,\infty}$ functions and the Vitali–Carathéodory property on general metric
spaces* (`arXiv:2605.22674v1`, `noteLinfty.tex`) hold as stated under
the paper's standing assumptions. We record one statement discrepancy in a motivating prose sentence
in Section 4:

### 1. Section 4, line 836 (`noteLinfty.tex`, `arXiv:2605.22674v1`): Openness of Connected Components vs. Local Connectedness

- **Compiled source text** (`noteLinfty.tex`, Section 4, lines
  833–836, immediately following Definition 4.1):
  > "(Connected) components are always closed. If $\mathcal{P}$ is locally connected then every
  > component is open. This is never the case when $\mathcal{P}$ is not locally connected."
- **Mathematical note**:
  The first two sentences hold on every topological space (`isClosed_connectedComponent`,
  `isOpen_connectedComponent`). However, the converse asserted in the third sentence holds for the
  connected components of **every open subset** $U \subseteq \mathcal{P}$, rather than for the
  global connected components of $\mathcal{P}$ itself: any connected metric measure space that is
  not locally connected has a single connected component equal to the whole space $\mathcal{P}$,
  which is open. More generally, every global connected component of $\mathcal{P}$ is open if and
  only if the components are well separated in the sense of Remark 4.3(a)
  ($x \notin \overline{\mathcal{P} \setminus \mathcal{P}_x}$ for all $x \in \mathcal{P}$).
  Proposition 4.2 immediately following line 836 is completely
  unaffected, as its proof works with the connected component $E$ of $x_0$ inside an open ball
  $B(x_0, r)$ rather than the global connected component of $\mathcal{P}$.
- **Lean counterexample under all standing assumptions**:
  In `Papers/arxiv_2605_22674/HarmonicComb.lean` and
  `Papers/arxiv_2605_22674/CapacityQuasicontinuity.lean`, `Papers.arxiv_2605_22674.HarmonicComb`
  equips the closed harmonic comb
  $$\mathcal{P} = ([0, 1] \times \{0\}) \cup (\{0\} \times [0, 1]) \cup \bigcup_{n=1}^{\infty} (\{2^{-n}\} \times [0, 1]) \subset \mathbb{R}^2$$
  with the completed Borel length measure `Papers.arxiv_2605_22674.harmonicCombMeasure` (total mass
  $3$, weighting the $n$-th tooth by $2^{-n}$). Theorem
  `Papers.arxiv_2605_22674.harmonicComb_standingAssumptions_and_counterexample` verifies that
  `(HarmonicComb, harmonicCombMeasure)` is a nonempty compact connected metric space equipped with a
  complete outer-regular Borel measure satisfying $0 < \mu(B) < \infty$ on every ball $B$, that
  every connected component of `HarmonicComb` is open
  (`Papers.arxiv_2605_22674.harmonicComb_isOpen_connectedComponent`), and that `HarmonicComb` is
  not locally connected (`Papers.arxiv_2605_22674.not_locallyConnectedSpace_harmonicComb`).
- **Sharp repaired characterizations**:
  - `Papers.arxiv_2605_22674.locallyConnectedSpace_iff_forall_isOpen_connectedComponentIn`
    (`HarmonicComb.lean`): $\mathcal{P}$ is locally connected if and only if every connected
    component of every open subset $U \subseteq \mathcal{P}$ is open.
  - `Papers.arxiv_2605_22674.forall_isOpen_connectedComponent_iff_notMem_closure_compl`
    (`HarmonicComb.lean`): every global connected component of $\mathcal{P}$ is open if and only if
    $x \notin \overline{\mathcal{P} \setminus \mathcal{P}_x}$ for every $x \in \mathcal{P}$.

## Source & Attribution

- **Title**: *Quasicontinuity of $N^{1,\infty}$ functions and the Vitali–Carathéodory property on general metric spaces*
- **Author(s)**: Anders Björn and Jana Björn (Department of Mathematics, Linköping University)
- **Copyright**: Copyright © 2026 Anders Björn and Jana Björn (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.22674v1 (`arXiv:2605.22674v1`, submitted 2026-05-21; LaTeX source `noteLinfty.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2605_22674/`, `Papers/arxiv_2605_22674.lean`, and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2605.22674v1`, translating its definitions, theorems, examples, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This directory provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2605.22674v1` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. No external
megatheorems or conditional conjecture hypotheses are used; all results cited in the note from
Björn–Björn–Malý (`[1]`, *Rev. Mat. Complut.*), including Theorem 1.1, Theorem 2.2, and Proposition
2.3, are proved unconditionally from first principles over `Mathlib`, `TauCeti`, and
`PaperLib.Analysis.Quasiconformal.CurveFamily`.

Under the standing assumptions of the paper — a metric space $\mathcal{P}$ equipped with a positive
complete outer-regular Borel measure $\mu$ satisfying $0 < \mu(B) < \infty$ for every open ball $B$
— the formalization establishes:

1. **Separability and Lindelöf consequences** of the standing metric-measure assumptions (`Defs.lean`).
2. **Everywhere-defined Newtonian space $N^{1,\infty}(\mathcal{P})$ and Sobolev $C_\infty$-capacity**
   with the extended-real convention $|(\pm\infty) - (\pm\infty)| = \infty$ on nonconstant
   rectifiable curves, $C_\infty(G) = 1$ on nonempty open sets, continuity of every quasicontinuous
   function, and the zero-one capacity dichotomy $C_\infty(E) \in \{0, 1\}$ (`Defs.lean`,
   `CapacityQuasicontinuity.lean`).
3. **Full implication and non-implication diagram** relating quasicontinuity `(A)`, outer capacity
   `(B)`, quasicontinuous representatives `(F)`, and weak quasicontinuity `(G)` in
   $N^{1,\infty}(\mathcal{P})$, together with compact metric measure spaces witnessing every negated
   implication and simultaneous failure of all four properties (`CapacityQuasicontinuity.lean`,
   `CounterexampleSpaces.lean`, `MainTheorems.lean`).
4. **Point-mass characterization of the Vitali–Carathéodory property for $L^\infty(\mathcal{P})$**
   ($\mu(\{x\}) > 0$ for all $x \in \mathcal{P}$, implying countability of $\mathcal{P}$ and failure
   on nontrivial connected spaces), the four-way equivalence under $L^\infty$-almost no nonconstant
   rectifiable curves, the discrete-topology criterion for density of continuous functions in
   $N^{1,\infty}(\mathcal{P})$, Theorem 1.1, Theorem 1.2, and Example 3.3 (`VitaliCaratheodory.lean`,
   `CounterexampleSpaces.lean`, `MainTheorems.lean`).
5. **Non-quasicontinuous $N^{1,\infty}(\mathcal{P})$ functions on non-locally-connected spaces**
   (Definition 4.1, Proposition 4.2, and Remark 4.3), plus a formalization note and harmonic-comb
   counterexample for a motivating prose sentence on line 836 (`HarmonicComb.lean`,
   `CapacityQuasicontinuity.lean`, `## Formalization Notes`).

## Section-to-Module Mapping

| Source item (`noteLinfty.tex`, `arXiv:2605.22674v1`) | Module | Key Lean declaration(s) |
|:--- |:--- |:--- |
| §1 Standing assumptions & separability/Lindelöf (`lines 455–459`) | `Defs.lean` | `Papers.arxiv_2605_22674.IsFiniteMeasureOnBalls`, `Papers.arxiv_2605_22674.separableSpace_of_isFiniteMeasureOnBalls`, `Papers.arxiv_2605_22674.lindelofSpace_of_isFiniteMeasureOnBalls` |
| §1 Properties `(A)`, `(B)`, `(F)`, `(G)` (`lines 471–487`) | `Defs.lean` | `Papers.arxiv_2605_22674.AllNewtonianQuasicontinuous`, `Papers.arxiv_2605_22674.IsOuterInftyCapacity`, `Papers.arxiv_2605_22674.AllNewtonianHaveQuasicontinuousRepr`, `Papers.arxiv_2605_22674.AllNewtonianWeaklyQuasicontinuous` |
| §1 Weakly quasicontinuous non-continuous witness (`line 498`) | `CounterexampleSpaces.lean` | `Papers.arxiv_2605_22674.isWeaklyQuasicontinuous_and_not_continuous_punctured` |
| §1 Theorem 1.1 (`lines 505–511`) | `VitaliCaratheodory.lean` | `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.isOuterInftyCapacity_of_locallyCompactSpace` |
| §1 Theorem 1.2 (`lines 518–527`) | `VitaliCaratheodory.lean`, `MainTheorems.lean` | `Papers.arxiv_2605_22674.vitaliCaratheodory_isOuter_and_quasicontinuity_equiv`, `Papers.arxiv_2605_22674.exists_compact_isOuterInftyCapacity_not_quasicontinuous_not_weakly`, `Papers.arxiv_2605_22674.exists_vitaliCaratheodory_all_quasicontinuity_hold` |
| §1 Proposition 1.3 (`lines 544–549`) & connected corollary (`lines 597–598`) | `VitaliCaratheodory.lean` | `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_iff_forall_measure_singleton_pos`, `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty.countable`, `Papers.arxiv_2605_22674.not_hasVitaliCaratheodoryInfty_of_connectedSpace` |
| §1 Proposition 1.4 (`lines 560–576`) & continuous density (`lines 581–585`) | `VitaliCaratheodory.lean`, `MainTheorems.lean` | `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty.vitaliCaratheodory_tfae`, `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty.isContinuousDenseInNewtonianInfty_iff_discreteTopology`, `Papers.arxiv_2605_22674.completedVolume_real_isOuterInftyCapacity_not_vitaliCaratheodory` |
| §2 Upper gradients, $N^{1,\infty}(\mathcal{P})$, $C_\infty$, Definition 2.1, almost no curves (`lines 616–671`) | `Defs.lean` | `Papers.arxiv_2605_22674.erealAbsSub`, `Papers.arxiv_2605_22674.IsUpperGradient`, `Papers.arxiv_2605_22674.newtonianInftyNorm`, `Papers.arxiv_2605_22674.MemNewtonianInfty`, `Papers.arxiv_2605_22674.sobolevInftyCapacity`, `Papers.arxiv_2605_22674.IsWeaklyQuasicontinuous`, `Papers.arxiv_2605_22674.IsQuasicontinuous`, `Papers.arxiv_2605_22674.HasAlmostNoRectifiableCurvesInfty` |
| §2 Theorem 2.2 (`lines 678–693`) | `CapacityQuasicontinuity.lean`, `CounterexampleSpaces.lean`, `MainTheorems.lean` | `Papers.arxiv_2605_22674.quasicontinuity_diagram_implications`, `Papers.arxiv_2605_22674.exists_compact_isOuterInftyCapacity_not_quasicontinuous_not_weakly`, `Papers.arxiv_2605_22674.exists_compact_weaklyQuasicontinuous_not_outer_not_repr`, `Papers.arxiv_2605_22674.exists_compact_all_four_properties_fail` |
| §2 Proposition 2.3 (`(i)`–`(iii)`, `lines 696–710`) | `Defs.lean`, `CapacityQuasicontinuity.lean`, `MainTheorems.lean` | `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_one_of_isOpen_nonempty`, `Papers.arxiv_2605_22674.IsQuasicontinuous.continuous`, `Papers.arxiv_2605_22674.sobolevInftyCapacity_eq_zero_or_one`, `Papers.arxiv_2605_22674.sobolevInftyCapacity_and_quasicontinuous_properties` |
| §3 Definition 3.1 (`lines 717–726`), Remark 3.2, Example 3.3 (`lines 790–818`) | `Defs.lean`, `CounterexampleSpaces.lean`, `MainTheorems.lean` | `Papers.arxiv_2605_22674.HasVitaliCaratheodoryInfty`, `Papers.arxiv_2605_22674.DyadicSeqSpace`, `Papers.arxiv_2605_22674.dyadicVCMeasure`, `Papers.arxiv_2605_22674.dyadicZeroIndicator`, `Papers.arxiv_2605_22674.dyadicVC_example_complete` |
| §4 Definition 4.1 (`lines 824–831`), Proposition 4.2 (`lines 838–865`), Remark 4.3 (`lines 867–889`) | `Defs.lean`, `HarmonicComb.lean`, `CapacityQuasicontinuity.lean` | `Papers.arxiv_2605_22674.IsLocallyConnectedAt`, `Papers.arxiv_2605_22674.IsLocallyConnectedMetric`, `Papers.arxiv_2605_22674.exists_memNewtonianInfty_not_isQuasicontinuous_of_not_locallyConnectedSpace`, `Papers.arxiv_2605_22674.isQuasicontinuous_iff_forall_continuousOn_connectedComponent`, `Papers.arxiv_2605_22674.harmonicComb_standingAssumptions_and_counterexample` |

# Formalization of *A Discretization of Bertrand's Paradox* (`arXiv:2608.14970v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following two statement discrepancies appear in Section 4 ("Discretization of the Within-disk Method", `pmetemplate03.tex`, line 301) of Gregory Churchill and Dakota Williams, *A Discretization of Bertrand's Paradox* (`arXiv:2608.14970v1`):

1. **Modulus of points solving $z^n = j/m$ vs. the circle $S^{j/m}$ (`pmetemplate03.tex`, line 301)**:
   - **Compiled statement**: For $m \ge 2$, $n \ge 2$, and $1 \le j \le m - 1$, Section 4 defines $S^{j/m} = \{z \in \mathbb{C} : |z| = j/m\}$ and writes $R^{j/m}_n = \{z \in \mathbb{C} : z^n = j/m\} \subseteq S^{j/m}$.
   - **Note**: If $z^n = j/m$, then $|z|^n = j/m$, so $|z| = (j/m)^{1/n} \neq j/m$ because $0 < j/m < 1$ and $n \ge 2$. In fact, $\{z \in \mathbb{C} : z^n = j/m\}$ and $S^{j/m}$ are disjoint (`disjoint_pow_eq_div_concentricCircle` in `Papers/arxiv_2608_14970/WithinDiskMethod.lean`), as witnessed at $m = 2, n = 2, j = 1$ by $z = 1/\sqrt{2}$ (`erratum1_counterexample`). The set of $n$ evenly spaced points on $S^{j/m}$ is instead $R^{j/m}_n = \{(j/m) A : A \in R_n\} = \{z \in \mathbb{C} : z^n = (j/m)^n\}$ (`concentricRoots`, `mem_concentricRoots_iff_pow`).

2. **Long-chord radius threshold on equidistant concentric circles (`pmetemplate03.tex`, line 301)**:
   - **Compiled statement**: With concentric circles of radii $r_j = j/m$ ($1 \le j \le m - 1$), Section 4 states that $\mathcal{C}^{j/m}_n$ is a set of long chords if and only if $j/m \le 1/4$, concluding $P[E] = \lfloor m/4 \rfloor / (m - 1) \to 1/4$.
   - **Note**: A chord of $S^1$ with midpoint $M$ has length $2\sqrt{1 - |M|^2}$, which exceeds $\sqrt{3}$ if and only if $|M| < 1/2$ (`isLongChord_iff_norm_midpoint_lt_half` in `Basic.lean`, already used in Section 3 line 236). Thus, on the circle $S^{j/m}$ of radius $r_j = j/m$, chords in $\mathcal{C}^{j/m}_n$ are long if and only if $j/m < 1/2$ rather than $j/m \le 1/4$ (`isLongChord_iff_of_mem_withinDiskChordSet`). For example, at $m = 3, n = 2, j = 1$, we have $j/m = 1/3 > 1/4$, yet every chord in $\mathcal{C}^{1/3}_2$ has length $4\sqrt{2}/3 > \sqrt{3}$ (`erratum2_counterexample`). Consequently, for equidistant concentric circles $r_j = j/m$, the sample space $\Omega_{m,n}$ coincides with the radial sample space (`withinDiskSampleSpace_eq_radialSampleSpace` in `Main.lean`), and the true long-chord probability is $(\lceil m/2 \rceil - 1)/(m - 1) \to 1/2$ (`tendsto_uniformChordProb_withinDiskSampleSpace`).
   - **Formalization**: Using concentric circles of equal-area radii $r_j = \sqrt{j/m}$ ($1 \le j \le m - 1$, `equalAreaWithinDiskSampleSpace`), a chord at radius $r_j$ is long if and only if $\sqrt{j/m} < 1/2 \iff j/m < 1/4$ (`isLongChord_iff_of_mem_equalAreaWithinDiskChordSet`), yielding $P[E] = (\lceil m/4 \rceil - 1)/(m - 1) \to 1/4$ as $m, n \to \infty$ (`tendsto_uniformChordProb_equalAreaWithinDiskSampleSpace`).

## Source & Attribution

- **Title**: *A Discretization of Bertrand's Paradox*
- **Author(s)**: Gregory Churchill, Dakota Williams
- **Copyright**: Copyright © 2026 Gregory Churchill, Dakota Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14970v1 (`arXiv:2608.14970v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate bounds, exact counting formulas, and asymptotic limits in Sections 1–5 of `pmetemplate03.tex` (`arXiv:2608.14970v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 4 (the discretized within-disk method), the formalization proves both the true behavior of the paper's equidistant concentric-circle sample space (radii $r_j = j/m$, which yields limiting probability $1/2$ rather than $1/4$) and the corrected equal-area concentric-circle discretization (radii $r_j = \sqrt{j/m}$, which recovers the classical within-disk limit $1/4$). See `## Formalization Notes` for details and counterexamples.

## Module Map

- `Papers/arxiv_2608_14970.lean`: root module re-exporting all submodules.
- `Papers/arxiv_2608_14970/Basic.lean`: chords `Chord` on `Circle` ($S^1$), Euclidean length `chordLength`, `IsLongChord` ($> \sqrt{3}$), `IsShortChord` ($\le \sqrt{3}$), `chordMidpoint`, unique midpoint inversion `chordOfMidpoint`, `isLongChord_iff_norm_midpoint_lt_half` ($\|M\| < 1/2$), `nthRootsOfUnityCircle` ($R_n$), and `uniformChordProb` via `MeasureTheory.Measure.uniformOfFinset`.
- `Papers/arxiv_2608_14970/AngularMethod.lean`: Section 2 angular separation model (`angularSampleSpace`, $|\Omega_n| = \binom{n}{2}$, arc-length inequalities (1)–(2), rotational symmetry, double counting (3), bounds (4)–(6), and convergence `tendsto_uniformChordProb_angularSampleSpace` to $1/3$).
- `Papers/arxiv_2608_14970/RadialMethod.lean`: Section 3 radial discretization (`radialMidpoint`, `radialChordSetAt`, `radialSampleSpace`, $|\Omega_{m,n}| = (m - 1)n$, bounds (8)–(12), and convergence `tendsto_uniformChordProb_radialSampleSpace` to $1/2$).
- `Papers/arxiv_2608_14970/WithinDiskMethod.lean`: Section 4 within-disk discretization (`concentricCircle`, `concentricRoots`, `withinDiskSampleSpace`, `erratum1_counterexample`, `erratum2_counterexample`, `tendsto_uniformChordProb_withinDiskSampleSpace` to $1/2$, `tendsto_paper_withinDisk_prob` to $1/4$, and the equal-area concentric-circle repair `equalAreaWithinDiskSampleSpace` converging to $1/4$).
- `Papers/arxiv_2608_14970/Main.lean`: equality of equidistant within-disk and radial chord sample spaces (`withinDiskSampleSpace_eq_radialSampleSpace`), the combined theorem `discretized_bertrand_paradox`, and finite-parameter verification (`sampleSpace_cards_four`).

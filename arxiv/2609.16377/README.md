# Rational Points near Monofractal Curves and the Strong Oscillation Principle (`arXiv:2609.16377`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Faustin Adiceam, Volodymyr Pavlenkov, and Evgeniy Zorin, *Rational Points near Monofractal Curves and the Strong Oscillation Principle* (`arXiv:2609.16377`, dated 2026-09-14).

## Formalization Notes

None. Every compiled definition, proposition, and theorem in `oscprincip__2_.tex` (`arXiv:2609.16377`, dated 2026-09-14) formalizes faithfully without requiring statement repairs.

## Source & Attribution

- **Title**: *Rational Points near Monofractal Curves and the Strong Oscillation Principle*
- **Author(s)**: Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin
- **Copyright**: Copyright © 2026 Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16377 (`arXiv:2609.16377v1`); arXiv math.NT (2026), dated 2026-09-14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`oscprincip__2_.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Notes

- **Compiled-source coverage**: Every compiled definition, conjecture statement, proposition, and theorem in `oscprincip__2_.tex` (Introduction, Section 2, and Section 3) is formalized faithfully with zero `sorry`s:
  - Conjecture 1.1 (`\label{conjoscprin}`, Oscillation Principle) is defined as the canonical open `Prop` predicate `Monofractal.OscillationPrincipleConjecture` in `PaperLib.NumberTheory.DiophantineApproximation.CurveRationalPoints` (never assumed as an axiom), and its equivalence with the equal-exponent formulation noted in the Introduction is proved in `Papers.arxiv_2609_16377.oscillationPrincipleConjecture_iff_same_exponent`.
  - Proposition 1.2 (`\label{monoandUO}`, Monofractality and Uniform Oscillation) is proved via both half-inequalities ($\gamma \le \beta$ via the Baire Category Theorem, and $\beta \le \gamma$ via dyadic scale sandwiching, three-neighbor oscillation estimates, Markov counting, and the first Borel–Cantelli lemma).
  - Definition 1.3 (`\label{suo}`, Strong Uniform Oscillation) and Proposition 1.4 (`\label{SUO=>UOandM}`, Strong Uniform Oscillation implies Uniform Oscillation and Monofractality), together with continuity and nowhere differentiability of strongly uniformly oscillating maps, are formalized unconditionally.
  - Theorem 1.5 (`\label{mainthm}`, Strong Oscillation Principle) is proved with both quantitative two-sided eventual bounds and `=Θ[Filter.atTop]` asymptotics, yielding unconditional verification of `Monofractal.OscillationPrincipleFor` for all strongly uniformly oscillating curves.
- **Deterministic curve applications**: Among the examples cited in the Introduction from the external literature (Takagi–van der Waerden, inhomogeneous Weierstrass, generalized Weierstrass, Kiesswetter, and Clausel–Nicolay wavelet prevalence), the inhomogeneous Weierstrass cosine family $W_{(a,b)}^{\bm{\varphi}}$ ($0 < 1/b < a < 1$, arbitrary phases $\bm{\varphi}$) is proved unconditionally strongly uniformly oscillating via a smooth quartic-kernel oscillatory integral estimate in `PaperLib.Analysis.Holder.WeierstrassOscillation`, and the resulting rational point count and concrete joint-satisfiability witness are exported in `Papers.arxiv_2609_16377.WeierstrassApplications`. The remaining literature surveys mentioned in the Introduction (Brownian motion non-SUO via Lévy's modulus, Takagi lower oscillation, Heurteaux transcendental $b$, Hu–Lau Weierstrass–Mandelbrot criterion, and Clausel–Nicolay wavelet prevalence) are cited background commentary in the preprint rather than proved theorems of this note.

## Section-to-Module Mapping

| Source Section & Labels | `oscprincip__2_.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire note | `Papers.arxiv_2609_16377` | Re-exports `UniformOscillation`, `StrongOscillationPrinciple`, `WeierstrassApplications` |
| Introduction definitions | Lines 153–240 | `PaperLib.Analysis.Holder.PointwiseMonofractal`, `PaperLib.Analysis.Holder.MonofractalRegularity`, `PaperLib.NumberTheory.DiophantineApproximation.CurveRationalPoints` | `Monofractal.oscOn`, `Monofractal.localOscWithin`, `Monofractal.localHolderExponentWithin`, `Monofractal.IsMonofractalOn`, `Monofractal.dyadicSubinterval`, `Monofractal.dyadicIntervals`, `Monofractal.avgOsc`, `Monofractal.IsUniformlyOscillatingOn`, `Monofractal.IsStronglyUniformlyOscillatingOn`, `Monofractal.tubularNeighborhood`, `Monofractal.tubularArea`, `Monofractal.rationalPointCount`, `Monofractal.OscillationPrincipleFor`, `Monofractal.OscillationPrincipleConjecture` |
| Proposition 1.2, Section 2.1 | Lines 214–216, 458–525 | `Papers.arxiv_2609_16377.UniformOscillation` | `le_of_isMonofractalOn_of_isUniformlyOscillatingOn`, `ge_of_isMonofractalOn_of_isUniformlyOscillatingOn`, `eq_of_isMonofractalOn_of_isUniformlyOscillatingOn`, `oscillationPrincipleConjecture_iff_same_exponent` |
| Proposition 1.4, Section 2.2 | Lines 239–243, 527–538 | `Papers.arxiv_2609_16377.UniformOscillation` | `continuousOn_and_not_differentiableWithinAt`, `isMonofractalOn_of_isStronglyUniformlyOscillatingOn`, `isUniformlyOscillatingOn_of_isStronglyUniformlyOscillatingOn`, `isUniformlyOscillatingOn_and_isMonofractalOn` |
| Theorem 1.5, Section 3 | Lines 254–264, 629–688 | `Papers.arxiv_2609_16377.StrongOscillationPrinciple` | `rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn`, `rationalPointCount_isBigO_of_isStronglyUniformlyOscillatingOn`, `isBigO_rationalPointCount_of_isStronglyUniformlyOscillatingOn`, `rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn`, `rationalPointCount_asymp_of_forall_rpow_le`, `oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn` |
| Deterministic inhomogeneous Weierstrass application and intended-domain witness | Lines 268–308 | `PaperLib.Analysis.Holder.WeierstrassSeries`, `PaperLib.Analysis.Holder.WeierstrassOscillation`, `Papers.arxiv_2609_16377.WeierstrassApplications` | `Monofractal.weierstrassExponent`, `Monofractal.takagiFunction`, `Monofractal.weierstrassFunction`, `Monofractal.isStronglyUniformlyOscillatingOn_weierstrassFunction`, `rationalPointCount_weierstrassFunction_isTheta`, `oscillationPrincipleFor_weierstrassFunction`, `exists_strongOscillationPrinciple_witness` |

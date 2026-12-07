# Formalization of *The Riesz representation in submetric spaces and its probabilistic aspects* (`arXiv:2610.35661`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In the proofs of Theorem `\ref{main}` (`Rieszrepr_clean.tex:295–308`) and Example `\ref{ExSmir}`
  (`Rieszrepr_clean.tex:412–416`), keeping the geometric series bound below `1` when starting from
  `K_0 = ∅` (`μ(K_0ᶜ) = 1`) uses a factor-`4` rescaling (`stepExhaustionWeight K 4`, i.e., `4 * 2^{-n}`
  on `K_n \ K_{n-1}` with `K_{n+1} = {0} ∪ [a_n, 1]`). Every compiled theorem, proposition,
  lemma, and corollary statement holds verbatim as written; see `## Formalization Notes`.
- Every declaration in `Papers/arxiv_2610_35661/` is enclosed inside `namespace Papers.arxiv_2610_35661`
  and exported via [`Papers/arxiv_2610_35661.lean`](Papers/arxiv_2610_35661/).

## Source & Attribution

- **Title**: *The Riesz representation in submetric spaces and its probabilistic aspects*
- **Author(s)**: Adam Jakubowski
- **Copyright**: Copyright © 2026 Adam Jakubowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35661 (`arXiv:2610.35661v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable compiled definitions, propositions, lemmas, theorems, corollaries, examples, and
mathematical remarks in `Rieszrepr_clean.tex` (`arXiv:2610.35661`,
submitted 2026-10-26) are formalized unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or imported
megatheorem axioms. Fernique's universal almost-sure parametrization theorem on Polish spaces
(`Theorem \ref{th:Fern}`) is formalized unconditionally under standard Lean axioms in
[`PaperLib.Probability.WeakConvergence.FerniqueParametrization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/WeakConvergence/FerniqueParametrization.lean).

## Module Structure

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| [`Submetric.lean`](Papers/arxiv_2610_35661/Submetric.lean) | Sec. 1, Sec. 2 (forward `\eqref{nes}`, Lemmas `\ref{Separ}`, `\ref{compid}`, Remark `\ref{rem:Kiiski}`) | `IsSubmetricSpace`, continuous/separately continuous metric & countable separating family criteria (`\eqref{eq:4}`), `VanishesAtInfinity`, `IsStrictlyContinuous`, `IsStrictlyEquicontinuous`, compact Urysohn separation, monotone continuous indicator approximation, and Tychonoff canonical submetric topology `canonicalSubmetricTopology`. |
| [`HalmosContent.lean`](Papers/arxiv_2610_35661/HalmosContent.lean) | Appendices A, B, C (`\ref{ApHalm}`, `\ref{sec:tight}`, `\ref{Ap:RandEl}`) | `TauContent` (`\ref{halmcont}`), inner content (`\ref{inncont}`), outer measure (`\ref{outmeas}`), thin `σ`-algebra `thinMeasurableSpace`, unique `τ`-regular / `τ`-Radon Borel extension (`\ref{prop: unif}`), universally compact `σ`-algebra, and `SubmetricRandomElement` completion measurability. |
| [`RieszRepresentation.lean`](Papers/arxiv_2610_35661/RieszRepresentation.lean) | Sec. 2 (Theorem `\ref{main}`, Remark `\ref{rem:Kiiski}`, vector lattice extension), Sec. 3 (Theorem `\ref{equicont}`) | Riesz representation for strictly `τ`-continuous normalized positive linear functionals, canonical-topology tightness lift, Riesz–Kantorovich signed/real functional representation, and equivalence of strict equicontinuity with uniform `τ`-tightness. |
| [`PaperLib.Probability.WeakConvergence.FerniqueParametrization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/WeakConvergence/FerniqueParametrization.lean) | Sec. 3 (Theorem `\ref{th:Fern}`) | Unconditional proof of Fernique's universal almost-sure parametrization on Polish spaces via randomized dyadic ball partition trees, plus sharpness counterexamples. |
| [`SkorokhodParametrization.lean`](Papers/arxiv_2610_35661/SkorokhodParametrization.lean) | Sec. 3 (Defs L495–508, Remark L500–502, Lemma `\ref{lem:sigmacomp}`, Theorem `\ref{th:SkPar}`, Corollary `\ref{cor:DPT}`) | `TendstoAEInCompacts`, `IsStronglyTight`, Polish strong tightness, continuous `σ`-compact embedding into `ℕ → ℝ`, Skorokhod parametrization on `unitInterval`, and strong direct Prohorov theorem on both `borel X` and `thinMeasurableSpace X`. |
| [`SmirnovSpace.lean`](Papers/arxiv_2610_35661/SmirnovSpace.lean) | Sec. 2 (Example `\ref{ExSmir}`, Remark `\ref{rem:comm}`) | Smirnov space `SmirnovPoint`: submetric, Hausdorff, non-regular, non-compact, `CB(SmirnovPoint) ≃ CB(unitInterval)`, Borel isomorphism, strict continuity of every Borel probability measure, and distinct compact families sharing the same continuous functions. |
| [`HilbertWeakTopology.lean`](Papers/arxiv_2610_35661/HilbertWeakTopology.lean) | Sec. 3 (Example `\ref{ExHilb}`), Sec. 4 (`[Fern67, Ex. 1.6.4]`) | Weak topology `WeakSpace ℝ H`: Tychonoff and submetric properties, coincidence of weak and norm Borel `σ`-algebras, uniform `τ_w`-tightness norm-tail criterion, individual vs. uniform `‖·‖`-strict continuity counterexample on `ℓ²(ℕ)`, and Fernique's weak-convergence counterexample (`fernique_counterexample`). |
| [`CouplingTopology.lean`](Papers/arxiv_2610_35661/CouplingTopology.lean) | Sec. 4 (Def L620–623, L625–631, Remarks `\ref{rem:rec}`, L641–644) | `TightProbMeasure`, convergence via coupling (`ConvergesViaCoupling`), Fréchet `L`-convergence axioms, `couplingSequentialTopology`, compatible Prohorov metrics (`prohorovMetricOfCompatible`), Kisyński's subsequential characterization, and maximality among compact-preserving topologies. |
| [`CouplingWeakConvergence.lean`](Papers/arxiv_2610_35661/CouplingWeakConvergence.lean) | Sec. 4 (L614–616, L626, Remark L650–662, Theorem L664–666) | Coincidence of `couplingSequentialTopology` with weak convergence on metric spaces, convergence in law via coupling (`ConvergesInLawViaCoupling`, `ConvergesInLawAPosteriori`), `submetricLaw`, and equivalence between uniform `τ_w`-tightness and coupling relative compactness on separable Hilbert spaces. |

## Building & Checking

```bash
lake build PaperLib.Probability.WeakConvergence.FerniqueParametrization
lake exe runLinter --no-build PaperLib.Probability.WeakConvergence.FerniqueParametrization
lake exe axioms --module 'Papers.arxiv_2610_35661'
lake exe axioms --module PaperLib.Probability.WeakConvergence.FerniqueParametrization
```

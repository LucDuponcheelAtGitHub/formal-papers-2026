# Formalization of `arxiv-2607.22670`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Nimai Sarkar and Gobinda Ghosh, *Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on Time Scales* (`arXiv:2607.22670v1`, `main.tex`, updated 2026-07-28).

**Umbrella module**: `Papers.arxiv_2607_22670` ([`Papers/arxiv_2607_22670.lean`](Papers/arxiv_2607_22670/)).

**Axioms & Scope**: Every definition, preliminary lemma, main theorem, corollary, unit-kernel specialization, and numerical validation example in Sections 2–4 of `main.tex` is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

---

## Formalization Notes

- **Compiled shared-counter numbering and internal cross-references**: Because `main.tex` declares `theorem`, `lemma`, `corollary`, and `remark` environments on a single shared section counter (`\newtheorem{remark}[theorem]{Remark}`), the compiled results in Section 3 are numbered Theorem 3.1, Theorem 3.4, Corollary 3.6, Theorem 3.7, Theorem 3.10, Corollary 3.12, and Theorem 3.13 (interleaved with Remarks 3.2, 3.3, 3.5, 3.8, 3.9, 3.11, 3.14, and 3.15). All Lean declaration names and docstrings follow this compiled numbering. In `main.tex`, the prose in Corollary 3.6 cites "Theorem 3.2" (meaning Theorem 3.4), and Corollary 3.12 and the proof of Theorem 3.13 cite "Theorem 3.4" (meaning Theorem 3.10); the formalization connects each corollary and proof to its intended preceding theorem.
- **Explicit kernel integrability hypothesis**: Where `main.tex` adopts a standing convention that all appearing integrals exist and are finite, the Lean theorems make this explicit via `𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s)`. Together with continuity of `w`, `f`, and `g` on `[a, b]_𝕋`, this implies integrability of all derived integrands.
- **Boundary case $L = 1$ in Theorem 3.13**: Lemma 2.3 in `main.tex` states $L > 1$, whereas constant functions ($m = M$ and $n = N$) in Theorem 3.13 yield $L = (M/m)^p (N/n)^q = 1$. The formalization states `lemma_2_3_kantorovich_reverse_young` verbatim for $1 < L$ and uses the non-strict extension `kantorovich_reverse_young_of_one_le` ($1 \le L$) in `theorem_3_13_kantorovich_reverse_rogers_holder` so that the boundary case holds without extra hypotheses.

## Source & Attribution

- **Title**: *Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on Time Scales*
- **Author(s)**: Nimai Sarkar, Gobinda Ghosh
- **Copyright**: Copyright © 2026 Nimai Sarkar, Gobinda Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22670v1 (`arXiv:2607.22670v1`, submitted 2026-07-06, updated 2026-07-28); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Supporting `PaperLib` Modules

| Module | Main Contents |
|:--- |:--- |
| `PaperLib/Analysis/TimeScales/Basic.lean` | Time scales `TimeScale` (nonempty closed subsets of `ℝ`), jump operators `sigma`/`rho`, graininess `mu`/`nu`, scattered-set partitions, Hilger caps, dynamic $\Delta$-, $\nabla$-, and $\diamond_\alpha$-derivatives, and canonical time scales `TimeScale.real`, `TimeScale.int`, and `TimeScale.quantum` (standard Lean axioms) |
| `PaperLib/Analysis/TimeScales/Integral.lean` | Lebesgue $\Delta$- and $\nabla$-measures, $\diamond_\alpha$-integrability and integrals, interval mass identities, integrability of continuous functions, linearity/monotonicity, and specializations to `TimeScale.real`, `TimeScale.int`, and `TimeScale.quantum` (standard Lean axioms) |

---

## Paper Modules (`Papers/arxiv_2607_22670/`)

| Module | Source Correspondence | Main Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_22670/Defs.lean) | Section 2 (`main.tex:121-238`), Section 3 (`main.tex:241-255`) | `kernelDiamondAlphaIntegral` ($\mathcal{I}_K^\alpha$), `kernelWeight` ($\Omega_t$), `reverseYoungLowerWeight` ($\beta$), `reverseYoungUpperWeight` ($\gamma$), `kantorovichRatio` ($K(h)$), `boundedHolderGapFactor` ($\Lambda$), `lemma_2_1_reverse_young`, `lemma_2_2_bounded_reverse_young`, `lemma_2_3_kantorovich_reverse_young`, and operator linearity/monotonicity/iterated-product API |
| [`Callebaut.lean`](Papers/arxiv_2607_22670/Callebaut.lean) | Section 3 (`main.tex:260-499`) | `theorem_3_1_kernel_reverse_callebaut`, `theorem_3_4_bounded_kernel_reverse_callebaut`, `corollary_3_6_kernel_reverse_cauchy_schwarz`, and unit-kernel specialization `diamondAlpha_reverse_callebaut_unit_kernel` (Remark 3.2) |
| [`RogersHolder.lean`](Papers/arxiv_2607_22670/RogersHolder.lean) | Section 3 (`main.tex:504-1099`) | `theorem_3_7_kernel_reverse_rogers_holder`, `theorem_3_10_bounded_reverse_rogers_holder`, `corollary_3_12_bounded_reverse_cauchy_schwarz`, `theorem_3_13_kantorovich_reverse_rogers_holder`, and unit-kernel specialization `diamondAlpha_reverse_rogers_holder_unit_kernel` (Remark 3.9) |
| [`Examples.lean`](Papers/arxiv_2607_22670/Examples.lean) | Section 4 (`main.tex:1101-1354`) | Exact algebraic and radical evaluations for continuous Example 1 ($\mathbb{T} = \mathbb{R}$, `section_4_example_1_continuous`) and discrete Example 2 ($\mathbb{T} = \mathbb{Z}$, `section_4_example_2_discrete`), plus joint-satisfiability witnesses for the main theorems |

---

## Verification

```bash
lake build \
  PaperLib.Analysis.TimeScales.Basic \
  PaperLib.Analysis.TimeScales.Integral
lake exe runLinter --no-build \
  PaperLib.Analysis.TimeScales.Basic \
  PaperLib.Analysis.TimeScales.Integral
lake exe module-system Papers.arxiv_2607_22670 \
  PaperLib.Analysis.TimeScales.Basic \
  PaperLib.Analysis.TimeScales.Integral
lake exe axioms --module Papers.arxiv_2607_22670
```

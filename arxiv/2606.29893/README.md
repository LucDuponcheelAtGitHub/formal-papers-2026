# AdaGrad Does Not Adapt to Hölder-Smoothness for Composite Objectives (`arXiv:2606.29893v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Matia Bojović, Saverio Salzo, and
Massimiliano Pontil, *AdaGrad does not adapt to Hölder-smoothness for composite objectives*
(`arXiv:2606.29893v1`, `adagrad_holder.tex`).

## Formalization Notes

Two statement discrepancies appear in the compiled preprint `adagrad_holder.tex` (`arXiv:2606.29893v1`), each with a compiling Lean counterexample on canonical objects satisfying all standing assumptions and a sharp amended statement.

### 1. Monotonicity direction for negative initializations in Lemma 1 (`adagrad_holder.tex:408`)

- **Compiled statement**: Lemma 1 (`adagrad_holder.tex:402-409`) assumes $p > 2$, $c \in \left]0, 1\right[$, $\varepsilon \ge 0$ (from Eq. (2)), $0 < \eta < \frac{1-c}{c(p-1)}$, and $x_0 \neq 0$, and states: *"Then $x_n \to 0$. Moreover, the sequence $(x_n)_{n \in \mathbb{N}}$ is nonincreasing and with constant sign."*
- **Note**: When $x_0 < 0$, the proof of Lemma 1 itself establishes $x_n \le x_{n+1} < 0$ (`adagrad_holder.tex:442`), so $(x_n)_{n \in \mathbb{N}}$ is strictly increasing rather than nonincreasing; it is the magnitude sequence $(|x_n|)_{n \in \mathbb{N}}$ (`adagrad_holder.tex:443`, `500`, `669`) that is nonincreasing for every $x_0 \neq 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2606_29893.not_antitone_adaGradIter_compositeSmoothPart_of_neg` (`Papers/arxiv_2606_29893/LowerBound.lean`): proves `¬ Antitone (adaGradIter (compositeSmoothPart p c) ...)` for every $p > 2$, $c \in (0, 1)$, $\varepsilon \ge 0$, $0 < \eta < \frac{1-c}{c(p-1)}$, and $x_0 < 0$.
  - `Papers.arxiv_2606_29893.not_antitone_adaGradIter_witness` (`Papers/arxiv_2606_29893/LowerBound.lean`): explicit witness $p = 4$, $c = 1/2$, $\varepsilon = 0$, $\eta = 1/4 < 1/3$, $x_0 = -1 \neq 0$.
- **Amended statements**:
  - `Papers.arxiv_2606_29893.strictAnti_abs_adaGradIter_compositeSmoothPart` and `Papers.arxiv_2606_29893.antitone_abs_adaGradIter_compositeSmoothPart` (strict decrease / antitonicity of $|x_n|$ for $x_0 \neq 0$ / all $x_0$).
  - `Papers.arxiv_2606_29893.strictAnti_adaGradIter_compositeSmoothPart_of_pos` (strict decrease of $x_n$ when $0 < x_0$) and `Papers.arxiv_2606_29893.strictMono_adaGradIter_compositeSmoothPart_of_neg` (strict increase of $x_n$ when $x_0 < 0$).

### 2. Proximal operator penalty scaling in Notation (`adagrad_holder.tex:163`)

- **Compiled statement**: In the Notation paragraph (`adagrad_holder.tex:159-163`), for $x \in \mathbb{R}$ and $\alpha > 0$, the proximal operator is printed as
  $$\mathrm{prox}_{\alpha h}(x) := \operatorname{argmin}_{y \in \mathbb{R}} \left\{ h(y) + \alpha |y - x|^2 \right\}.$$
  Subsequently, Section 3 (`adagrad_holder.tex:366`) evaluates $\mathrm{prox}_{\gamma \varphi}(v) = v - \gamma$ for $\varphi(y) = y$ and $\gamma > 0$, which corresponds to the standard scaling $h(y) + \frac{1}{2\gamma}|y - v|^2$.
- **Note**: Under the literal penalty $y \mapsto y + \alpha (y - x)^2$ for the paper's own regularizer $\varphi(y) = y \in \Gamma_0(\mathbb{R})$ (`Papers.arxiv_2606_29893.isProper_coe_compositeLinearReg`, `Papers.arxiv_2606_29893.lowerSemicontinuous_coe_compositeLinearReg`, `Papers.arxiv_2606_29893.convex_epigraph_coe_compositeLinearReg`), the unique minimizer is $x - \frac{1}{2\alpha}$, which differs from $x - \alpha$ whenever $\alpha \neq 1/\sqrt{2}$.
- **Lean counterexample**:
  - `Papers.arxiv_2606_29893.isMinOn_unscaled_prox_linear_id` and `Papers.arxiv_2606_29893.unscaled_prox_linear_id_ne_sub` (`Papers/arxiv_2606_29893/AdaGrad.lean`): show that $y \mapsto y + \alpha (y - x)^2$ attains its unique global minimum at $x - 1/(2\alpha)$ and that $x - 1/(2\alpha) \neq x - \alpha$ for all $\alpha > 0$ with $\alpha \neq 1/\sqrt{2}$.
- **Formalized statement**:
  - `Papers.arxiv_2606_29893.proximalMap_affine_coe` and `Papers.arxiv_2606_29893.proximalMap_id_coe` (`Papers/arxiv_2606_29893/AdaGrad.lean`), using the standard $1/(2\gamma)$-scaled Moreau–Yosida proximal map `TauCeti.proximalMap`, prove $\mathrm{prox}_{\gamma \varphi}(v) = v - \gamma$ for $\varphi(y) = y$.

## Source & Attribution

- **Title**: AdaGrad does not adapt to Hölder-smoothness for composite objectives
- **Authors**: Matia Bojović, Saverio Salzo, and Massimiliano Pontil
- **Copyright**: Copyright © 2026 Matia Bojović, Saverio Salzo, and Massimiliano Pontil (retained
  under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2606.29893> (`arXiv:2606.29893v1`, `2026-06-29`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2606_29893/` and
  `Papers/arxiv_2606_29893.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the scalar Hölder-smoothness class $C^{1,\nu}(\mathbb{R})$,
  the composite objective $F_{p,c}(x) = (g_{p,c}(x) - x) + x$, the composite AdaGrad algorithm, the
  convergence and nonasymptotic lower-bound proofs (for both last and averaged iterates), and the
  Section 4 gradient-mapping and gradient-difference accumulator analyses into Lean 4. Routine index
  guards `1 ≤ n` are made explicit for negative powers $n^{-\alpha}$ in accordance with the proof
  at `adagrad_holder.tex:630` and Remark 2 (`adagrad_holder.tex:679`), and two statement
  discrepancies in the preprint are documented in the Formalization Notes section above. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2606_29893.lean`](Papers/arxiv_2606_29893/)
  (`Papers.arxiv_2606_29893`, declarations in `namespace Papers.arxiv_2606_29893`).
- Every definition, proposition, lemma, theorem, corollary, and Section 4 analysis in
  `adagrad_holder.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero extra axioms.

| Module | Source section (`adagrad_holder.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2606_29893/Model.lean) | Section 1 Notation (`164–168`), Section 2 (Eqs. (3)–(4)), Proposition 1, Remark 1 (`353–359`) | `IsHolderSmooth1D`, `isHolderSmooth1D_iff_exists_hasHolderGradOn`, `huberPower`, `huberPowerDeriv`, `compositeSmoothPart`, `compositeLinearReg`, `compositePathologicalObj`, `compositeSmoothPart_holder_smoothness`, `hasLipschitzGrad_compositeSmoothPart`, `deriv_compositeSmoothPart_zero_eq_neg_one`, `isMinOn_erealCompositeObj_zero`, `isMinOn_compositePathologicalObj_zero` |
| [`AdaGrad.lean`](Papers/arxiv_2606_29893/AdaGrad.lean) | Section 1 (Eq. (2), `159–163`), Section 3 (`364–398`), Section 4 (`687–741`) | `proximalMap_affine_coe`, `proximalMap_id_coe`, `isMinOn_unscaled_prox_linear_id`, `unscaled_prox_linear_id_ne_sub`, `adaGradWeight`, `adaGradStepSize`, `adaGradIter`, `adaGradIter_succ_linear_id`, `gradMapping_eq_zero_iff_forall_erealCompositeObj_le`, `stationary_gradMapping_contrast`, `adaGradDiffTerm`, `adaGradDiffWeight`, `adaGradDiffWeight_bddAbove_of_summable`, `exists_adaGradDiffWeight_le_mul_rpow_of_holder` |
| [`LowerBound.lean`](Papers/arxiv_2606_29893/LowerBound.lean) | Figure 1 (`170–260`), Section 3 (`369–398`), Lemma 1, Theorem 1, Corollary 1, Remark 2 (`664–685`), Section 4 (`687–741`) | `adaGradIter_compositeSmoothPart_succ`, `adaGradStepSize_compositeSmoothPart_decay`, `sign_adaGradIter_compositeSmoothPart`, `strictAnti_abs_adaGradIter_compositeSmoothPart`, `not_antitone_adaGradIter_compositeSmoothPart_of_neg`, `not_antitone_adaGradIter_witness`, `tendsto_adaGradIter_compositeSmoothPart_zero`, `compositePathologicalObj_adaGradIter_lower_bound`, `exists_composite_holder_adaGrad_lower_bound`, `not_adaGrad_holder_rate`, `adaGradAvgIter`, `compositePathologicalObj_adaGradAvgIter_lower_bound`, `exists_composite_holder_adaGradAvg_lower_bound`, `gradMapping_compositeSmoothPart`, `tendsto_gradMapping_adaGradIter_zero`, `stationary_gradMapping_contrast_compositePathologicalObj`, `summable_adaGradIter_compositeSmoothPart_diff_sq`, `bddAbove_adaGradDiffWeight_compositeSmoothPart`, `adaGradDiffStepSize_pos_lower_bound`, `exists_adaGradDiffWeight_le_mul_rpow_of_isHolderSmooth1D`, `fig1_pathological_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2606_29893
```

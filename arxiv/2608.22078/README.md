# Positive Logarithmic Hausdorff Measures of Exceptional Sets for the $p$-adic and $t$-adic Littlewood Conjectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.22078v1` by Dzmitry Badziahin, Volodymyr Pavlenkov, and
Evgeniy Zorin.

## Formalization Notes

None. All definitions, lemmas, theorems, and corollaries in
*Positive Logarithmic Hausdorff Measures of Exceptional Sets for the $p$-adic and $t$-adic
Littlewood Conjectures* by Dzmitry Badziahin, Volodymyr Pavlenkov, and Evgeniy Zorin
(`arXiv:2608.22078v1`) formalize as stated under standard mathematical conventions.

## Source & Attribution

- **Title**: *Positive Logarithmic Hausdorff Measures of Exceptional Sets for the $p$-adic and $t$-adic Littlewood Conjectures*
- **Author(s)**: Dzmitry Badziahin, Volodymyr Pavlenkov, and Evgeniy Zorin
- **Source**: https://arxiv.org/abs/2608.22078 (`arXiv:2608.22078v1`, submitted 2026-08-22)
- **Copyright**: Copyright © 2026 Dzmitry Badziahin, Volodymyr Pavlenkov, and Evgeniy Zorin, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_22078/`, `Papers/arxiv_2608_22078.lean`, and `README.md` constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, and quantitative remark in the compiled LaTeX source
(`log_hausdorff_measure_Final.tex`) is formalized completely and
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` declarations and zero external megatheorems:

1. **Logarithmic Hausdorff measures and dimension** (`PaperLib/MeasureTheory/LogarithmicHausdorff/`):
   Carathéodory $\delta$-content convergence $\mathcal{H}^h(E) = \lim_{\delta \to 0^+} \mathcal{H}^h_\delta(E)$,
   the Borel-set mass distribution principle, infinite-ratio gauge comparison, similarity scaling
   for slowly varying gauges, countable nullity and Polish continuum cardinality, logarithmic
   dimension functions $h_s(r) = (\log(1/r))^{-s}$, and logarithmic Hausdorff dimension
   $\dim_{\log} E = \inf\{s > 0 : \mathcal{H}^{h_s}(E) = 0\}$.
2. **$p$-adic Littlewood exceptional sets on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$**
   (`PadicOrbit.lean`, `PadicMain.lean`):
   orbit-closure stability $x \in L_p(\varepsilon) \implies F_p(x) \subseteq L_p(\varepsilon)$,
   badly approximable membership of counterexamples to the $p$-adic and classical Littlewood
   conjectures, uniform Diophantine lower bound $\beta = \inf_{q \ge 1} q |q|_p \|q x\| > 0$ across
   $F_p(x)$ (Lemma 2.5), absence of rational points and uniqueness of base-$p$ expansions on
   $F_p(x)$ (Corollary 2.6), linear return-time separation $n < d + \log_p(1/\beta)$ to base-$p$
   cylinders (Lemma 2.7), Krylov--Bogolyubov $T_p$-invariant probability measures, positivity and
   divergent-gauge infinity of $\mathcal{H}^h(F_p(x))$ (Theorem 2.2), $\mathcal{H}^{h_1}(E_p) > 0$
   and continuum cardinality $\# E_p = \mathfrak{c}$ whenever $E_p \ne \emptyset$ (Corollary 2.3),
   and $\dim_{\log} F_p(x) \ge 1$ (Corollary 2.4).
3. **Conditional $t$-adic Littlewood theorem in arbitrary characteristic**
   (`TAdicSpace.lean`, `TAdicConditional.lean`):
   the compact ultrametric space $\mathbb{I}_q = t^{-1}\mathbb{F}_q\llbracket t^{-1}\rrbracket$,
   one-sided left shift $T$, orbit closure $K(\Theta)$, contracting similarity branches $S_a$ and
   $S_w$, positivity $\mathcal{H}^{h_1}(K(\Theta)) > 0$ for $\Theta \in E_q^{(t)}$, and
   $\mathcal{H}^{h_1}(E_q^{(t)}) = \infty$, $\dim_{\log} E_q^{(t)} \ge 1$, and
   $\# E_q^{(t)} = \mathfrak{c}$ whenever $E_q^{(t)} \ne \emptyset$ over any finite field
   $\mathbb{F}_q$ (Theorem 3.1).
4. **Unconditional odd-characteristic $t$-adic construction and critical gauge**
   (`LaiSprangDescent.lean`, `OddCharacteristicMain.lean`):
   the quadratic non-residue set $Z \subseteq \mathbb{F}_q^\times$, critical exponent
   $A_q = \frac{q-1}{2}\log_2(q-1)$, parametrized Laurent series family
   $\mathcal{C}_q = \{\Lambda_{\mathbf{a}}\}$, Mahler parity descent and Vandermonde determinant
   proof of the Uniform Counterexample Lemma $m_t(\Lambda_{\mathbf{a}}) \ge q^{-2(q-1)}$
   (Lemma 3.4), infinite-product Frostman measure $\nu$ on $\mathcal{C}_q$ and dyadic covering bound
   establishing $0 < \mathcal{H}^{h_{A_q}}(\mathcal{C}_q) \le (\log q)^{-A_q} < \infty$ (hence
   $\dim_{\log} \mathcal{C}_q = A_q$), and similarity-branch amplification yielding
   $\mathcal{H}^{h_A}(E_q^{(t)}) = \infty$ for all $0 < A \le A_q$,
   $\dim_{\log} E_q^{(t)} \ge A_q$, and $\# E_q^{(t)} = \mathfrak{c}$ for every odd prime power $q$
   (Theorem 3.2), instantiated explicitly on $\mathbb{F}_3$ and $\mathbb{F}_5$.

## Module Correspondence

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1 Gauge Hausdorff measures & $\dim_{\log}$ | `PaperLib/MeasureTheory/LogarithmicHausdorff/Basic.lean` | `MeasureTheory.gaugeHausdorffContent`, `MeasureTheory.inv_le_gaugeHausdorffMeasure_of_forall_measurableSet_diam_le`, `MeasureTheory.logGauge`, `MeasureTheory.logHausdorffDim` |
| §1, §2.1--§2.3 Circle orbits & base-$p$ return times | `Papers/arxiv_2608_22078/PadicOrbit.lean` | `AddCircle.padicOrbitClosure`, `AddCircle.padicLittlewoodLiminf`, `AddCircle.padicOrbitInf_pos`, `AddCircle.padicOrbitInf_le_of_mem_padicOrbitClosure`, `AddCircle.ratCast_notMem_padicOrbitClosure`, `AddCircle.lt_add_logb_inv_padicOrbitInf_of_mem_orbitBasePCylinder` |
| §2.1, §2.4 Main $p$-adic theorems & corollaries | `Papers/arxiv_2608_22078/PadicMain.lean` | `AddCircle.gaugeHausdorffMeasure_logGauge_one_padicOrbitClosure_pos`, `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_pos_of_liminf_pos`, `AddCircle.gaugeHausdorffMeasure_padicOrbitClosure_eq_top_of_tendsto_atTop`, `AddCircle.padicExceptionalSet_pos_and_continuum_of_nonempty`, `AddCircle.one_le_logHausdorffDim_padicOrbitClosure` |
| §3.1 Ultrametric space $\mathbb{I}_q$, shift $T$, & branches $S_w$ | `Papers/arxiv_2608_22078/TAdicSpace.lean` | `LaurentSeries.TAdicUnitBall`, `LaurentSeries.tAdicMark`, `LaurentSeries.tAdicExceptionalSet`, `LaurentSeries.tAdicShift`, `LaurentSeries.tAdicOrbitClosure`, `LaurentSeries.le_sub_of_tAdicShift_mem_tAdicCylinder`, `LaurentSeries.tAdicWordBranch` |
| §3.1 Conditional $t$-adic theorem | `Papers/arxiv_2608_22078/TAdicConditional.lean` | `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicOrbitClosure_pos`, `LaurentSeries.gaugeHausdorffMeasure_logGauge_one_tAdicExceptionalSet_eq_top`, `LaurentSeries.tAdicExceptionalSet_infinite_dim_continuum_of_nonempty` |
| §3.2 Lai--Sprang family & Uniform Counterexample Lemma | `Papers/arxiv_2608_22078/LaiSprangDescent.lean` | `LaurentSeries.quadNonresidues`, `LaurentSeries.laiSprangExp`, `LaurentSeries.laiSprangSeries`, `LaurentSeries.laiSprangFamily`, `LaurentSeries.zpow_neg_two_mul_card_sub_one_le_laiSprangSeries` |
| §3.2 Unconditional odd-characteristic theorem | `Papers/arxiv_2608_22078/OddCharacteristicMain.lean` | `LaurentSeries.laiSprangFamily_subset_tAdicExceptionalSet`, `LaurentSeries.gaugeHausdorffMeasure_laiSprangFamily_pos_and_lt_top`, `LaurentSeries.gaugeHausdorffMeasure_logGauge_tAdicExceptionalSet_eq_top_of_le`, `LaurentSeries.laiSprangExp_le_logHausdorffDim_tAdicExceptionalSet` |
| Paper umbrella | `Papers/arxiv_2608_22078.lean` | Re-exports all paper modules |

# Prescribed Realisation of Longest Runs in Continued Fractions (`arXiv:2606.00505`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Ying Wai Lee, *Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Cylinder Closure Ordering in $\mathcal{I}(\omega)$ (`main.tex:196–200`, Lemma 3)

- **Source text (`main.tex:196–200`)**:
  Defines the continued-fraction cylinder of $\omega = (\omega_1, \ldots, \omega_n) \in \mathbb{N}^n$ with closure taken *inside* the finite intersection:
  $$\mathcal{I}(\omega) \coloneqq \bigcap_{i=1}^n \overline{\{x \in [0, 1) \setminus \mathbb{Q} : a_i(x) = \omega_i\}},$$
  and subsequently states in Lemma 3 (`\label{lem:prefix-map-derivative}`, `main.tex:234`) that $T_\omega([0, 1]) = \mathcal{I}(\omega)$.
- **Discrepancy and counterexample**:
  Take $\omega = [2, 1]$. The rational point $1/2$ belongs to $\overline{\{x \in [0, 1) \setminus \mathbb{Q} : a_1(x) = 2\}} = [1/3, 1/2]$ and also belongs to $\overline{\{x \in [0, 1) \setminus \mathbb{Q} : a_2(x) = 1\}}$ (every irrational $x$ slightly above $1/2$ satisfies $1/x \in (1, 2)$, $a_1(x) = 1$, $T(x) = 1/x - 1 \to 1^-$, and $a_2(x) = 1$). However, $T_{[2, 1]}([0, 1]) = [1/3, 2/5]$ does not contain $1/2$.
- **Lean 4 counterexample and formalization**:
  - Counterexample theorem: `Papers.arxiv_2606_00505.erratum_cylinder_closure_counterexample` (`BasicLemmas.lean`), proved strictly under standard Lean axioms.
  - Repair: defining `wordCyl ω` (`Basic.lean`) as `GenContFract.closedCylinder (wordToSeq ω) ω.length`—the closure of the *intersection* $\{x \in [0, 1) \setminus \mathbb{Q} : a_i(x) = \omega_i \ \forall 1 \le i \le n\}$—yields `prefixMap ω '' Set.Icc (0 : ℝ) 1 = wordCyl ω` (`prefixMap_image_Icc`) and validates Lemma 3 (`hasDerivAt_prefixMap`, `bilipschitz_prefixMap`, `dimH_image_prefixMap`).

### 2. Interval Bounds for $\mathcal{F}_B$ in Proposition 3 (`main.tex:633–646, 657`)

- **Source text (`main.tex:633–646, 657`)**:
  In the proof of Proposition 3, the source defines
  $$J_{B, u} \coloneqq \left[\frac{1}{u + 1/\varphi}, \frac{1}{u + 1/\tau_B}\right] \qquad (u \in \{1, \ldots, B\})$$
  and asserts (`main.tex:641`) that for every $\xi \in \mathcal{F}_B$ with $a_1(\xi) = u$, one has $T(\xi) \in [1/\tau_B, 1/\varphi]$ and $\xi \in J_{B, u}$, and later (`main.tex:657`) that $\mathcal{F}_B \subset [1/\tau_B, 1/\varphi]$.
- **Discrepancy and counterexample**:
  Because $\mathcal{F}_B$ allows the digit $1$ to alternate with $B$, the interval $[1/\tau_B, 1/\varphi]$ is too narrow whenever $B \ge 2$. Specifically, for every integer $B \ge 2$, the irrational point $\xi = [B, 1, B, 1, \ldots] \in \mathcal{F}_B$ satisfies $a_1(\xi) = B$ and $T(\xi) = [1, B, 1, B, \ldots] = (1 + \xi)^{-1}$, so:
  1. $T(\xi) = (1 + \xi)^{-1} > (1 + B^{-1})^{-1} > (1 + \varphi^{-1})^{-1} = \varphi^{-1}$, hence $T(\xi) \notin [1/\tau_B, 1/\varphi]$;
  2. $\xi = (B + T(\xi))^{-1} < (B + \varphi^{-1})^{-1} < (B + \tau_B^{-1})^{-1} = \tau_B^{-1}$, hence $\xi \notin [1/\tau_B, 1/\varphi]$ and $\xi \notin J_{B, B}$.
- **Lean 4 counterexample and formalization**:
  - Counterexample theorem: `Papers.arxiv_2606_00505.erratum_local_holder_interval_counterexample` (`Projection.lean`), proved strictly under standard Lean axioms for all $B \ge 2$.
  - Repair: any $\xi \in \mathcal{F}_B$ satisfies $T(\xi) \in (1/(B + 1), 1)$, so any two points $\xi_1, \xi_2 \in \mathcal{F}_B$ with distinct first partial quotients $a_1(\xi_1) \ne a_1(\xi_2)$ lie in distinct intervals $\bigl[(u + 1)^{-1}, (u + (B + 1)^{-1})^{-1}\bigr]$ separated by at least $\Delta_B = \frac{1}{B(B + 1)^2} > 0$ (`deltaB B` in `Projection.lean`). Using `deltaB B` proves the exact separation estimate (`sep_of_mem_boundedSet_ne_first`) and validates Proposition 3 (`local_holder_final`) without altering its statement.

## Source & Attribution

- **Title**: *Prescribed realisation of longest runs in continued fractions*
- **Author(s)**: Ying Wai Lee
- **Copyright**: Copyright © 2026 Ying Wai Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.00505 (`arXiv:2606.00505v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers **100%** of the compiled definitions, lemmas (Lemmas 1–8), propositions (Propositions 1–5), main theorem (Theorem 1), and corollaries (Corollaries 1–3) of `main.tex` (`arXiv:2606.00505`) strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. In particular, the classical Jarník–Hensley limit $\lim_{B \to \infty} \dim_H \mathcal{F}_B = 1$ used in Proposition 5 is proved unconditionally under standard Lean axioms (`tendsto_dimH_boundedSet_one`) via Kaufman's Frostman measures (`TauCeti.kaufmanMeasure` and `MeasureTheory.IsFrostmanMeasure.ofReal_le_dimH`).

Two statement discrepancies identified in the source text—the order of closure and intersection in the definition of $\mathcal{I}(\omega)$ (`main.tex:196–200`) and the interval containment $[1/\tau_B, 1/\varphi]$ asserted during the proof of Proposition 3 (`main.tex:633–646, 657`)—are recorded with explicit counterexamples and repaired proofs in `## Formalization Notes`. All declarations live inside `namespace Papers.arxiv_2606_00505`.

## Module Map

- [`Papers/arxiv_2606_00505.lean`](Papers/arxiv_2606_00505/) — top-level module exporting all eight submodules.
- [`Basic.lean`](Papers/arxiv_2606_00505/Basic.lean) — longest-run functions (`seqRunFrom`, `seqLongestRun`, `longestRun`, `overallLongestRun`), admissibility (`IsAdmissible`), finite words (`wordToSeq`), closed cylinders (`wordCyl`), prefix maps (`prefixMap`), and bounded-quotient sets (`boundedSet`).
- [`BasicLemmas.lean`](Papers/arxiv_2606_00505/BasicLemmas.lean) — continuant concatenation and growth bounds (Lemmas 1–2), prefix-map derivative bounds and bi-Lipschitz Hausdorff-dimension invariance (Lemma 3), bounded-prefix dimension invariance (Lemma 4), Hölder dimension estimate (Lemma 5), fixed-multiple self-neglecting lemma (Lemma 6), Jarník–Hensley limit (`tendsto_dimH_boundedSet_one`), and `erratum_cylinder_closure_counterexample`.
- [`StageScales.lean`](Papers/arxiv_2606_00505/StageScales.lean) — stage parameter sequences (`HParam`, `stageT`, `stageR`, `stageM`, `stageG`, `stageP`, `stageQ`, `stageS`, `stageD`, `stageL`, `freeStart`) and Proposition 1 (`scale_inputs_final`).
- [`CantorConstruction.lean`](Papers/arxiv_2606_00505/CantorConstruction.lean) — free and expanded blocks (`freeBlock`, `expandBlock`), stage indexing (`stageIndex`), infinite sequence expansion (`expandSeq`), Cantor-type set (`cantorSet`), coding map (`zetaMap`), eventual-dominance sets (`eventualDomSet`, `eventualDomSetFrom`), and Proposition 2 (`cantorSet_subset_eventualDomSet`).
- [`Distortion.lean`](Papers/arxiv_2606_00505/Distortion.lean) — distortion parameters (`CConst`, `etaConst`), Lemma 7 (`full_stage_comparison`), positional retained prefixes (`retainedLen`, `retainedWord`), and Lemma 8 (`stage_prefix_comparison`).
- [`StageCylinders.lean`](Papers/arxiv_2606_00505/StageCylinders.lean) — free prefix reconstruction (`freePrefix`, `extractOffset`), stage-$k$ cylinder family (`stageCylinders`), uniqueness of generating words (`stageCylinders_unique`), and inverse projection map (`freeStageIndex`, `extractDigit`, `piMap`).
- [`Projection.lean`](Papers/arxiv_2606_00505/Projection.lean) — quantitative separation bound (`deltaB`), local surjectivity and $\alpha$-Hölder continuity on stage cylinders (Proposition 3, `local_holder_final`), and `erratum_local_holder_interval_counterexample`.
- [`Main.lean`](Papers/arxiv_2606_00505/Main.lean) — Cantor-set dimension lower bound (Proposition 4, `dimension_lower_final`), eventual-dominance full dimension (Proposition 5, `eventual_full_dimension`), prescribed-dominance set (`prescribedDomSet`), Theorem 1 (`main_sn_final`), Corollaries 1–3 (`coro1`, `coro2`, `coro3`), and non-vacuity and negative benchmark witnesses (`isAdmissible_sqrt_succ`, `not_isAdmissible_succ`, `prescribedDomSet_nonempty`, `local_holder_nonvacuity`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2606_00505`) | Module |
|:--- |:--- |:--- |
| $L_n(x, \lambda)$, $R_n(x)$ (`lines 64–73`) | `longestRun`, `overallLongestRun`, `isGreatest_overallLongestRun` | `Basic.lean` |
| Definition 1 (`lines 134–138`) | `IsAdmissible` | `Basic.lean` |
| $\mathcal{I}(\omega)$, $T_\omega$, $\mathcal{F}_B$ (`lines 194–252`) | `wordCyl`, `prefixMap`, `boundedSet` | `Basic.lean` |
| Lemma 1 | `continuant_append_bounds` | `BasicLemmas.lean` |
| Lemma 2 | `goldenRatio_pow_le_continuant`, `continuant_replicate_le_metallicMean_pow` | `BasicLemmas.lean` |
| Lemma 3 | `hasDerivAt_prefixMap`, `abs_deriv_prefixMap_bounds`, `bilipschitz_prefixMap`, `dimH_image_prefixMap` | `BasicLemmas.lean` |
| Lemma 4 | `wordCyl_inter_boundedSet_eq_image`, `dimH_wordCyl_inter_boundedSet` | `BasicLemmas.lean` |
| Lemma 5 | `dimH_le_div_of_holderOn_surjective`, `dimH_le_div_of_holder_surjective` | `BasicLemmas.lean` |
| Lemma 6 | `tendsto_admissible_add_mul_div` | `BasicLemmas.lean` |
| Jarník–Hensley limit (`lines 779`) | `tendsto_dimH_boundedSet_one` | `BasicLemmas.lean` |
| $H_\lambda$, $t_k, r_k, m_k, g_k, p_k, q_k, s_k, d_k, l_k$ (`lines 298–312`) | `HParam`, `stageT`–`stageL`, `freeStart` | `StageScales.lean` |
| Proposition 1 | `scale_inputs_final` | `StageScales.lean` |
| $U_k^+$, $\mathcal{K}_{\lambda,f,M,B}$, $\zeta_{\lambda,f,M,B}$, $\mathfrak{F}_{\lambda,f}$ (`lines 372–404`) | `expandBlock`, `cantorSet`, `zetaMap`, `eventualDomSet` | `CantorConstruction.lean` |
| Proposition 2 | `cantorSet_subset_eventualDomSet` | `CantorConstruction.lean` |
| $C_\lambda$, $\eta_{\lambda,M,\alpha}$ (`lines 497–501`) | `CConst`, `etaConst`, `etaConst_pos` | `Distortion.lean` |
| Lemma 7 | `full_stage_comparison` | `Distortion.lean` |
| $W^-$ (`lines 546`), Lemma 8 | `retainedWord`, `stage_prefix_comparison` | `Distortion.lean` |
| $\mathscr{C}_k(\mathcal{K}_{\lambda,f,M,B})$, $\pi_{\lambda,f,M,B}$ (`lines 591–598`) | `stageCylinders`, `stageCylinders_unique`, `piMap` | `StageCylinders.lean` |
| Proposition 3 | `deltaB`, `local_holder_final` | `Projection.lean` |
| Proposition 4 | `dimension_lower_final` | `Main.lean` |
| Proposition 5 | `eventual_full_dimension` | `Main.lean` |
| $\mathfrak{E}_{\lambda,f}$, Theorem 1 | `prescribedDomSet`, `main_sn_final` | `Main.lean` |
| Corollaries 1–3 (`\label{label:coro1}`–`\label{label:coro3}`) | `coro1`, `coro2`, `coro3` | `Main.lean` |
| Joint non-vacuity and admissibility checks | `isAdmissible_sqrt_succ`, `not_isAdmissible_succ`, `prescribedDomSet_nonempty`, `local_holder_nonvacuity` | `Main.lean` |

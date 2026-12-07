# Revisiting $\mathfrak{b}$ and $\mathfrak{d}$ through Interval Structures (`arXiv:2605.21215`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miguel A. Cardona and Adam Marton, *Revisiting $\mathfrak{b}$ and $\mathfrak{d}$ through Interval Structures* (`arXiv:2605.21215`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical shared carriers `Cardinal.boundingNumber` ($\mathfrak{b}$), `Cardinal.dominatingNumber` ($\mathfrak{d}$), and Vojtáš's relational-system / Galois–Tukey framework in `PaperLib.SetTheory.Cardinal.RelationalSystem`.

## Scope

- **Completeness**: All compiled definitions, facts, lemmas, corollaries, remarks, and main theorems (Theorems A–F) of `arXivCM2026.tex` are formalized. Three mathematical statement discrepancies in the source preprint (swapped $\mathfrak{b}/\mathfrak{d}$ in existential summaries, the reversed Section 3 cardinal inequality / emptiness of $\mathbf{M}^{\mathrm{sum}}$, and the omitted positivity hypothesis at $g \equiv 0$ in the general-threshold remark) are formally refuted or characterized and amended, and one typographical notation slip ($\mathfrak{v}$ for $\mathfrak{b}$ in Theorem F) is documented; see `## Formalization Notes`. Section 3's open question (`arXivCM2026.tex:1586-1588`) is noted alongside the formal analysis of $\mathbf{M}^{\vec{\varepsilon}}_\forall$ and $\mathbf{M}^{\mathrm{sum}}$.

## Module Map

- `PaperLib/SetTheory/Cardinal/RelationalSystem.lean`: paper-independent relational-system framework (`SetTheory.relDual`, `SetTheory.IsRelBounded`, `SetTheory.IsRelUnbounded`, `SetTheory.IsRelDominating`, `SetTheory.relBoundingNumber`, `SetTheory.relDominatingNumber`, `SetTheory.IsTukeyConnection`, `SetTheory.RelTukeyLe`, `SetTheory.RelTukeyEquiv`, and the identification of $\mathbf{D} = \langle \omega^{\uparrow\omega}, \omega^{\uparrow\omega}, \le^* \rangle$ with `Cardinal.boundingNumber` and `Cardinal.dominatingNumber`).
- `Papers/arxiv_2605_21215/Basic.lean`: paper carriers (`StrictMonoNat`, `InfiniteNat`, `CoinfiniteNat`, `BoundedStepStrictMono`, `VariableStepStrictMono`, `DivergingDiffSeq`, `FinNatPartition`, `InfiniteLebesguePos`), all interval relational systems, increasing enumeration / interval-counting helpers, and Blass's interval-inclusion Tukey equivalence $\mathbb{I} \cong_T \mathbf{D}$.
- `Papers/arxiv_2605_21215/FixedThreshold.lean`: fixed-threshold systems $\mathbf{R}_\iota^k$ — degenerate $k = 0$ analysis, Fact 2.3, Vojtáš's reduction, Lemmas 2.4, 2.5, 2.7, 2.9, Corollaries 2.8, 2.10, and Theorem A (`mainTheorem_one`).
- `Papers/arxiv_2605_21215/ColoredPartition.lean`: colored partition systems $\mathbf{R}_\iota^{\mathrm{col}, k}$ — Remark 2.12 ($\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{col}, 1}) = 2$), Fact 2.13, Fact 2.17, Lemmas 2.14–2.15 and 2.18, Corollaries 2.16 and 2.19, and Theorem B (`mainTheorem_third`).
- `Papers/arxiv_2605_21215/RestrictedCoinfinite.lean`: step-bounded co-infinite systems $\mathbf{L}_\iota^k$ — degenerate $k = 0$ analysis, Fact 2.22, Lemmas 2.23, 2.24, 2.26, 2.27, Corollaries 2.25, 2.28, 2.29, and Theorem C (`mainTheorem_five`, `mainTheorem_five_exists`).
- `Papers/arxiv_2605_21215/MeasureSystems.lean`: Lebesgue-measure systems $\mathbf{M}_\iota^\varepsilon$ — Lemmas 2.31, 2.33 and their $\exists$-counterparts (Lemmas 2.32, 2.34), Corollaries 2.36, 2.38 (repaired + literal characterization), Theorem D (`mainTheorem_six`), and the Section 3 hierarchy ($\mathbf{M}^{\vec{\varepsilon}}_\forall$, $\mathbf{M}^{\mathrm{sum}}$, and ZFC disproof of the reversed inequality).
- `Papers/arxiv_2605_21215/VariableAndBounded.lean`: variable-threshold systems $\mathbf{R}^{\mathrm{id}}_\iota$ and general $\mathbf{R}^g_\iota$ (Lemmas 2.40 and 2.42, Theorem E: `mainTheorem_seven`, plus literal characterization and $g \equiv 0$ counterexample) and bounded-threshold systems $\mathbf{R}^{\mathrm{bd}}_\iota$ (Fact 2.45, Lemmas 2.46, 2.48, Corollaries 2.47, 2.49, and Theorem F: `mainTheorem_two`).
- `Papers/arxiv_2605_21215.lean`: public umbrella re-exporting all paper modules.

## Main Theorems

| Source result | Lean declaration |
|:--- |:--- |
| Theorem A | `Papers.arxiv_2605_21215.mainTheorem_one` |
| Theorem B | `Papers.arxiv_2605_21215.mainTheorem_third` |
| Theorem C | `Papers.arxiv_2605_21215.mainTheorem_five`, `Papers.arxiv_2605_21215.mainTheorem_five_exists` |
| Theorem D | `Papers.arxiv_2605_21215.mainTheorem_six` |
| Theorem E (repaired) | `Papers.arxiv_2605_21215.mainTheorem_seven` |
| Theorem F | `Papers.arxiv_2605_21215.mainTheorem_two` |

## Formalization Notes

Source analyzed: Miguel A. Cardona and Adam Marton, *Revisiting $\mathfrak{b}$ and $\mathfrak{d}$ through Interval Structures*, `arXiv:2605.21215` (`arXivCM2026.tex`, compiled lines 1–1603).

All disproofs, characterizations, and repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Swapped $\mathfrak{b}$ and $\mathfrak{d}$ in existential invariants

- **Locations**:
  - Theorem E (`arXivCM2026.tex:831-841`): states $\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$ and $\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$.
  - Corollary 2.38 (`arXivCM2026.tex:1425-1429`): states $\mathfrak{b}(\mathbf{M}^\varepsilon_\exists) = \mathfrak{b}$ and $\mathfrak{d}(\mathbf{M}^\varepsilon_\exists) = \mathfrak{d}$.
  - Section 2 remark for general non-decreasing $g \in \omega^\omega$ (`arXivCM2026.tex:1481-1482`): states $\mathfrak{b}(\mathbf{R}^g_\exists) = \mathfrak{b}$ and $\mathfrak{d}(\mathbf{R}^g_\exists) = \mathfrak{d}$.
- **Note**: In all three cases the existential invariants are actually reversed ($\mathfrak{b}(\cdot) = \mathfrak{d}$ and $\mathfrak{d}(\cdot) = \mathfrak{b}$), matching the paper's own abstract (`arXivCM2026.tex:691`), Theorem D (`arXivCM2026.tex:796`), and Corollary 2.43 immediately following Lemma 2.42 (`arXivCM2026.tex:1477-1479`). Consequently, the literal equalities are equivalent to $\mathfrak{b} = \mathfrak{d}$ in ZFC and fail whenever $\mathfrak{b} < \mathfrak{d}$.
- **Formalization**:
  - Equivalence with $\mathfrak{b} = \mathfrak{d}$ and refutation under $\mathfrak{b} < \mathfrak{d}$:
    - `Papers.arxiv_2605_21215.mainTheorem_seven_literal_iff` and `Papers.arxiv_2605_21215.mainTheorem_seven_literal_false_of_lt`
    - `Papers.arxiv_2605_21215.corollary_a116_literal_iff` and `Papers.arxiv_2605_21215.corollary_a116_literal_false_of_lt`
    - `Papers.arxiv_2605_21215.rGenRelExists_literal_iff`
  - Amended theorems:
    - `Papers.arxiv_2605_21215.mainTheorem_seven` ($\mathfrak{b}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{d}$, $\mathfrak{d}(\mathbf{R}^{\mathrm{id}}_\exists) = \mathfrak{b}$)
    - `Papers.arxiv_2605_21215.corollary_a116` ($\mathfrak{b}(\mathbf{M}^\varepsilon_\exists) = \mathfrak{d}$, $\mathfrak{d}(\mathbf{M}^\varepsilon_\exists) = \mathfrak{b}$)
    - `Papers.arxiv_2605_21215.rGenRelExists_cardinals` ($\mathfrak{b}(\mathbf{R}^g_\exists) = \mathfrak{d}$, $\mathfrak{d}(\mathbf{R}^g_\exists) = \mathfrak{b}$)

### 2. Reversed cardinal inequality and emptiness of $\mathbf{M}^{\mathrm{sum}}$ in Section 3

- **Location**: Section 3 (*Open questions*, `arXivCM2026.tex:1575-1582`).
- **Compiled claim**: From $f \vartriangleleft^{\mathrm{sum}} Y \implies f \vartriangleleft^{\vec{\varepsilon}}_\forall Y \implies f \vartriangleleft^\varepsilon_\forall Y$, the text concludes $\mathfrak{b}(\mathbf{M}^\varepsilon_\forall) \le \mathfrak{b}(\mathbf{M}^{\mathrm{sum}})$ and $\mathfrak{d}(\mathbf{M}^{\mathrm{sum}}) \le \mathfrak{d}(\mathbf{M}^\varepsilon_\forall)$.
- **Note**:
  1. For every strictly increasing $f \in \omega^{\uparrow\omega}$ and every $Y \in \mathcal{P}_\infty(\mathbb{R}_{\ge 0})$, $Y \subseteq [0, f(0)) \cup \bigcup_{n=0}^\infty ([f(n), f(n+1)) \cap Y)$ with $\mu([0, f(0))) = f(0) < \infty$, so countable subadditivity of Lebesgue measure forces $\sum_{n=0}^\infty \mu([f(n), f(n+1)) \cap Y) = \infty$. Thus $f \vartriangleleft^{\mathrm{sum}} Y$ never holds, yielding $\mathfrak{b}(\mathbf{M}^{\mathrm{sum}}) = 1$ and no $\mathbf{M}^{\mathrm{sum}}$-dominating family.
  2. Furthermore, any pointwise implication $r_1(x, y) \implies r_2(x, y)$ induces the Tukey reduction $r_2 \preceq_T r_1$ (via identity maps), which gives $\mathfrak{b}(r_1) \le \mathfrak{b}(r_2)$ and $\mathfrak{d}(r_2) \le \mathfrak{d}(r_1)$ — the reverse direction of line 1582. Since $\mathfrak{b}(\mathbf{M}^\varepsilon_\forall) = \mathfrak{b} > \aleph_0 > 1 = \mathfrak{b}(\mathbf{M}^{\mathrm{sum}})$, the inequality $\mathfrak{b}(\mathbf{M}^\varepsilon_\forall) \le \mathfrak{b}(\mathbf{M}^{\mathrm{sum}})$ does not hold as stated in ZFC.
- **Formalization**:
  - Disproofs (under standard Lean axioms, with zero additional assumptions):
    - `Papers.arxiv_2605_21215.not_mSumRel`
    - `Papers.arxiv_2605_21215.mSumRel_boundingNumber_eq_one`
    - `Papers.arxiv_2605_21215.not_exists_isRelDominating_mSumRel`
    - `Papers.arxiv_2605_21215.not_mRelForall_boundingNumber_le_mSumRel`
  - Corrected monotonicity:
    - `Papers.arxiv_2605_21215.mRelForall_tukeyLe_mVanishingRel`
    - `Papers.arxiv_2605_21215.mRelForall_tukeyLe_mSumRel`
    - `Papers.arxiv_2605_21215.mSumRel_boundingNumber_le_mRelForall`

### 3. Omitted positivity assumption in the universal general-threshold remark

- **Location**: Section 2 prose remark following Corollary 2.41 (`arXivCM2026.tex:1461`).
- **Compiled claim**: For any non-decreasing function $g \in \omega^\omega$, $\mathfrak{b}(\mathbf{R}^g_\forall) = \mathfrak{b}$ and $\mathfrak{d}(\mathbf{R}^g_\forall) = \mathfrak{d}$.
- **Note**: The constant-zero function $g \equiv 0$ is non-decreasing, yet $\mathbf{R}^0_\forall$ is empty (every infinite $X \subseteq \omega$ meets infinitely many intervals $[f(n), f(n+1))$), so $\mathfrak{b}(\mathbf{R}^0_\forall) = 1 \ne \mathfrak{b}$ and no $\mathbf{R}^0_\forall$-dominating family exists.
- **Formalization**:
  - Counterexample at $g \equiv 0$: `Papers.arxiv_2605_21215.rGenRelForall_zero_boundingNumber_eq_one`, `Papers.arxiv_2605_21215.not_rGenRelForall_zero_boundingNumber_eq_b`, `Papers.arxiv_2605_21215.not_exists_isRelDominating_rGenRelForall_zero`.
  - Adjusted formulation (assuming $\exists n, 0 < g(n)$): `Papers.arxiv_2605_21215.rGenRelForall_cardinals`.

### 4. Minor typographical note in Theorem F

- **Location**: Theorem F (`arXivCM2026.tex:893`).
- **Note**: Prints $\mathfrak{v}(\mathbf{R}_\forall^{\mathrm{bd}}) = \mathfrak{b}$ instead of $\mathfrak{b}(\mathbf{R}_\forall^{\mathrm{bd}}) = \mathfrak{b}$; Corollary 2.49 (`arXivCM2026.tex:1560`) states the intended identity $\mathfrak{b} = \mathfrak{b}(\mathbf{R}_\forall^{\mathrm{bd}})$, formalized in `Papers.arxiv_2605_21215.mainTheorem_two`.

## Source & Attribution

- **Title**: *Revisiting $\mathfrak b$ and $\mathfrak d$ through Interval Structures*
- **Author(s)**: Miguel A. Cardona, Adam Marton
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.21215 (`arXiv:2605.21215v1`); arXiv math.LO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

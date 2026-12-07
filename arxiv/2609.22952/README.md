# Formalization of `arXiv:2609.22952`: Representation-free Densities of Ratios and Powers of Stable Variables

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Representation-free Densities of Ratios and Powers of Stable Variables*
- **Author(s)**: Nomvelo Karabo Sibisi, Sibusiso Sibisi
- **Copyright**: Copyright © 2026 Nomvelo Karabo Sibisi, Sibusiso Sibisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22952 (`arXiv:2609.22952v3`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Nomvelo Karabo Sibisi and
Sibusiso Sibisi, *Representation-free Densities of Ratios and Powers of Stable Variables*
(`arXiv:2609.22952`, source `Stable_rv_Products_2026.tex`), verified
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, propositions, theorem, corollary, table entries (Tables 1–3), special-case laws
(Lamperti occupation-time law, BFRY Bessel excursion law, $\mathrm{Beta}(1/2, 1/2)$), and Section 4
generalised gamma convolution (GGC) commutative diagrams are proved on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers inside `namespace Papers.arxiv_2609_22952`:

- Positive $\alpha$-stable laws and densities (`ProbabilityTheory.stableSubMeasure`,
  `ProbabilityTheory.stableSubDensity`) and Mainardi $M$-Wright / Mittag-Leffler functions
  (`Real.mWright`, `Real.mittagLefflerOne`).
- Beta/arcsine densities (`ProbabilityTheory.betaMeasure`, `ProbabilityTheory.betaPDFReal`,
  `TauCeti.Probability.arcsinePDFReal`).
- Modified Bessel functions (`Real.besselI`).
- Bernstein–Hausdorff–Widder and Thorin–Bernstein / GGC foundations (`TauCeti.RepresentsThorinBernstein`,
  `TauCeti.IsThorinBernsteinFunction`, `TauCeti.bernsteinMeasure`, `ProbabilityTheory.IsGGC`).

Five local statement discrepancies found in the compiled preprint (`arXiv:2609.22952`) are
formally disproved under standard Lean axioms and repaired with complete downstream proofs; see
[Formalization Notes](#formalization-notes) for full details.

---

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2609_22952.lean`](Papers/arxiv_2609_22952/) | Umbrella re-exporting all 9 leaf modules |
| [`StableDistribution.lean`](Papers/arxiv_2609_22952/StableDistribution.lean) | Definition 1 (`def:stable`), scaling remark (`rem:stableProperty`), stable power & Mittag-Leffler densities (`prop:stablePowerDensity`), `mlLaw` / `fα` bridge to `Real.mWright` |
| [`MittagLefflerMoments.lean`](Papers/arxiv_2609_22952/MittagLefflerMoments.lean) | Proposition 1 (`prop:stablePower`) inverse moments & Mittag-Leffler Laplace transform, plus Feller's double-Laplace proof (`eq:MLLT1`) |
| [`PollardAndProducts.lean`](Papers/arxiv_2609_22952/PollardAndProducts.lean) | Proposition 3 (`prop:infseries`, Pollard contour & infinite series), Theorem 1 (`thm:gen_rvproduct`), Corollary 1 (`cor:stableMLproduct`), geometric series reduction `eq:hGeometricSeries`, and `stieltjes_hαα` |
| [`BFRYContourKernel.lean`](Papers/arxiv_2609_22952/BFRYContourKernel.lean) | Contour-integral evaluation of the BFRY Stieltjes kernel $J_\alpha(r)$ on $(0, \infty)$ for $r \neq 1$ and $r = 1$ |
| [`BesselTransforms.lean`](Papers/arxiv_2609_22952/BesselTransforms.lean) | Modified Bessel $I_{1/2}$ identity (`1 - e^{-x}`), Laplace transforms of $e^{-x/2} I_0(x/2)$ and $(\mu/x) e^{-x/2} I_\mu(x/2)$ |
| [`RatiosAndLamperti.lean`](Papers/arxiv_2609_22952/RatiosAndLamperti.lean) | Table 1/2 Rows 6–9, 11, and 14 (`stableRatio*`, `mittagRatio*`, `stableRatioInv*`), Proposition 5 (`prop:freeLampertiDensity`), Lamperti occupation-time specialization (Sec. 3.1), and $\mathrm{Beta}(1/2, 1/2)$ case |
| [`BFRYAndErrata.lean`](Papers/arxiv_2609_22952/BFRYAndErrata.lean) | Proposition 4 (`prop:stableRatioPowerDensity`), Proposition 6 (`prop:freeBFRYDensity`), Table 1/2 Rows 10 and 12–13, exact Stieltjes transforms, and formal disproofs/repairs for local discrepancies (Notes 1–3) |
| [`GeneralizedGammaConv.lean`](Papers/arxiv_2609_22952/GeneralizedGammaConv.lean) | Section 4 & Table 3 (`table:GGCCD`) Rows 1–2 (`genGGC`, `stableGGC`), Lévy–Khintchine formula, Steutel–van Harn limit, and `IsGGC` for positive stable laws |
| [`BFRYGeneralizedGammaConv.lean`](Papers/arxiv_2609_22952/BFRYGeneralizedGammaConv.lean) | Section 4 & Table 3 Rows 3–5 (`genBFRYGGC`, `BFRYGGC`, `halfgenBFRYGGC`), sliding window convolution $\tau_\alpha \star \mathbb{1}_{[0, 1]}$, Bessel GGC laws, and formal disproofs/repairs for local discrepancies (Notes 4–5) |

---

## Formalization Notes

All five local discrepancies in `arXiv:2609.22952` are formally proved false as written and
replaced by sharp verified statements in `Papers.arxiv_2609_22952` (detailed below):

1. **Proposition 6 (`eq:freeBFRYDensityST`) & Table 1/2 Row 12 ($z \neq 1$)**: Missing additive
   pole term $(1 - z^{-1/\alpha})/((1 - \alpha)(1 + (1 - z^{-1/\alpha})s))$ in the Stieltjes
   transform for $z \neq 1$ (disproved by `bfryIntervalLaw_stieltjes_ne_paper`,
   `bfryIntervalLaw_stieltjes_half_two_one_contra`; repaired by `stieltjes_bfryIntervalLaw_of_ne` /
   `_of_eq`, with $z = 1$ Row 13 confirmed in `stieltjes_bfryIntervalLaw_one`).
2. **Proposition 4 (`eq:stableRatioPowerST`) & Table 1/2 Row 10**: Analytic continuation differs
   from the true Stieltjes integral by $((1 - \alpha)(s - z^{-1/\alpha}))^{-1}$ for $z s^\alpha \neq 1$
   (`bfryRatioPowerLaw_stieltjes_sub_paper`, `bfryRatioPowerLaw_stieltjes_ne_paper`; repaired by
   `stieltjes_bfryRatioPowerLaw_of_ne` / `_of_eq`).
3. **Table 1/2 Row 10 Mittag-Leffler ratio exponent**: $(M_{1-\alpha;z}/M_{1-\alpha})^{-1/\alpha}$
   yields scale $z^{-1}$ when $z \neq 1$ (`mlRatio_neg_rpow_eq_bfryRatioPowerLaw_inv`,
   `bfryRatioPowerLaw_ne_mlRatio_neg_rpow`); the sharp exponent matching $(S_{1-\alpha;z}/S_{1-\alpha})^{-\beta}$
   is $+1/\alpha$ (`bfryRatioPowerLaw_eq_mlRatio_pos_rpow`).
4. **Table 3 header (`L981`)**: Prints $\beta = \alpha/(1 - \alpha)$ instead of $\beta = (1 - \alpha)/\alpha$
   (`table3_beta_header_ne`, `bfryThorinDensity_ne_header_beta`; repaired in Rows 3–4 via
   `bfryThorinDensity_eq_beta_rep`, `stieltjes_bfryThorinDensity`).
5. **Section 4 BFRY GGC density displays (`L1044`, `L1059`)**: Omits the leading factor $\alpha$
   from $\rho_\alpha(x) = \alpha x^{-\alpha}/\Gamma(1-\alpha)$, giving total mass $\alpha^{-1} \neq 1$
   (`bfryGGCDensity_ne_paper_omitted_alpha`, `integral_bfryGGCDensity_paper_omitted_alpha_ne_one`;
   repaired by `bfryGGCDensity_eq_rpow`, `integral_bfryGGCDensity_eq_one`, `isGGC_bfryGGCLaw`).

During the formalization of Nomvelo Karabo Sibisi and Sibusiso Sibisi, *Representation-free
Densities of Ratios and Powers of Stable Variables* (`arXiv:2609.22952`, source file
`Stable_rv_Products_2026.tex`), five local statement discrepancies
were identified under the paper's standing assumptions ($0 < \alpha < 1$, $z > 0$, $s > 0$). Each
is formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers.arxiv_2609_22952`, and every affected claim and downstream result is formally proved in
its repaired form.

---

### 1. Stieltjes transform of the BFRY interval law ($z \neq 1$)

- **Compiled source location**: Proposition 6 (`prop:freeBFRYDensity`, `eq:freeBFRYDensityST`,
  `Stable_rv_Products_2026.tex:1248-1251`), Table 1 Row 12 (`free:stableRatioPower[0,1]`,
  `Stable_rv_Products_2026.tex:685`), Table 2 Row 12 (`simple:stableRatioPower[0,1]`,
  `Stable_rv_Products_2026.tex:797`); see also the typo `1 - s^\alpha` for `1 - z s^\alpha` in
  `proof:freeBFRYDensity` (`Stable_rv_Products_2026.tex:1265`).
- **Discrepancy**: For $U = \bigl(1 + (S_{1-\alpha;z}/S_{1-\alpha})^{-\beta}\bigr)^{-1}$ with
  $\beta = (1 - \alpha)/\alpha$, the paper states
  $$\mathbb{E}\!\left[\frac{1}{s + U}\right] = \frac{1}{\beta}\,\frac{z(1 + s)^{\alpha - 1} -
  s^{\alpha - 1}}{s^\alpha - z(1 + s)^\alpha}.$$
  The derivation in `proof:freeBFRYDensity` (`Stable_rv_Products_2026.tex:1264-1277`) substitutes
  the analytic-continuation formula from Proposition 4 (`eq:stableRatioPowerST`) and
  $\int_0^\infty \Pr(t)\,dt \overset{\text{ac}}{=} -1$ without accounting for the simple pole at
  $t = z^{-1/\alpha}$ (or the extra residue contribution when integrating over $t \in (0, \infty)$).
  When $z = 1$ (Table 1/2 Row 13), the discrepancy term vanishes identically, whereas for every
  $0 < \alpha < 1$, $z > 0$ with $z \neq 1$, and $s > 0$, the literal formula disagrees with the
  true Stieltjes transform (and even becomes negative at $\alpha = 1/2$, $z = 2$, $s = 1$, where
  the integrand $(1 + u)^{-1}$ is strictly positive on $(0, 1)$).
- **Formal disproofs**:
  - `Papers.arxiv_2609_22952.bfryIntervalLaw_stieltjes_ne_paper`: proves
    $\mathbb{E}[(s + U)^{-1}] \neq \beta^{-1}(z(1+s)^{\alpha-1} - s^{\alpha-1})/(s^\alpha -
    z(1+s)^\alpha)$ for all $0 < \alpha < 1$, $z > 0$ ($z \neq 1$), $s > 0$.
  - `Papers.arxiv_2609_22952.bfryIntervalLaw_stieltjes_half_two_one_contra`: proves at
    $\alpha = 1/2$, $z = 2$, $s = 1$ that $0 < \mathbb{E}[(1 + U)^{-1}]$ while the paper's
    right-hand side is strictly negative.
- **Sharp repair**:
  - `Papers.arxiv_2609_22952.stieltjes_bfryIntervalLaw_of_ne`: for $z(1+s)^\alpha \neq s^\alpha$,
    $$\mathbb{E}\!\left[\frac{1}{s + U}\right] = \frac{1}{\beta}\,\frac{z(1 + s)^{\alpha - 1} -
    s^{\alpha - 1}}{s^\alpha - z(1 + s)^\alpha} + \frac{1 - z^{-1/\alpha}}{(1 - \alpha)\bigl(1 +
    (1 - z^{-1/\alpha})s\bigr)}.$$
  - `Papers.arxiv_2609_22952.stieltjes_bfryIntervalLaw_of_eq`: at the removable singularity
    $z(1 + s)^\alpha = s^\alpha$, $\mathbb{E}[(s + U)^{-1}] = (2s + 1)/(2s(s + 1))$.
  - `Papers.arxiv_2609_22952.stieltjes_bfryIntervalLaw_one` and
    `Papers.arxiv_2609_22952.stieltjes_bfryIntervalDensity_one`: confirms Row 13 ($z = 1$)
    unconditionally for all $0 < \alpha < 1$, $s > 0$.

---

### 2. Stieltjes transform vs. analytic continuation in Proposition 4

- **Compiled source location**: Proposition 4 (`prop:stableRatioPowerDensity`,
  `eq:stableRatioPowerST`, `Stable_rv_Products_2026.tex:1094-1097`), Table 1 Row 10
  (`free:stableRatioPower3`, `Stable_rv_Products_2026.tex:652`), Table 2 Row 10
  (`simple:stableRatioPower3`, `Stable_rv_Products_2026.tex:775`).
- **Discrepancy**: For $T = (S_{1-\alpha;z}/S_{1-\alpha})^{-\beta}$ ($\beta = (1-\alpha)/\alpha$),
  the paper equates $\mathbb{E}[1/(s+T)]$ via $\overset{\text{ac}}{=}$ to
  $\frac{1}{\beta}\frac{z s^{\alpha - 1}}{1 - z s^\alpha}$ and notes in Remark
  `rem:analyticContinuation` (`Stable_rv_Products_2026.tex:705-713`) that this expression is an
  analytic continuation rather than an actual Stieltjes transform. Evaluated literally for $s > 0$,
  it differs everywhere from the actual integral $\int_0^\infty (s+t)^{-1} \Pr(T \equiv t)\,dt$
  by the pole term $\bigl((1 - \alpha)(s - z^{-1/\alpha})\bigr)^{-1}$ when $z s^\alpha \neq 1$.
- **Formal disproofs**:
  - `Papers.arxiv_2609_22952.bfryRatioPowerLaw_stieltjes_sub_paper`: proves the exact difference
    equals $\bigl((1 - \alpha)(s - z^{-1/\alpha})\bigr)^{-1}$ whenever $z s^\alpha \neq 1$.
  - `Papers.arxiv_2609_22952.bfryRatioPowerLaw_stieltjes_ne_paper`: proves strict inequality for
    all $0 < \alpha < 1$, $z > 0$, $s > 0$.
- **Sharp repair**:
  - `Papers.arxiv_2609_22952.stieltjes_bfryRatioPowerLaw_of_ne`,
    `Papers.arxiv_2609_22952.stieltjes_bfryRatioPowerDensity_of_ne`: exact Stieltjes transform for
    $z s^\alpha \neq 1$.
  - `Papers.arxiv_2609_22952.stieltjes_bfryRatioPowerLaw_of_eq`,
    `Papers.arxiv_2609_22952.stieltjes_bfryRatioPowerLaw_of_eq_inv` (and density forms): exact
    removable-singularity value $z^{1/\alpha}/2 = (2s)^{-1}$ at $z s^\alpha = 1$.

---

### 3. Exponent sign on $(M_{1-\alpha;z} / M_{1-\alpha})$ in Row 10

- **Compiled source location**: Table 1 Row 10 (`free:stableRatioPower3`,
  `Stable_rv_Products_2026.tex:648`), Table 2 Row 10 (`simple:stableRatioPower3`,
  `Stable_rv_Products_2026.tex:772`).
- **Discrepancy**: Row 10 writes
  $(S_{1-\alpha;z}/S_{1-\alpha})^{-\beta} \equiv (M_{1-\alpha;z}/M_{1-\alpha})^{-1/\alpha}$ for
  $\beta = (1 - \alpha)/\alpha$. Since $M_{1-\alpha;z} = S_{1-\alpha;z}^{-(1-\alpha)}$, raising
  $(M_{1-\alpha;z}/M_{1-\alpha})$ to the negative power $-1/\alpha$ yields
  $(S_{1-\alpha;z}/S_{1-\alpha})^{+\beta}$, whose law has scale parameter $z^{-1}$ rather than
  $z$. The two laws disagree whenever $z \neq 1$.
- **Formal disproofs**:
  - `Papers.arxiv_2609_22952.mlRatio_neg_rpow_eq_bfryRatioPowerLaw_inv`: proves the paper's
    $-1/\alpha$ expression has law `bfryRatioPowerLaw α z⁻¹`.
  - `Papers.arxiv_2609_22952.bfryRatioPowerLaw_ne_mlRatio_neg_rpow`: proves the two laws differ
    for all $0 < \alpha < 1$ and $z > 0$ with $z \neq 1$.
  - `Papers.arxiv_2609_22952.bfryRatioPower_stieltjes_half_two_one`: concrete witness at
    $\alpha = 1/2$, $z = 2$, $s = 1$, where the Stieltjes transforms are $2/3$ and $1/3$.
- **Sharp repair**:
  - `Papers.arxiv_2609_22952.bfryRatioPowerLaw_eq_mlRatio_pos_rpow`: proves
    $(M_{1-\alpha;z}/M_{1-\alpha})^{+1/\alpha} \stackrel{d}{=}$ `bfryRatioPowerLaw α z` for all
    $0 < \alpha < 1$ and $z > 0$.

---

### 4. Parameter $\beta$ in Table 3 header

- **Compiled source location**: Table 3 (`table:GGCCD`, parameter row,
  `Stable_rv_Products_2026.tex:981`).
- **Discrepancy**: Line 981 prints $\beta = \alpha/(1 - \alpha)$, inverting $\beta = (1 - \alpha)/\alpha$
  used throughout Tables 1–2 (`Stable_rv_Products_2026.tex:635, 760`), Proposition 4 (`L1089`),
  Proposition 6 (`L1241`), and Rows 3–4 of Table 3 itself (`L990, L994, L1004, L1008`, where
  $\mu / \beta = \alpha$ at $\mu = 1 - \alpha$).
- **Formal disproofs**:
  - `Papers.arxiv_2609_22952.table3_beta_header_ne`: proves $\alpha/(1-\alpha) \neq (1-\alpha)/\alpha$
    for all $0 < \alpha < 1$ with $\alpha \neq 1/2$.
  - `Papers.arxiv_2609_22952.bfryThorinDensity_ne_header_beta`: proves that substituting
    $\beta = \alpha/(1 - \alpha)$ into Table 3 Row 3 (`L990`) changes the density at every
    $u \in (0, 1)$ whenever $\alpha \neq 1/2$ and $\mu > 0$.
- **Sharp repair**:
  - `Papers.arxiv_2609_22952.bfryThorinDensity_eq_beta_rep`,
    `Papers.arxiv_2609_22952.stieltjes_bfryThorinDensity`, and
    `Papers.arxiv_2609_22952.bfryThorinDensity_one_sub_eq`: formalizes Table 3 Rows 3–4 with
    $\beta = (1 - \alpha)/\alpha$, matching the Laplace exponent $((1+s)^\alpha - s^\alpha)^{\mu/(1-\alpha)}$
    (`Papers.arxiv_2609_22952.laplace_genBFRYLaw`).

---

### 5. Missing factor $\alpha$ in Section 4 BFRY GGC density displays

- **Compiled source location**: Section 4 prose and display equation (`sec:GGC`,
  `Stable_rv_Products_2026.tex:1044, 1059`).
- **Discrepancy**: While Table 3 Row 4 (`Stable_rv_Products_2026.tex:998`) correctly writes the
  BFRY GGC density as $\rho_\alpha(x)\frac{1}{x}(1 - e^{-x})$ with
  $\rho_\alpha(x) = \frac{\alpha}{\Gamma(1 - \alpha)} x^{-\alpha}$ (`L976`), lines 1044 and 1059
  write $x^{-\alpha - 1}(1 - e^{-x})/\Gamma(1 - \alpha) \equiv \rho_\alpha(x)(1 - e^{-x})/x$,
  dropping the leading factor $\alpha$. The expression without $\alpha$ integrates to $\alpha^{-1} \neq 1$
  on $(0, \infty)$ rather than forming a probability density.
- **Formal disproofs**:
  - `Papers.arxiv_2609_22952.bfryGGCDensity_ne_paper_omitted_alpha`: proves the omitted-$\alpha$
    formula disagrees pointwise with `bfryGGCDensity α x` for all $x > 0$ and $\alpha < 1$.
  - `Papers.arxiv_2609_22952.integral_bfryGGCDensity_paper_omitted_alpha_ne_one`: proves its
    integral over $(0, \infty)$ equals $\alpha^{-1} \neq 1$ for every $0 < \alpha < 1$.
- **Sharp repair**:
  - `Papers.arxiv_2609_22952.bfryGGCDensity_eq_rpow`,
    `Papers.arxiv_2609_22952.integral_bfryGGCDensity_eq_one`, and
    `Papers.arxiv_2609_22952.laplace_bfryGGCDensity`: restores the factor $\alpha$, proving unit
    total mass, the Laplace transform $(1 + s)^\alpha - s^\alpha$, and GGC membership
    (`Papers.arxiv_2609_22952.isGGC_bfryGGCLaw`).

# On the Pre-Schwarzian Norm Estimate of Special Close-to-Convex Harmonic Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sushil Pandit**, *"On the pre-Schwarzian norm estimate of special close-to-convex harmonic mappings"*, `arXiv:2606.19022v1` (2026-06-17), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and minor proof-level typographical notes observed while formalizing Sushil Pandit, *"On the pre-Schwarzian norm estimate of special close-to-convex harmonic mappings"*, `arXiv:2606.19022v1` (`8th.tex`). Every item affecting a theorem statement is accompanied by a compiling counterexample on canonical unit-disk harmonic mappings satisfying all standing assumptions of the paper, together with a machine-checked proof of the sharp amended statement.

---

### 1. Theorem 2.3 (`8th.tex` lines 328–357, `arXiv:2606.19022v1`)

#### Source statement (`8th.tex` lines 328–332)
> Let $f = h + \overline{g} \in \mathcal{H}$ be a harmonic mapping of the form (1.2). Then
> $$\frac{1}{(1 + |z|)^{2(1 - c)}} \le |h'(z)| \le \frac{1}{(1 - |z|)^{2(1 - c)}} \quad\text{and}\quad 0 \le |g'(z)| \le \frac{1}{1 - |z|^{2(1 - c)}}.$$

#### Discrepancies and proof comparison
1. **Omitted subscript $c$ in the class hypothesis (`line 329`)**: Line 326 introduces the subsection as *"growth and distortion theorems for harmonic mappings in the class $\mathcal{H}_c$"*, and line 336 of the proof immediately uses $\mathrm{Re}(1 + z h''(z)/h'(z)) > c$, i.e., $f \in \mathcal{H}_c$ (`-1/2 \le c \le 0`). Writing $f \in \mathcal{H}$ without the subscript $c$ leaves $c$ unbound and does not hold across general $f \in \mathcal{H}$ (for example, $f(z) = ((1 - z)^{-4} - 1)/4 \in \mathcal{H}$ satisfies $|h'(1/2)| = 32 > 8 \ge (1 - 1/2)^{-2(1 - c)}$ for all $c \in [-1/2, 0]$; see `Papers.arxiv_2606_19022.counterexample_general_harmonic_analytic_distortion`).
2. **Dropped parentheses in the upper bound on $|g'(z)|$ (`lines 331 and 357`)**: In the proof, line 354 derives
   $$|g'(z)| \le \frac{|z| + \alpha}{1 + \alpha |z|} \frac{1}{(1 - |z|)^{2(1 - c)}},$$
   and line 356 notes that this right-hand side approaches $\frac{1}{(1 - |z|)^{2(1 - c)}}$ as $\alpha \to 1^-$ (confirmed also by the sharpness calculation $g'(z) \to \frac{1}{(1 - z)^{2(1 - c)}}$ in line 364). In lines 331 and 357, the parentheses around $1 - |z|$ were inadvertently dropped, printing $\frac{1}{1 - |z|^{2(1 - c)}}$ instead of $\frac{1}{(1 - |z|)^{2(1 - c)}}$. For every $c \in [-1/2, 0]$, the mapping $f \in \mathcal{H}_c$ with $h = h_c$ and dilatation $\omega(z) = z$ satisfies at $z = 1/2$:
   $$|g'(1/2)| = \frac{1}{2} \cdot \frac{1}{(1 - 1/2)^{2(1 - c)}} = 2^{1 - 2c} \ge 2 > \frac{4}{3} \ge \frac{1}{1 - (1/2)^{2(1 - c)}}.$$
3. **Lower Schwarz–Pick modulus bound in Eq. (2.7) (lines 350 and 354)**: For the extremal Möbius dilatation $\omega_\alpha(z) = \frac{z + \alpha}{1 + \alpha z}$, one has $\frac{||z| - \alpha|}{1 - \alpha |z|} \le |\omega_\alpha(z)|$ on $\mathbb{D}$ (`Papers.arxiv_2606_19022.norm_extremalDistortionDilatation_bounds`). For an arbitrary holomorphic self-map $\omega : \mathbb{D} \to \mathbb{D}$ with $|\omega(0)| = \alpha$, the pseudo-hyperbolic Schwarz–Pick inequality yields the lower bound $\max\left(0, \frac{\alpha - |z|}{1 - \alpha |z|}\right) \le |\omega(z)|$, which vanishes once $|z| \ge \alpha$ (for example, $\omega \equiv 0$ has $\alpha = 0$ and $|\omega(1/2)| = 0 < 1/2$; see `Papers.arxiv_2606_19022.counterexample_unclamped_dilatation_lower_bound`).

#### Lean counterexamples and amended statements (`Papers/arxiv_2606_19022/DistortionGrowth.lean`)
- **Counterexamples**:
  - `Papers.arxiv_2606_19022.counterexample_unparenthesized_coanalytic_distortion` (counterexample to $|g'(z)| \le \frac{1}{1 - |z|^{2(1 - c)}}$ on $\mathcal{H}_c$ for every $c \in [-1/2, 0]$).
  - `Papers.arxiv_2606_19022.counterexample_general_harmonic_analytic_distortion` (shows $f \in \mathcal{H}_c$ is required in place of $f \in \mathcal{H}$).
  - `Papers.arxiv_2606_19022.counterexample_unclamped_dilatation_lower_bound` (illustrates clamping at $0$ in Eq. (2.7) when $|z| > |\omega(0)|$).
- **Amended sharp theorems**:
  - `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.distortion_bounds` (proves $(1 + |z|)^{-2(1 - c)} \le |h'(z)| \le (1 - |z|)^{-2(1 - c)}$, the clamped $\alpha$-dependent bounds on $|g'(z)|$, and $0 \le |g'(z)| < (1 - |z|)^{-2(1 - c)}$).
  - `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_le` and `Papers.arxiv_2606_19022.sSup_norm_deriv_coanalyticPart_eq` (prove $|g'(z)| \le (1 - |z|)^{-2(1 - c)}$ and $\sup_{f \in \mathcal{H}_c} |g'(z)| = (1 - |z|)^{-2(1 - c)}$ at every $z \in \mathbb{D}$).

---

### 2. Theorem 2.4 (`8th.tex` lines 377–408, `arXiv:2606.19022v1`)

#### Source statement (`8th.tex` lines 377–386)
> Let $f \in \mathcal{H}_c$ be a sense preserving harmonic mapping with dilatation $\omega = g'/h'$. Then for $|z| = r$ the sharp inequalities
> $$|g(z)| \le \begin{cases} \dfrac{1 - (1 - r)^{2c - 1}}{\alpha(2c - 1)} + \left(\alpha - \dfrac{1}{\alpha}\right)\dfrac{{}_2F_1(1, 2c - 1; 2c; \gamma) - (1 - r)^{2c - 1}\,{}_2F_1(1, 2c - 1; 2c; \gamma(1 - r))}{(1 + \alpha)(2c - 1)}, & \text{when } |\omega(0)| = \alpha \neq 0, \\[6pt] \dfrac{1 - (1 - r)^{2c - 1}}{2c - 1} - \dfrac{1 - (1 - r)^{2c - 1}}{2c}, & \text{when } \omega(0) = 0 \end{cases}$$
> hold [where $\gamma = \frac{\alpha}{1 + \alpha}$ from line 397].

#### Discrepancies and boundary-parameter analysis
1. **Exponent typographical slip in the $\omega(0) = 0$ closed form (`lines 383 and 403`)**: Integrating $\int_0^r t(1 - t)^{-2(1 - c)}\,dt = \int_0^r \bigl((1 - t)^{2c - 2} - (1 - t)^{2c - 1}\bigr)\,dt$ for $c \neq 0$ yields
   $$\frac{1 - (1 - r)^{2c - 1}}{2c - 1} - \frac{1 - (1 - r)^{2c}}{2c},$$
   with exponent $2c$ (rather than $2c - 1$) in the second numerator. With $2c - 1$ repeated in both numerators, the printed expression simplifies to
   $$\frac{1 - (1 - r)^{2c - 1}}{(2c - 1)(2c)},$$
   which is strictly negative for all $c \in [-1/2, 0)$ and $r \in (0, 1)$ because $2c - 1 < 0$, $2c < 0$, and $(1 - r)^{2c - 1} > 1$, contradicting $0 \le |g(z)|$.
2. **Logarithmic degeneration at the endpoints $c = 0$ and $c = -1/2$ of $[-1/2, 0]$**:
   - At $c = 0$, the denominator factor $2c$ vanishes (and in ${}_2F_1(1, -1; 0; z)$ the rising factorial $(0)_n$ vanishes for all $n \ge 1$); the radial integral $\int_0^r \frac{\alpha + t}{1 + \alpha t}(1 - t)^{-2}\,dt$ acquires a $\log(1 - r)$ (and $\log(1 + \alpha r)$) term (for $\alpha = 0$, $\int_0^r t(1 - t)^{-2}\,dt = \frac{r}{1 - r} + \log(1 - r)$).
   - At $c = -1/2$ with $\alpha \neq 0$, the lower parameter of ${}_2F_1(1, -2; -1; z)$ is $2c = -1$, so the Pochhammer denominator $(2c)_n = (-1)_n$ in Eq. (2.8) vanishes for every $n \ge 2$, and $\int_0^r \frac{\alpha + t}{1 + \alpha t}(1 - t)^{-3}\,dt$ likewise evaluates in elementary rational + logarithmic terms.
   - Across the entire parameter range $c \in [-1/2, 0]$ and $\alpha = |\omega_f(0)| \in [0, 1)$, the sharp integral bound from lines 394 and 402,
     $$|g(z)| \le \int_0^r \frac{\alpha + t}{1 + \alpha t} \frac{1}{(1 - t)^{2(1 - c)}}\,dt,$$
     holds uniformly and is attained at $z = r$ by $h_c$ with $\omega_\alpha(z) = \frac{z + \alpha}{1 + \alpha z}$.

#### Lean counterexamples and amended statements (`Papers/arxiv_2606_19022/DistortionGrowth.lean`)
- **Counterexamples and boundary witnesses**:
  - `Papers.arxiv_2606_19022.counterexample_printed_growth_dilatation_zero` (proves that for every $c \in [-1/2, 0)$ and every $r \in (0, 1)$, $f = \mathrm{extremalDistortionHarmonic}\,c\,0 \in \mathcal{H}_c$ satisfies $\omega_f(0) = 0$ and $\frac{1 - (1 - r)^{2c - 1}}{2c - 1} - \frac{1 - (1 - r)^{2c - 1}}{2c} < 0 \le |g(r)|$).
  - `Papers.arxiv_2606_19022.exp_sub_norm_coanalyticPart_extremalDistortionHarmonic_zero` and `Papers.arxiv_2606_19022.three_tenths_lt_norm_coanalyticPart_extremalDistortionHarmonic_zero_half` (exact logarithmic evaluation at $c = 0, \alpha = 0$).
  - `Papers.arxiv_2606_19022.ascPochhammer_two_mul_neg_half_eq_zero` (confirms $(2c)_n = 0$ for all $n \ge 2$ at $c = -1/2$).
- **Amended sharp theorems**:
  - `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_integral` and `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_ofReal` (master sharp integral bound and radial attainment for all $c \in [-1/2, 0]$ and $\alpha \in [0, 1)$).
  - `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric_of_eq` and `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_eq_hypergeometric` (exact Gauss hypergeometric closed form and attainment for $c \in (-1/2, 0)$ and $\omega_f(0) \neq 0$).
  - `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_of_dilatation_zero` and `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_zero_eq` (repaired algebraic closed form $\frac{1 - (1 - r)^{2c - 1}}{2c - 1} - \frac{1 - (1 - r)^{2c}}{2c}$ and attainment for $\omega_f(0) = 0$ and $c \in [-1/2, 0)$).

---

### 3. Minor Proof-Step Notes (Statement Unaffected)

- **Theorem 2.1 sharpness limit (`8th.tex` lines 299–300, `arXiv:2606.19022v1`)**: In the sharpness proof of Theorem 2.1, after showing that the stationary-point value $M(r_0)$ tends to $4(1 - c) + 1$ as $d \to 1^-$, lines 299–300 write $L_d = 4(1 - c) + 1$ and $\|P_{f_d}\| = 4(1 - c) + 1$ at fixed $d$. For any single fixed $d \in (0, 1)$, $\|P_{f_d}\| < 4(1 - c) + 1$ (for instance, at $c = 0, d = 1/2$, `Papers.arxiv_2606_19022.sSup_radialWeight_le_nine_halves_at_half` and `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_extremal_zero_half_lt_five` show $L_{1/2} \le 9/2 < 5$ and $\|P_{f_{0, 1/2}}\| < 5$), while taking the supremum over $d \in (0, 1)$ yields $\sup_{d \in (0, 1)} \|P_{f_{c,d}}\| = 4(1 - c) + 1$ (`Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_extremalFamily`), confirming the theorem statement as written.
- **Theorem 2.2 (`8th.tex` line 314, and line 319 inequality direction)**: Line 314 writes $h(z) = \frac{(1 - z)^{2c - 1}}{1 - 2c}$ without the $-1$ numerator shift required for $h(0) = 0$ in Eq. (1.2) (cf. lines 268, 283, 359, and 406), and line 319 writes $\le$ where restricting the supremum from $\mathbb{D}$ to $(0, 1)$ gives $\ge$; since $h'(z) = (1 - z)^{2c - 2}$ is unchanged by subtracting $\frac{1}{1 - 2c}$ and restricting to $(0, 1)$ bounds $\beta_f$ from below by $+\infty$, the theorem statement holds as written (`Papers.arxiv_2606_19022.exists_isSpecialCloseToConvexHarmonic_not_isHarmonicBloch`).
- **Theorem 2.4 proof left-hand side (`8th.tex` lines 390, 393, and 401)**: Line 390 writes $|h'(z)| = (1 - r)^{-2(1 - c)}$ for $\le$, and lines 393 and 401 write $|g'(z)| \le \int_0^r \dots$ on the left-hand side where $|g(z)|$ is being bounded via $g(z) = \int_0^z \omega(\zeta)h'(\zeta)\,d\zeta$.

## Source & Attribution

- **Title**: *On the pre-Schwarzian norm estimate of special close-to-convex harmonic mappings*
- **Author**: Sushil Pandit (Department of Mathematics, Government Engineering College Palamu, Lesliganj, India)
- **Copyright**: Copyright © 2026 Sushil Pandit (retained under Creative Commons Attribution 4.0 International)
- **Source**: [https://arxiv.org/abs/2606.19022](https://arxiv.org/abs/2606.19022) (formalized version: `arXiv:2606.19022v1`, 2026-06-17; primary MSC 2010: `30C55`, `30C45`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided as-is and as-available, without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2606_19022.lean` and `Papers/arxiv_2606_19022/*.lean`) and companion markdown files (`README.md`) are an AI-generated formalization adapted from `arXiv:2606.19022v1`, translating the mathematical definitions, theorems, sharpness constructions, and proofs into machine-checked Lean 4 code and recording minor statement discrepancies with repaired formulations in `## Formalization Notes`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, sharpness results, and growth/distortion estimates in `arXiv:2606.19022v1` (`8th.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven assumptions:

1. **Planar Harmonic Mappings, Bloch Weight, and Pre-Schwarzian Norm (Section 1 & Section 2 Background)**:
   - Sense-preserving normalized planar harmonic mappings $\mathcal{H}$ (`Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic`) on the open unit disk $\mathbb{D} = B(0, 1) \subset \mathbb{C}$, canonical holomorphic decomposition $f = h + \overline{g}$ normalized by $g(0) = 0$ (`Papers.arxiv_2606_19022.analyticPart`, `Papers.arxiv_2606_19022.coanalyticPart`), univalent subclass $\mathcal{S}_{\mathcal{H}}$ (`Papers.arxiv_2606_19022.IsUnivalentHarmonic`), and second complex dilatation $\omega_f = g' / h'$ (`Papers.arxiv_2606_19022.harmonicDilatation`).
   - Harmonic Bloch weight $(1 - |z|^2)(|h'(z)| + |g'(z)|)$, boundedness predicate, class, and seminorm $\beta_f$ (`Papers.arxiv_2606_19022.harmonicBlochWeight`, `Papers.arxiv_2606_19022.IsHarmonicBloch`, `Papers.arxiv_2606_19022.diskHarmonicBlochSeminorm`).
   - Analytic (`Papers.arxiv_2606_19022.analyticPreSchwarzian`), Kanas–Klimek-Smęt (`Papers.arxiv_2606_19022.kanasPreSchwarzian`), and Hernández–Martín (`Papers.arxiv_2606_19022.harmonicPreSchwarzian`) pre-Schwarzian derivatives and norms (`Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm`), including the Wirtinger log-Jacobian identity $\partial_z(\log J_f) = P_f$ (`Papers.arxiv_2606_19022.planarWirtingerDeriv_log_complexJacobian`).
   - The special close-to-convex harmonic class $\mathcal{H}_c$ (`-1/2 \le c \le 0`, `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic`) whose analytic part belongs to $\mathcal{A}_c = \{\phi \in \mathcal{A} : \mathrm{Re}(1 + z\phi''(z)/\phi'(z)) > c\}$ (`Complex.IsConvexOfOrder c`), primitive realization from $(h, \omega)$ (`Papers.arxiv_2606_19022.harmonicFromDilatation`), and the extremal analytic part $h_c(z) = \frac{(1 - z)^{2c - 1} - 1}{1 - 2c}$ (`Papers.arxiv_2606_19022.extremalAnalyticPart`) together with its $c = 0$ half-plane image $\{w \in \mathbb{C} : \mathrm{Re}\,w > -1/2\}$ (`Papers.arxiv_2606_19022.image_div_one_sub_ball`).
2. **Sharp Pre-Schwarzian Norm Estimate, Convex Corollary, and Non-Bloch Witness (Section 2)**:
   - **Subordination bound (Eq. (2.1), in the proof of Theorem 2.1)**: for $h \in \mathcal{A}_c$, $1 + z h''/h' \prec \frac{1 + (1 - 2c)z}{1 - z}$ and $|z h''(z)/h'(z)| \le \frac{2|z|(1 - c)}{1 - |z|}$ (`Papers.arxiv_2606_19022.IsConvexOfOrder.norm_mul_analyticPreSchwarzian_le`).
   - **Theorem 2.1**: for every $f \in \mathcal{H}_c$ (`-1/2 \le c \le 0`), $\|P_f\| \le 4(1 - c) + 1$ (`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.harmonicPreSchwarzianNorm_le`), with sharpness $\sup_{d \in (0, 1)} \|P_{f_{c,d}}\| = \sup_{f \in \mathcal{H}_c} \|P_f\| = 4(1 - c) + 1$ established via the Möbius-dilatation family $\omega_d(z) = (z - d)/(1 - dz)$ (`Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_extremalFamily`, `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_specialCloseToConvex`).
   - **Corollary 2.1 (lines 302–307)**: equivalence between geometric image convexity on $\mathcal{S}$ and Study's analytic criterion (`Papers.arxiv_2606_19022.isConvexAnalytic_iff_isSchlicht_and_convex_image`), yielding the sharp bound $\|P_f\| \le 5$ whenever $f \in \mathcal{H}$ has convex univalent analytic part (`Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm_le_five_of_convex_analyticPart`, `Papers.arxiv_2606_19022.sSup_harmonicPreSchwarzianNorm_convex_analyticPart`).
   - **Theorem 2.2 (lines 310–323)**: for every $c \in [-1/2, 0]$, there exists $f \in \mathcal{H}_c$ that is not harmonic Bloch (`Papers.arxiv_2606_19022.exists_isSpecialCloseToConvexHarmonic_not_isHarmonicBloch`).
3. **Distortion and Co-Analytic Growth Theorems (Section 2)**:
   - **Theorem 2.3**: sharp analytic derivative bounds $(1 + |z|)^{-2(1 - c)} \le |h'(z)| \le (1 - |z|)^{-2(1 - c)}$ (Eq. (2.6)), finite Schwarz–Pick dilatation bounds (Eq. (2.7)), $\alpha$-dependent co-analytic derivative bounds, and the repaired sharp co-analytic bound $0 \le |g'(z)| \le (1 - |z|)^{-2(1 - c)}$ (`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.distortion_bounds`, `Papers.arxiv_2606_19022.sSup_norm_deriv_coanalyticPart_eq`).
   - **Theorem 2.4**: master sharp integral growth bound $|g(z)| \le \int_0^{|z|} \frac{\alpha + t}{1 + \alpha t} (1 - t)^{-2(1 - c)}\,dt$ valid for all $c \in [-1/2, 0]$ and $\alpha = |\omega_f(0)| \in [0, 1)$ with radial attainment (`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_integral`, `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_ofReal`), Gauss hypergeometric closed form in terms of ${}_2F_1(1, 2c - 1; 2c; \cdot)$ for $c \in (-1/2, 0)$ and $\omega_f(0) \neq 0$ (`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric_of_eq`), and repaired algebraic closed form $\frac{1 - (1 - r)^{2c - 1}}{2c - 1} - \frac{1 - (1 - r)^{2c}}{2c}$ for $\omega_f(0) = 0$ and $c \in [-1/2, 0)$ (`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_of_dilatation_zero`).

See `## Formalization Notes` for a detailed account of the statement discrepancies noted during formalization and their machine-checked counterexamples and repairs.

## Module Layout

| Source Section (`8th.tex`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.5)) & Section 2 background | `Papers/arxiv_2606_19022/Defs.lean` | Classes $\mathcal{H}$, $\mathcal{S}_{\mathcal{H}}$, and $\mathcal{H}_c$; canonical analytic/co-analytic parts; dilatation $\omega_f$; harmonic Bloch class and seminorm; pre-Schwarzian derivative $P_f = \partial_z(\log J_f)$ and norm $\|P_f\|$; primitive constructor and extremal analytic part $h_c$. |
| Section 2, lines 256–324 (Eq. (2.1), Theorem 2.1, Corollary 2.1, Theorem 2.2) | `Papers/arxiv_2606_19022/PreSchwarzianNorm.lean` | Subordination and pre-Schwarzian bound on $\mathcal{A}_c$; sharp bound $\|P_f\| \le 4(1 - c) + 1$ on $\mathcal{H}_c$ and supremum attainment; Study's convexity equivalence and Corollary 2.1 ($\|P_f\| \le 5$); explicit non-harmonic-Bloch witness in $\mathcal{H}_c$. |
| Section 2, lines 326–409 (Theorem 2.3, Eqs. (2.6)–(2.8), Theorem 2.4) | `Papers/arxiv_2606_19022/DistortionGrowth.lean` | Sharp derivative distortion bounds on $\mathcal{A}_c$ and $\mathcal{H}_c$; finite Schwarz–Pick modulus bounds; master integral, Gauss hypergeometric ${}_2F_1$, and algebraic co-analytic growth bounds; radial sharpness and counterexample witnesses. |
| Paper umbrella | `Papers/arxiv_2606_19022.lean` | Public re-export of all paper modules. |

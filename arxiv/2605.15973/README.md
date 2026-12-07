# On the Rate of Convergence to Steady State in a Linear Chromatography Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the rate of convergence to steady state in a linear chromatography
model* (`arXiv:2605.15973v1`) by Joaquín Menacho, Marta Pellicer, and J. Solà-Morales. All
definitions, lemmas, propositions, theorems, remarks, and repaired formalization notes counterexamples in
`Papers/arxiv-2605.15973/` and the supporting positive-operator resolvent module
`PaperLib/Analysis/Normed/KreinRutman/ResolventPositivity.lean` are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records eight localized typographical discrepancies encountered in the compiled TeX
source `MenachoPellicerSolaM_submission.tex` of `arXiv:2605.15973v1` (*On the rate of convergence
to steady state in a linear chromatography model*, by Joaquín Menacho, Marta Pellicer, and
J. Solà-Morales). None of these affect the main qualitative or quantitative conclusions of the
paper (including Theorem 1.2). For each item, the Lean formalization proves both a public
counterexample theorem to the literal printed formula on genuine carriers satisfying the paper's
standing and local assumptions and the sharp amended identity or asymptotic statement under
standard Lean axioms. Joint non-vacuity of the standing physical and port-dissipativity assumptions
is witnessed by `Papers.arxiv_2605_15973.caseStudy_complete_program` in
`Papers/arxiv-2605.15973/SteadyState.lean`.

---

### 1. Omitted `1/2` Factor on Port-Boundary Terms in Eq. (2.4) (Lemma 2.2(i))

- **Source location**: Section 2, Lemma 2.2, Eq. (2.4)
  (`MenachoPellicerSolaM_submission.tex:347-351`, `arXiv:2605.15973v1`).
- **Printed formula**:
  $$\operatorname{Re}\langle A(c, q)^T, (c, q)^T\rangle_X
    = -R \int_{-2}^2 \lvert P c - q\rvert^2 \, dx
      - (v_1 - v_2)\lvert c(-1)\rvert^2
      - (v_3 - v_4)\lvert c(1)\rvert^2
      - (v_1 - v_4)\lvert c(-2^+)\rvert\lvert c(2^-)\rvert
      - (v_3 - v_2)\lvert c(0^-)\rvert\lvert c(0^+)\rvert \le 0.$$
- **Note**: On line 344, integrating $-v_i c_x \bar{c}$ by parts on each zone yields
  $\frac{1}{2}\sum_{i=1}^4 v_i(-\lvert c(x_{i+1}^-)\rvert^2 + \lvert c(x_i^+)\rvert^2) - \int_{-2}^2 R\lvert P c - q\rvert^2\,dx$.
  Substituting the port jump conditions Eq. (1.8) preserves the factor $1/2$ in front of all
  four boundary terms, whereas lines 349–351 omit that factor $1/2$ (doubling the port boundary
  contribution relative to the bulk integral).
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_dEdt_missing_half_ne`
  (`Papers/arxiv-2605.15973/Energy.lean`).
- **Amended formal theorems**:
  `Papers.arxiv_2605_15973.re_inner_tmbOperatorComplex_self` and
  `Papers.arxiv_2605_15973.inner_tmbOperatorReal_self`
  (`Papers/arxiv-2605.15973/Energy.lean`), restoring the factor `1 / 2` on the four port-jump
  terms. Because `1 / 2 > 0`, the sign of every port term and all dissipativity conclusions are
  unchanged.

---

### 2. Omitted Factor `R` in Equal-Velocity Energy Dissipation Rate (Section 6)

- **Source location**: Section 6, opening paragraph
  (`MenachoPellicerSolaM_submission.tex:1065`, `arXiv:2605.15973v1`).
- **Printed formula**:
  $$\frac{d}{dt} E(t) = -\int_{-2}^2 \lvert P c - q\rvert^2 \, dx \le 0.$$
- **Note**: Specializing Eq. (2.4) to $v_1 = v_2 = v_3 = v_4 = v > 0$ annihilates the
  four port terms and leaves $\frac{d}{dt} E(t) = -R \int_{-2}^2 \lvert P c - q\rvert^2 \, dx$;
  the positive factor $R$ is omitted on line 1065 whenever $R \ne 1$ and $P c \ne q$.
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_equalVel_dEdt_missing_R_ne`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).
- **Amended formal theorem**:
  `Papers.arxiv_2605_15973.re_inner_tmbOperatorComplex_self_equalVelocity`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).

---

### 3. Sign Placement on `±` and Degenerate `P = 1` Sign in Eqs. (6.3)–(6.4)

- **Source location**: Section 6, Eqs. (6.3)–(6.4)
  (`MenachoPellicerSolaM_submission.tex:1107-1115`, `arXiv:2605.15973v1`).
- **Note**: In Eq. (6.2) (`MenachoPellicerSolaM_submission.tex:1101`),
  $$\lambda_k^\pm = -\frac{1}{2}\Bigl(R(P^2+1) + \frac{\pi k}{2}(v-1)\,i\Bigr)
    \pm \frac{1}{2}\sqrt{X(k) + i Y(k)},$$
  the $\pm$ sign multiplies only $\frac{1}{2}(U(k) + i V(k)) = \frac{1}{2}\sqrt{X(k) + i Y(k)}$.
  In Eq. (6.3), the printed imaginary part writes
  $\pm\bigl(-\frac{\pi k}{4}(v-1) + \frac{V(k)}{2}\bigr)$, which flips the drift term
  $-\frac{\pi k}{4}(v-1)$ on the $\lambda_k^-$ branch. In addition, Eq. (6.4) defines
  $V(k) = \operatorname{sign}(Y(k))\sqrt{\frac{-X(k)+\sqrt{X(k)^2+Y(k)^2}}{2}}$; at $P = 1$ one has
  $Y(k) = 0$ and $X(k) < 0$ for large $\lvert k\rvert$, where the standard convention
  $\operatorname{sign}(0) = 0$ makes $U(k) = V(k) = 0$ instead of $\sqrt{X(k) + i 0} = i\sqrt{-X(k)}$.
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_lamReIm_ne`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).
- **Amended formal theorems**:
  `Papers.arxiv_2605_15973.lambdaPlus_re`, `Papers.arxiv_2605_15973.lambdaPlus_im`,
  `Papers.arxiv_2605_15973.lambdaMinus_re`, and `Papers.arxiv_2605_15973.lambdaMinus_im`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`), keeping $-\frac{\pi k}{4}(v-1)$ outside
  $\pm \frac{V(k)}{2}$ and using the non-vanishing sign convention (`1` when $0 \le Y(k)$, `-1`
  when $Y(k) < 0$) matching `Complex.sqrt`.

---

### 4. Overlapping `P ≥ 1` and `P ≤ 1` Regimes at `P = 1` in Lemma 6.3

- **Source location**: Section 6, Lemma 6.3
  (`MenachoPellicerSolaM_submission.tex:1126-1194`, `arXiv:2605.15973v1`).
- **Note**: Lemma 6.3 writes weak inequalities `if P ≥ 1` and `if P ≤ 1` in the two-branch
  asymptotic formulas for $\lambda_k^+$ and $\lambda_k^-$. At $P = 1$ with $v \ne 1$, the two
  leading imaginary slopes $\frac{\pi}{2} k$ and $-\frac{\pi v}{2} k$ differ by
  $\frac{\pi(v+1)}{2} k$ (rather than $O(k^{-1})$), and because $Y(k) \equiv 0$ at $P = 1$, the
  sign of $k$ determines which of $\lambda_k^\pm$ tracks $+i\frac{\pi}{2}\lvert k\rvert$ vs.
  $-i\frac{\pi v}{2}\lvert k\rvert$ (note that the commented author draft on lines 1310–1357 uses
  strict `P > 1` and `P < 1`).
- **Formal refutation of literal overlap**:
  `Papers.arxiv_2605_15973.exists_printed_lemma63_P_eq_one_conflict`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).
- **Amended formal theorems**:
  `Papers.arxiv_2605_15973.lambdaPlus_asymp_of_gt_one`,
  `Papers.arxiv_2605_15973.lambdaPlus_asymp_of_lt_one`,
  `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_gt_one`,
  `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_lt_one`, and the dedicated $P = 1$ formulas
  `Papers.arxiv_2605_15973.lambdaPlus_P_eq_one_re`,
  `Papers.arxiv_2605_15973.lambdaPlus_P_eq_one_im`,
  `Papers.arxiv_2605_15973.lambdaMinus_P_eq_one_re`, and
  `Papers.arxiv_2605_15973.lambdaMinus_P_eq_one_im`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).

---

### 5. Missing Factor `v` in `Im(λ_k^-)` for `P > 1` in Lemma 6.3

- **Source location**: Section 6, Lemma 6.3
  (`MenachoPellicerSolaM_submission.tex:1171`, `arXiv:2605.15973v1`).
- **Printed formula**: In the first branch of $\lambda_k^-$ (`P > 1`), the leading imaginary term
  is printed as $i\bigl(-\frac{\pi}{2} k + \frac{2 R^2 P^2}{\pi(v+1)}\frac{1}{k}\bigr)$.
- **Note**: By the trace identity $\lambda_k^+ + \lambda_k^- = -R(P^2 + 1) - i\frac{\pi(v-1)}{2} k$,
  since $\operatorname{Im}(\lambda_k^+) = \frac{\pi}{2} k - \frac{2 R^2 P^2}{\pi(v+1)}\frac{1}{k} + O(k^{-3})$
  for $P > 1$, the companion branch satisfies
  $\operatorname{Im}(\lambda_k^-) = -\frac{\pi v}{2} k + \frac{2 R^2 P^2}{\pi(v+1)}\frac{1}{k} + O(k^{-3})$
  (consistent with Proposition 6.4(3) on lines 1226–1230, which states slope $-\frac{\pi v}{2}$).
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_lemma63_lambdaMinus_im_conflict`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).
- **Amended formal theorem**:
  `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_gt_one`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSpectrum.lean`).

---

### 6. Extra Factor `2` Under the Radical in Eq. (6.6) (Proof of Proposition 6.4)

- **Source location**: Section 6, proof of Proposition 6.4, Eq. (6.6)
  (`MenachoPellicerSolaM_submission.tex:1278-1280`, `arXiv:2605.15973v1`).
- **Printed formula**: Solving $\operatorname{Im}(\lambda_k^\pm) = 0$ for $k \ne 0$ ($v \ne 1$) is
  written as
  $$k = \pm\frac{2 R}{\pi (v - 1)}\sqrt{\frac{2\bigl(P^2 v^2 - (P^4 + 1)v + P^2\bigr)}{v}}.$$
- **Note**: Simplifying the polynomial equation on line 1275 (or equivalently eliminating a
  purely real root $r = -R(v - P^2)/(v - 1)$ between the real and imaginary parts of the quadratic
  dispersion equation) yields
  $$k^2 = \frac{4 R^2 \bigl(P^2 v^2 - (P^4 + 1)v + P^2\bigr)}{\pi^2 (v - 1)^2 v},$$
  i.e., $k = \pm\frac{2 R}{\pi (v - 1)}\sqrt{\frac{P^2 v^2 - (P^4 + 1)v + P^2}{v}}$ without the
  extra factor $2$ inside the square root. The qualitative threshold conditions $v \notin [1/P^2, P^2]$
  ($P > 1$) and $v \notin [P^2, 1/P^2]$ ($P < 1$) in Proposition 6.4(4) depend only on the sign of
  $P^2 v^2 - (P^4 + 1)v + P^2$ and are unaffected.
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_prop64_threshold_ne`
  (`Papers/arxiv-2605.15973/EqualVelocitiesProperties.lean`).
- **Amended formal theorem**:
  `Papers.arxiv_2605_15973.im_lambda_eq_zero_iff`
  (`Papers/arxiv-2605.15973/EqualVelocitiesProperties.lean`).

---

### 7. Extra `sign(λ)` Factor on the `|λ|⁻¹` Term of `b_i(λ)` as `λ → -∞` (Appendix B)

- **Source location**: Appendix B (`MenachoPellicerSolaM_submission.tex:1821`,
  `arXiv:2605.15973v1`).
- **Printed formula**:
  $$b_i(\lambda) = \frac{v_i + 1}{2 v_i}\lvert\lambda\rvert
    + \frac{R(v_i + P^2)}{2 v_i}\operatorname{sign}(\lambda)
    - \frac{P^2 R^2}{v_i + 1}\operatorname{sign}(\lambda)\lvert\lambda\rvert^{-1}
    + O(\lvert\lambda\rvert^{-2}).$$
- **Note**: Since $b_i(\lambda) = \sqrt{\phi_{a_i}(\lambda)^2 - R^2 P^2 / v_i} > 0$ for large
  $\lvert\lambda\rvert$ with $\phi_{a_i}(\lambda) = \frac{v_i + 1}{2 v_i}\lambda + \frac{R(v_i + P^2)}{2 v_i}$,
  the expansion $\sqrt{S^2 - C} = \lvert S\rvert - \frac{C}{2\lvert S\rvert} + O(\lvert S\rvert^{-2})$
  makes the $\lvert\lambda\rvert^{-1}$ correction strictly negative ($-\frac{P^2 R^2}{v_i + 1}\lvert\lambda\rvert^{-1}$)
  for **both** $\lambda \to +\infty$ and $\lambda \to -\infty$. Including $\operatorname{sign}(\lambda)$
  on the $\lvert\lambda\rvert^{-1}$ term flips its sign for $\lambda \to -\infty$, leaving an
  $O(\lvert\lambda\rvert^{-1})$ error rather than $O(\lvert\lambda\rvert^{-2})$.
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_appendixB_bi_atBot_not_isBigOOne`
  (`Papers/arxiv-2605.15973/ZoneAsymptotics.lean`).
- **Amended formal theorems**:
  `Papers.arxiv_2605_15973.zoneRealB_expansion_isBigOOne_atTop` and
  `Papers.arxiv_2605_15973.zoneRealB_expansion_isBigOOne_atBot`
  (`Papers/arxiv-2605.15973/ZoneAsymptotics.lean`).

---

### 8. Plus Sign Instead of Minus Sign in Entry `(1, 2)` of Mass-Transfer Matrix Exponential (Appendix C)

- **Source location**: Appendix C (`MenachoPellicerSolaM_submission.tex:1956`,
  `arXiv:2605.15973v1`).
- **Printed formula**: Entry `(1, 2)` of $\exp(\Delta t \, M_{\mathrm{mt}})$ for
  $M_{\mathrm{mt}} = \begin{pmatrix} -R P^2 & R P \\ R P & -R \end{pmatrix}$ is printed as
  $\frac{1}{P^2 + 1} P\bigl(1 + e^{-R(P^2+1)\Delta t}\bigr)$.
- **Note**: At $\Delta t = 0$, the matrix exponential must equal the identity matrix $I_2$,
  whereas $\frac{P}{P^2 + 1}(1 + e^0) = \frac{2P}{P^2 + 1} \ne 0$ for $P > 0$; the off-diagonal
  entries of $\exp(\Delta t \, M_{\mathrm{mt}})$ both equal
  $\frac{P}{P^2 + 1}\bigl(1 - e^{-R(P^2+1)\Delta t}\bigr)$ (as printed in entry `(2, 1)` on line
  1957).
- **Formal refutation of literal expression**:
  `Papers.arxiv_2605_15973.exists_printed_massTransfer_entry_ne`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSemigroup.lean`).
- **Amended formal theorem**:
  `Papers.arxiv_2605_15973.exp_smul_massTransferMatrix`
  (`Papers/arxiv-2605.15973/EqualVelocitiesSemigroup.lean`).

---

### 9. Branch-Cut Behavior at `P = 1` in Remark 6.1 and Proposition 6.4(3)

- **Source location**: Section 6, Remark 6.1 (`MenachoPellicerSolaM_submission.tex:1117-1119`) and
  Proposition 6.4(3) (`MenachoPellicerSolaM_submission.tex:1226-1230`, `arXiv:2605.15973v1`).
- **Note on Remark 6.1 (`P ≠ 1` restriction)**: Remark 6.1 states that $\lambda_k^\pm$ and
  $\lambda_{-k}^\pm$ are complex conjugates of each other for all $k \in \mathbb{Z} \setminus \{0\}$.
  When $P \ne 1$ (or when $P = 1$ and $\lvert k\rvert < 4 R / (\pi (v + 1))$), the discriminant
  $X(k) + i Y(k)$ lies off the negative real branch cut $(-\infty, 0]$, so
  $\sqrt{X(-k) + i Y(-k)} = \overline{\sqrt{X(k) + i Y(k)}}$ and $\lambda_{-k}^\pm = \overline{\lambda_k^\pm}$.
  When $P = 1$ and $\lvert k\rvert \ge 4 R / (\pi (v + 1))$, however, $Y(k) = 0$ and $X(k) \le 0$
  lies on the branch cut of the principal square root $\sqrt{X(k) + i 0} = +i\sqrt{-X(k)}$, so
  $\lambda_{-k}^+ = \overline{\lambda_k^-}$ rather than $\overline{\lambda_k^+}$.
- **Note on Proposition 6.4(3) (`P = 1`, `k → -∞` branch swap)**: At $P = 1$, because
  `Complex.sqrt` remains in the upper half-plane ($+i\sqrt{-X(k)}$) for both $k > 0$ and $k < 0$,
  as $k \to +\infty$ one has $\operatorname{Im}(\lambda_k^+) \sim +\frac{\pi}{2} k \to +\infty$
  and $\operatorname{Im}(\lambda_k^-) \sim -\frac{\pi v}{2} k \to -\infty$ monotonically
  (`Papers.arxiv_2605_15973.im_lambda_tendsto_and_mono_P_eq_one_atTop`), whereas as
  $k \to -\infty$ the two branches swap asymptotic slopes ($\operatorname{Im}(\lambda_k^+) \sim -\frac{\pi v}{2} k \to +\infty$
  and $\operatorname{Im}(\lambda_k^-) \sim +\frac{\pi}{2} k \to -\infty$). For this reason,
  `im_lambda_tendsto_and_mono_P_eq_one_atTop` restricts to `k → +∞`.

## Source & Attribution

- **Title**: *On the rate of convergence to steady state in a linear chromatography model*
- **Author(s)**: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
- **Copyright**: Copyright © 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15973 (`arXiv:2605.15973`, `arXiv:2605.15973v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Complete analytical coverage**: Every theorem, proposition, lemma, definition, analytical
  remark, and appendix derivation in `MenachoPellicerSolaM_submission.tex` (Sections 1–7 and
  Appendices A–C) is formalized and proved under standard Lean axioms.
- **Open asymptotic-profile conjecture (Eq. (1.12))**: The large-time profile statement
  `e^{tA} w = ⟨w, u₀*⟩_X e^{t λ₀} u₀ + o(e^{t λ₀})` (`MenachoPellicerSolaM_submission.tex:281-289`),
  explicitly left open as a conjecture by the authors, is formalized as the predicate
  `Papers.arxiv_2605_15973.TendstoDominantProfile` in `MainTheorem.lean`, together with its
  equivalence to the Landau `o(e^{t λ₀})` formulation (`tendstoDominantProfile_iff_isLittleO`),
  linearity, and validity along `span{u₀} ⊕ {z | ⟨z, u₀*⟩ = 0 ∧ e^{-t λ₀} e^{tA} z → 0}`.
- **Empirical MATLAB plots**: Graphical illustrations generated numerically in MATLAB (Figures 1–8)
  are not formal mathematical claims; all underlying analytical objects—including the omeprazole
  enantiomer separation case study (`caseStudyV`, `caseStudyR`, `caseStudyP`, `f₀ = 1` in
  `SteadyState.lean`) and the operator-splitting mass-transfer exponential (`Appendix C` in
  `EqualVelocitiesSemigroup.lean`)—are formalized.
- **Repaired typographical discrepancies**: Eight localized typographical slips in intermediate or
  auxiliary formulas are documented in `## Formalization Notes`, each paired with both a
  public refutation theorem for the literal printed formula and the sharp amended theorem under
  standard Lean axioms.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.Normed.KreinRutman.ResolventPositivity` | General Neumann-series resolvent positivity beyond `gelfandRadius T` and contrapositive spectral-radius lower bounds on ordered Banach spaces. |
| `Papers.arxiv_2605_15973.Basic` | Dimensionless rescaling (Eqs. (1.4)–(1.5)), port-velocity regimes (Eq. (1.6)), `Q₀`, `M₀`, `εp`, `Mp`, case-study parameters, `TMBRealSpace`, `TMBComplexSpace`, `tmbComplexifyEquiv`, `tmbNonnegCone`, `tmbEnergyReal`, `tmbEnergyComplex`, and zone gluing/restriction. |
| `Papers.arxiv_2605_15973.RealOperator` | Piecewise `H¹` spaces, endpoint traces, real domain `tmbDomainReal`, operator `tmbOperatorReal`, density of `D(A)`, and global periodic `H¹(-2, 2)` characterization for `q`. |
| `Papers.arxiv_2605_15973.ComplexOperator` | Complex domain `tmbDomainComplex`, operator `tmbOperatorComplex`, compatibility with `tmbOperatorReal` along `ofRealDomain`, and complex domain density. |
| `Papers.arxiv_2605_15973.Energy` | Integration-by-parts energy identity (`Lemma 2.2(i)`), dissipativity, strict negativity `Re(λ) < 0` (`Proposition 2.7`), and nonpositivity `Re(λ) ≤ 0`. |
| `Papers.arxiv_2605_15973.Resolvent` | Closedness of `A`, closed range and surjectivity of `λ I - A` for `λ > 0`, `m`-dissipativity, and Rellich–Kondrachov compactness of `(λ I - A)⁻¹` (`Lemma 4.1`). |
| `Papers.arxiv_2605_15973.Semigroup` | Lumer–Phillips contraction semigroup `tmbSemigroup`, classical/mild Cauchy-problem well-posedness, energy monotonicity (`Lemma 2.2(ii)`), and positivity of `(s I - A)⁻¹` and `e^{tA}` (`Lemmas 4.2–4.3`). |
| `Papers.arxiv_2605_15973.Characteristic` | Zone spatial matrices `F_i(λ)`, propagators `M_i(λ)` (`fundamentalMatrix`), return matrix `C(λ)`, `det C(λ)` formula, `charDelta`, and Section 3 eigenvalue equivalence (`λ ∈ σ_p(A) ↔ Δ(λ) = 0`). |
| `Papers.arxiv_2605_15973.ZoneTransition` | Closed-form `2 × 2` zone transition formulas for `M_i(λ)` across real discriminant regimes (`Appendix A.1`). |
| `Papers.arxiv_2605_15973.ModalSystem` | Primal `8 × 8` modal eigenfunction system `M(λ) C = 0` (`Appendix A.2`) and determinant relation to `Δ(λ)`. |
| `Papers.arxiv_2605_15973.Adjoint` | Adjoint domain `D(A*)` and operator `A*` (`Section 5`), `⟨A u, w⟩ = ⟨u, A* w⟩`, and adjoint `8 × 8` modal system (`Appendix A.2`). |
| `Papers.arxiv_2605_15973.Sensitivity` | Eigenvalue sensitivity formulas `∂λ/∂v_j`, `∂λ/∂R`, `∂λ/∂P` (`Section 5`) and closed-form exponential product integrals (`Appendix A.3`). |
| `Papers.arxiv_2605_15973.ZoneAsymptotics` | Asymptotic expansions of `d_i(λ)`, `b_i(λ)`, and `M_i(λ)` as `λ → ±∞` (`Appendix B`). |
| `Papers.arxiv_2605_15973.DeltaAsymptotics` | Dominant exponential growth of `Δ(λ)` as `λ → ±∞`, `Δ(λ) → +∞` (`charDeltaReal`), and existence of extremal real zeros of `Δ` (`Appendix B`). |
| `Papers.arxiv_2605_15973.ResolventBound` | Strict positivity `0 < gelfandRadius ((I - A)⁻¹)`, classical `C¹` zone primitives of eigenfunctions, and strict positivity of cone eigenfunctions (`Section 4`). |
| `Papers.arxiv_2605_15973.DominantEigenvalue` | Sharp bound `-M₀ < μ` on cone eigenvalues, `Lemma 4.4` (`ε^p(Q^p) ≤ r_0`), `gelfandRadius ((s I - A)⁻¹) = (s - λ₀)⁻¹`, and Krein–Rutman spectral dominance (`Section 4`). |
| `Papers.arxiv_2605_15973.EqualVelocitiesSpectrum` | Equal-velocity dispersion determinant, exact eigenvalues `λ_k^±`, and `Lemma 6.3` asymptotic expansions (`Section 6`). |
| `Papers.arxiv_2605_15973.EqualVelocitiesProperties` | `Proposition 6.4` conjugate symmetry, vertical asymptotes `-R` and `-R P²`, tail monotonicity, real-eigenvalue criterion, and spectral strip bounds (`Section 6`). |
| `Papers.arxiv_2605_15973.EqualVelocitiesSemigroup` | Global periodic `H¹` domain (`Remark 1.1`), total solute mass conservation, full point-spectrum equivalence, non-compactness of `e^{tA}` (`Remark 6.6`), and mass-transfer step exponential (`Appendix C`). |
| `Papers.arxiv_2605_15973.MainTheorem` | `Theorem 1.2(i)–(iii)` large-time behavior, optimal comparison constant `K`, accompanying remarks, and Conjecture Eq. (1.12) predicate `TendstoDominantProfile`. |
| `Papers.arxiv_2605_15973.SteadyState` | Bijectivity of `A`, existence and uniqueness of inhomogeneous steady states (`f₀` inflow), perturbation decay, and Section 7 omeprazole case study. |

## Source-to-Lean Correspondence

| Source item (`MenachoPellicerSolaM_submission.tex`) | Lean declaration(s) |
|:--- |:--- |
| §1.1 Eqs. (1.1)–(1.5) (lines 145–183): dimensionless reduction | `Papers.arxiv_2605_15973.dimless_pde_iff`, `Papers.arxiv_2605_15973.dimless_port_boundary_iff` |
| §1.1 Eq. (1.6) & line 188: port-velocity regimes & equal-velocity collapse | `Papers.arxiv_2605_15973.IsStrictDissipative`, `Papers.arxiv_2605_15973.IsNonStrictDissipative`, `Papers.arxiv_2605_15973.IsAnyStrictDissipative`, `Papers.arxiv_2605_15973.IsEqualVelocity`, `Papers.arxiv_2605_15973.isEqualVelocity_of_isNonStrictDissipative_of_eq` |
| §1.1 Remark 1.1 (line 200): equal-velocity global `4`-periodic `H¹` domain | `Papers.arxiv_2605_15973.mem_tmbDomainReal_equalVelocity_iff`, `Papers.arxiv_2605_15973.mem_tmbDomainComplex_equalVelocity_iff` |
| §1.1 lines 203–206: inhomogeneous steady state (`f₀`) & perturbation reduction | `Papers.arxiv_2605_15973.IsInhomogeneousSteadyState`, `Papers.arxiv_2605_15973.existsUnique_inhomogeneousSteadyState`, `Papers.arxiv_2605_15973.inhomogeneous_perturbation_decay` |
| §1.2 Theorem 1.2(i) (Eq. (1.10), lines 247–252) & Remark 1.6 (line 272) | `Papers.arxiv_2605_15973.large_time_behavior_part_i`, `Papers.arxiv_2605_15973.exists_dominant_eigenpair` |
| §1.2 Theorem 1.2(ii) (Eq. (1.11), lines 253–258) | `Papers.arxiv_2605_15973.large_time_behavior_part_ii`, `Papers.arxiv_2605_15973.large_time_behavior_part_ii_complex`, `Papers.arxiv_2605_15973.isLeast_optimalDecayConstant` |
| §1.2 Theorem 1.2(iii) (line 259): equal-velocity limit `λ₀ = 0` & bound Eq. (1.11) | `Papers.arxiv_2605_15973.large_time_behavior_part_iii`, `Papers.arxiv_2605_15973.exists_dominant_eigenpair_nonStrict` |
| §1.2 Remarks 1.3–1.5 (lines 263, 266, 269): dominant eigenvalue, rate optimality, pointwise `D(A)` bound | `Papers.arxiv_2605_15973.IsDominantEigenvalue`, `Papers.arxiv_2605_15973.optimal_decay_rate_attained`, `Papers.arxiv_2605_15973.large_time_behavior_pointwise_of_mem_domain` |
| §1.2 Conjecture Eq. (1.12) (lines 281–289): asymptotic dominant profile | `Papers.arxiv_2605_15973.TendstoDominantProfile`, `Papers.arxiv_2605_15973.tendstoDominantProfile_iff_isLittleO`, `Papers.arxiv_2605_15973.tendstoDominantProfile_of_decomp` |
| §2 Eq. (2.1) & Remark 2.1 (line 320): abstract operator `A`, `D(A)`, global `H¹` for `q` | `Papers.arxiv_2605_15973.tmbOperatorReal`, `Papers.arxiv_2605_15973.tmbOperatorComplex`, `Papers.arxiv_2605_15973.mem_qBoundaryReal_iff_global_H1`, `Papers.arxiv_2605_15973.mem_qBoundaryComplex_iff_global_H1` |
| §2 Lemma 2.2: energy dissipation identity & monotonicity | `Papers.arxiv_2605_15973.inner_tmbOperatorReal_self`, `Papers.arxiv_2605_15973.re_inner_tmbOperatorComplex_self`, `Papers.arxiv_2605_15973.derivWithin_tmbEnergyReal_nonpos_of_isClassicalSolution`, `Papers.arxiv_2605_15973.antitoneOn_tmbEnergyReal_of_isClassicalSolution` |
| §2 Proposition 2.4 & Theorem 2.5 (`m`-dissipativity & Lumer–Phillips Cauchy problem, lines 360–375) | `Papers.arxiv_2605_15973.isMDissipative_tmbOperatorReal`, `Papers.arxiv_2605_15973.tmbSemigroup`, `Papers.arxiv_2605_15973.isClassicalSolution_tmbSemigroup`, `Papers.arxiv_2605_15973.eq_tmbSemigroup_of_isClassicalSolution`, `Papers.arxiv_2605_15973.isMildSolution_tmbSemigroup`, `Papers.arxiv_2605_15973.eq_tmbSemigroup_of_isMildSolution` |
| §2 Proposition 2.7: `Re(λ) < 0` under strict port dissipativity | `Papers.arxiv_2605_15973.re_eigenvalue_lt_zero`, `Papers.arxiv_2605_15973.real_eigenvalue_lt_zero`, `Papers.arxiv_2605_15973.re_eigenvalue_le_zero` |
| §3 Eqs. (3.2), (3.5), (3.3), Section 3 text: monodromy & `Δ(λ) = 0` | `Papers.arxiv_2605_15973.returnMatrix`, `Papers.arxiv_2605_15973.det_returnMatrix`, `Papers.arxiv_2605_15973.charDelta`, `Papers.arxiv_2605_15973.hasEigenvalue_iff_charDelta_eq_zero`, `Papers.arxiv_2605_15973.hasRealEigenvalue_iff_charDeltaReal_eq_zero` |
| §4 Lemma 4.1: compactness of `(s I - A)⁻¹` | `Papers.arxiv_2605_15973.isCompactOperator_resolvent_tmbOperatorReal` |
| §4 Lemma 4.2 & Lemma 4.3: resolvent & semigroup positivity | `Papers.arxiv_2605_15973.mapsTo_resolvent_tmbNonnegCone`, `Papers.arxiv_2605_15973.mapsTo_tmbSemigroup_tmbNonnegCone` |
| §4 Lemma 4.4: positive lower bound on `r((I - A)⁻¹)` & Krein–Rutman proof | `Papers.arxiv_2605_15973.gelfandRadius_resolvent_one_pos`, `Papers.arxiv_2605_15973.strict_neg_M₀_lt_cone_eigenvalue`, `Papers.arxiv_2605_15973.εp_lt_gelfandRadius_resolvent_one`, `Papers.arxiv_2605_15973.εp_le_gelfandRadius_resolvent_one`, `Papers.arxiv_2605_15973.cone_eigenfunction_strict_pos` |
| §5 Eqs. (5.1)–(5.2) & Eqs. (5.6)–(5.8): adjoint & sensitivity | `Papers.arxiv_2605_15973.tmbAdjointOperatorComplex`, `Papers.arxiv_2605_15973.inner_tmbOperatorComplex_eq_inner_adjoint`, `Papers.arxiv_2605_15973.hasDerivAt_eigenvalue_velocity`, `Papers.arxiv_2605_15973.hasDerivAt_eigenvalue_R`, `Papers.arxiv_2605_15973.hasDerivAt_eigenvalue_R_factored`, `Papers.arxiv_2605_15973.hasDerivAt_eigenvalue_P` |
| §6 line 1065, Remark 6.2, Eq. (6.2): solute mass & exact eigenvalues `λ_k^±` | `Papers.arxiv_2605_15973.totalSoluteMass_tmbSemigroup_equalVelocity`, `Papers.arxiv_2605_15973.hasEigenvalue_equalVelocity_iff`, `Papers.arxiv_2605_15973.constant_eigenpair_zero_equalVelocity`, `Papers.arxiv_2605_15973.constant_eigenpair_neg_equalVelocity` |
| §6 Lemma 6.3 & Proposition 6.4 | `Papers.arxiv_2605_15973.lambdaPlus_asymp_of_gt_one`, `Papers.arxiv_2605_15973.lambdaPlus_asymp_of_lt_one`, `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_gt_one`, `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_lt_one`, `Papers.arxiv_2605_15973.lambdaPlus_neg_of_ne_one`, `Papers.arxiv_2605_15973.lambdaMinus_neg_of_ne_one`, `Papers.arxiv_2605_15973.re_lambda_bounds`, `Papers.arxiv_2605_15973.re_lambda_chain`, `Papers.arxiv_2605_15973.re_lambdaPlus_antitone_abs`, `Papers.arxiv_2605_15973.re_lambdaMinus_monotone_abs`, `Papers.arxiv_2605_15973.tendsto_re_lambdaPlus_cocompact`, `Papers.arxiv_2605_15973.tendsto_re_lambdaMinus_cocompact`, `Papers.arxiv_2605_15973.im_lambda_tendsto_and_mono_of_gt_one`, `Papers.arxiv_2605_15973.im_lambda_tendsto_and_mono_of_lt_one`, `Papers.arxiv_2605_15973.im_lambda_tendsto_and_mono_P_eq_one_atTop`, `Papers.arxiv_2605_15973.im_lambda_eq_zero_iff` |
| §6 Remark 6.6: non-compactness of `e^{tA}` for every `t ≥ 0` | `Papers.arxiv_2605_15973.not_isCompactOperator_tmbSemigroupComplex_equalVelocity`, `Papers.arxiv_2605_15973.not_isCompactOperator_tmbSemigroup_equalVelocity` |
| §7: omeprazole enantiomer separation case study (`f₀ = 1`) | `Papers.arxiv_2605_15973.caseStudyV`, `Papers.arxiv_2605_15973.caseStudyR`, `Papers.arxiv_2605_15973.caseStudyP`, `Papers.arxiv_2605_15973.caseStudy_complete_program` |
| Appendix A (Sections A.1–A.2): `2 × 2` matrices `M_i(λ)`, `8 × 8` modal systems, sensitivity integrals | `Papers.arxiv_2605_15973.fundamentalMatrixReal_eq_case1`, `Papers.arxiv_2605_15973.fundamentalMatrixReal_eq_case2`, `Papers.arxiv_2605_15973.fundamentalMatrixReal_eq_case3`, `Papers.arxiv_2605_15973.hasEigenvalue_iff_exists_primalModalMatrix_mulVec_eq_zero`, `Papers.arxiv_2605_15973.tmbAdjointOperatorComplex_adjointModalState`, `Papers.arxiv_2605_15973.zoneIntegral_twoMode_mul_star`, `Papers.arxiv_2605_15973.zoneIntegral_deriv_twoMode_mul_star` |
| Appendix B: asymptotics of `M_i(λ)` & `Δ(λ) → +∞` as `λ → ±∞`, extremal real roots | `Papers.arxiv_2605_15973.tendsto_exp_smul_fundamentalMatrixReal_atTop`, `Papers.arxiv_2605_15973.tendsto_exp_smul_fundamentalMatrixReal_atBot`, `Papers.arxiv_2605_15973.tendsto_charDeltaReal_atTop_atTop`, `Papers.arxiv_2605_15973.tendsto_charDeltaReal_atBot_atTop`, `Papers.arxiv_2605_15973.exists_extremal_charDeltaReal_zeros` |
| Appendix C: interphase mass-transfer step matrix exponential | `Papers.arxiv_2605_15973.massTransferMatrix`, `Papers.arxiv_2605_15973.massTransferStepMatrix`, `Papers.arxiv_2605_15973.exp_smul_massTransferMatrix` |

## Repaired Formalization Notes

Full details and exact line citations in `MenachoPellicerSolaM_submission.tex` (`arXiv:2605.15973v1`)
are given in `## Formalization Notes`:

1. Eq. (2.4) (`MenachoPellicerSolaM_submission.tex:347-351`): factor `1/2` on the four port
   boundary terms (`Papers.arxiv_2605_15973.exists_printed_dEdt_missing_half_ne`; repaired in
   `Papers.arxiv_2605_15973.re_inner_tmbOperatorComplex_self`).
2. Section 6 (`MenachoPellicerSolaM_submission.tex:1065`): factor `R` in equal-velocity `dE/dt`
   (`Papers.arxiv_2605_15973.exists_printed_equalVel_dEdt_missing_R_ne`; repaired in
   `Papers.arxiv_2605_15973.re_inner_tmbOperatorComplex_self_equalVelocity`).
3. Eqs. (6.3)–(6.4) (`MenachoPellicerSolaM_submission.tex:1107-1115`):
   placement of `±` on `Im(λ_k^±)` and `P = 1` branch sign
   (`Papers.arxiv_2605_15973.exists_printed_lamReIm_ne`; repaired in
   `Papers.arxiv_2605_15973.lambdaMinus_im`).
4. Lemma 6.3 (`MenachoPellicerSolaM_submission.tex:1126-1194`): strict `P > 1` / `P < 1` separation
   at `P = 1` (`Papers.arxiv_2605_15973.exists_printed_lemma63_P_eq_one_conflict`; repaired in
   `Papers.arxiv_2605_15973.lambdaPlus_P_eq_one_im`).
5. Lemma 6.3 (`MenachoPellicerSolaM_submission.tex:1171`): factor `v` in `Im(λ_k^-)` for `P > 1`
   (`Papers.arxiv_2605_15973.exists_printed_lemma63_lambdaMinus_im_conflict`; repaired in
   `Papers.arxiv_2605_15973.lambdaMinus_asymp_of_gt_one`).
6. Proposition 6.4 proof Eq. (6.6) (`MenachoPellicerSolaM_submission.tex:1278-1280`): extra
   factor `2` under the radical (`Papers.arxiv_2605_15973.exists_printed_prop64_threshold_ne`;
   repaired in `Papers.arxiv_2605_15973.im_lambda_eq_zero_iff`).
7. Appendix B (`MenachoPellicerSolaM_submission.tex:1821`): extra `sign(λ)` factor on the `|λ|⁻¹`
   term of `b_i(λ)` as `λ → -∞`
   (`Papers.arxiv_2605_15973.exists_printed_appendixB_bi_atBot_not_isBigOOne`; repaired in
   `Papers.arxiv_2605_15973.zoneRealB_expansion_isBigOOne_atBot`).
8. Appendix C (`MenachoPellicerSolaM_submission.tex:1956`): minus sign in `(1, 2)` entry of
   `exp(Δt M_mt)` (`Papers.arxiv_2605_15973.exists_printed_massTransfer_entry_ne`; repaired in
   `Papers.arxiv_2605_15973.exp_smul_massTransferMatrix`).

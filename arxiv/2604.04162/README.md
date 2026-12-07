# Formalization of *Laplace measure transitions and ghosts for meromorphic functions* (`arXiv:2604.04162v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of João Fontinha, Jorge Buescu, and Jaouen Ramalho,
*Laplace measure transitions and ghosts for meromorphic functions* (`arXiv:2604.04162v2`),
formalized in `namespace Papers.arxiv_2604_04162` under
[`Papers/arxiv_2604_04162/`](Papers/arxiv_2604_04162/).

## Formalization Notes

This section documents the local mathematical discrepancies identified between the literal text of
`Revised_Laplace_ghosts.tex` (`arXiv:2604.04162v2`,
*Laplace measure transitions and ghosts for meromorphic functions*, by João Fontinha, Jorge Buescu,
and Jaouen Ramalho) and the amended theorems formalized in `Papers.arxiv_2604_04162`.

Each discrepancy below is verified by one or more explicit, genuine-carrier counterexamples proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
[`Errata.lean`](Papers/arxiv_2604_04162/Errata.lean).

---

### 1. Finite-Pole Transition Formula Exponential Factors (`lem:transitionforfinite`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 339–417 (Lemma 3.4 `lem:transitionforfinite`, equation `eq:transitionformula` at L345, equation `eq_finite_transition` at L367, and equation `eq:differentiationofresidues` at L407–415).
- **Note**:
  1. In `Revised_Laplace_ghosts.tex` (L345), equation `eq:transitionformula` prints $e^{i p_n t}$
     with the imaginary unit $i$ in the exponent. We retain `erratum1_missing_I_counterexample` in
     `Errata.lean` as a regression check verifying the necessity of the factor $i$ in the exponent
     (as opposed to $e^{t p_n}$).
  2. Equation `eq:differentiationofresidues` (L407–415) omits the factor $e^{i t p_n}$
     in the final equality at L411–414.
  3. Equation `eq_finite_transition` (L367) expands $1/s$ around $s = i p_n$ by dividing by
     $(i p_n)^{m+1}$, which does not apply when $p_n = 0$.
- **Counterexamples in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum1_missing_I_counterexample`: shows that
    $F(s) = (s - i)^{-1} + (s + i)^{-1}$ forms an `IsAbsContLaplacePair` on $\Omega_{-1,1}$
    satisfying `SatisfiesPLCondition` with simple poles at $\pm i$ and residues $1$, while at
    $t = 1$ we have $f_r(1) - f_l(1) = 2\cos 1 \neq e^1 + e^{-1}$ (confirming the necessity of
    the $i$ factor in `eq:transitionformula`).
  - `Papers.arxiv_2604_04162.erratum1_differentiation_missing_exp_counterexample`: shows that for
    $F(s) = (s - i)^{-1}$ ($p = 1$, $a_1 = 1$) at $u = \pi$,
    $\frac{d}{du} \mathrm{Res}_{s=i}(e^{s u} F(s) / s)\big|_{u=\pi} = e^{i\pi} = -1 \neq 1$.
- **Amended formalization**: [`TransitionFinitePoles.lean`](Papers/arxiv_2604_04162/TransitionFinitePoles.lean) repairs all
  issues using the entire kernel `finitePoleKer t s` (valid uniformly at $s = 0$ and $s \neq 0$) in
  `hasDerivAt_residue_cexp_mul_div_of_laurent` and `lem_transitionforfinite` (together with
  `lem_transitionforfinite_primitive`, `lem_transitionforfinite_ae`, and
  `lem_transitionforfinite_of_continuousAt`).

---

### 2. Periodicity of $\mathrm{sgn}(\sin t)$ and Pointwise Fourier Convergence (`ex:periodic`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 678–744 (Example `ex:periodic`,
  equation `eq:fouriertransition` at L713–718, and L734–741).
- **Note**:
  1. Line 734 describes $f(t) = \operatorname{sgn}(\sin t)$ as "$\pi$-periodic", whereas
     $\operatorname{sgn}(\sin(t + \pi)) = -\operatorname{sgn}(\sin t)$ so its minimal positive
     period is $2\pi$.
  2. Display `eq:fouriertransition` (L713–718) writes the transition identity
     $f_r(t) - f_l(t) = \sum_{n \in \mathbb{Z}} a_n e^{2\pi i n t / T}$ pointwise for bounded
     periodic $f$, which is sensitive to measure-zero modifications of $f$ (line 741 notes that
     $L^1$ Cesàro convergence always holds).
- **Counterexamples in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum2_sgnSin_not_pi_periodic`: proves
    `¬ Function.Periodic sgnSin Real.pi`.
  - `Papers.arxiv_2604_04162.erratum2_bounded_periodic_pointwise_counterexample`: constructs the
    bounded measurable $2\pi$-periodic indicator $f_0 = \mathbf{1}_{2\pi\mathbb{Z}}$, whose
    Laplace transform `periodicLaplace f₀ (2 * π)`, poles/residues, and Fourier coefficients are all
    identically $0$, yet $f_{0,r}(0) - f_{0,l}(0) = 1 \neq 0$.
- **Amended formalization**: [`ExamplesPeriodic.lean`](Papers/arxiv_2604_04162/ExamplesPeriodic.lean) formalizes
  `sgnSin_add_pi` and `periodic_sgnSin` ($2\pi$-periodicity), the $L^1$ Cesàro–Fejér convergence of
  the transition formula (`tendsto_eLpNorm_periodicResidueCesaroMean_sub_transition` and
  `tendsto_eLpNorm_circleCesaroMean_sgnSin`), and pointwise/uniform convergence under absolute
  Fourier summability (`thm_infinitepoles_periodic_primitive`,
  `periodic_ae_eq_residue_tsum_of_summable`,
  `tendstoUniformly_periodic_fourierTransition_of_continuous`).

---

### 3. Stepanoff Almost Periodic Functions Without Discrete Spectrum (`ex:almostperiodic`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 745–787 (Example `ex:almostperiodic`,
  specifically L765).
- **Note**: Line 765 states that *every* Stepanoff almost periodic function $f$ defines a
  meromorphic Laplace pair $(f_l, f_r)$ on $\mathbb{C}$ with simple poles at $s = i\lambda$ for
  $\lambda \in \sigma(f)$. When the Bohr spectrum $\sigma(f)$ has a finite accumulation point, any
  such meromorphic function on $\mathbb{C}$ would have non-isolated singularities.
- **Counterexamples in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum3_no_meromorphic_laplacePair` and
    `Papers.arxiv_2604_04162.erratum3_no_meromorphic_absContLaplacePair`: prove that the
    Stepanoff almost periodic function
    `apAccumExample t = ∑' k : ℕ, 2^{-(k+1)} * exp (i · 2^{-(k+1)} t)`
    (`isStepanoffAlmostPeriodic_apAccumExample`) admits no meromorphic `F : ℂ → ℂ` forming an
    `IsLaplacePair` or `IsAbsContLaplacePair` on $\mathbb{C}$.
- **Amended formalization**: [`ExamplesAlmostPeriodic.lean`](Papers/arxiv_2604_04162/ExamplesAlmostPeriodic.lean) proves the
  unconditional Bochner–Fejér Stepanoff convergence (`exists_bochnerFejer_transition_seq`) and
  half-plane Laplace integrability for all Stepanoff almost periodic functions, proves the
  meromorphic Laplace-pair, analyticity, pole, and residue statements under discrete Bohr spectrum
  and the sharp series-convergence condition
  `Summable (fun lam ↦ ‖bohrFourierCoeff f lam‖ / (1 + |lam|))`
  (`stepanoff_almostPeriodic_laplacePair_of_summable_div`,
  `isAbsContLaplacePair_apLaplaceSeries_of_summable_div`), and also proves the almost-everywhere
  Bohr–Fourier `tsum` transition identity under `Summable (fun lam ↦ ‖bohrFourierCoeff f lam‖)`
  (`repaired_stepanoff_almostPeriodic_laplacePair`).

---

### 4. Gamma Quotient Residue Sign and Real-Parameter Polarity (`ex:gamma`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 790–931 (Example `ex:gamma`,
  L842–844, `eq:confluenttrans` context at L852–858, L868–870, and L872–930).
- **Note**:
  1. Lines 842–844 write
     $\mathrm{Res}(\Gamma(a:b; a+n)) = \frac{(-1)^n}{n!} \frac{\Gamma(a+n)}{\Gamma(b-a-n)}$, and
     lines 852–858 carry the same sign $(-1)^n$ into the jump $f_{n+1}(t) - f_n(t)$. Because
     $\Gamma(a - s)$ expands around $s = a + n$ via $(a - s) + n = -(s - (a + n))$, the residue
     and transition carry an additional minus sign, i.e., $(-1)^{n+1}$.
  2. Lines 872–930 discuss polarity and alternating polarity of $\Gamma(a-s)/\Gamma(b-s)$ and
     $\Gamma(a:b;s)$ when $b - a = m \in \mathbb{Z}_{>0}$ without restricting the standing assumption
     $a, b \in \mathbb{C}$ ($\mathrm{Re}(a), \mathrm{Re}(b) > 0$, L801) to real parameters $a, b \in \mathbb{R}_{>0}$.
- **Counterexamples in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum4_gammaQuotient_residue_sign`: proves at $a = 1$, $b = 3/2$,
    $n = 0$ that $\mathrm{Res}(\Gamma(1:3/2;\cdot), 1) \neq +1 / \sqrt{\pi}$ (its actual value is
    $-1/\sqrt{\pi}$).
  - `Papers.arxiv_2604_04162.erratum4_gammaRightFn_transition_sign`: proves at $a = 1$,
    $b = 3/2$, $n = 0$, $t = 0$ that $f_1(0) - f_0(0) \neq +1/\sqrt{\pi}$.
  - `Papers.arxiv_2604_04162.erratum4_complex_ab_not_isPolar`: proves for $a = 1 + i$,
    $b = 2 + i$ (which satisfy $\mathrm{Re}(a) > 0$, $\mathrm{Re}(b) > 0$, and $b - a = 1$) that
    neither $s \mapsto \Gamma(a-s)/\Gamma(b-s)$ on $\Omega_{-\infty, 1}$ nor `gammaQuotient a b` on
    $\Omega_{0, 1}$ is polar (`¬ IsPolar`), because their restrictions to real points in those
    strips have nonzero imaginary parts.
- **Amended formalization**: `gammaRightCoeff` ([`ExamplesGammaDefs.lean`](Papers/arxiv_2604_04162/ExamplesGammaDefs.lean)),
  `residue_gammaQuotient_add_nat` ([`ExamplesGammaPoles.lean`](Papers/arxiv_2604_04162/ExamplesGammaPoles.lean)), and
  `gammaRight_transition_formula` ([`ExamplesGammaShifted.lean`](Papers/arxiv_2604_04162/ExamplesGammaShifted.lean)) use
  the exact sign $(-1)^{n+1}$; [`ExamplesGamma.lean`](Papers/arxiv_2604_04162/ExamplesGamma.lean) establishes alternating
  polarity (`isPolar_gammaSubQuotient_of_strip`, `ex_gamma_integer_alternating_polarity`) for real
  $a > 0$, as well as non-polarity (`not_isPolar_gammaQuotient_one_three_halves`) on $\Omega_{1, 2}$
  when $a - b \notin \mathbb{Z}$ (L868–870).

---

### 5. Orientation of the Hyperbolic Contour $\gamma_M$ (`lem:ghostconstruction`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 972–1040
  (Lemma 6.2 `lem:ghostconstruction`, equation `eq:cauchyint`, equation `eq:entireghost`, and
  Figure 4 at L980–1002).
- **Note**: Lines 972, 978, and Figure 4 describe and depict $\gamma_M$ as oriented
  **clockwise** (so $D_M$ lies to the right of $\gamma_M$). With clockwise orientation (`ghostCauchyCW`),
  the Cauchy integral produces $-F(s)$ outside $\overline{D_M}$ and $e^{e^{-s^2}} - F(s)$ inside
  $D_M$; the literal piecewise formula `eq:entireghost` (`I` outside $\overline{D_M}$ and
  $e^{e^{-s^2}} + I$ inside $D_M$) requires the **counterclockwise** orientation of $\gamma_M$.
- **Counterexample in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum5_clockwise_cauchy_not_entire`: proves that `ghostCauchyCW 1`
    disagrees with `ghostEntire` outside $\overline{D_1}$, and that no entire function can equal
    `ghostCauchyCW 1` outside $\overline{D_1}$ while equaling `ghostExp + ghostCauchyCW 1` inside
    $D_1$.
- **Amended formalization**: [`GhostConstruction.lean`](Papers/arxiv_2604_04162/GhostConstruction.lean) proves the literal
  entire continuation `ghostEntire` for the counterclockwise integral `ghostCauchyCCW`
  (`ghostEntire_eq_ghostCauchyCCW_of_notMem_closure`,
  `ghostEntire_eq_add_ghostCauchyCCW_of_mem`) alongside the exact sign-flipped identities for the
  clockwise integral `ghostCauchyCW` (`neg_ghostEntire_eq_ghostCauchyCW_of_notMem_closure`,
  `neg_ghostEntire_eq_ghostCauchyCW_sub_of_mem`).

---

### 6. Pointwise vs. Compact-Uniform Vertical $L^2$ Bounds in Harper's Theorem (`thm:Harper`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 1114–1122 (Theorem 6.5 `thm:Harper`,
  equation `eq:l2norm` at L1118–1120 and `eq:fundacalor` at L1120).
- **Note**:
  1. The source theorem states only that for each $0 < |x| < 1$,
     $\int_{-\infty}^{+\infty} |F(x + i y)|^2\,dy < +\infty$ (pointwise finiteness on each vertical
     line). Without uniform $L^2$ boundedness on compact subintervals $[a, b] \subset (-1, 0)$ and
     $[a, b] \subset (0, 1)$ (a standard Hardy-strip hypothesis), an entire function can be vertically
     $L^2$-integrable on every line in $\Omega_{-1, 1}$ yet grow faster than $o(|y|)$ on strips and
     fail to admit a Laplace pair.
  2. For $t > 0$, the Gaussian factor $e^{-t \lambda^2}$ ensures Lebesgue integrability of the
     Fourier integral in `eq:fundacalor`, whereas $f_r - f_l$ need not lie in $L^1(\mathbb{R})$ at
     $t = 0$ (as shown explicitly by `not_integrable_ghostKernel` in Section 7 below). Extending the
     nulltemperature function piecewise as `if t ≤ 0 then 0 else ∫ ...` avoids Mathlib's junk
     `0` convention on non-integrable Bochner integrals at $t = 0$, while `IsNulltemperature`
     proves full $C^\infty$ smoothness and heat-equation gluing across $t = 0$ via the contour
     representation.
- **Counterexample in `Errata.lean`**:
  - `Papers.arxiv_2604_04162.erratum6_harper_pointwise_L2_counterexample`: constructs
    `harperCounterexample s = ghostEntire (s - 1/2 - (2 * π * i) / (s + 2))`, proves it is
    holomorphic on $\Omega_{-1, 1}$ (`differentiableOn_harperCounterexample`) and vertically $L^2$
    integrable on every line $\mathrm{Re}\,s = x \in (-1, 1)$ (`integrable_sq_harperCounterexample`),
    and proves it admits no `IsAbsContLaplacePair` on $(-1, 0, 1)$ (by violating Widder's uniform
    $o(|y|)$ growth along $s_N = (1/2 + 2\pi / N) + i N$).
- **Amended formalization**: [`HarperTheorem.lean`](Papers/arxiv_2604_04162/HarperTheorem.lean) formalizes `thm_Harper`
  under the compact-subinterval uniform vertical $L^2$ boundedness hypothesis on $(-1, 0)$ and
  $(0, 1)$, with the piecewise $t \le 0 \mapsto 0$ totalization guard and $C^\infty$ gluing across
  $t = 0$.

---

### 7. Piecewise $t \le 0 \mapsto 0$ Extension of `ghostHeatSolution` (`thm:moraldahistoria`)

- **Source location**: `Revised_Laplace_ghosts.tex`, lines 1128–1134 (Theorem 6.6
  `thm:moraldahistoria`, equation `eq_heat_solution` at L1131–1133).
- **Note**: Equation `eq_heat_solution` writes the Fourier–Gaussian integral
  $H(x, t) = \int_{-\infty}^{+\infty} e^{-t \lambda^2 + i x \lambda} f(\lambda)\,d\lambda$
  directly on $\mathbb{R} \times [0, +\infty)$. Because `ghostKernel` ($f$) grows super-exponentially
  in the Laplace conjugate sense and is not Lebesgue integrable on $\mathbb{R}$
  (`not_integrable_ghostKernel` in [`HeatEquation.lean`](Papers/arxiv_2604_04162/HeatEquation.lean)), the raw integral at
  $t = 0$ is not Lebesgue integrable (so a bare `∫` in Mathlib would only vanish at $t = 0$ by
  totalization).
- **Formalization treatment**: [`HeatEquation.lean`](Papers/arxiv_2604_04162/HeatEquation.lean) defines
  `ghostHeatSolution x t` piecewise as `0` for `t ≤ 0` and the convergent Fourier–Gaussian integral
  for `t > 0`, and rigorously proves $C^\infty$ smoothness across $t = 0$
  (`contDiff_ghostHeatSolution`) and the Cauchy heat IVP (`isNulltemperature_ghostHeatSolution`) via
  Fubini contour deformation to Chung's rotated integral (`ghostHeatSolution_eq_rotated_contour`).

## Source & Attribution

- **Title**: *Laplace measure transitions and ghosts for meromorphic functions*
- **Author(s)**: João Fontinha, Jorge Buescu, Jaouen Ramalho
- **Copyright**: Copyright © 2026 João Fontinha, Jorge Buescu, Jaouen Ramalho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04162 (`arXiv:2604.04162v2`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every theorem in `Papers.arxiv_2604_04162` (and all imported `PaperLib` and `TauCeti`
  dependencies) is proved under standard Lean axioms with zero `sorry`s and zero conjecture axioms.
- **Repaired local discrepancies**: Local statement discrepancies in
  `Revised_Laplace_ghosts.tex` (`arXiv:2604.04162v2`) are repaired in the corresponding formalized
  theorems, and each literal discrepancy is verified by an explicit genuine-carrier counterexample in
  [`Errata.lean`](Papers/arxiv_2604_04162/Errata.lean). See [Formalization Notes](#formalization-notes) for exact line
  citations, counterexamples, and amended statements.

## Module Map

### Paper Modules (`Papers/arxiv_2604_04162/`)

| Module | Source Scope | Main Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_04162/Defs.lean) | Section 2 (`sec_definitions`) | `verticalStrip`, midpoint normalization invariance, `IsLaplacePair`, `IsAbsContLaplacePair`, `SatisfiesPLCondition`, pole localization on the separatrix and bounded imaginary range |
| [`Polarity.lean`](Papers/arxiv_2604_04162/Polarity.lean) | Section 2 (`def_coco`, `eq_Widder`, L119–134) | `IsCoPositiveDefinite`, `IsCoNegativeDefinite`, `IsPolar`, normalized monotone equivalence, vertical-line positive-semidefiniteness and Bochner measure correspondence |
| [`TransitionHolomorphic.lean`](Papers/arxiv_2604_04162/TransitionHolomorphic.lean) | Section 3 (`lem:prehol`, `thm:hol`, `cor:finitepoles`) | `lem_prehol`, `thm_hol` (uniqueness without separatrix poles), `cor_finitepoles` and `cor_finitepoles_of_separatrix` |
| [`TransitionFinitePoles.lean`](Papers/arxiv_2604_04162/TransitionFinitePoles.lean) | Section 3 (`lem:transitionforfinite`, `eq:transitionformula`) | Entire kernel `finitePoleKer`, higher-order residue formulas, repaired `lem_transitionforfinite` (primitive, a.e., continuity-point, and continuous forms) |
| [`MellinTransform.lean`](Papers/arxiv_2604_04162/MellinTransform.lean) | Section 3 (Remark "The Mellin Transform", L419–427) | `IsMellinMidpointNormalized`, `IsMellinPair`, `IsAbsContMellinPair`, equivalence with Laplace pairs under $x = e^{-t}$, `cor_finitepoles_mellin`, `lem_transitionforfinite_mellin` |
| [`TransitionInfinitePoles.lean`](Papers/arxiv_2604_04162/TransitionInfinitePoles.lean) | Section 4 (`sec_infinite_poles`, `lem:polespart`, `thm:infinitepoles`) | `polePrincipalPart`, `infinitePolesSeries`, `formalInverseTransform`, `lem_polespart`, `thm_infinitepoles` (pointwise and compact-uniform convergence) |
| [`ExamplesZeta.lean`](Papers/arxiv_2604_04162/ExamplesZeta.lean) | Section 5 (`ex_zeta_function`) | `riemannZeta` on $\Omega_{1,\infty}$, $\Omega_{0,1}$, and $\zeta(s)/s$ on $\Omega_{-1,0}$, transition formulas, non-polarity on $\Omega_{0,1}$, and boundary divergence |
| [`ExamplesPeriodic.lean`](Papers/arxiv_2604_04162/ExamplesPeriodic.lean) | Section 5 (`ex:periodic`) | `periodicLaplace`, Fourier residue formula, absolute-summable transition, `sgnSin` ($2\pi$-periodic non-absolutely convergent case), general $L^1$ Cesàro–Fejér convergence |
| [`ExamplesAlmostPeriodic.lean`](Papers/arxiv_2604_04162/ExamplesAlmostPeriodic.lean) | Section 5 (`ex:almostperiodic`) | Stepanoff Bochner–Fejér transition sequence (`exists_bochnerFejer_transition_seq`), half-plane Laplace integrability, sharp discrete-spectrum Laplace-pair theorem (`stepanoff_almostPeriodic_laplacePair_of_summable_div`, `repaired_stepanoff_almostPeriodic_laplacePair`) |
| [`ExamplesGammaDefs.lean`](Papers/arxiv_2604_04162/ExamplesGammaDefs.lean) | Section 5 (`ex:gamma`, L790–834) | `gammaQuotient`, `gammaBaseFn`, `gammaLeftCoeff`, `gammaRightCoeff`, `gammaLeftFn`, `gammaRightFn`, Euler integral and contiguous identities for Kummer's ${}_1F_1$ |
| [`ExamplesGammaBase.lean`](Papers/arxiv_2604_04162/ExamplesGammaBase.lean) | Section 5 (`ex:gamma`, L790–835) | Tail exponential bounds and central-strip bilateral Laplace representation on $\Omega_{0,\mathrm{Re}\,a}$ |
| [`ExamplesGammaPoles.lean`](Papers/arxiv_2604_04162/ExamplesGammaPoles.lean) | Section 5 (`ex:gamma`, L836–846) | Meromorphy, Stirling vertical-strip PL condition, simple poles and residues at $-n$ and $a+n$ |
| [`ExamplesGammaShifted.lean`](Papers/arxiv_2604_04162/ExamplesGammaShifted.lean) | Section 5 (`ex:gamma`, L848–873) | Shifted Laplace representations, `IsAbsContLaplacePair`, and `eq:confluenttrans` transitions |
| [`ExamplesGamma.lean`](Papers/arxiv_2604_04162/ExamplesGamma.lean) | Section 5 (`ex:gamma`, `eq:quot`, Fig. 3, L868–931) | Integer-shift quotient identity, removable singularities at $a + m + \mathbb{N}$, non-polarity witness (`not_isPolar_gammaQuotient_one_three_halves`), and alternating polarity (`ex_gamma_integer_alternating_polarity`) |
| [`GhostContour.lean`](Papers/arxiv_2604_04162/GhostContour.lean) | Section 6 (`sec_ghosts`, `eq:gammaM`, L950–1002) | `IsGhostTransition`, `IsAbsContGhostTransition`, hyperbolic strip `ghostRegion` and contour `ghostContourIntegralCCW`, Leibniz deformation |
| [`GhostConstruction.lean`](Papers/arxiv_2604_04162/GhostConstruction.lean) | Section 6 (`lem:ghostconstruction`, `eq:cauchyint`, `eq:entireghost`, `eq:Ibound`, `eq:condition`) | Counterclockwise/clockwise Cauchy integrals `ghostCauchyCCW` / `ghostCauchyCW`, entire continuation `ghostEntire`, imaginary-axis bound, super-exponential growth |
| [`GhostKernel.lean`](Papers/arxiv_2604_04162/GhostKernel.lean) | Section 6 (`thm:ghost`) | `ghostDiff`, `ghostKernel`, $M$-independence, sub-exponential bounds, $C^\infty$ smoothness and contour derivatives |
| [`GhostEulerMascheroni.lean`](Papers/arxiv_2604_04162/GhostEulerMascheroni.lean) | Section 6 (`thm:ghost`, L1096–1099) | Real double-exponential Euler–Mascheroni integral identity `integral_one_sub_exp_neg_exp_Iic_sub_Ioi` |
| [`GhostLaplace.lean`](Papers/arxiv_2604_04162/GhostLaplace.lean) | Section 6 (`thm:ghost`, L1066–1094) | `ghostLeftFn`, `ghostRightFn`, and Fubini proof of `isAbsContLaplacePair_ghostEntire` on $\mathbb{C}$ |
| [`GhostTransition.lean`](Papers/arxiv_2604_04162/GhostTransition.lean) | Section 6 (`thm:ghost`, L1049–1101) | Evaluation `iteratedDeriv_three_ghostKernel_zero` ($f^{(3)}(0) = \gamma/2$), positive-measure support, and `thm_ghost` |
| [`HeatEquationCore.lean`](Papers/arxiv_2604_04162/HeatEquationCore.lean) | Section 6 (`eq:cauchy`, L1107–1108) | `IsNulltemperature`, complexified heat kernel `heatKernelK`, local heat-family $C^\infty$ gluing across $t = 0$ |
| [`HarperTheorem.lean`](Papers/arxiv_2604_04162/HarperTheorem.lean) | Section 6 (`thm:Harper`, L1114–1122) | `thm_Harper` under uniform $L^2$ bounds on compact subintervals of $(-1, 0)$ and $(0, 1)$ |
| [`HeatEquation.lean`](Papers/arxiv_2604_04162/HeatEquation.lean) | Section 6 (`thm:moraldahistoria`, L1128–1143) | `ghostHeatSolution`, contour rotation to Chung's solution, Fourier non-triviality, and `thm_moraldahistoria` |
| [`Errata.lean`](Papers/arxiv_2604_04162/Errata.lean) | Sections 3–6 | Explicit genuine-carrier counterexamples for all local discrepancies listed in `## Formalization Notes` |

### Reusable Background Modules Used (`PaperLib` & `TauCeti`)

- `PaperLib.Analysis.LaplaceTransform.ExponentialConvex.{Defs,Basic,BilateralStieltjes,BilateralStrip,BilateralVerticalDecay,BilateralInversion}`:
  bilateral Laplace–Stieltjes integrals, midpoint normalization, inversion (`lem:inv`), and vertical-line $o(|y|)$ growth (`lem:order`).
- `PaperLib.Analysis.Complex.HalfPlaneSpace.VerticalHalfStrip`: Phragmén–Lindelöf theorem on
  vertical half-strips (`thm:lindaloffi`).
- `PaperLib.Analysis.Complex.IsolatedSingularity`: isolated singularities and removable-singularity
  classification.
- `PaperLib.Analysis.Fourier.Summability.{Convergence,StepanoffAlmostPeriodic}`: Fejér–Cesàro
  summability on `AddCircle T` and Stepanoff almost periodic Bochner–Fejér approximation.
- `PaperLib.Analysis.SpecialFunctions.{VerticalStirling,Hypergeometric.Kummer}` and
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds`: vertical-strip Gamma asymptotics,
  confluent hypergeometric series, and $\zeta$-bounds.
- `TauCeti.Analysis.Contour.{Residue.Basic,Curve.Rectangle,StarConvex,Winding.Number.Rectangle}`,
  `TauCeti.Analysis.Bochner.BochnerTheorem`, `TauCeti.Topology.EMetricSpace.BoundedVariation`,
  `TauCeti.Analysis.SpecialFunctions.{Gamma.Order,RegularizedHypergeometric}`, and
  `TauCeti.Analysis.Fourier.{Continuous,Inversion,LpSpace}` /
  `TauCeti.Analysis.Distribution.TemperedDistribution.Lp`.

## Source-to-Lean Theorem Correspondence

| Source Label (`Revised_Laplace_ghosts.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| `def_normalized` (L88–94) | `Function.IsMidpointNormalized`, `hasBilateralLaplace_midpointNormalize` | Via `PaperLib` + `Defs.lean` |
| Laplace pair / `rem_polos_na_separatriz` (L97–114) | `IsLaplacePair`, `IsAbsContLaplacePair`, `IsLaplacePair.re_eq_of_isPoleAt` | `Defs.lean` |
| `def_coco` / `eq_Widder` / Bochner remark (L119–134) | `IsCoPositiveDefinite`, `IsCoNegativeDefinite`, `IsPolar`, `IsCoPositiveDefinite.existsUnique_bochnerMeasure_vertical` | `Polarity.lean` |
| `lem:inv`, `lem:order`, `thm:lindaloffi` (L139–174) | `BilateralLaplace.tendsto_inversion_of_pos_of_isMidpointNormalized`, `tendsto_div_im_uniform_of_hasBilateralLaplaceOnStrip`, `PhragmenLindelof.vertical_half_strip_upper`, `PhragmenLindelof.vertical_half_strip_lower` | Imported `PaperLib` prerequisites |
| `def:PL`, `def:containnopoles` (L178–191) | `SatisfiesPLCondition`, `SatisfiesPLCondition.not_isPoleAt_of_abs_im_ge` | `Defs.lean` |
| `lem:prehol`, `thm:hol` (L200–297) | `lem_prehol`, `thm_hol`, `eq_of_isLaplacePair_of_differentiableOn` | `TransitionHolomorphic.lean` |
| `cor:finitepoles` (L299–334) | `cor_finitepoles`, `cor_finitepoles_of_separatrix` | `TransitionHolomorphic.lean` |
| `lem:transitionforfinite` (L339–417) | `lem_transitionforfinite`, `lem_transitionforfinite_ae`, `lem_transitionforfinite_primitive` | Amended signs/factors (`## Formalization Notes` §1) |
| Remark "The Mellin Transform" (L419–427) | `IsMellinPair`, `IsAbsContMellinPair`, `isMellinPair_iff_isLaplacePair`, `isAbsContMellinPair_iff_isAbsContLaplacePair`, `cor_finitepoles_mellin`, `lem_transitionforfinite_mellin` | `MellinTransform.lean` |
| `lem:polespart`, `thm:infinitepoles` (L442–529) | `lem_polespart`, `thm_infinitepoles`, `thm_infinitepoles_eq_integral` | `TransitionInfinitePoles.lean` |
| `ex_zeta_function` (L532–673) | `isCoPositiveDefinite_riemannZeta_right`, `transition_riemannZeta_one`, `not_isPolar_riemannZeta_zero_one`, `isAbsContLaplacePair_riemannZeta_div_id`, `not_exists_isLaplacePair_riemannZeta_zero`, `not_exists_isLaplacePair_riemannZeta_div_id_neg_one` | `ExamplesZeta.lean` |
| `ex:periodic` (L678–744) | `isAbsContLaplacePair_periodicLaplace`, `residue_periodicLaplace_eq_fourierCoeff`, `thm_infinitepoles_periodic_primitive`, `tendsto_eLpNorm_periodicResidueCesaroMean_sub_transition`, `periodic_sgnSin`, `tendsto_eLpNorm_circleCesaroMean_sgnSin` | Repaired `sgnSin` period & pointwise vs $L^1$ convergence (`## Formalization Notes` §2) |
| `ex:almostperiodic` (L745–787) | `exists_bochnerFejer_transition_seq`, `stepanoff_almostPeriodic_laplacePair_of_summable_div`, `repaired_stepanoff_almostPeriodic_laplacePair` | Repaired accumulation condition & sharp series condition (`## Formalization Notes` §3) |
| `ex:gamma` (L790–931) | `hasBilateralLaplaceOnStrip_gammaBaseFn`, `residue_gammaQuotient_neg_nat`, `residue_gammaQuotient_add_nat`, `gammaLeft_transition_formula`, `gammaRight_transition_formula`, `not_isPolar_gammaQuotient_one_three_halves`, `ex_gamma_integer_alternating_polarity` | Repaired $(-1)^{n+1}$ sign & $a, b \in \mathbb{R}_{>0}$ polarity condition (`## Formalization Notes` §4) |
| Ghost Transition Def. (L950–955) | `IsGhostTransition`, `IsAbsContGhostTransition` | `GhostContour.lean` |
| `lem:ghostconstruction` (L1006–1040) | `differentiable_ghostEntire`, `ghostEntire_eq_ghostCauchyCCW_of_notMem_closure`, `ghostEntire_eq_add_ghostCauchyCCW_of_mem`, `tendsto_ghostEntire_growth` | Repaired CCW orientation (`## Formalization Notes` §5) |
| `thm:ghost` (L1049–1101) | `thm_ghost`, `iteratedDeriv_three_ghostKernel_zero`, `measure_ghostRightFn_ne_ghostLeftFn_pos` | `GhostTransition.lean` |
| `thm:Harper` (L1114–1122) | `thm_Harper` | Repaired compact-subinterval uniform $L^2$ condition & piecewise $t \le 0 \mapsto 0$ guard (`## Formalization Notes` §6) |
| `thm:moraldahistoria` (L1128–1143) | `thm_moraldahistoria`, `isNulltemperature_ghostHeatSolution`, `exists_pos_ghostHeatSolution_ne_zero` | Piecewise $t \le 0 \mapsto 0$ totalization guard & $C^\infty$ gluing (`## Formalization Notes` §7) |

## Building

From the repository root:

```bash
lake build
```

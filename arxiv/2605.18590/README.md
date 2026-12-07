# On Starlikeness of $p$-Valent Analytic Functions (`arXiv:2605.18590`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Mamoru Nunokawa and Janusz Sokół,
*"On starlikeness of $p$-valent analytic functions"* (`arXiv:2605.18590`, compiled source
`MN_JS96.tex`, lines 1–854).

All definitions, background lemmas, main theorems, corollaries, remarks, and counterexamples are
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2605_18590`, building on canonical complex-analysis infrastructure from
`Mathlib`, `TauCeti`, and `PaperLib` (`Complex.nunokawa_lemma`, `Complex.IsNormalizedAnalytic`,
`Complex.IsStarlikeOfOrder`, `TauCeti.Contour.argumentPrinciple`,
`TauCeti.exists_differentiableOn_eqOn_exp_comp`, and
`AnalyticAt.exists_openPartialHomeomorph_sub_eq_pow`).

## Scope and Mathematical Fidelity

Every compiled definition, lemma, theorem, corollary, limit proof, and remark in
`MN_JS96.tex` is formalized. Three minor compiled discrepancies were
identified during formalization and are documented with compiling holomorphic counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes):

1. **Lemma 1.3**: stated with $\operatorname{Re}\{p + z f^{(p+1)}(z)/f^{(p)}(z)\} > 0$
   instead of $\operatorname{Re}\{1 + z f^{(p+1)}(z)/f^{(p)}(z)\} > 0$; disproved for $p = 2, k = 1$
   (`lemma_l3_counterexample`) and proved in the repaired form (`nunokawa_tsukuba_lemma1_repaired`).
2. **Theorem 2.6**: omits the positivity assumption $a_s > 0$ used in the proof;
   disproved for complex $a_2$ (`theorem_t5_counterexample`) and proved in both the repaired form
   with $a_s > 0$ (`theorem_t5_repaired`) and the rotation-invariant form for arbitrary
   $a_s \neq 0$ (`theorem_t5_div`).
3. **Remark 3**: contains an arithmetic slip replacing $\frac{\pi(1 + 2\sqrt{3})}{6}$ with
   $\frac{\pi(2 + \sqrt{3})}{6}$; documented by `remark3_typo_strict_lt` and proved in corrected
   form (`remark3_repaired`).

Note also a notational convention in Corollary 2.3: the source text defines
$\mathcal{S}_p^*(\alpha)$ as the strongly starlike class of order $\alpha \in (0, 1]$ (where
$\alpha = 1$ is ordinary $p$-valent starlikeness $\mathcal{S}_1^*(1) = \mathcal{S}^*$), while
Corollary 2.3 writes $\mathcal{S}_p^*(0)$ for ordinary $p$-valent starlikeness (ordinary order $0$).
In Lean this is formalized directly as `IsPStronglyStarlikeOfOrder p 1 f`.

## Module Map

- [Papers/arxiv-2605.18590.lean](Papers/arxiv_2605_18590/): public umbrella exporting all modules.
- [Defs.lean](Papers/arxiv_2605_18590/Defs.lean): operators `jCV` and `jST`, `IsAtMostPValentOn`, `IsPValentOn`,
  `IsAtMostPValent`, `IsPValent`, `IsPNormalizedAnalytic` ($\mathcal{A}_p$) with power-series
  equivalence `isPNormalizedAnalytic_iff_hasSum`, normalized removable-singularity quotients
  `normDerivQuot`, `IsPStronglyStarlikeOfOrder` ($\mathcal{S}_p^*(\alpha)$),
  `IsPStronglyConvexOfOrder` ($\mathcal{C}_p(\alpha)$), bridge to `Complex.IsStarlikeOfOrder`,
  and monomial non-vacuity witnesses.
- [BackgroundLemmas.lean](Papers/arxiv_2605_18590/BackgroundLemmas.lean): principal-branch argument helpers,
  `exists_holomorphic_log_ball`, `exists_first_arg_exit`, Lemma 1.1 (`nunokawa_arg_lemma` for
  all $\gamma > 0$ and `nunokawa_arg_lemma_principal` for $0 < \gamma < 2$), positive-real-part
  propagation `re_normDerivQuot_pos_of_succ` / `re_iteratedDeriv_div_pow_pos_of_re_div_pos`
  (`[Nunokawa87Tsukuba, Lemma 5]`), and Lemma 1.2 (`nunokawa_tsukuba_lemma5`).
- [ValencyCriteria.lean](Papers/arxiv_2605_18590/ValencyCriteria.lean): Ozaki's condition (`ozaki_atMostPValentOn`,
  `ozaki_atMostPValent`, `ozaki_isPValent`) via the Hermite–Genocchi divided-difference formula,
  the Kaplan–Umezawa winding bound (`winding_le_of_tangent_angle_bound`), Nunokawa 1987 Theorem 8
  (`nunokawa_tsukuba_thm8`), $p$-valency from starlikeness (`isPValent_of_re_jST_pos`), and
  repaired Lemma 1.3 (`nunokawa_tsukuba_lemma1_repaired`).
- [ArgSequence.lean](Papers/arxiv_2605_18590/ArgSequence.lean): open-mapping nonvanishing (`ne_zero_of_abs_arg_lt_pi`),
  the differential argument-bound step (`differential_arg_bound_step`), the recursive sequence
  `alphaSeq`, its comparison sequence `xSeq`, the limit `tendsto_alphaSeq_zero` (equation (2.10)),
  the asymptotic existence lemma `exists_sigma_alphaSeq_add_lt_one`, and the Corollary 2.3 root
  `gammaZero`.
- [MainResults.lean](Papers/arxiv_2605_18590/MainResults.lean): Theorem 2.1 (`theorem_t1`, `theorem_t1_normDerivQuot`),
  Corollary 2.2 (`corollary_c1`), Corollary 2.3 (`corollary_c2`), Theorem 2.4 (`theorem_t3`,
  `theorem_t3_normDerivQuot`), Theorem 2.5 (`theorem_t4`), Remarks 1–2 (`theorem_t4_remark1`,
  `theorem_t4_remark2`), and joint non-vacuity witness `mainResults_witness_pow`.
- [MissingCoefficient.lean](Papers/arxiv_2605_18590/MissingCoefficient.lean): rotation-invariant and repaired Theorem 2.6
  (`theorem_t5_div`, `theorem_t5_repaired`), repaired Remark 3 (`remark3_repaired`,
  `remark3_typo_strict_lt`), and compiling counterexamples `lemma_l3_counterexample` and
  `theorem_t5_counterexample`.

## Source & Attribution

- **Title**: *On starlikeness of $p$-valent analytic functions*
- **Author(s)**: Mamoru Nunokawa and Janusz Sokół
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.18590v1 (`arXiv:2605.18590v1`); arXiv math.CV (submitted 2026-05-18)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source
`MN_JS96.tex` (lines 1–854, `arXiv:2605.18590v1`, submitted
2026-05-18) of Mamoru Nunokawa and Janusz Sokół, *"On starlikeness of $p$-valent analytic
functions"*, together with compiling counterexamples and repaired statements in Lean 4.

### 1. Lemma 1.3 (`MN_JS96.tex` lines 149–164)

- **Compiled statement**: For $f \in \mathcal{A}_p$, the lemma assumes
  $$\operatorname{Re}\left\{p + \frac{z f^{(p+1)}(z)}{f^{(p)}(z)}\right\} > 0 \quad (z \in \mathbb{D})$$
  and concludes that $f$ is $p$-valent in $\mathbb{D}$ and that
  $\operatorname{Re}\left\{k + \frac{z f^{(k+1)}(z)}{f^{(k)}(z)}\right\} > 0$ for all
  $k \in \{1, \dots, p - 1\}$ and all $z \in \mathbb{D}$.
- **Discrepancy**: The downward implication fails as stated when $p \ge 2$ because the leading
  constant in the hypothesis is written as $p$ rather than $1$. (Lemma 1.3 is cited from
  `[Nunokawa87Tsukuba, Theorem 1]`, and is not invoked in the proofs of Section 2.)
- **Counterexample (`Papers.arxiv_2605_18590.lemma_l3_counterexample`)**: Take $p = 2$ and
  $$f(z) = \frac{1}{3}\left(\frac{1}{(1 - z)^2} - 1 - 2z\right) = z^2 + \frac{4}{3}z^3 + \cdots \in \mathcal{A}_2.$$
  Then $f''(z) = 2(1 - z)^{-4} \neq 0$ and
  $$2 + \frac{z f'''(z)}{f''(z)} = 2 \cdot \frac{1 + z}{1 - z}$$
  has strictly positive real part on all of $\mathbb{D}$, whereas at
  $z_0 = \frac{4}{5} + \frac{11}{20}i \in \mathbb{D}$ ($\lvert z_0 \rvert^2 = \frac{377}{400} < 1$),
  $f'(z_0) \neq 0$ and
  $$\operatorname{Re}\left\{1 + \frac{z_0 f''(z_0)}{f'(z_0)}\right\} < 0.$$
- **Repair (`Papers.arxiv_2605_18590.nunokawa_tsukuba_lemma1_repaired`)**: Replacing the
  hypothesis constant $p$ with $1$, i.e., assuming
  $\operatorname{Re}\left\{1 + \frac{z f^{(p+1)}(z)}{f^{(p)}(z)}\right\} > 0$ on $\mathbb{D}$
  (with $f^{(p)}(z) \neq 0$), implies both that $f$ is $p$-valent in $\mathbb{D}$ and that
  $\operatorname{Re}\left\{k + \frac{z f^{(k+1)}(z)}{f^{(k)}(z)}\right\} > 0$ for all
  $k \in \{1, \dots, p - 1\}$ and $z \in \mathbb{D} \setminus \{0\}$.

### 2. Theorem 2.6 (`MN_JS96.tex` lines 640–658)

- **Compiled statement**: Assumes $f(z) = \sum_{k=1}^\infty a_k z^k$ is analytic in $\mathbb{D}$,
  $a_{s-1} = 0$, $a_s \neq 0$ for some integer $s \ge 2$, $\delta > 0$ with
  $2\delta + \frac{2}{\pi}\tan^{-1}\delta < 2$, and
  $$\lvert \arg\{f^{(s)}(z)\} \rvert < \frac{\pi}{2}\left(\delta + \frac{2}{\pi}\tan^{-1}\delta\right) \quad (z \in \mathbb{D}),$$
  and concludes
  $$\left\lvert \arg\left\{\frac{z f^{(s)}(z)}{f^{(s-1)}(z)}\right\} \right\rvert < \frac{\pi}{2}\left(2\delta + \frac{2}{\pi}\tan^{-1}\delta\right) \quad (z \in \mathbb{D}).$$
- **Discrepancy**: The proof defines $p(z) = f^{(s-1)}(z)/(s!\, a_s z)$ so that
  $f^{(s)}(z) = s!\, a_s (p(z) + z p'(z))$, and then deduces the same argument bound on
  $p(z) + z p'(z)$ (line 686) and identifies $\arg(f^{(s-1)}(z)/(s!\, a_s z))$ with
  $\arg(f^{(s-1)}(z)/z)$ (line 739). Both steps require $a_s \in \mathbb{R}_{>0}$, whereas the
  theorem statement only assumes $a_s \neq 0$. When $a_s$ is non-real complex, the conclusion can
  fail.
- **Counterexample (`Papers.arxiv_2605_18590.theorem_t5_counterexample`)**: Take $s = 2$,
  $\delta = \frac{2}{3}$ (so $2\delta + \frac{2}{\pi}\tan^{-1}\delta < \frac{11}{6} < 2$ and
  $\frac{\pi}{2} < \frac{\pi}{2}(\delta + \frac{2}{\pi}\tan^{-1}\delta)$), and
  $$f(z) = \frac{500 i - 1}{2} z^2 + 2(1 - z)\log(1 - z) + 2z.$$
  Then $f$ is holomorphic on $\mathbb{D}$ with $f(0) = 0$, $a_1 = 0$, $a_2 = \frac{500i + 1}{2} \neq 0$,
  and $f''(z) = 500i + \frac{1 + z}{1 - z}$ satisfies $\operatorname{Re}\{f''(z)\} > 0$ on $\mathbb{D}$,
  hence $\lvert \arg\{f''(z)\} \rvert < \frac{\pi}{2} < \frac{\pi}{2}(\delta + \frac{2}{\pi}\tan^{-1}\delta)$
  on all of $\mathbb{D}$. Yet at $z_0 = \frac{9999}{10000} - \frac{1}{1000}i \in \mathbb{D}$,
  $$\left\lvert \arg\left\{\frac{z_0 f''(z_0)}{f'(z_0)}\right\} \right\rvert > \frac{11\pi}{12} > \frac{\pi}{2}\left(2\delta + \frac{2}{\pi}\tan^{-1}\delta\right).$$
- **Repairs**:
  - `Papers.arxiv_2605_18590.theorem_t5_repaired` restores the missing positivity hypothesis
    $a_s > 0$ (`0 < (a s).re ∧ (a s).im = 0`).
  - `Papers.arxiv_2605_18590.theorem_t5_div` gives the rotation-invariant sharp version valid for
    every nonzero complex $a_s \neq 0$, replacing $\arg\{f^{(s)}(z)\}$ in the hypothesis by
    $\arg\{f^{(s)}(z)/a_s\}$.

### 3. Remark 3 (`MN_JS96.tex` lines 764–773)

- **Compiled statement**: Specializing Theorem 2.6 to $\delta = \frac{\sqrt{3}}{3}$ and $s = 2$,
  Remark 3 writes the resulting upper bound in equation (2.22) as $\frac{\pi(2 + \sqrt{3})}{6}$
  (line 771).
- **Discrepancy**: Since $\tan^{-1}(\sqrt{3}/3) = \frac{\pi}{6}$, the formula from Theorem 2.6 gives
  $$\frac{\pi}{2}\left(2 \cdot \frac{\sqrt{3}}{3} + \frac{2}{\pi} \cdot \frac{\pi}{6}\right) = \frac{\pi(1 + 2\sqrt{3})}{6} > \frac{\pi(2 + \sqrt{3})}{6}.$$
  The coefficients of $1$ and $\sqrt{3}$ were transposed in the displayed conclusion.
- **Verification and repair**: `Papers.arxiv_2605_18590.remark3_typo_strict_lt` proves the
  strict inequality between the printed expression and the Theorem 2.6 bound, and
  `Papers.arxiv_2605_18590.remark3_repaired` proves the corrected Remark 3 specialization with
  $a_2 > 0$ and upper bound $\frac{\pi(1 + 2\sqrt{3})}{6}$.

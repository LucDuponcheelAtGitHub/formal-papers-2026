# Landau-Type Theorems for $K$-Quasiregular Harmonic Mappings (`arXiv:2607.04377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasudevarao Allu and Raju Biswas, *"Landau-type theorems for
$K$-quasiregular harmonic mappings"* (`arXiv:2607.04377v1`).

## Formalization Notes

The notes below record verified statement and formula discrepancies in the compiled source
`P17_Allu_Biswas.tex` (`arXiv:2607.04377v1`, Vasudevarao Allu and
Raju Biswas, *"Landau-type theorems for $K$-quasiregular harmonic mappings"*), together with the
corresponding Lean 4 counterexamples and amended statements.

---

### 1. Section 1.1, Remark 1.1 (line 150 of `arXiv:2607.04377v1`)

#### Source statement

Comparing Theorem E of Wang and Zhong (2026) against Lemma 2.2 under $\Lambda_f(z) \le M$ and
$\lambda_f(0) = 1$, lines 149–150 state:

> *"However, under the same hypotheses $\Lambda_f(z) \le M$ and $\lambda_f(0) = 1$, Lemma 2.2
> directly implies that $f$ is univalent in the disk $\mathbb{D}_{1/M}$. The radius $1/M$ is larger
> than $\rho_4$ and is sharp by the extremal function $f_0(z) = Mz(1 - Mz)/(M - z)$."*

#### Note

The rational function $f_0(z) = Mz(1 - Mz)/(M - z)$ is the extremal function for the classical
bounded-value Landau theorem ($|f(z)| < M$ on $\mathbb{D}$, with univalence radius
$1/(M + \sqrt{M^2 - 1}) < 1/M$; line 111), rather than for the bounded-stretch hypothesis
$\Lambda_f(z) \le M$. For every $M > 1$, $f_0(z) = Mz(1 - Mz)/(M - z)$ is neither univalent on
$\mathbb{D}_{1/M}$ nor bounded by $\Lambda_{f_0}(z) \le M$ on $\mathbb{D}$ (as $z \to 1^-$,
$|f_0'(z)| \to \frac{2M^2}{M - 1} > M$). Sharpness of the univalence radius $1/M$ under
$\Lambda_f(z) \le M$ and $\lambda_f(0) = 1$ is instead witnessed by the antiderivative
$$f_0(z) = \int_0^z M\,\frac{1 - M\zeta}{M - \zeta}\,\mathrm{d}\zeta = M^2 z + M(M^2 - 1)\log\!\left(1 - \frac{z}{M}\right)$$
used subsequently in Theorems 3.1 and 3.4 (lines 187 and 420).

#### Lean counterexample and amended statement

* **Counterexample** (`Papers/arxiv_2607_04377/PriorEstimates.lean`):
  `Papers.arxiv_2607_04377.classicalLandauExtremal_not_injOn_inv`, proving for every $1 < M$ that
  `Complex.classicalLandauExtremal M` satisfies `HarmonicOnNhd`, `f_0(0) = 0`, and
  `minDirectionalStretch f_0 0 = 1`, yet fails both `Set.InjOn (classicalLandauExtremal M) (ball 0 (1 / M))`
  and `∀ z ∈ ball 0 1, maxDirectionalStretch (classicalLandauExtremal M) z ≤ M`.
* **Amended statement** (`Papers/arxiv_2607_04377/PriorEstimates.lean`):
  `Papers.arxiv_2607_04377.wangZhongRoot_lt_inv_and_sharp`, proving $\rho_4 < 1/M$, univalence on
  $\mathbb{D}_{1/M}$, and sharpness of $1/M$ via `Papers.arxiv_2607_04377.boundedStretchExtremal M`.

---

### 2. Section 2, Lemma 2.1 (line 166 of `arXiv:2607.04377v1`)

#### Source statement

For $h(z) = \sum_{n=0}^\infty a_n z^n$ analytic in $\mathbb{D}$ with $|h(z)| \le 1$ on
$\mathbb{D}$, line 166 prints the higher-order derivative estimate cited from Dai and Pan (2008) as

$$\left|\frac{h^{(n)}(z)}{n!}\right| \le \frac{1 - |h(z)|^2}{(1 - |z|^{n-1})(1 - |z|^2)} \qquad (n \ge 1,\; z \in \mathbb{D}).$$

#### Note

In Dai and Pan (*Proc. Amer. Math. Soc.* **136** (2008), Theorem 1, p. 636), the denominator factor
is $(1 - |z|)^{n-1}(1 - |z|^2)$ rather than $(1 - |z|^{n-1})(1 - |z|^2)$:

1. At $n = 1$ (the case subsequently applied in eq. (3.3), line 231, where the paper uses the
   intended denominator $1 - |z|^2$), the printed factor $1 - |z|^0 = 0$ vanishes identically.
2. For $n \ge 3$ and $z \ne 0$, $(1 - |z|)^{n-1} < 1 - |z|^{n-1}$, and the printed inequality does
   not hold even where its denominator is strictly positive: at $n = 3$ and $z = 4 / 5 \in \mathbb{D}$,
   the disk automorphism
   $$h(w) = \frac{4/5 - w}{1 - (4/5)w}$$
   is analytic on $\mathbb{D}$ with $|h(w)| \le 1$ on $\mathbb{D}$ and $h(4/5) = 0$, giving printed
   denominator $(1 - (4/5)^2)(1 - (4/5)^2) = 81 / 625 > 0$, yet
   $$\left|\frac{h'''(4/5)}{3!}\right| = \frac{10000}{729} > \frac{625}{81} = \frac{1 - |h(4/5)|^2}{(1 - |4/5|^2)(1 - |4/5|^2)}.$$

#### Lean counterexample and amended statement

* **Counterexamples** (`Papers/arxiv_2607_04377/Foundations.lean`):
  `Papers.arxiv_2607_04377.dai_pan_literal_typo_denom_eq_zero_at_one` and
  `Papers.arxiv_2607_04377.dai_pan_literal_typo_counterexample_three`.
* **Amended statement** (`Papers/arxiv_2607_04377/Foundations.lean`):
  `Papers.arxiv_2607_04377.norm_iteratedDeriv_div_factorial_le_and_norm_coeff_le_of_hasSum` and
  `Papers.arxiv_2607_04377.norm_iteratedDeriv_div_factorial_le_of_norm_le_one`, proving
  $$\left|\frac{h^{(n)}(z)}{n!}\right| \le \frac{1 - |h(z)|^2}{(1 - |z|)^{n-1}(1 - |z|^2)} \quad \text{and} \quad |a_n| \le 1 - |a_0|^2 \qquad (n \ge 1,\; z \in \mathbb{D}).$$

---

### 3. Section 3, Theorem 3.3 (lines 322–367 of `arXiv:2607.04377v1`)

#### Source statement

Let $f = h + \overline{g}$ be a $K$-quasiregular harmonic mapping in $\mathbb{D}$ such that
$f(0) = 0$, $J_f(0) = 1$, and $|h(z)| \le M$ for $z \in \mathbb{D}$. Theorem 3.3 states:

* **(i)** If $M > \frac{K + 1}{3 K^{3/2}}$, then $f$ is univalent in $\mathbb{D}_{r_4}$ with
  $r_4 = \frac{K + 1}{3\sqrt{3}\, M K^{3/2}}$, and $f(\mathbb{D}_{r_4})$ contains a schlicht disk
  $\mathbb{D}_{r_5}$, where
  $$r_5 = \frac{\sqrt{3}\, M K^{3/2}}{K + 1}\left(1 + \left(\frac{9 M^2 K^3}{(K + 1)^2} - 1\right)\log\!\left(1 - \frac{(K + 1)^2}{9 M^2 K^3}\right)\right).$$
* **(ii)** If $M = \frac{K + 1}{3 K^{3/2}}$, then $f$ is univalent in $\mathbb{D}_{1/\sqrt{3}}$ and
  $f(\mathbb{D}_{1/\sqrt{3}})$ contains a schlicht disk $\mathbb{D}_{1/\sqrt{3}}$.

#### Note

1. **Missing $\lambda_f(0) \ge 1 / \sqrt{K}$ factor in the schlicht radius of Part (i)**:
   In the proof of Theorem 3.3, $P(z) = f(z) / \lambda_f(0)$ and $Q(z) = C P(z / C)$ satisfy
   $Q(\mathbb{D}_{\rho_1(C)}) \supseteq \mathbb{D}_{\sigma_1(C)}$. On line 355, rewriting
   $f(z) = \lambda_f(0) Q(C z) / C$ scales the schlicht disk of $Q$ by $\lambda_f(0) / C$ rather
   than $1 / C$; combined with $\lambda_f(0) \ge 1 / \sqrt{K}$ (line 335), this yields the schlicht
   radius $\lambda_f(0)\, r_5 \ge r_5 / \sqrt{K}$ rather than $r_5$ whenever $K > 1$.

   Concretely, take $K = 9$, $M = 5 / 3$, $h(z) = \frac{5}{3} z$, $g(z) = \frac{4}{3} z$, and
   $f(z) = \frac{5}{3} z + \frac{4}{3}\overline{z}$. Then $f$ is harmonic on $\mathbb{D}$ with
   $f(0) = 0$, $J_f(z) \equiv (5/3)^2 - (4/3)^2 = 1 > 0$, $\Lambda_f(z) \equiv 3 = 9 \cdot (1/3) =
   K \lambda_f(z)$, $|h(z)| \le 5/3 = M$ on $\mathbb{D}$, and $M = 5/3 > 10/81 =
   (K + 1)/(3 K^{3/2})$. Here $r_4 = \frac{2}{27\sqrt{3}}$, and every $w \in f(\mathbb{D}_{r_4})$
   satisfies $|\mathrm{Im}\,w| = \frac{1}{3}|\mathrm{Im}\,z| < \frac{1}{3} r_4 = \frac{2}{81\sqrt{3}}$,
   whereas $r_5 \ge \frac{1}{27\sqrt{3}} = \frac{3}{81\sqrt{3}} > \frac{2}{81\sqrt{3}}$. Thus
   $f(\mathbb{D}_{r_4})$ contains no open disk of radius $r_5$ anywhere in $\mathbb{C}$.

2. **Automatic validity of $M \ge 1 > \frac{K + 1}{3 K^{3/2}}$ and emptiness of Part (ii)**:
   Under $J_f(0) = |h'(0)|^2 - |g'(0)|^2 = 1$ and $|h(z)| \le M$ on $\mathbb{D}$, the Schwarz–Pick
   bound at the origin forces $M \ge |h'(0)| = \sqrt{1 + |g'(0)|^2} \ge 1$. Since
   $\frac{K + 1}{3 K^{3/2}} \le \frac{2}{3} < 1$ for every $K \ge 1$, the inequality
   $M > \frac{K + 1}{3 K^{3/2}}$ in Part (i) holds automatically (noting also that parameter choices
   with $M < 1$ in Table 2 cannot arise from normalized mappings), while the equality hypothesis
   $M = \frac{K + 1}{3 K^{3/2}}$ in Part (ii) is never satisfied.

#### Lean counterexample and amended statement

* **Counterexample and threshold refutation** (`Papers/arxiv_2607_04377/BoundedAnalytic.lean`):
  `Papers.arxiv_2607_04377.theorem_3_3_part_i_printed_schlicht_counterexample`,
  `Papers.arxiv_2607_04377.one_le_and_threshold_lt_of_complexJacobian_eq_one`, and
  `Papers.arxiv_2607_04377.not_exists_complexJacobian_eq_one_and_eq_threshold`.
* **Amended statement** (`Papers/arxiv_2607_04377/BoundedAnalytic.lean`):
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_norm_analytic_le`
  and `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_threshold_lt`,
  proving univalence on $\mathbb{D}_{r_4}$ and schlicht-disk covering of radius $r_5 / \sqrt{K}$
  (as well as $\lambda_f(0)\, r_5$, plus the $K = 1$ specialization
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_one` where $r_5$
  holds as printed).

---

### 4. Section 3, Example 3.1 (line 561 of `arXiv:2607.04377v1`)

#### Source statement

Setting $h(z) = \frac{5}{8}\,i\,\log\frac{1+z}{1-z}$ and $g(z) = k\,h(z) = \frac{1}{5}\,h(z)$ on
$\mathbb{D}$ ($K = 3/2$, $k = 1/5$), line 561 displays

$$f(z) = h(z) + \overline{g(z)} = \frac{5}{8}\,i\,\log\frac{1+z}{1-z} + \frac{1}{8}\,i\,\overline{\log\frac{1+z}{1-z}}.$$

#### Note

Because $\overline{i} = -i$, conjugating $g(z) = \frac{1}{8}\,i\,\log\frac{1+z}{1-z}$ gives
$\overline{g(z)} = -\frac{1}{8}\,i\,\overline{\log\frac{1+z}{1-z}}$, so

$$h(z) + \overline{g(z)} = \frac{5}{8}\,i\,\log\frac{1+z}{1-z} - \frac{1}{8}\,i\,\overline{\log\frac{1+z}{1-z}},$$

which differs from the printed right-hand side at every $z \in \mathbb{D} \setminus \{0\}$ (for
instance, at $z = 1/2$, $\frac{1}{2}\,i\log 3 \ne \frac{3}{4}\,i\log 3$). Note that the printed
right-hand side itself corresponds to $g(z) = -\frac{1}{5}\,h(z)$ and likewise satisfies all
hypotheses and conclusions of Theorem 3.5 with $K = 3/2$ and $M = 5\pi/16$.

#### Lean counterexample and amended statement

* **Counterexample** (`Papers/arxiv_2607_04377/RealPartAndBloch.lean`):
  `Papers.arxiv_2607_04377.example31Mapping_ne_printed_add_conj_at_half`, proving at
  $z = 1/2 \in \mathbb{D}$ that $h(1/2) + \overline{\frac{1}{5}h(1/2)}$ is unequal to the printed
  `+ (1/8) * I * conj (log ((1 + z)/(1 - z)))` expression.
* **Amended identity and companion verification** (`Papers/arxiv_2607_04377/RealPartAndBloch.lean`):
  `Papers.arxiv_2607_04377.example31Mapping_eq_sub_conj`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_example31Mapping` (for $g = \frac{1}{5}h$),
  and `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_example31PrintedMapping` (for the printed
  right-hand side corresponding to $g = -\frac{1}{5}h$).

## Source & Attribution

- **Title**: *Landau-type theorems for $K$-quasiregular harmonic mappings*
- **Author(s)**: Vasudevarao Allu, Raju Biswas
- **Copyright**: Copyright © 2026 Vasudevarao Allu, Raju Biswas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04377v1 (`arXiv:2607.04377v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All preliminary lemmas, cited comparison theorems from the introduction, main theorems, corollaries,
quantitative remarks, and concrete harmonic examples in `arXiv:2607.04377v1` are proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axiom assumptions. Statement and formula discrepancies in Remark 1.1, Lemma 2.1, Theorem 3.3, and
Example 3.1 are documented with counterexamples and amended theorems in `## Formalization Notes`.

All paper-specific definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2607_04377`
and build directly on canonical complex-analytic and planar harmonic-mapping carriers:

- **Planar harmonicity and Wirtinger calculus**: `InnerProductSpace.HarmonicOnNhd`,
  `Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`.
- **Directional stretches and $K$-quasiregular harmonic mappings**:
  `Complex.maxDirectionalStretch` ($\Lambda_f$), `Complex.minDirectionalStretch` ($\lambda_f$),
  `Complex.IsSensePreservingOn` ($J_f > 0$), `Complex.IsQuasiregularHarmonicOn`
  ($1 \le K$, $J_f > 0$, harmonicity, and $\Lambda_f \le K \lambda_f$), and
  `Complex.IsKQuasiregularOn` (covering critical-point extremals at $K = 1$).
- **Univalence, schlicht disks, and Bloch seminorm**: `Set.InjOn`, `Metric.ball`,
  `Complex.IsSchlichtDisk`, `Complex.HasSchlichtDisk`, `Complex.IsBlochBoundedBy`,
  `Complex.blochSeminorm`.

## Module Structure and Source Correspondence

Umbrella export: [`Papers/arxiv_2607_04377.lean`](Papers/arxiv_2607_04377/).

| Module | Source correspondence (`P17_Allu_Biswas.tex`) | Mathematical content |
|:--- |:--- |:--- |
| [`Foundations.lean`](Papers/arxiv_2607_04377/Foundations.lean) | Section 2, Lemma 2.1, eq. (3.3), Lemma 2.2 | Dai–Pan higher-order Schwarz–Pick and Wiener coefficient bounds, Lemma 2.1 typo counterexamples, quasiregular Wirtinger/dilatation helpers, and Huang / Liu–Chen sharp bounded-stretch rigidity ($\Lambda_f \le 1$) and univalence/covering ($\Lambda_f < M$ and $\Lambda_f \le M$). |
| [`ExtremalAndRescaling.lean`](Papers/arxiv_2607_04377/ExtremalAndRescaling.lean) | Section 3 sharpness proofs (lines 186–188, 204–210, 418–421, 436–440) and rescaling proofs (lines 237–267, 344–367) | Explicit extremal primitive $f_0(z) = M^2 z + M(M^2 - 1)\log(1 - z/M)$ witnessing sharpness of $1/M$ and $\sigma(M)$, optimization of $(C^2 - 1)/C^3$ on $(1, \infty)$ at $C = \sqrt{3}$, and parametric/optimal hyperbolic-growth rescaling engines. |
| [`PriorEstimates.lean`](Papers/arxiv_2607_04377/PriorEstimates.lean) | Section 1, Theorems A–F, eq. (1.1), Remark 1.1 | Chen–Gauthier–Hengartner (2000) Theorems A & B (with exact minimizer $r_0 = \sqrt{4 - \sqrt{13}}$ and $6.85 < m < 6.86$), Grigoryan (2006) Theorems C & D, Wang–Zhong (2026) Theorem E & Remark 1.1 ($\rho_4 < 1/M$), and Liu–Xu (2024) Theorem F. |
| [`BoundedAnalytic.lean`](Papers/arxiv_2607_04377/BoundedAnalytic.lean) | Section 3, Theorems 3.1–3.4 and Remarks 3.1–3.5 | Landau-type theorems under $\lambda_f(z) \le M$ (Theorem 3.1 + Remark 3.1), $|h(z)| \le M$ with $\lambda_f(0) = 1$ (Theorem 3.2 + Remarks 3.2–3.3), $|h(z)| \le M$ with $J_f(0) = 1$ (amended Theorem 3.3 with $r_5 / \sqrt{K}$ + $K = 9, M = 5/3$ counterexample), and $|h'(z)| \le M$ (Theorem 3.4 + Remarks 3.4–3.5). |
| [`RealPartAndBloch.lean`](Papers/arxiv_2607_04377/RealPartAndBloch.lean) | Section 3, Theorem 3.5, Example 3.1, Corollary 3.1, Theorem 3.6, Example 3.2, Remark 3.6 | Landau-type theorems under $|\mathrm{Re}\,h(z)| \le M$ (both $0 \le M < 1$ via Carathéodory distortion and arbitrary $M \ge 0$ via strip Schwarz–Pick, plus $\pi/4 \le M$), vertical-strip witness ($K = 3/2, M = 5\pi/16$), holomorphic Corollary 3.1, Bloch-space Theorem 3.6, logarithmic witness ($K = 3, B = 2$), and unboundedness of $h$, $h'$, and $\mathrm{Re}\,h$ (Remark 3.6). |

## Verification

Build, lint, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_04377
lake exe axioms --module Papers.arxiv_2607_04377
```

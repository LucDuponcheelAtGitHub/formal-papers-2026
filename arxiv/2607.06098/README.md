# Small Sums of Roots of Unity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexandros Kalogirou**, *Small sums of roots of unity*
(`arXiv:2607.06098v1`).

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Alexandros Kalogirou,
*Small sums of roots of unity* (`arXiv:2607.06098v1`). It affects only a domain-boundary convention
in Lemma 2 and leaves Proposition 1, Theorem 1, and all remaining results of the paper intact.

### 1. Section 2, Lemma 2 (`main.tex`, lines 131–147, `arXiv:2607.06098v1`)

- **Source statement**: Lemma 2 restricts $(x, y)$ to the one-sided product interval
  $$x \in \left[\frac{1}{3}, \frac{1}{3} + \delta\right], \qquad
    y \in \left[\frac{1}{6}, \frac{1}{6} + \delta\right]$$
  with $\delta > 0$ small and $z \in [0, 1/2]$ satisfying $1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$
  (where $c(t) = \cos(2\pi t)$ and $s(t) = \sin(2\pi t)$), and concludes that the image of
  $F(x, y) = (s(x)/s(z), s(y)/s(z))$ contains an open $\mathbb{R}^2$ ball centered at $(1, 1)$.
- **Note**: On $[1/3, 1/3 + \delta] \times [1/6, 1/6 + \delta]$, the basepoint
  $(x_0, y_0) = (1/3, 1/6)$ with $F(1/3, 1/6) = (1, 1)$ is a corner boundary point rather than an
  interior point. Whenever $\delta \le 1/24$, every $(x, y) \in [1/3, 1/3 + \delta] \times
  [1/6, 1/6 + \delta]$ satisfies $c(x) \le -1/2$, so for $w = 1/2 - z \in [0, 1/4)$ one has
  $c(w) = -c(z) = 1/2 + c(x) + c(y) \le c(y)$, hence $y \le w < 1/4$ and $0 < s(y) \le s(w) = s(z)$.
  Consequently $s(y)/s(z) \le 1$ throughout the one-sided box, so points $(1, 1 + \varepsilon/2)$
  ($\varepsilon > 0$) never lie in the image and no open $\mathbb{R}^2$ ball centered at $(1, 1)$
  is contained in the image.
- **Formalized counterexample**: `Papers.arxiv_2607_06098.sinUnit_div_le_one_on_oneSidedBox` and
  `Papers.arxiv_2607_06098.not_exists_ball_one_one_subset_image_oneSidedBox` in
  `Papers/arxiv_2607_06098/SevenTermBound.lean`.
- **Formalized statement**: Matching the proof of Lemma 2 (`main.tex`, lines 162–203), which applies
  the Implicit and Inverse Function Theorems on a two-sided neighborhood of $(1/3, 1/6)$, replacing
  the domain by the symmetric closed neighborhood
  $[1/3 - \delta, 1/3 + \delta] \times [1/6 - \delta, 1/6 + \delta]$ ($0 < \delta \le 1/24$) places
  $(1/3, 1/6)$ in the interior and yields an open $\mathbb{R}^2$ ball centered at $(1, 1)$ inside
  the image (`Papers.arxiv_2607_06098.exists_ball_one_one_subset_image_symmBox` in
  `Papers/arxiv_2607_06098/SevenTermBound.lean`). Proposition 1 and Theorem 1 follow without change.

## Source & Attribution

- **Title**: *Small sums of roots of unity*
- **Author**: Alexandros Kalogirou (Erdős Center, Rényi Institute, Budapest)
- **Source**: `arXiv:2607.06098v1` — <https://arxiv.org/abs/2607.06098v1> (arXiv `math.NT`, 2026-07-07)
- **Copyright**: Copyright © 2026 Alexandros Kalogirou, retained under the Creative Commons license
  below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided "as-is" and without warranties of any kind, as set forth in
  Section 5 of `CC BY 4.0`.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_06098/` (together with
  `Papers/arxiv_2607_06098.lean`, and `README.md`) constitute an AI-generated formal
  mathematical adaptation derived from `arXiv:2607.06098v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original author or licensor.

## Mathematical Scope

For positive integers $k, N \ge 1$, the preprint studies
$$f(k, N) = \min\left\{ |S| : 0 \neq S = \sum_{i=1}^k \zeta_i,\; \zeta_i^N = 1
  \text{ for } 1 \le i \le k \right\},$$
the smallest modulus of a non-vanishing sum of $k$ complex $N$-th roots of unity.

Every definition, lemma, proposition, and theorem in `arXiv:2607.06098v1` is formalized and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
external megatheorems, or unproved conditional hypotheses:

1. **Seven-term upper bound (Theorem 1)**: $f(7, N) = O(N^{-3/2})$
   (`Papers.arxiv_2607_06098.minNonzeroRootSumNorm_seven_isBigO`,
   `Papers.arxiv_2607_06098.exists_minNonzeroRootSumNorm_seven_le`),
   combining a pigeonhole perturbation of rational vanishing sums of $N$-th roots of unity
   (Proposition 2, via Conway–Jones finiteness modulo rotation) with an inhomogeneous Diophantine
   perturbation around an irrational real zero-sum configuration at scale $Q = N^{1/4}$
   (Lemma 1, Lemma 2, and Proposition 1).
2. **General $k$-term logarithmic exponent bound (Theorem 2)**:
   $f(k, N) = O(N^{-\lfloor \log k / \log 6 \rfloor})$ for every $k \ge 1$
   (`Papers.arxiv_2607_06098.minNonzeroRootSumNorm_isBigO_rpow_neg_floor_log_div_log_six`,
   `Papers.arxiv_2607_06098.exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six`),
   proved via the Frobenius coin decomposition $k = 2^a p + 3^b q$ for $k \ge 2^a 3^b$.
3. **Divisor-conditional improvements (Propositions 3, 4, and 5)**:
   - $6 \mid N \implies f(5, N) = O(N^{-2})$
     (`Papers.arxiv_2607_06098.minNonzeroRootSumNorm_five_isBigO_of_six_dvd`),
   - $10 \mid N \implies f(7, N) = O(N^{-2})$
     (`Papers.arxiv_2607_06098.minNonzeroRootSumNorm_seven_isBigO_of_ten_dvd`),
   - $2 \mid N \implies f(10, N) = O(N^{-4})$ (and $f(8, N) = O(N^{-4})$)
     (`Papers.arxiv_2607_06098.minNonzeroRootSumNorm_ten_isBigO_of_two_dvd`,
     `Papers.arxiv_2607_06098.exists_minNonzeroRootSumNorm_eight_le_of_two_dvd`).

One domain-boundary discrepancy in Lemma 2 (where the printed one-sided box places the local
diffeomorphism basepoint $(1/3, 1/6)$ on the boundary rather than inside a symmetric neighborhood)
is documented with a compiling counterexample and amended statement in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Eq. (1)) & Section 2 (Conway–Jones unnumbered Theorem, Proposition 2) | `Papers/arxiv_2607_06098/RootOfUnitySum.lean` | `minNonzeroRootSumNorm`, `cosUnit`, `sinUnit`, quadratic Taylor bounds, Conway–Jones finiteness modulo `Circle` rotations, and Proposition 2 ($f(k, N) \ll_k N^{-(2k-2)/(k+1)}$). |
| Section 2 (Lemma 1 & planar simultaneous approximation) | `Papers/arxiv_2607_06098/InhomogeneousApproximation.lean` | `distIntVec`, `colForm`, `colFormDist`, `rowForm`, `bugeaudLaurentConst`, Lemma 1 (Bugeaud–Laurent inhomogeneous transference), and badly approximable pairs in open balls of $\mathbb{R}^2$. |
| Section 1 (Theorem 1) & Section 2 (Lemma 2, Proposition 1, proof of Theorem 1) | `Papers/arxiv_2607_06098/SevenTermBound.lean` | `zeroSumCosImplicitZ`, `zeroSumSinRatioMap`, one-sided box counterexample and symmetric-neighborhood Lemma 2, Proposition 1, and Theorem 1 ($f(7, N) = O(N^{-3/2})$). |
| Section 1 (Theorem 2), Section 3, & Section 4 (Propositions 3–5) | `Papers/arxiv_2607_06098/GeneralAndDivisorBounds.lean` | Frobenius coin decomposition $k = 2^a p + 3^b q$, Theorem 2 ($f(k, N) = O(N^{-\lfloor \log k / \log 6 \rfloor})$), and Propositions 3, 4, and 5 ($6 \mid N$, $10 \mid N$, $2 \mid N$). |
| Umbrella re-export | `Papers/arxiv_2607_06098.lean` | Re-exports all four modules above. |

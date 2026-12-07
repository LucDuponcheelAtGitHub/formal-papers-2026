# A Universal Support Theorem for 1-Wasserstein Optimal Transport (`arXiv:2606.15249`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ng Ze-An's preprint *A universal support theorem for 1-Wasserstein optimal transport* (`arXiv:2606.15249`).

## Formalization Notes

All source citations below refer to `main.tex` (`arXiv:2606.15249`, submitted 2026-06-16).

1. **Missing non-constancy hypothesis $0 < \mathrm{Lip}(f)$ in Theorem 2, Lemma 5, and Question 2** (`main.tex`, Section 3 lines 94–96, 118, 139; Section 5 line 284):
   - *Discrepancy*: Theorem 2 states that for any Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$, the stretch set $\mathbf{\Gamma}(f)$ is closed and $(n+1)$-rectifiable, and its proof begins by rescaling $f$ to be $1$-Lipschitz ($\mathrm{Lip}(f) = 1$). Likewise, Lemma 5 and Question 2 omit a non-constancy assumption on $f$. When $f$ is constant ($\mathrm{Lip}(f) = 0$), every pair $(x, y)$ satisfies $|f(x) - f(y)| = 0 = \mathrm{Lip}(f)|x - y|$, so $\mathbf{\Gamma}(f) = \mathbb{R}^n \times \mathbb{R}^n$ has Hausdorff dimension $2n$, which is strictly greater than $n + 1$ for $n \ge 2$ (and strictly greater than $n + m$ for $m < n$ in Question 2). Moreover, for $f \equiv 0$, every unit vector $e \in S^{n-1}$ yields centered oriented stretch rays at every $x \in \mathbb{R}^n$.
   - *Lean counterexamples*: `Papers.arxiv_2606_15249.counterexample_stretchSetTheorem_const`, `Papers.arxiv_2606_15249.counterexample_uniqueDirection_const`, and `Papers.arxiv_2606_15249.not_isGlobalLipschitzCover_vectorStretchSet_const` in [QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean).
   - *Amended statements*: `Papers.arxiv_2606_15249.stretch_set_theorem` ([SupportTheorem.lean](Papers/arxiv_2606_15249/SupportTheorem.lean)) and `Papers.arxiv_2606_15249.existsUnique_stretchDir` ([StretchRays.lean](Papers/arxiv_2606_15249/StretchRays.lean)) include `0 < Metric.lipschitzSeminorm f`; `Papers.arxiv_2606_15249.stretch_set_theorem_of_le_one` establishes the $n \le 1$ case unconditionally without `0 < Metric.lipschitzSeminorm f`; and `Papers.arxiv_2606_15249.VectorStretchSetRectifiableQuestion` ([QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean)) includes `0 < Metric.lipschitzSeminorm f`.

2. **"Any associated Kantorovich potential" phrasing in Theorem 1** (`main.tex`, Section 3 lines 89–90, 98–100):
   - *Discrepancy*: Theorem 1 states that $\mathrm{supp}(\pi)$ is contained in a closed $(n+1)$-rectifiable set, "which can be taken to be the stretch set of any associated Kantorovich potential." When $\mu = \nu$ and $n \ge 2$, the constant function $f \equiv 0$ is a valid $1$-Lipschitz Kantorovich potential ($\int f\,d\mu - \int f\,d\mu = 0 = W_1(\mu, \mu)$ and $\pi(\mathbf{\Gamma}(0)) = 1$ for any optimal self-coupling $\pi$), yet $\mathbf{\Gamma}(0) = \mathbb{R}^n \times \mathbb{R}^n$ is not $(n+1)$-rectifiable.
   - *Lean counterexample*: `Papers.arxiv_2606_15249.counterexample_supportTheorem_anyPotential_const` ([QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean)), using the Lebesgue-absolutely-continuous probability measure `sharpSourceMeasure (n - 1)` and its diagonal self-coupling `μ.diagonalCoupling` with `f = 0`.
   - *Amended statements*: `Papers.arxiv_2606_15249.support_theorem` ([SupportTheorem.lean](Papers/arxiv_2606_15249/SupportTheorem.lean)) guarantees the existence of an associated $1$-Wasserstein Kantorovich potential $f$ (with `Metric.lipschitzSeminorm f = 1` whenever $n \ge 1$) whose stretch set contains `π.support`, is closed, and is $(n+1)$-rectifiable; `Papers.arxiv_2606_15249.support_theorem_of_ne` proves the statement for *every* associated Kantorovich potential whenever $\mu \ne \nu$.

3. **Unsigned offset $|m - \pi(m)|$ and non-integral index $3/|a - b|$ in the proof of Lemma 6** (`main.tex`, Section 3 lines 201–205):
   - *Discrepancy*: Letting $m := (a+b)/2$ and $\pi(m)$ be its orthogonal projection onto $\mathbf{H}_i$, the proof chooses $q \in \mathbb{Q}$ within $\delta \le w|a-b|/6$ of the unsigned norm $|m - \pi(m)|$ and claims $\Gamma_{i, q, 3/|a-b|} \cap [a, b]$ is nonempty. Whenever $\langle m, \nu_i \rangle < 0$, the unsigned offset places $\mathbf{H}_{i, q} = \mathbf{H}_i + q\nu_i$ on the opposite side of $\mathbf{H}_i$ from $m$, so $\mathbf{H}_{i, q} \cap [a, b] = \emptyset$; furthermore, the index $m$ in $\Gamma_{i, q, m}$ ranges over $\mathbb{Z}_+$, whereas $3/|a-b|$ need not be an integer.
   - *Lean counterexample*: `Papers.arxiv_2606_15249.counterexample_shiftedHyperplane_abs_offset` ([QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean)), on `EuclideanSpace ℝ (Fin 1)` with $f(x) = x_0$, stretch ray $[-3, -1]$, unit normal $\nu = (1)$, $w = 1$, and $|m - \pi(m)| = 2$.
   - *Repaired proof*: `Papers.arxiv_2606_15249.exists_gammaDirSet_inter_segment_nonempty` ([StretchRays.lean](Papers/arxiv_2606_15249/StretchRays.lean)) chooses $q \in \mathbb{Q}$ near the signed inner product $\langle m, \nu_i \rangle$ and chooses a positive integer $m > 4/|b - a|$.

4. **Trigonometric identity in the proof of Lemma 8** (`main.tex`, Section 3 lines 222–224):
   - *Discrepancy*: The proof asserts $\cos(\theta) = \sin(\pi - \theta) - 1$ and writes $\sqrt{2 - 2\cos(d_{S^{n-1}}(e(x), -e(y)))} = \sqrt{4 - 2\sin(d_{S^{n-1}}(e(x), e(y)))}$. Both equalities fail in general (for instance at $\theta = 0$ and $\alpha = \pi/3$).
   - *Lean counterexamples*: `Papers.arxiv_2606_15249.cos_ne_sin_pi_sub_sub_one` and `Papers.arxiv_2606_15249.sqrt_two_sub_two_cos_ne_sqrt_four_sub_two_sin` ([QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean)), together with the exact identity `Papers.arxiv_2606_15249.two_sub_two_cos_pi_sub_eq`: $2 - 2\cos(\pi - \alpha) = 4 - 4\sin^2(\alpha / 2)$.
   - *Repaired proof*: `Papers.arxiv_2606_15249.lipschitzOnWith_stretchDir` ([StretchRays.lean](Papers/arxiv_2606_15249/StretchRays.lean)) derives the sharp global Lipschitz constant $m$ on $\Gamma_{i, q, m}$ directly from the two endpoint stretch-ray equations via the parallelogram law.

## Source & Attribution

- **Title**: A universal support theorem for 1-Wasserstein optimal transport
- **Author**: Ng Ze-An (Ze-An Ng)
- **Copyright**: Copyright © 2026 Ng Ze-An (retained under the source license; no separate copyright notice is embedded in the source `.tex` file)
- **Source**: <https://arxiv.org/abs/2606.15249> (`arXiv:2606.15249v2`, submitted 2026-06-16; no DOI or journal reference supplied, and the source archive records the submission date without an explicit `vN` version tag)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: <https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2606.15249.lean`, `Papers/arxiv-2606.15249/*.lean`, and reusable prerequisites in `PaperLib/`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and formalizing its definitions, statements, and proofs in Lean 4 (with sharp hypotheses made explicit as documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Coverage**: All definitions, auxiliary lemmas, main theorems (Theorem 1 `support theorem` and Theorem 2 `stretch set theorem` with the amended hypotheses documented in `## Formalization Notes`), the Section 4 sharpness example (`n ≥ 1`), and both Section 5 open questions are formalized.
- **Open Questions**: Section 5 Question 1 (`Papers.arxiv_2606_15249.OneWassersteinSmoothSupportDimConjecture`, proved at `n = 0`) and Question 2 (`Papers.arxiv_2606_15249.VectorStretchSetRectifiableQuestion`, with its constant-map failure for `m < n`) are formalized as `Prop` predicates rather than proved claims.

## Section-to-Module Correspondence

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`) & Lemma `closed` | Line segments, best Lipschitz constant $\mathrm{Lip}(u)$, stretch set $\mathbf{\Gamma}(u)$, off-diagonal projection $\Gamma(u)$, global $k$-rectifiability, Kirszbraun–Valentine extension equivalence, $\dim_H \le k$, closedness of $\mathbf{\Gamma}(u)$ | [Preliminaries.lean](Papers/arxiv_2606_15249/Preliminaries.lean) |
| Reusable prerequisite | 1-Wasserstein Kantorovich potential attainment on Polish spaces, complementary slackness, unit Lipschitz seminorm for $\mu \ne \nu$, and unit-seminorm attainment on nontrivial normed spaces | `PaperLib.MeasureTheory.OptimalTransport.KantorovichPotential` |
| Section 3 (`stretch ray`–`lipschitz angle`) | Stretch rays, oriented stretch rays, stretch-ray decomposition, countable dense hyperplanes and directional slices $\Gamma_{i,q,m}$, unique direction field $e_{i,q,m}$, nonempty intersection, chart covering $\psi_{i,q,m,k}$, and global $m$-Lipschitz regularity | [StretchRays.lean](Papers/arxiv_2606_15249/StretchRays.lean) |
| Section 3 (Theorems `stretch set theorem` & `support theorem`) | Diagonal chart $\psi_\Delta$, chart Lipschitz bound, $(n+1)$-rectifiability of $\mathbf{\Gamma}(f)$ (`stretch_set_theorem`, `stretch_set_theorem_of_le_one`), and universal 1-Wasserstein support theorem (`support_theorem`, `support_theorem_of_ne`, `support_theorem_wassersteinSpace`) | [SupportTheorem.lean](Papers/arxiv_2606_15249/SupportTheorem.lean) |
| Section 4 (`Sharpness of Theorem 1`) | Restricted Lebesgue measures on $[0, 1]^n$ and $[0, 1]^{n-1} \times [-1, 0]$, Fubini disintegration into $\mathcal{H}^1$ fibers, fiberwise product optimal plan certified by $f(x) = x_n$, explicit bi-Lipschitz equivalence with $[0, 1]^{n+1}$, and $\dim_H(\mathrm{supp}(\pi)) = n+1$ for $n \ge 1$ | [Sharpness.lean](Papers/arxiv_2606_15249/Sharpness.lean) |
| Section 5 (`Further Questions`) & formal formalization notes | Open Questions 1 and 2, constant-map counterexamples, unsigned-offset witness, and trigonometric identities | [QuestionsAndErrata.lean](Papers/arxiv_2606_15249/QuestionsAndErrata.lean) |
| Umbrella export | Re-exports all paper modules | [../arxiv-2606.15249.lean](Papers/arxiv_2606_15249/) |

# Cutoff on Abelian Groups (`arXiv:2611.23180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cutoff on abelian groups* by Guy Blachar, Jonathan Hermon, and Justin
Salez (`arXiv:2611.23180v1`).

## Formalization Notes

Source inspected: `draft.tex` (`arXiv:2611.23180v1`).

### 1. Proof of Proposition 1 (`draft.tex`, line 276)

- **Source location**: `draft.tex` (`arXiv:2611.23180v1`), Section 2.2, Proof of Proposition 1, line 276.
- **Note**: In the case $t < 1$, the proof writes
  $$\pi^2(0) q_\star(0) = \frac{\phi(t)}{t e^{2t}} \ge \frac{1}{3 t e^2 \log(1/t)},$$
  for all $t \in (0, 1)$, where $\phi(u) = (u - 1 - \log u) / \log^2 u$. This inequality does not hold across all of $(0, 1)$: as $t \to 1^-$, the left-hand side converges to $\phi(1) / e^2 = 1 / (2 e^2) < \infty$, whereas the right-hand side diverges to $+\infty$ because $\log(1/t) \to 0^+$.
- **Lean counterexample**: `Papers.arxiv_2611_23180.prop1_proof_bound_counterexample` in `Papers/arxiv_2611_23180/PoissonPoincare.lean` formally proves
  $$\frac{\phi(9/10)}{(9/10)\, e^{2(9/10)}} < \frac{1}{3 \cdot (9/10)\, e^2 \log(1 / (9/10))}$$
  at $t = 9/10 \in (0, 1)$.
- **Formalization**: The statement of Proposition 1 itself holds without modification. In `Papers.arxiv_2611_23180.poisson_poincare_ennreal` (`Papers/arxiv_2611_23180/PoissonPoincare.lean`), the $t \in (0, 1)$ bound is proved by splitting at $t = e^{-1}$:
  - for $0 < t \le e^{-1}$, `phi_ge_one_div_three_log` gives $\phi(t) \ge 1 / (3 \log(1/t))$ and $e^{2t} \le e^2$, yielding $4 / (\pi(0)^2 q_\star(0)) \le 12 e^2 t \log(1/t) \le 550 t \max(1, \log(1/t))$;
  - for $e^{-1} \le t < 1$, `phi_ge_exp_neg_one` gives $\phi(t) \ge \phi(e^{-1}) = e^{-1} > 1/3$ and $e^{2t} \le e^2$, yielding $4 / (\pi(0)^2 q_\star(0)) \le 4 e^3 t \le 550 t \max(1, \log(1/t))$.

## Source & Attribution

- **Title**: *Cutoff on abelian groups*
- **Authors / Creators**: Guy Blachar, Jonathan Hermon and Justin Salez
- **Copyright**: Copyright © 2026 Guy Blachar, Jonathan Hermon and Justin Salez
- **Source**: [arXiv:2611.23180](https://arxiv.org/abs/2611.23180) (`arXiv:2611.23180v1`,
  submitted 2026-11-17; compiled TeX entry `draft.tex`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: As set out in Section 5 of CC BY 4.0, this adapted work is provided
  without warranties or representations of any kind.
- **Modifications / Adaptation notice**: These Lean 4 modules, and `README.md` are
  an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement**: No endorsement of this formalization by the original authors is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, and corollary in Sections 1–3 of the
compiled preprint `draft.tex` (`arXiv:2611.23180v1`) is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without extra axioms or
conditional hypotheses.

All statement-level results in the paper hold unconditionally. One intermediate inequality in the
proof of Proposition 1 (`draft.tex`, line 276) does not hold for $t$ near $1$; this is documented
with a formal counterexample at $t = 9/10$ and repaired unconditionally in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv-2611.23180.lean`](Papers/arxiv_2611_23180/): Umbrella module re-exporting all 12
  submodules.
- [`PoincareBirthDeath.lean`](Papers/arxiv_2611_23180/PoincareBirthDeath.lean): Logarithmic weight $\phi$, perspective
  `phiWeight`, super-additivity, Poisson rate `psiPoincare`, and the attractive
  birth–death weighted Poincaré inequality (Lemma 1).
- [`PoissonPoincare.lean`](Papers/arxiv_2611_23180/PoissonPoincare.lean): Weighted Poincaré inequality for Poisson laws
  (Proposition 1), tensorization to $\mathbb{N}^d$ (Proposition 2), and the proof-step
  counterexample at $t = 9/10$.
- [`UniversalIDI.lean`](Papers/arxiv_2611_23180/UniversalIDI.lean): Projected local Poincaré inequality on finite abelian
  groups (Proposition 3), Shannon entropy derivative, and the universal IDI (Theorem 3).
- [`CyclicFourier.lean`](Papers/arxiv_2611_23180/CyclicFourier.lean): Discrete Fourier transform on $\mathbb{Z}/n\mathbb{Z}$,
  spectral-radius TV and gap bounds (Lemma 3), and concentration for random symmetric measures
  (Lemma 4).
- [`Defs.lean`](Papers/arxiv_2611_23180/Defs.lean): Continuous-time abelian random walks, transition kernel, law, TV
  distance, mixing time, mixing window, Dirichlet form, spectral gap, irreducibility, and Fourier
  characters.
- [`BasicBounds.lean`](Papers/arxiv_2611_23180/BasicBounds.lean): Character spectral-gap formula, classical mixing bounds
  ($d(t) \ge \tfrac{1}{2} e^{-\mathrm{gap}\,t}$, $\mathrm{gap}\cdot t_{\mathrm{mix}} \ge 1$,
  submultiplicativity), slow mixing for sparse walks (Lemma 2), `AbelianWalkHasCutoff`, and
  concrete non-degenerate witnesses.
- [`VarentropyWindow.lean`](Papers/arxiv_2611_23180/VarentropyWindow.lean): Bridge from `UniversalIDI` to continuous-time
  abelian walks and the non-reversible varentropy mixing-window estimate.
- [`CutoffCriteria.lean`](Papers/arxiv_2611_23180/CutoffCriteria.lean): IDI window integration, mixing
  window upper bound (Theorem 1), sufficient cutoff criterion (Corollary 1), necessity of the
  product condition, and logarithmic-sparsity cutoff equivalence (Corollary 2).
- [`PolySharpness.lean`](Papers/arxiv_2611_23180/PolySharpness.lean): Cayley-walk utilities, cyclic Fourier–spectral-gap
  bridge, collision-free random signed generator tuples, and mixing-time upper bounds.
- [`SharpnessExamples.lean`](Papers/arxiv_2611_23180/SharpnessExamples.lean): Polynomially sparse Cayley graphs on
  $\mathbb{Z}/(n+1)\mathbb{Z}$ satisfying the product condition without cutoff (Proposition 4).
- [`ProductCayleyWalk.lean`](Papers/arxiv_2611_23180/ProductCayleyWalk.lean): Cartesian-product Cayley walks, law
  factorization, TV and mixing-time bounds, and spectral-gap tensorization.
- [`NearLogSharpness.lean`](Papers/arxiv_2611_23180/NearLogSharpness.lean): Near-logarithmically sparse Cartesian-product
  abelian Cayley graphs proving optimality of Theorem 1 and Corollary 2 (Theorem 2).

## Paper-to-Lean Correspondence

| Source Reference (`draft.tex`, `arXiv:2611.23180v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.1 (Generator `L`, $\dd(t)$, $\tmix$, $\wmix$, $\mu_\star$, $\gap$) | `abelianWalkGenerator`, `abelianWalkDist`, `abelianWalkMixTime`, `abelianWalkMixWindow`, `abelianWalkMinProb`, `abelianWalkSpectralGap` | `Defs` |
| Theorem 1 (line 97) | `Papers.arxiv_2611_23180.abelianWalkMixWindow_le_wmixBound` | `CutoffCriteria` |
| Section 1.2 (Cutoff definition, line 108) | `Papers.arxiv_2611_23180.AbelianWalkHasCutoff`, `hasContCutoff_of_abelianWalkHasCutoff` | `BasicBounds` |
| Corollary 1 (line 113) | `Papers.arxiv_2611_23180.abelianWalkHasCutoff_of_spectralGap_mul_stdMixTime_div_log` | `CutoffCriteria` |
| Product condition necessity (line 121) | `Papers.arxiv_2611_23180.tendsto_spectralGap_mul_stdMixTime_of_abelianWalkHasCutoff` | `CutoffCriteria` |
| Corollary 2 (line 134) | `Papers.arxiv_2611_23180.abelianWalkHasCutoff_iff_product_of_sparse` | `CutoffCriteria` |
| Theorem 2 (line 138) | `Papers.arxiv_2611_23180.theorem_two_sharpness` | `NearLogSharpness` |
| Section 2.1 (IDI definition, line 176) | `shannonEntropy`, `varentropy`, `abelianWalkEntropy`, `abelianWalkVarentropy` | `UniversalIDI`, `BasicBounds` |
| IDI window estimate (line 181) | `Papers.arxiv_2611_23180.abelianWalkMixWindow_mul_cube_le_idi` | `CutoffCriteria` |
| Theorem 3 (line 185) | `Papers.arxiv_2611_23180.abelianWalk_universal_idi` | `UniversalIDI` |
| Lemma 1 (line 208) | `Papers.arxiv_2611_23180.birthDeath_poincare_ennreal`, `birthDeath_poincare_real` | `PoincareBirthDeath` |
| Weight function (line 249) | `Papers.arxiv_2611_23180.phi`, `Papers.arxiv_2611_23180.phiWeight`, `Papers.arxiv_2611_23180.psiPoincare` | `PoincareBirthDeath` |
| Proposition 1 (line 252) | `Papers.arxiv_2611_23180.poisson_poincare_ennreal`, `poisson_poincare_real`, `poisson_poincare_real_of_bounded` | `PoissonPoincare` |
| Proof of Proposition 1 step (line 276) | `Papers.arxiv_2611_23180.prop1_proof_bound_counterexample` | `PoissonPoincare` |
| Proposition 2 (line 281) | `Papers.arxiv_2611_23180.poisson_tensor_poincare_ennreal`, `poisson_tensor_poincare_real`, `poisson_tensor_poincare_real_of_bounded` | `PoissonPoincare` |
| Proposition 3 (line 309) | `Papers.arxiv_2611_23180.abelianWalk_local_poincare` | `UniversalIDI` |
| Super-additivity (line 327) | `Papers.arxiv_2611_23180.phiWeight_sum_le`, `Papers.arxiv_2611_23180.phiWeight_tsum_le` | `PoincareBirthDeath` |
| Lemma 2 (line 354) | `Papers.arxiv_2611_23180.exists_eta_log_card_le_abelianWalkStdMixTime` | `BasicBounds` |
| Section 3.1 (Fourier transform, $\varrho$, line 397) | `Papers.arxiv_2611_23180.fourierTransformZMod`, `Papers.arxiv_2611_23180.spectralRadiusZMod` | `CyclicFourier` |
| Lemma 3 (line 405) | `Papers.arxiv_2611_23180.one_sub_spectralRadiusZMod_le_spectralGap`, `Papers.arxiv_2611_23180.zmod_tvDist_le_poisson_tail` | `CyclicFourier` |
| Lemma 4 (line 439) | `Papers.arxiv_2611_23180.prob_spectralRadiusZMod_randomSymmMeasure_ge_le`, `Papers.arxiv_2611_23180.exists_randomSymmMeasure_spectralRadius_lt` | `CyclicFourier` |
| Proposition 4 (line 464) | `Papers.arxiv_2611_23180.proposition_four_poly_sharpness` | `SharpnessExamples` |

## Verification

Built and checked with Lean `v4.36.0`:

- `lake build`
- `lake exe --no-build runLinter --no-build 'Papers.arxiv_2611_23180'`
- `lake exe --no-build axioms --module 'Papers.arxiv_2611_23180'` (uses only standard axioms
  `propext`, `Classical.choice`, and `Quot.sound`)

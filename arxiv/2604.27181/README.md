# Sidon-Type Inequalities for $p$-Adic Analogues of Rademacher Chaos

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: A. D. Kazakova
- **Source**: `arXiv:2604.27181v1` (`Sidon-property.tex`; staging metadata does not record an explicit `vN` suffix)
- **Module root**: `Papers.arxiv_2604_27181` (`Papers/arxiv_2604_27181/`)

## Formalization Notes

Source: A. D. Kazakova, *"Sidon-type inequalities for $p$-adic analogues of Rademacher chaos"*,
`arXiv:2604.27181` (`Sidon-property.tex`; staging metadata does not
record an explicit `vN` suffix).

### 1. Missing Selector Total-Variation Factor in Remark 1, Eq. (3.4)

- **Location**: Section 3, proof of Remark 1 (`Sidon-property.tex`, lines 380–383, Eq. (3.4) in
  `arXiv:2604.27181`).
- **Source statement**: For a polynomial
  $Q = \sum_{s=1}^d Q^{(s)}$ in the union of $s$-chaos systems ($1 \le s \le d$), where $Q^{(s)}$
  denotes the homogeneous $s$-chaos component, the proof invokes Lemma 2.2 to
  write
  $$
  \|Q^{(s)}\|_\infty \le \|Q\|_\infty.
  $$
- **Note**: Convolving $Q$ with the level-selector measure $\nu$ constructed in Lemma 2.2
  gives $Q^{(s)} = Q * \nu$, so Young's convolution inequality yields
  $\|Q^{(s)}\|_\infty \le \|\nu\| \cdot \|Q\|_\infty$. Because $\nu = \sum_{m=1}^d c_m \rho^{*m}$ is
  a signed/complex linear combination of convolution powers whose total variation $\|\nu\|$ exceeds
  $1$ in general, the unscaled bound $\|Q^{(s)}\|_\infty \le \|Q\|_\infty$ does not hold for
  arbitrary union chaos polynomials when $d \ge 3$.

  Concretely, for $p = 2$, $d = 3$, $s = 1$, and $N = 4$, consider on $[0, 1)$
  $$
  Q(x) = \sum_{k=0}^4 R_k(x) - \frac{1}{2} \sum_{0 \le k_1 < k_2 < k_3 \le 4} R_{k_1}(x) R_{k_2}(x) R_{k_3}(x),
  $$
  whose $1$-chaos component is $Q^{(1)}(x) = \sum_{k=0}^4 R_k(x)$ and whose $2$-chaos component is
  $0$. Since $R_k(x) \in \{-1, +1\}$ for $p = 2$, setting $S(x) = \sum_{k=0}^4 R_k(x) \in
  \{-5, -3, -1, 1, 3, 5\}$ gives the elementary symmetric cubic identity
  $$
  \sum_{0 \le k_1 < k_2 < k_3 \le 4} R_{k_1}(x) R_{k_2}(x) R_{k_3}(x) = \frac{S(x)^3 - 13\,S(x)}{6},
  $$
  and therefore
  $$
  Q(x) = \frac{S(x)\bigl(25 - S(x)^2\bigr)}{12} \in \{-4, -2, 0, 2, 4\}.
  $$
  Attaining $S(x) = 3$ (e.g. four $+1$ signs and one $-1$ sign) gives $|Q(x)| = 4$, so
  $\|Q\|_{L^\infty([0, 1))} = 4$, whereas attaining $S(x) = 5$ on $[0, 1/32)$ gives
  $\|Q^{(1)}\|_{L^\infty([0, 1))} = 5 > 4 = \|Q\|_{L^\infty([0, 1))}$.
- **Counterexample in Lean**: `Papers.arxiv_2604_27181.remarkOne_eq_lemma2_counterexample` and
  `Papers.arxiv_2604_27181.not_forall_unionChaos_level_norm_le` in
  `Papers/arxiv_2604_27181/MainResults.lean`.
- **Formalized statement**: Retaining the total-variation bound
  $\|\nu\| \le C_{\mathrm{Lem2}}(p, d, s)$ (`Papers.arxiv_2604_27181.lemmaTwoVarBound p d s`) gives
  $$
  \|Q^{(s)}\|_{L^\infty([0, 1))} \le C_{\mathrm{Lem2}}(p, d, s)\,\|Q\|_{L^\infty([0, 1))}
  $$
  (`Papers.arxiv_2604_27181.norm_vilenkinChaosPoly_level_le` and
  `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_level_le`), which depends only on $p$, $d$, and
  $s$. Substituting this bound into the remainder of the proof preserves the Remark 1 statement
  that $\bigsqcup_{s=1}^d A_s$ is a $\frac{2d}{d+1}$-Sidon system on $[0, 1)$
  (`Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystemWith`,
  `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystem`, and
  `Papers.arxiv_2604_27181.unionChaos_sidon_bound`).

## Source & Attribution

- **Title**: *Sidon-type inequalities for $p$-adic analogues of Rademacher chaos*
- **Author(s)**: Anna Kazakova
- **Copyright**: Copyright © 2026 Anna Kazakova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27181 (`arXiv:2604.27181`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all compiled definitions, lemmas, theorems, and remarks of
`arXiv:2604.27181` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). No custom axioms, open conjectures, or external megatheorems are assumed; in
particular, Blei's classical $\ell_{2d/(d+1)}$-Sidon inequality for $d$-th order Rademacher chaos
is proved unconditionally in `PaperLib.Analysis.Fourier.SidonChaos.ChaosSidon`.

For any integer base $p \ge 2$ and order $d \ge 1$, the generalized Rademacher functions on
$[0, 1)$ are

$$
R_k(x) := \exp\!\left(\frac{2\pi i}{p}\lfloor x p^{k+1}\rfloor\right), \qquad k \in \mathbb{N}_0,
$$

and the $d$-th order $p$-adic generalized Rademacher chaos is

$$
A_d := \bigl\{R_{k_1}^{l_1} \cdots R_{k_d}^{l_d} : 0 \le k_1 < \dots < k_d,\; l_1, \dots, l_d \in \{1, \dots, p - 1\}\bigr\}.
$$

The formalization establishes:

1. **Single-sequence $p$-adic chaos (Theorem 1)**: for every $p > 1$,
   $d \ge 1$, and digit sequence $J = (j_k)_{k=0}^\infty$ in $\{1, \dots, p - 1\}$, the subsystem
   $\{R_{k_1}^{j_{k_1}} \cdots R_{k_d}^{j_{k_d}} : k_1 < \dots < k_d\}$ is a
   $(\frac{2d}{d+1}, C_d)$-Sidon system on $([0, 1), \mathrm{Leb})$ with an explicit constant
   $C_d = 2^d C_{\mathrm{Blei}}(d)$ independent of $p$, $N$, the polynomial coefficients, and $J$.
2. **Full $d$-th order $p$-adic chaos (Theorem 2)**: for every $p > 1$ and
   $d \ge 1$, the full system $A_d$ is a $\frac{2d}{d+1}$-Sidon system on $([0, 1), \mathrm{Leb})$.
3. **Unions of chaos levels up to order $d$ (Remark 1)**: for every $p > 1$ and $d \ge 1$, the
   disjoint union $\bigsqcup_{s=1}^d A_s$ is a $\frac{2d}{d+1}$-Sidon system on
   $([0, 1), \mathrm{Leb})$ (after retaining the selector total-variation factor in the proof's
   level-projection step; see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper section | Source lines (`Sidon-property.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1: Introduction (Sidon systems, $R_k$, $A_d$, Paley set $N_d$) | 53–84 | `Papers.arxiv_2604_27181.Basic` | `MeasureTheory.IsQSidonSystemWith`, `MeasureTheory.IsQSidonSystem`, `MeasureTheory.IsSidonSystem`, `Papers.arxiv_2604_27181.genRademacher`, `Papers.arxiv_2604_27181.ChaosIndex`, `Papers.arxiv_2604_27181.chaosFunction`, `Papers.arxiv_2604_27181.singleJChaosFunction`, `Papers.arxiv_2604_27181.unionChaosFunction`, `Papers.arxiv_2604_27181.paleyIndex`, `Papers.arxiv_2604_27181.paleyChaosIndices`, `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_sum_eq_ofReal_norm` |
| Section 2: Constructions of measures (Riesz--Rademacher products, Lemmas 2.1 and 2.2) | 85–223 | `Papers.arxiv_2604_27181.MeasureConstruction` | `Papers.arxiv_2604_27181.integral_norm_rieszRademacherDensity`, `Papers.arxiv_2604_27181.rieszRademacherDensity_eq_genRademacher_ae`, `Papers.arxiv_2604_27181.lemmaOneMeasureFunctional`, `Papers.arxiv_2604_27181.det_vandermonde_lemmaOneNodeVal`, `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaOneMeasure`, `Papers.arxiv_2604_27181.exists_measure_selector_single_J`, `Papers.arxiv_2604_27181.exists_complexMeasure_selector_single_J`, `Papers.arxiv_2604_27181.lemmaTwoMeasureFunctional`, `Papers.arxiv_2604_27181.addFourierStieltjes_lemmaTwoMeasure`, `Papers.arxiv_2604_27181.exists_measure_level_selector`, `Papers.arxiv_2604_27181.exists_complexMeasure_level_selector` |
| Section 3: Main results (Theorems 1 and 2, Remark 1) | 224–392 | `Papers.arxiv_2604_27181.MainResults` | `Papers.arxiv_2604_27181.singleJChaosSidonConst`, `Papers.arxiv_2604_27181.singleJChaosFunction_isQSidonSystemWith`, `Papers.arxiv_2604_27181.singleJChaos_sidon_bound`, `Papers.arxiv_2604_27181.exists_singleJChaos_uniform_sidonConst`, `Papers.arxiv_2604_27181.padicChaosSidonConst`, `Papers.arxiv_2604_27181.chaos_decomposition_avg`, `Papers.arxiv_2604_27181.chaosFunction_isQSidonSystemWith`, `Papers.arxiv_2604_27181.chaos_sidon_bound`, `Papers.arxiv_2604_27181.eLpNormEssSup_chaos_level_le`, `Papers.arxiv_2604_27181.unionChaosSidonConst`, `Papers.arxiv_2604_27181.unionChaosFunction_isQSidonSystemWith`, `Papers.arxiv_2604_27181.unionChaos_sidon_bound`, `Papers.arxiv_2604_27181.remarkOne_eq_lemma2_counterexample` |

## Shared Mathematical Infrastructure (`PaperLib`)

General harmonic-analytic and probabilistic foundations developed alongside this formalization reside
in `PaperLib.Analysis.Fourier.SidonChaos`:

- `PaperLib.Analysis.Fourier.SidonChaos.SidonSystem`: measure-theoretic $\ell_q$-Sidon systems
  (`MeasureTheory.IsQSidonSystemWith`, `MeasureTheory.IsQSidonSystem`, `MeasureTheory.IsSidonSystem`)
  and structural permanence lemmas.
- `PaperLib.Analysis.Fourier.SidonChaos.ChaosSidon`: unconditional proof of Blei's
  $\ell_{2d/(d+1)}$-Sidon inequality for classical $d$-th order Rademacher chaos on the sign cube
  and on $[0, 1)$.
- `PaperLib.Analysis.Fourier.SidonChaos.RadonConvolution`: Banach-algebra convolution on
  `StrongDual ℂ C(G, ℂ)`, Young's $L^\infty$ inequality, and Banach--Alaoglu weak-$^*$ convergence
  from character convergence.
- `PaperLib.Analysis.Fourier.SidonChaos.VilenkinGroup`: the compact $p$-adic Vilenkin group
  $G_p = \mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$, normalized Haar probability measure, Paley
  characters, and measure-preserving bridge to $([0, 1), \mathrm{Leb})$.
- `PaperLib.Analysis.Fourier.SidonChaos.VilenkinRiesz`: generalized single-coordinate product
  probability measures and complex Riesz--Rademacher product measures on $G_p$.

# Depth Profile of Depth-Weighted Trees with Bounded Weights (`arXiv:2607.05366v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate lemmas, main theorems, and
counterexample construction of Emmanuel Kammerer, *Depth profile of depth-weighted trees with
bounded weights* (`arXiv:2607.05366v1`, `math.PR`, 2026), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  `arXiv:2607.05366v1` (`math.PR`, 2026), https://arxiv.org/abs/2607.05366.

All main results of `arXiv:2607.05366v1` (Theorem 1.1, Remark 1.2, Theorem 1.3, Proposition 1.4,
and Remark 3.14) hold as stated and are proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). During formalization, three minor local statement discrepancies
were identified in intermediate lemmas of Section 3 (`depth_weighted_trees.tex`). Each discrepancy
admits a straightforward local repair that preserves all downstream arguments; for each item we
provide both the amended theorem used downstream and a compiling counterexample theorem (together
with a standing-hypothesis non-vacuity witness) in
`Papers/arxiv_2607_05366/ErrataCounterexamples.lean`.

---

### Item 1 — Sign-Dependent Scaling by $c$ vs. $1 / c$ in Lemma 3.1 and Proposition 3.2

- **Source location**: Lemma 3.1 (label `lemme moment Lp martingale`,
  `depth_weighted_trees.tex:366–370`) and Proposition 3.2
  (label `prop controle increments martingale`, `depth_weighted_trees.tex:391–402`), in
  `arXiv:2607.05366v1`.
- **Literal statement**: Fix a compact set $K \subset \mathcal{E}$, $p \in (1, 2)$, and
  $\varepsilon \in (0, 2 - p)$, and write
  $\Delta(z) \coloneqq e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z)$. Lemma 3.1
  states
  $$\mathbb{E}\!\left(\frac{\mathcal{L}_n(p \mathrm{Re}(z) + (p - 1)\varepsilon)}{|C_n(z)|^p}\right)
    \le \exp\!\big((\Delta(z) / c)\log n + O(1)\big),$$
  and Proposition 3.2 states the same $(\Delta(z) / c)\log n + O(1)$ exponent in both the one-step
  bound $\mathbb{E}[|M_{n+1}(z) - M_n(z)|^p] \le n^{-1}\exp((\Delta(z)/c)\log n + O(1))$ and the
  window bound $\max_{0 \le k \le n} \mathbb{E}[|M_{n+k}(z) - M_n(z)|^p] \le
  \exp((\Delta(z)/c)\log n + O(1))$.
- **Note**: In the proof (`depth_weighted_trees.tex:386–388`), the deterministic sandwich
  $c \log n - O(1) \le \mathrm{h}_n \le (1 / c)\log n + O(1)$ (Equation (1.3)) is applied to upper
  bound $\Delta(z) \mathrm{h}_n$. When $\Delta(z) \ge 0$, $\Delta(z)\mathrm{h}_n \le
  (\Delta(z)/c)\log n + O(1)$; however, when $\Delta(z) < 0$ and $0 < c < 1$ (precisely the
  negative-exponent regime used in Proposition 3.4 to deduce $L^p$ convergence of $M_n(z)$ near the
  real axis), multiplying $\mathrm{h}_n \ge c \log n - O(1)$ by $\Delta(z) < 0$ reverses the
  inequality and yields $\Delta(z)\mathrm{h}_n \le c\,\Delta(z)\log n + O(1)$, which decays slower
  than $(\Delta(z)/c)\log n$.
- **Lean counterexamples and non-vacuity witness**:
  - Standing-hypothesis witness (`f(0) = 1/10`, `f(k) = 1` for `k ≥ 1`, `c = 1/10`):
    `Papers.arxiv_2607_05366.errataWeight_satisfies_hypotheses`.
  - Disproof of literal Lemma 3.1 (at $z = 0$, $p = 3/2$, $\varepsilon = 1/10$, where LHS is at
    least $n^{-3/2}$ while literal RHS is $O(n^{-4})$):
    `Papers.arxiv_2607_05366.not_lemma_3_1_literal_div_c`.
  - Simultaneous disproof of both displays of literal Proposition 3.2 (at $z = -\log 2$, $p = 3/2$,
    $\varepsilon = 1/10$, where $\mathbb{E}[|M_{n+1}(z) - M_n(z)|^{3/2}] = \Omega(n^{-5/2})$ while
    the literal window bound at $k = 1$ is $O(n^{-3})$ and the one-step bound is $O(n^{-4})$):
    `Papers.arxiv_2607_05366.not_prop_3_2_literal_div_c`.
- **Repair and downstream impact**: Replacing $\Delta(z) / c$ with
  `martingaleScaledDelta c p ε z = max (c * Δ(z)) (Δ(z) / c)` gives the sharp upper bound across
  both signs of $\Delta(z)$, formalized in
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.integral_profileLaplace_div_normProd_rpow_le`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.integral_profileMartingale_succ_sub_rpow_le`,
  and
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.integral_profileMartingale_window_sub_rpow_le`.
  Because $c \Delta(z)$ and $\Delta(z) / c$ share the exact same sign for $c > 0$, Proposition 3.4
  and all subsequent results remain unaffected.

---

### Item 2 — Omitted Additive $+ O(1)$ Term in the Second Part of Lemma 3.11

- **Source location**: Lemma 3.11 (label `lemme equivalent ps h n`,
  `depth_weighted_trees.tex:757–759`; see also Remark 1.2 at `depth_weighted_trees.tex:240`), in
  `arXiv:2607.05366v1`.
- **Literal statement**: "More precisely, we have
  $\mathrm{h}_n = \log n + O(\max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$ almost surely."
- **Note**: In standard asymptotic notation, $O(g_n)$ means $|\mathrm{h}_n - \log n| \le
  C g_n$ eventually. When $f \equiv 1$ ($c = 1$), $S_k = 0$ for every $k \in \mathbb{N}$, so
  $\max_{0 \le k \le d(\mathcal{T}_n)} |S_k| = 0$ identically, whereas
  $\mathrm{h}_n = \sum_{k=n_0}^{n-1} \frac{1}{k+1}$ omits the initial harmonic terms $k < n_0$ (plus
  the Euler--Mascheroni constant and $-\log M_\infty(0)$ from Lemma 2.2 and Lemma 3.7), leaving a
  strictly positive additive offset $|\mathrm{h}_n - \log n| \ge 13 / 12$ for all $n \ge n_0$.
- **Lean counterexample and non-vacuity witness**:
  - Standing-hypothesis witness (`unitWeight`, $f \equiv 1$, $c = 1$):
    `Papers.arxiv_2607_05366.unitWeight_satisfies_hypotheses`.
  - Disproof of literal Lemma 3.11 without $+ O(1)$:
    `Papers.arxiv_2607_05366.not_lemma_3_11_literal_without_const`.
- **Repair and downstream impact**: Including the additive $+ O(1)$ term yields
  $|\mathrm{h}_n - \log n| \le C + \max_{0 \le k \le d(\mathcal{T}_n)} |S_k|$ a.s., formalized in
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le` (and
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le_of_periodic`
  for Remark 1.2). Notice Remark 1.2 itself writes "$\mathrm{h}_n = \log n + O(1)$" for periodic
  weights, confirming that $+ O(1)$ was intended.

---

### Item 3 — Upper Endpoint $\beta_+ < 1$ vs. $\beta_+ \le 1$ in Theorem 3.13

- **Source location**: Theorem 3.13 (label `th edgeworth expansion`,
  `depth_weighted_trees.tex:870–889`), in `arXiv:2607.05366v1`.
- **Literal statement**: "For all $\beta_- < \beta_+ \le 1$, there exists $\eta > 0$ such that on
  the event that $M_\infty$ does not vanish on $(\beta_-, \beta_+)$, the following holds almost
  surely: ... (A2) Locally uniformly on $\{\beta + i u;\ \beta \in (\beta_-, \beta_+),\ u \in
  (-\eta, \eta)\}$, we have $W_n(z) \coloneqq e^{-e^z \mathrm{h}_n} \mathcal{L}_n(z) \to W_\infty(z)
  \coloneqq e^{c(z)} M_\infty(z)$ ..."
- **Note**: At the boundary $\beta_+ = 1$, for every $\eta > 0$ the open strip
  $S(\beta_-, 1, \eta) = (\beta_-, 1) + i(-\eta, \eta)$ reaches $\mathrm{Re}(z) \to 1^-$ at fixed
  nonzero imaginary parts $u \in (0, \min(\eta / 2, 1)]$, exiting every convergence strip
  $\mathcal{E}_\beta = \{z : \mathrm{Re}(z) < 1 - 2\beta,\ |\mathrm{Im}(z)| < \beta / 2\}$ of
  Proposition 3.4. Concretely, for $f \equiv 1$ ($c = 1$), the conditioning event
  $\{\forall x \in (\beta_-, 1), M_\infty(x) \neq 0\}$ has probability `1`, yet for $u =
  \min(\eta / 2, 1)$ and $x = \max((\beta_- + 1)/2, 1 - (1 - \cos u)/4) \in (\beta_-, 1)$, the
  one-step jump $W_{n+1}(x + i u) - e^{-e^{x+iu}/(n+1)} W_n(x + i u)$ has modulus
  $\exp(x D_{n+1} - e^x \cos(u)\,\mathrm{h}_{n+1})$, which diverges to $+\infty$ along the
  infinitely many record-depth steps $d(\mathcal{T}_{n+1}) > d(\mathcal{T}_n)$ since
  $x e - e^x \cos u > 0$.
- **Lean counterexamples and non-vacuity witnesses**:
  - Full-measure non-vacuity of the conditioning event for $f \equiv 1$
    ($\mathbb{P}(\forall x < 1, M_\infty(x) \neq 0) = 1$):
    `Papers.arxiv_2607_05366.ae_forall_lt_one_canonical_unit_ne_zero` and
    `Papers.arxiv_2607_05366.canonical_unit_nonvanishing_prob_eq_one`.
  - Disproof of Assumption (A2) and of the literal four-part statement of Theorem 3.13 at
    $\beta_+ = 1$:
    `Papers.arxiv_2607_05366.not_theorem_3_13_A2_at_beta_plus_one` and
    `Papers.arxiv_2607_05366.not_theorem_3_13_literal_at_beta_plus_one`.
- **Repair and downstream impact**: Restricting Theorem 3.13 to $\beta_- < \beta_+ < 1$ (matching
  the prose introduction immediately preceding Theorem 3.13 at `depth_weighted_trees.tex:869`,
  "on every open interval $(\beta_-, \beta_+) \subset (-\infty, 1)$", where strict boundedness away
  from $1$ places $S(\beta_-, \beta_+, \eta)$ inside $\mathcal{E}_{\beta_s}$) makes all four
  conditions (A1)--(A4) hold, formalized in
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.theorem_edgeworth_hypotheses`. Moreover,
  Equation (3.17) (`depth_weighted_trees.tex:894–903`) holds as written for all
  $\beta_- < \beta_+ \le 1$ because any compact subset $K \subset (\beta_-, 1)$ satisfies
  $\sup K < 1$ and therefore lies inside $(\beta_-, \beta_+')$ with $\beta_+' = (\sup K + 1) / 2 <
  1$; this is proved in full generality for $\beta_+ \le 1$ in
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_universal_edgeworth_expansion`.

## Source & Attribution

- **Title**: *Depth profile of depth-weighted trees with bounded weights*
- **Author(s)**: Emmanuel Kammerer
- **Copyright**: Copyright © 2026 Emmanuel Kammerer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05366 (`arXiv:2607.05366v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, corollary, lemma, and remark in `arXiv:2607.05366v1` is formalized in
`namespace Papers.arxiv_2607_05366` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom or external literature axioms:

- **Holomorphic martingale convergence and growth** (Section 3.1, Lemma 3.3, citing Sénizergues
  2021) is proved from first principles in `PaperLib.Probability.Martingale.{HilbertLp,CauchyDoob,HolomorphicGrowth,HolomorphicLimit}` via Biggins' $L^p$ inequality, Hilbert-space $L^2$ orthogonality, Cauchy integral formulas on discs, and Doob's martingale convergence theorem.
- **Mod-$\phi$ / lattice Edgeworth expansions** (Section 3.3, citing Kabluchko--Marynych--Sulzbach
  2017, Theorem 2.1) are proved from first principles in `PaperLib.Probability.CentralLimitTheorem.ProfileEdgeworth.{LaplaceHermite,Polynomials,SaddleBound,Expansion}` via Fourier inversion on $[-\pi, \pi]$, Taylor expansion of the cumulant generating function, Hermite/Bell polynomial identities, and Gaussian saddle-point integration.
- **Formalization notes (`## Formalization Notes`)**: Three minor local statement discrepancies in intermediate
  Section 3 lemmas (sign-dependent scaling by $c$ vs. $1 / c$ in Lemma 3.1 and Proposition 3.2; an
  omitted additive $+ O(1)$ term in Lemma 3.11; and $\beta_+ < 1$ vs. $\beta_+ \le 1$ in Theorem
  3.13, whereas Equation (3.17) holds for all $\beta_+ \le 1$) are locally repaired so that all main
  results hold as stated, and are accompanied by compiling counterexamples and non-vacuity witnesses
  in `Papers/arxiv_2607_05366/ErrataCounterexamples.lean`. See `## Formalization Notes`
  for details.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_05366/Tree.lean` | Rooted recursive trees `RecursiveTree n`, vertex depth $d(v)$, maximal depth $d(\mathcal{T}_n)$, level profile $\mathbb{L}_n(k)$, log-weight sum $S_n$, `IsBoundedWeight`, `HasErgodicLogWeight`, total weight $Z_n$, base index $n_0$, and harmonic sum $\mathrm{h}_n$ (Eqs. (1.2)–(1.3)) |
| `Papers/arxiv_2607_05366/Process.lean` | Natural filtration `treeFiltration`, attachment law `IsDepthWeightedTreeProcess`, scale invariance, finite-horizon marginal uniqueness, and canonical product-space realization `canonicalTree` |
| `Papers/arxiv_2607_05366/Martingale.lean` | Weighted profile Laplace transform `profileLaplace`, Lemma 2.1 (`condExp_profileLaplace_succ`), normalizing product `normProd`, and profile martingale `profileMartingale` |
| `Papers/arxiv_2607_05366/Normalizer.lean` | Asymptotic behavior $C_n(z) = \exp(e^z \mathrm{h}_n + c(z) + O(1/n))$ on $\mathcal{E}'$ (Lemma 2.2) |
| `Papers/arxiv_2607_05366/MartingaleIncrements.lean` | Amended Lemma 3.1, conditional increment bounds (Eqs. (3.3)–(3.4)), amended Proposition 3.2, and Lemma 3.3 |
| `Papers/arxiv_2607_05366/MartingaleConvergence.lean` | Uniform almost-sure and $L^1$ holomorphic martingale convergence with polynomial rate and $L^p$ boundedness on $\mathcal{E}_\beta$ (Proposition 3.4) |
| `Papers/arxiv_2607_05366/ZeroFreeOrigin.lean` | Subtree martingale reflection, Laplace lower bounds, and almost-sure positivity $M_\infty(0) > 0$ with countable isolated real zeros on $(-\infty, 1)$ (Lemma 3.5, Corollary 3.6, Lemma 3.7) |
| `Papers/arxiv_2607_05366/NormalizerAsymptotics.lean` | Conditional increment variant (Lemma 3.9), $\mathrm{h}_n \sim \log n$ and repaired logarithmic error bound (Lemma 3.11), and periodic-weight corollary (Remark 1.2) |
| `Papers/arxiv_2607_05366/HarmonicMoments.lean` | Exponential tail bounds for $d(\mathcal{T}_n)$ and polynomial moment bounds for $e^{\alpha \mathrm{h}_n}$ and $\mathcal{L}_n(0)^\alpha$ (Eqs. (3.10)–(3.11), Lemma 3.10) |
| `Papers/arxiv_2607_05366/Concentration.lean` | Off-axis martingale growth control (Lemma 3.12) and off-axis Laplace integral decay (Lemma 3.8) |
| `Papers/arxiv_2607_05366/EdgeworthProfile.lean` | Repaired KMS Edgeworth verification (Theorem 3.13 for $\beta_+ < 1$), universal Edgeworth expansion for $\beta_+ \le 1$ (Eq. (3.17)), local Gaussian limit (Eq. (3.18)), and large-deviation profile asymptotics (Eq. (3.19)) |
| `Papers/arxiv_2607_05366/MainProfile.lean` | **Theorem 1.1** (`theorem_profile`), **Theorem 1.3** (`ae_tendsto_typical_depth_count_div`, `tendsto_uniform_vertex_depth_prob`, `tendstoInMeasure_uniform_vertex_depth`), and Remark 3.14 |
| `Papers/arxiv_2607_05366/Coupling.lean` | Monotone pair coupling for truncated `{1, 3}`-weights (Lemma 4.1) and uniform typical-depth concentration across coupled horizons (Lemma 4.2) |
| `Papers/arxiv_2607_05366/Counterexample.lean` | Sub-exponential tail bound $\mathbb{P}(d(\mathcal{T}^{(n)}_n) \ge \frac{5}{2}\log n) \to 0$ (Lemma 4.3) and alternating-block weight construction proving **Proposition 1.4** (`proposition_counterexample`) |
| `Papers/arxiv_2607_05366/ThreeStreamUrn.lean` | Three-stream Pólya-urn recursive grafting decomposition of uniform random recursive trees ($f \equiv 1$) |
| `Papers/arxiv_2607_05366/UnitZeroFree.lean` | Simultaneous almost-sure nonvanishing of $M_\infty$ on $(-\infty, 1)$ for uniform random recursive trees |
| `Papers/arxiv_2607_05366/ErrataCounterexamples.lean` | Genuine-carrier counterexamples and standing-hypothesis non-vacuity witnesses for all three items in `## Formalization Notes` |
| `Papers/arxiv_2607_05366.lean` | Top-level umbrella re-exporting all modules |

## Paper-to-Lean Correspondence

| Paper Result (`depth_weighted_trees.tex`) | Lean Declaration(s) in `Papers.arxiv_2607_05366` |
|:--- |:--- |
| **Theorem 1.1** (label `theoreme profil`, lines 225–237) | `IsDepthWeightedTreeProcess.theorem_profile`, `IsDepthWeightedTreeProcess.ae_tendsto_treeDepth_div_log` |
| **Remark 1.2** (lines 240–241) | `IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le_of_periodic` |
| **Theorem 1.3** (label `th hauteur sommet typique`, lines 243–249) | `IsDepthWeightedTreeProcess.tendstoInMeasure_uniform_vertex_depth`, `IsDepthWeightedTreeProcess.tendsto_uniform_vertex_depth_prob`, `IsDepthWeightedTreeProcess.ae_tendsto_typical_depth_count_div` |
| **Proposition 1.4** (label `lemme contre-exemple`, lines 253–258) | `proposition_counterexample`, `IsDepthWeightedTreeProcess.ae_liminf_limsup_counterexampleWeight` |
| **Lemma 2.1** (label `lemme martingale`, lines 271–287) | `IsDepthWeightedTreeProcess.condExp_profileLaplace_succ`, `IsDepthWeightedTreeProcess.condExp_profileMartingale_succ`, `IsDepthWeightedTreeProcess.martingale_profileMartingale_shift`, `IsDepthWeightedTreeProcess.martingale_profileMartingale_max` |
| **Lemma 2.2** (label `lemme equivalent C n`, lines 305–354) | `normProd_asymptotic_O1`, `normProd_asymptotic_limitLogConst`, `differentiableOn_limitLogConst`, `normProd_ratio_asymptotic` |
| **Lemma 3.1** (label `lemme moment Lp martingale`, lines 361–370) | `norm_profileMartingale_rpow_le`, `IsDepthWeightedTreeProcess.integral_profileLaplace_div_normProd_rpow_le` (repaired; counterexample `not_lemma_3_1_literal_div_c`) |
| **Proposition 3.2** (label `prop controle increments martingale`, lines 391–402) | `IsDepthWeightedTreeProcess.integral_profileMartingale_succ_sub_rpow_le`, `IsDepthWeightedTreeProcess.integral_profileMartingale_window_sub_rpow_le` (repaired; counterexample `not_prop_3_2_literal_div_c`) |
| **Lemma 3.3** (label `lemme 37`, lines 435–465) | `holomorphic_martingale_growth_lemma`, `holomorphic_martingale_limit_lemma` |
| **Proposition 3.4** (label `prop cv unif martingale`, lines 467–520) | `IsDepthWeightedTreeProcess.proposition_cv_unif_martingale`, `IsDepthWeightedTreeProcess.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain`, `IsDepthWeightedTreeProcess.bdd_lp_profileMartingale_on_stripE` |
| **Lemma 3.5** (label `lemme controle hauteur totale`, lines 527–603) | `IsDepthWeightedTreeProcess.tendsto_integral_exp_treeDepth_div`, `IsDepthWeightedTreeProcess.bdd_integral_exp_treeDepth_div`, `IsDepthWeightedTreeProcess.ae_eventually_treeDepth_le` |
| **Corollary 3.6** (label `cor controle transformee de Laplace`, lines 605–627) | `IsDepthWeightedTreeProcess.ae_tendsto_log_profileLaplace_zero` |
| **Lemma 3.7** (label `lemme limite non nulle`, lines 629–684) | `IsDepthWeightedTreeProcess.ae_pos_profileMartingaleLimit_zero`, `IsDepthWeightedTreeProcess.ae_countable_isolated_zeros_limit` |
| **Lemma 3.8** (label `lemme controle queue integrale`, lines 688–695 and 836–866) | `IsDepthWeightedTreeProcess.ae_profileLaplace_tail_integral_bigO`, `IsDepthWeightedTreeProcess.ae_profileLaplace_tail_setIntegral_bigO`, `IsDepthWeightedTreeProcess.ae_profileLaplace_tail_sup_bigO` |
| **Lemma 3.9** (label `lemme variante controle increments martingale`, lines 697–722) | `IsDepthWeightedTreeProcess.bdd_dyadicScaledCondIncrement`, `IsDepthWeightedTreeProcess.dyadicScaledCondIncrement_bounds_of_compact` |
| **Lemma 3.10** (label `lemme moment exponentiel h n`, lines 724–755) | `IsDepthWeightedTreeProcess.tendsto_log_integral_exp_invWeightSum`, `IsDepthWeightedTreeProcess.bdd_integral_exp_mul_invWeightSum`, `IsDepthWeightedTreeProcess.bdd_integral_profileLaplace_zero_rpow` |
| **Lemma 3.11** (label `lemme equivalent ps h n`, lines 757–772) | `IsDepthWeightedTreeProcess.ae_tendsto_invWeightSum_div_log`, `IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le` (repaired; counterexample `not_lemma_3_11_literal_without_const`) |
| **Lemma 3.12** (label `lemme controle uniforme martingale queue`, lines 774–834) | `IsDepthWeightedTreeProcess.ae_martingale_tail_sub_baseStep_bigO` |
| **Theorem 3.13** (label `th edgeworth expansion`, lines 870–893) & Eqs. (3.17)–(3.19) | `IsDepthWeightedTreeProcess.theorem_edgeworth_hypotheses` (repaired to $\beta_+ < 1$; counterexample `not_theorem_3_13_literal_at_beta_plus_one`), `IsDepthWeightedTreeProcess.ae_universal_edgeworth_expansion`, `IsDepthWeightedTreeProcess.ae_edgeworth_expansion_profile`, `IsDepthWeightedTreeProcess.ae_edgeworth_expansion_profile_iSup`, `IsDepthWeightedTreeProcess.ae_local_limit_profile`, `IsDepthWeightedTreeProcess.ae_universal_large_deviation_profile`, `IsDepthWeightedTreeProcess.ae_large_deviation_profile` |
| **Remark 3.14** (label `more precise behaviour of h n`, lines 966–970) | `IsDepthWeightedTreeProcess.exists_shrinking_window_profile_equiv`, `IsDepthWeightedTreeProcess.ae_invWeightSum_sub_log_add_logWeightSum` |
| **Lemma 4.1** (label `lemma coupling`, lines 979–1001) | `lemma_coupling`, `coupledTreeFirst_isDepthWeightedTreeProcess`, `coupledTreeSecond_isDepthWeightedTreeProcess` |
| **Lemma 4.2** (label `lemme hauteur sommet typique`, lines 1004–1016) | `lemma_typical_depth_coupled` |
| **Lemma 4.3** (label `lemme hauteur au plus cinq demi`, lines 1018–1070) | `lemma_depth_le_five_halves`, `lemma_depth_le_five_halves_canonical` |

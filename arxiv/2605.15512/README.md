# Auto-Conditioned Frank-Wolfe Algorithms (`arXiv:2605.15512v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Auto-Conditioned Frank-Wolfe Algorithms* by Khanh-Hung Giang-Tran,
Soroosh Shafiee, and Nam Ho-Nguyen (`arXiv:2605.15512v2`).

## Source & Attribution

- **Title**: *Auto-Conditioned Frank-Wolfe Algorithms*
- **Author(s)**: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam Ho-Nguyen
- **Copyright**: Copyright © 2026 Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam Ho-Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15512 (`arXiv:2605.15512v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical sections of `unified.tex` (`arXiv:2605.15512v2`,
Sections 1–4, covering Algorithms 1–5, Assumptions 1–8, Conditions 1–2, Definitions 1–3,
Lemmas 1–11, Theorems 1–4, and Corollaries 1–2, together with full-sequence specializations across
all four subroutines) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with a concrete counterexample and sharp linear-growth repair
for Corollary 1 documented under `## Formalization Notes`. Section 5 (`Numerical Results`) consists
of empirical benchmark experiments and plots and contains no mathematical theorems.

## Formalization Notes

- **Corollary 1 (Section 3.1, `unified.tex:860-865`, `arXiv:2605.15512v2`):**
  The literal statement of Corollary 1 assumes Assumptions 1–2 (dictionary representation and
  Lipschitz gradient) and Conditions 1–2 (damping schedule and subroutine admissibility),
  where Condition 2 (`unified.tex:309-318`) requires only that the good-iteration
  set $\mathcal{G}$ be infinite without lower-bounding the growth rate of
  $|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]|$. Under Condition 2 alone, the minimum stationarity
  measure satisfies $\min_{k \in [t]} \nabla f(x_k)^\top d_k \to 0$ as $t \to \infty$
  (`Papers.arxiv_2605_15512.acFw_min_stationarity_tendsto_zero`), whereas the quantitative
  $O(1 / \sqrt{t})$ rate relies on a linear growth lower bound
  $|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b$ ($a > 0$, $b \ge 0$), as noted in the
  preceding prose (`unified.tex:858`) and stated explicitly in Corollary 2
  (Section 3.2, `unified.tex:1016-1027`).
  - **Counterexample (standard Lean axioms):**
    `Papers.arxiv_2605_15512.cor_nonconvex_counterexample`
    (`Papers/arxiv_2605_15512/Witnesses.lean`) exhibits a 2D instance on
    $E_2 = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
    $\mathcal{A} = \{0, e_0, e_1\}$ (compact with diameter $D_{\mathcal{A}} = \sqrt{2}$),
    $\mathcal{X} = \mathrm{conv}(\mathcal{A})$,
    $f(x) = \frac{1}{2}\|x\|_2^2 + \frac{1}{2}\langle e_1, x\rangle + \frac{1}{2}\max\!\left(0,\, \frac{9}{8}\langle e_1 - e_0, x\rangle - \frac{5}{8}\right)^2$
    (with $L = 4$-Lipschitz gradient, minimized over $\mathcal{X}$ at $x^\star = 0$),
    Algorithm 1 initialization $x_{-1} = e_1 \in \mathcal{A}$,
    $x_0 = e_0 \in \arg\min_{v \in \mathcal{A}} \nabla f(x_{-1})^\top v$,
    $L_0 = \ell(x_{-1}, x_0) = 2 \le L$, constant damping $r_t = 1$, $\eta = 3/2$, and an
    admissible Frank-Wolfe-direction subroutine (`Papers.arxiv_2605_15512.sparseCfwSubroutine`)
    with $\mathcal{G} = \{64^m : m \in \mathbb{N}\}$ and $\mathcal{I}_\eta = \mathbb{N}$. Every
    hypothesis of literal Corollary 1 and Algorithm 1 holds (with
    $x_t = (1/2)^{|\{k < t : k \in \mathcal{G}\}|} e_0$ and $L_t = 2$ for all $t$), yet at
    $t = 64^m$ we have $\min_{k \le t} \nabla f(x_k)^\top d_k = (1/4)^m$ while
    $1 / \sqrt{t} = (1/8)^m$, so $\min_{k \le t} \nabla f(x_k)^\top d_k$ is not $O(1 / \sqrt{t})$.
  - **Sharp repair and downstream specializations:**
    Adding the linear growth bound $|\mathcal{G} \cap \mathcal{I}_\eta \cap [t]| \ge a t - b$
    ($a > 0$, $b \ge 0$), `Papers.arxiv_2605_15512.acFw_nonconvex_rate_of_linear_good` and
    `Papers.arxiv_2605_15512.acFw_nonconvex_isBigO_of_linear_good`
    (`Papers/arxiv_2605_15512/GeneralConvergence.lean`) establish the explicit and asymptotic
    $O(1 / \sqrt{t})$ bounds. Combining this with Lemmas 5–8 yields the full-sequence
    $O(1 / \sqrt{t})$ guarantees for all four subroutines in
    `Papers/arxiv_2605_15512/LinearConvergence.lean`:
    `Papers.arxiv_2605_15512.cfw_nonconvex_isBigO`,
    `Papers.arxiv_2605_15512.mp_nonconvex_isBigO`,
    `Papers.arxiv_2605_15512.pfw_nonconvex_isBigO`, and
    `Papers.arxiv_2605_15512.afw_nonconvex_isBigO`.
- **Standing framework conventions:**
  Positivity $0 < L_0 \le L$ from Lemma 3 (significant-descent index bound, `unified.tex:263`),
  nonnegativity $0 \le \nabla f(x_t)^\top d_t$ from `unified.tex:26`, and existence of a nonzero
  dictionary atom $\exists a \in \mathcal{A},\, a \neq 0$ in Definition 3 (minimal directional width,
  `unified.tex:1401-1411`) and Lemma 11(i) (Matching Pursuit quadratic gap bound,
  `unified.tex:1436-1442`) are stated explicitly as hypotheses. Joint non-vacuity of all
  hypotheses is witnessed on non-degenerate 2D domains in
  `Papers.arxiv_2605_15512.witness_crossPolytope_all_hypotheses` and
  `Papers.arxiv_2605_15512.witness_closedBall_theorem3`.

## Module Map

| Module | Contents | Paper Correspondence (`unified.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2605_15512.lean` | Umbrella re-export | Entire paper (Sections 1–4) |
| `Framework.lean` | Local Lipschitz estimator, Algorithm 1 trajectory, index sets $\mathcal{I}_\eta$ and $\mathcal{G}$, Conditions 1–2, Lemmas 2–4 | Section 1 (local estimator $\ell$); Section 2 (Algorithm 1, Definition 1, Condition 1, Lemma 2, Lemma 3, Condition 2, Lemma 4) |
| `Damping.lean` | Explicit damping schedule $r_t$ and admissibility | Section 2 (canonical damping schedule $r_t$, Lemma 1) |
| `BasicSubroutines.lean` | Closed-Loop Frank-Wolfe (Algorithm 2) and Matching Pursuit (Algorithm 3), regular dictionary, atomic radius, polar inequality | Section 2.1 (Algorithm 2, Lemma 5); Section 2.2 (Algorithm 3, Assumption 3, Lemma 6) |
| `ActiveSet.lean` | Finite active-set convex representations (`IsActiveSetRep`), away-oracle interface (`IsAmoFor`), shared acceptance helpers | Section 2.3–2.4 active-set mechanics |
| `PairwiseSubroutine.lean` | Pairwise Frank-Wolfe (Algorithm 4), active-set invariants, cardinality/good-step lower bound | Section 2.3 (Algorithm 4, Assumption 4, Lemma 7) |
| `AwayStepSubroutine.lean` | Away-Step Frank-Wolfe (Algorithm 5), active-set invariants, good-step lower bound | Section 2.4 (Algorithm 5, Lemma 8) |
| `GeneralConvergence.lean` | Nonconvex stationarity bounds (Theorem 1); asymptotic stationarity and linear-growth $O(1/\sqrt{t})$ rate (repaired Corollary 1); subsequence-to-full-sequence translation (Lemma 9); convex $O(1/t)$ subsequence rate (Theorem 2); full-sequence inheritance (Corollary 2) | Section 3.1: Theorem 1, repaired Corollary 1; Section 3.2: Assumption 5, Lemma 9, Theorem 2, Corollary 2 |
| `Acceleration.lean` | Strongly convex domains, uniform gradient lower bound, intermediate recursion, accelerated $O(1/t^2)$ and linear rates for Closed-Loop FW | Section 4.1 (Assumptions 6–8, Lemma 10, Theorem 3) |
| `GeometricQuantities.lean` | Geometric strong convexity $\mu_{\mathcal{A}}$, minimal directional width $w_{\mathcal{A}}$, positivity, quadratic error bounds for MP/PFW/AFW | Section 4.2 (Definitions 2–3, Lemma 11) |
| `LinearConvergence.lean` | Linear convergence for MP/PFW/AFW (Theorem 4) and full-sequence specializations of repaired Corollary 1, Corollary 2, Theorem 3, and Theorem 4 across all four subroutines | Section 4.2 (Theorem 4); subroutine specializations of repaired Corollary 1, Corollary 2, and Theorems 3–4 |
| `Witnesses.lean` | Joint non-vacuity witnesses on $\mathbb{R}^2$ (cross-polytope and closed unit ball) and literal Corollary 1 counterexample on $\mathbb{R}^2$ | Non-vacuity witnesses (Assumptions 1–8, Conditions 1–2, Theorem 3) and literal Corollary 1 counterexample |

## Main Declarations

- `Papers.arxiv_2605_15512.paperDamping`, `isAdmissibleDamping_paperDamping` (Lemma 1)
- `Papers.arxiv_2605_15512.acFwL_le_L` (Lemma 2)
- `Papers.arxiv_2605_15512.index_bound_sigDescentSet` (Lemma 3)
- `Papers.arxiv_2605_15512.acFw_one_step`, `acFw_descent_sig`, `acFw_descent_good_sig`,
  `frankWolfeGap_convex_ge` (Lemma 4)
- `Papers.arxiv_2605_15512.cfw_isAdmissibleSubroutine`, `cfw_good_sig_card_ge` (Lemma 5)
- `Papers.arxiv_2605_15512.mp_isAdmissibleSubroutine`, `mp_good_sig_card_ge` (Lemma 6)
- `Papers.arxiv_2605_15512.pfw_isAdmissibleSubroutine`, `pfw_good_sig_card_ge` (Lemma 7)
- `Papers.arxiv_2605_15512.afw_isAdmissibleSubroutine`, `afw_good_sig_card_ge` (Lemma 8)
- `Papers.arxiv_2605_15512.acFw_nonconvex_stationarity` (Theorem 1)
- `Papers.arxiv_2605_15512.acFw_min_stationarity_tendsto_zero`,
  `acFw_nonconvex_rate_of_linear_good`, `acFw_nonconvex_isBigO_of_linear_good`,
  `cor_nonconvex_counterexample` (Corollary 1 repair and counterexample)
- `Papers.arxiv_2605_15512.goodSigIndex_le_of_ncard_ge` (Lemma 9)
- `Papers.arxiv_2605_15512.acFw_convex_subseq_rate` (Theorem 2)
- `Papers.arxiv_2605_15512.acFw_convex_full_sequence` (Corollary 2)
- `Papers.arxiv_2605_15512.cfw_intermediate_identity_grad`,
  `cfw_intermediate_identity_strongConvex` (Lemma 10)
- `Papers.arxiv_2605_15512.cfw_accelerate_sublinear`, `cfw_accelerate_linear` (Theorem 3)
- `Papers.arxiv_2605_15512.quadratic_gap_mp`, `quadratic_gap_pairwise`, `quadratic_gap_away` (Lemma 11)
- `Papers.arxiv_2605_15512.mp_accelerate_linear`, `pfw_accelerate_linear`,
  `afw_accelerate_linear`, and full-sequence counterparts (Theorem 4)
- `Papers.arxiv_2605_15512.witness_crossPolytope_all_hypotheses`,
  `witness_closedBall_theorem3` (joint non-vacuity witnesses)

# Universal Inequalities for Dirichlet Eigenvalues on Convex Domains (`arXiv:2604.11114`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kei Funano's paper *"Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain"* (`arXiv:2604.11114`).

## Source & Attribution

- **Title**: *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain*
- **Author(s)**: Kei Funano
- **Copyright**: Copyright © 2026 Kei Funano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11114v1 (`arXiv:2604.11114v1`); arXiv math.SP (2026), published 2026-04-13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems, lemmas, corollaries, preliminaries, and counterexamples are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. Every compiled mathematical theorem, proposition, lemma, claim, corollary, and counterexample in `main.tex` (original language: English) is formalized faithfully in `namespace Papers.arxiv_2604_11114`, including full proofs for `Theorem 1.2` (omitted in the preprint by reference to the proof of `Theorem 1.1`) and self-contained proofs of the Section 2 cited ingredients (Hatcher's orthotope sandwich, ball-inradius upper bound, Hersch–Protter lower bound, Berezin–Li–Yau inequality) and Watson's first Bessel zero upper bound.

Three proof-level and literature-citation discrepancies encountered in `main.tex` are documented with verified Lean counterexamples and repaired proofs in [Formalization Notes](#formalization-notes): (1) the corner-inradius bound inside the Section 3 covering proofs (`Lemma 3.1` and `Lemma 3.3`, repaired via direct lattice-ellipsoid counting so the exact statements of `Lemma 3.1`, `Lemma 3.3`, `Theorem 1.1`, `Theorem 1.2`, and `Corollary 1.3` remain valid for all dimensions $n \ge 1$), (2) the $n = 1$ dimension case of an intermediate Gamma-function inequality in `Lemma 3.1`, and (3) misprinted constants in two cited inequalities in Section 4 (`(4.1)`/`(4.2)` and `(4.7)`).

## Module Map

### Paper Modules (`Papers/arxiv-2604.11114/`)

| File | Role |
| :--- | :--- |
| [Papers/arxiv-2604.11114.lean](Papers/arxiv_2604_11114/) | Root export importing all paper submodules |
| [Defs.lean](Papers/arxiv_2604_11114/Defs.lean) | Paper constants, Bessel lower bounds, exact orthotope spectra/inradii, counting–eigenvalue sandwiches, `IsOpenOrthotope` |
| [OrthotopeLemmas.lean](Papers/arxiv_2604_11114/OrthotopeLemmas.lean) | `Lemma 3.1`, `Claim 3.2`, `Lemma 3.3`, $n \ge 2$ covering estimate, and Section 3 errata counterexamples |
| [MainTheorems.lean](Papers/arxiv_2604_11114/MainTheorems.lean) | Section 2 preliminaries, `Theorem 1.1`, `Theorem 1.2`, counterexample $\Omega_k = (0, k) \times (0, 1)$, `Corollary 1.3`, and non-vacuity witnesses |
| [PreviousResultsAndErrata.lean](Papers/arxiv_2604_11114/PreviousResultsAndErrata.lean) | Section 4 Watson Bessel bound, universal inequality comparisons `(4.2)–(4.7)`, and Section 4 misprint disproofs |
| [Formalization Notes](#formalization-notes) | Formalized statement/proof discrepancies and repairs |

### Reusable `PaperLib` Modules Added

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib.Analysis.Spectral.DirichletMaxMin.Invariance` | Affine isometry invariance and positive dilation scaling laws for variational Dirichlet eigenvalues and counting functions |
| `PaperLib.Analysis.Spectral.DirichletMaxMin.BallInradius` | Attainment of domain inradius, ball first-eigenvalue Bessel upper bound, and $\lambda_1(\Omega) \le (j_{d/2-1, 1} / \mathrm{inrad}(\Omega))^2$ |
| `PaperLib.Analysis.Spectral.DirichletMaxMin.BerezinLiYau` | Berezin–Li–Yau lower bound for finite sums and individual Dirichlet eigenvalues on bounded open domains |
| `PaperLib.Analysis.Spectral.DirichletMaxMin.HerschProtter` | Hersch–Protter lower bound $\pi^2 / (4\,\mathrm{inrad}(\Omega)^2) \le \lambda_1(\Omega)$ on bounded open convex domains |
| `PaperLib.Analysis.SpecialFunctions.BesselUpperBound` | Watson's upper bound $j_{\nu, 1} < \sqrt{2(\nu + 1)(\nu + 3)}$ for real order $\nu > -1$ |

## Theorem-to-Lean Correspondence

| Compiled Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_11114.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1.1 (L145–149) | `theorem1_1_explicit`, `theorem1_1` | Universal upper bound with $c_n = 12 n^3 j_{n/2-1,1}^2$ for all $n \ge 1$ |
| Theorem 1.2 (L151–158) | `theorem1_2_explicit`, `theorem1_2` | Conditional universal lower bound with $\alpha_n = \frac{16}{\pi^2} j_{n/2-1,1}^2 n^3$, $\beta_n = c_n^{-1}$ |
| Counterexample $\Omega_k$ (L160–161) | `counterexampleRect`, `dirichletVariationalEigenvalue_counterexampleRect_one`, `dirichletVariationalEigenvalue_counterexampleRect_k`, `not_unconditional_lower_universal` | Exact $\lambda_1(\Omega_k) = \pi^2(1 + k^{-2})$ and $\lambda_k(\Omega_k) = 2\pi^2$ on $(0, k) \times (0, 1)$ |
| Corollary 1.3 (L163–167) | `dirichletEigenvalueMultiplicity`, `corollary1_3` | Multiplicity bound $m_k(\Omega) \le 12^{n/2} n^{3n/2} j_{n/2-1,1}^n k$ when $\lambda_k > \alpha_n \lambda_1$ |
| Lemma 2.1 (Hatcher, L173–177) | `lemma2_1_hatcher`, `lemma2_1_hatcher_closed`, `lemma2_1_hatcher_closure` | Proved via John ellipsoid + orthogonal diagonalization |
| Domain monotonicity (L180–182) | `domain_monotonicity` | Reuses `TauCeti.PDE.dirichletVariationalEigenvalue_anti_domain` |
| Eq. (2.1) (L185–187) | `eq2_1_inradius_upper` | $\lambda_1(\Omega) \le (j_{n/2-1,1} / \mathrm{inrad}(\Omega))^2$ via `BallInradius` |
| Theorem 2.2 (Hersch–Protter, L190–194) | `theorem2_2_hersch_protter` | $\pi^2 / (4\,\mathrm{inrad}(\Omega)^2) \le \lambda_1(\Omega)$ via `HerschProtter` |
| Theorem 2.3 (Berezin–Li–Yau, L198–202) | `theorem2_3_berezin_li_yau` | Proved via zero-extension Plancherel + Bessel + Bathtub principle |
| Lemma 3.1 (L216–220) | `lemma3_1_orthotope` | Proved for all $n \ge 1$ via lattice-ellipsoid counting; see [Formalization Notes](#formalization-notes) |
| Claim 3.2 ($a_1 \ge r/2$, L248–259) | `claim_inradius_ge_half_r` | Strictly sharpens to $r/2 < a_0$ for sorted orthotope semi-axes |
| Lemma 3.3 (L263–271) | `lemma3_2_orthotope` | Proved for all $n \ge 1$ via Euclidean-division lattice projection; see [Formalization Notes](#formalization-notes) |
| Section 4 Bessel bound & `(4.2)–(4.7)` comparisons (L344–347) | `watson_besselJOrderZero_upper`, `thm1_1_weaker_than_uni2`, `thm1_1_weaker_than_uni3`, `thm1_1_weaker_than_uni4`, `thm1_1_weaker_than_uni5`, `thm1_1_weaker_than_uni6`, `thm1_1_weaker_than_uni7` | Includes explicit convex-domain comparison corollaries and Section 4 misprint disproofs in [Formalization Notes](#formalization-notes) |

## Formalization Notes

All main statements of Kei Funano's *"Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain"* (`arXiv:2604.11114`, `main.tex`, 2026-04-13) — `Theorem 1.1`, `Theorem 1.2`, `Corollary 1.3`, `Lemma 3.1`, `Claim 3.2`, and `Lemma 3.3` — hold unconditionally across all dimensions $n \ge 1$ and are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization, three local proof-level and literature-citation discrepancies were identified in `main.tex`, documented below together with Lean counterexamples and complete repairs.

### 1. Corner-Inradius Claim in the Section 3 Proofs (`main.tex:251, 279, 287`)

- **Compiled claim**: Inside the proof of `Lemma 3.1` (`main.tex:251`), for an orthotope $R = [-a_1, a_1] \times \cdots \times [-a_n, a_n]$ with $a_1 \le \cdots \le a_n$ and an $r$-separated point $x_i \in R$ satisfying $a_1 \ge r/2$, it is asserted that $\mathrm{inrad}(B(x_i, r/2) \cap R) \ge r/4$. Similarly, inside the proof of `Lemma 3.3` (`main.tex:279, 287`), it is asserted that $\mathrm{inrad}(B(x_i, a_1) \cap R) \ge a_1/2$ (when $a_1 \le r/2$) and $\mathrm{inrad}(B(x_i, r/2) \cap R) \ge r/4$ (when $a_1 > r/2$).
- **Discrepancy and Lean counterexample**: When $x_i$ lies near a corner of $R$ in dimension $n \ge 2$, the inscribed ball of $B(x_i, \rho) \cap R$ shrinks as $\rho \to 0$ or $x_i \to \text{corner}$, approaching $\rho / (\sqrt{n} + 1) < \rho / 2$ for every $n \ge 2$. In `Papers.arxiv_2604_11114.corner_inradius_counterexample` (`Papers/arxiv-2604.11114/OrthotopeLemmas.lean:897`), taking $n = 2$, $R = (-1, 1)^2$, $x_0 = (19/20, 19/20) \in R$, and $\rho = 1/2 \le \mathrm{inrad}(R) = 1$, every $y \in B(x_0, \rho) \cap R$ has boundary distance at most $6/25 < 1/4 = \rho / 2$, so $\mathrm{inrad}(B(x_0, \rho) \cap R) < \rho / 2$.
- **Repair**: Using the exact lattice-ellipsoid counting formula for open boxes (`dirichletCountingLe_openBox_eq_ncard`), both `Papers.arxiv_2604_11114.lemma3_1_orthotope` and `Papers.arxiv_2604_11114.lemma3_2_orthotope` are proved directly for all $n \ge 1$ with the paper's exact constants (`lem3_1Const n = 12 j_{n/2-1,1}^2`, `lem3_2AlphaConst n = (16/\pi^2) j_{n/2-1,1}^2`, `lem3_2BetaConst n = (12 j_{n/2-1,1}^2)^{-1}`) via coordinate subdivision $m \mapsto (q(m_i - 1) + r_i + 1)_i$ ($q = \lceil (k/l)^{1/n} \rceil$) and Euclidean-division projection $m' \mapsto (\lfloor (m'_i - 1)/p \rfloor + 1)_i$ ($p = \lfloor (k/l)^{1/n} \rfloor$).

### 2. Dimension $n = 1$ Intermediate Gamma Bound in `Lemma 3.1` (`main.tex:245`)

- **Compiled claim**: Line 245 of `main.tex` states
  $$2\left(\frac{n}{n+2}\right)^{1/2} \Gamma\!\left(\frac{n}{2} + 1\right)^{2/n} \ge \frac{2}{\sqrt{3}}$$
  while deriving $k \le k'$ from the Berezin–Li–Yau bound without restricting to $n \ge 2$.
- **Discrepancy and Lean counterexample**: For $n \ge 2$ one has $\Gamma(n/2 + 1) \ge 1$, so the inequality holds (`Papers.arxiv_2604_11114.maximal_r_separated_card_ge` for `2 ≤ n`). At $n = 1$, however, $\Gamma(3/2) = \sqrt{\pi}/2 < 1$, giving LHS $= \pi / (2\sqrt{3}) < 2/\sqrt{3}$. This is refuted in `Papers.arxiv_2604_11114.gamma_step_false_at_dim_one` (`Papers/arxiv-2604.11114/OrthotopeLemmas.lean:873`).
- **Repair**: The lattice-counting proof of `Papers.arxiv_2604_11114.lemma3_1_orthotope` covers $n = 1$ alongside $n \ge 2$ unconditionally, while `maximal_r_separated_card_ge` records the covering step under its sharp hypothesis `2 ≤ n`.

### 3. Section 4 Misprints in Cited Previous Inequalities (`main.tex:298, 301, 338, 341`)

- **Payne–Pólya–Weinberger inequalities (`(4.1)` at `main.tex:298` and `(4.2)` at `main.tex:301`)**:
  - `main.tex` prints $1 / (nk)$ and $1 + 1/n$ where the Payne–Pólya–Weinberger inequality has $4 / (nk)$ and $1 + 4/n$.
  - On the unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ ($n = 2$, $k = 1$), $\lambda_1(\Omega) = 2\pi^2$ and $\lambda_2(\Omega) = 5\pi^2$, so $\lambda_2 - \lambda_1 = 3\pi^2 > \pi^2 = \frac{1}{2}\lambda_1$ and $\lambda_2 = 5\pi^2 > 3\pi^2 = (1 + \frac{1}{2})\lambda_1$. These are formally refuted in `Papers.arxiv_2604_11114.ppw_one_div_n_false_on_unitSquare`, `Papers.arxiv_2604_11114.not_ppw_uni1_universal`, and `Papers.arxiv_2604_11114.not_ppw_uni2_universal` (`Papers/arxiv-2604.11114/PreviousResultsAndErrata.lean:621–662`).
  - The constant-comparison theorems `Papers.arxiv_2604_11114.thm1_1_weaker_than_uni2` and `Papers.arxiv_2604_11114.thm1_1_weaker_than_uni2_printed` verify that `Theorem 1.1` is weaker than both the corrected $1 + 4/n$ bound and the printed $1 + 1/n$ expression.
- **Cheng–Yang display (`main.tex:338` and `(4.7)` at `main.tex:341`)**:
  - `main.tex:338` prints $a(p) \le 2.2 - 4\log(1 + \frac{p-3}{50})$ (missing hyphen/decimal in $2.24\log(\dots)$, making the RHS strictly negative for large $p$, e.g., $p = 103$, refuted in `Papers.arxiv_2604_11114.cheng_yang_printed_a_neg`).
  - Line 1 of `(4.7)` (`main.tex:341`) omits the factor $1/n$ in front of $2.24\log(1 + \frac{n-3}{50})$, making the printed first line strictly larger than the second line $\left(1 + \max\!\left\{\frac{2.64}{n}, \frac{2.24}{50}\frac{n-3}{n}\right\}\right) k^{2/n} \lambda_1(\Omega)$ starting at $n = 10$ ($2.24\log(57/50) \ge 2.24 \cdot 7/57 > 0.264 = 2.64/10$). Formally refuted in `Papers.arxiv_2604_11114.uni7_line2_lt_line1_at_ten`, `Papers.arxiv_2604_11114.uni7_line1_le_line2_false_at_ten`, and `Papers.arxiv_2604_11114.uni7_line1_le_line2_false_on_cube_ten` (`Papers/arxiv-2604.11114/PreviousResultsAndErrata.lean:699–742`). The comparison `Papers.arxiv_2604_11114.thm1_1_weaker_than_uni7` proves `Theorem 1.1` is weaker than the valid second line of `(4.7)`.

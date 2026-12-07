# A Noisy Min-Max Game on Trees (`arXiv:2605.11539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Omer Angel, Gourab Ray, and Yinon Spinka,
*A noisy min-max game on trees* (`arXiv:2605.11539v1`), verified entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A noisy min-max game on trees*
- **Author(s)**: Omer Angel, Gourab Ray, Yinon Spinka
- **Copyright**: Copyright © 2026 Omer Angel, Gourab Ray, Yinon Spinka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11539 (`arXiv:2605.11539v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, claim, fact, theorem, corollary, figure example
  (`fig:tree_eg`), and mathematical remark in `minmax_tree.tex` is
  formalized and proved inside `namespace Papers.arxiv_2605_11539` under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- The computer-assisted Python interval-arithmetic verification for $3 \le d \le 15$
  (`contraction_verify.py`, Section 5.2 and Appendix A–B) is formalized completely inside Lean via
  verified integer-scaled interval arithmetic (`LowDegreeInterval.lean`), without relying
  on external floating-point or Python scripts.
- The eight open problems in Section 6 and the illustrative numerical table (Table 1) are outside
  the proved theorem scope.

## Formalization Notes

During formalization of `arXiv:2605.11539v1` (`minmax_tree.tex`), two
minor mathematical discrepancies were identified in intermediate statements/proofs; both admit
sharp repairs that preserve all main theorems of the paper:

1. **Parity restriction in Theorem 1.4(i) uniqueness (`thm:fixed-points`, `minmax_tree.tex:108-117`,
   proof at `minmax_tree.tex:323-336`, `arXiv:2605.11539v1`)**:
   - In Section 1.2 (`minmax_tree.tex:249`), an even CDF is defined by $F(2i) = F(2i+1)$ for all
     $i \in \mathbb{Z}$. In Section 2 (`minmax_tree.tex:323-336`), the proof of Theorem 1.4(i) fixes
     $F_\alpha(0) = \alpha$ and iterates $F_\alpha(i) = h(F_\alpha(i-2))$ with
     $h(x) = 2\sqrt{x} - x$, concluding uniqueness without explicitly restating the even-parity
     restriction.
   - As noted in Remark 2.1 (`minmax_tree.tex:338-344`), the two-step recursion decouples even and
     odd integer indices: for any $\alpha \in (0, 1)$ and $\beta \in [\alpha, 2\sqrt{\alpha} - \alpha]$,
     the two-parameter integer CDF `twoParamFixedPointCdfTwo α β` ($F_{\alpha,\beta}(2m) = h^{(m)}(\alpha)$,
     $F_{\alpha,\beta}(2m+1) = h^{(m)}(\beta)$) satisfies $F_{\alpha,\beta}(0) = \alpha$,
     $\Psi F_{\alpha,\beta} = F_{\alpha,\beta}$, and $\Phi' F_{\alpha,\beta} = S F_{\alpha,\beta}$
     (`Papers.arxiv_2605_11539.isIntCdf_and_fixedPoint_twoParamFixedPointCdfTwo`). At $\alpha = 1/4$,
     `evenFixedPointCdfTwo (1 / 4)` and `twoParamFixedPointCdfTwo (1 / 4) (1 / 2)` are distinct
     integer CDFs satisfying all conditions while disagreeing at $i = 1$ ($1/4 \ne 1/2$),
     formalized in `Papers.arxiv_2605_11539.counterexample_thm_fixed_points_i_non_even` and the
     universal refutation `Papers.arxiv_2605_11539.not_thm_fixed_points_i_without_even`
     (`ConvergenceMain.lean`).
   - **Sharp repair**: Restricting to even integer CDFs (`IsEvenIntCdf`, matching Section 1.2) yields
     uniqueness (`Papers.arxiv_2605_11539.existsUnique_evenIntCdf_fixedPoint_two` in
     `CdfFixedPoints.lean` and `Papers.arxiv_2605_11539.thm_fixed_points` in
     `ConvergenceMain.lean`), while `Papers.arxiv_2605_11539.existsUnique_intCdf_fixedPoint_two`
     classifies all general integer CDF solutions via $(F(0), F(1)) = (\alpha, \beta)$.

2. **Boundary derivative entries in Lemma 5.4 (`lem:conjugation_condition`,
   `minmax_tree.tex:1004-1033`, `arXiv:2605.11539v1`)**:
   - For an invertible $5 \times 5$ matrix $\tilde{E}$ indexed by $\{-4, -2, 0, 2, 4\}$ with
     identity extension $E$ to $\ell_\infty(2\mathbb{Z})$, and any CDF sequence
     $x \in [0, 1]^{2\mathbb{Z}}$ with $x(4) \ge a$ and $x(-4) \le b$, Lemma 5.4 states
     $$\|E^{-1} (D\Psi)|_x E\|_\infty \le \|\tilde{E}^{-1} (D\Psi)|_x^{\mathrm{approx}} \tilde{E}\|_\infty + 5 E_{\max} \cdot \varepsilon_{a,b},$$
     where $\varepsilon_{a,b} = d^2(1-a)^{d-1} + d^2(1-(1-b)^d)^{d-1}$, asserting in the proof that
     every entry of the off-diagonal blocks $D_{21}$ and $D_{23}$ is bounded by $\varepsilon_{a,b}$
     via Lemma 5.3 (`lem:row_sum_outside`).
   - However, Lemma 5.3 only bounds rows $i \le -6$ and $i \ge 6$, omitting the two boundary entries
     $(D\Psi|_x)_{-4,-6}$ (in $D_{21}$) and $(D\Psi|_x)_{4,6}$ (in $D_{23}$). For $d = 3$,
     $\tilde{E} = I_5$, $a = 1$, $b = 0$, and the even CDF $x_0 = \mathrm{cdf}(\delta_{-2})$
     (`diracNegTwoCdf`, satisfying $x_0(4) = 1 \ge a$ and $x_0(-4) = 0 \le b$), we have
     $\varepsilon_{1,0} = 0$, so the stated right-hand side equals
     $\|(D\Psi)|_{x_0}^{\mathrm{approx}}\|_\infty = 4050/4096$, whereas the omitted boundary entry
     $(D\Psi|_{x_0})_{-4,-6} = 441/1024$ raises $\|E^{-1} (D\Psi)|_{x_0} E\|_\infty$ to at least
     $4410/4096 > 4050/4096$. Formalized in
     `Papers.arxiv_2605_11539.counterexample_lem_conjugation_condition`
     (`ConjugationContraction.lean`) and the universal refutation
     `Papers.arxiv_2605_11539.not_lem_conjugation_condition` (`ConvergenceMain.lean`).
   - **Sharp repair**: Explicitly retaining the two boundary coupling terms
     $|\tilde{E}^{-1}_{i,-4}| (D\Psi|_x)_{-4,-6} + |\tilde{E}^{-1}_{i,4}| (D\Psi|_x)_{4,6}$ in each
     central row bound yields an unconditional operator-norm inequality
     (`Papers.arxiv_2605_11539.norm_conj_dPsiOp_le` and
     `Papers.arxiv_2605_11539.norm_conj_extendMatrix5Equiv_dPsiOp_le` in
     `ConjugationContraction.lean`). Evaluating this sharp bound in `LowDegreeInterval.lean`
     verifies contraction ($c_* < 1$) for every $3 \le d \le 15$, yielding Claim 5.5
     (`cl_conjugation_existence`), Proposition 5.1 (`prop_derivative`), and Theorem 1.2
     (`thm_distributional_convergence`).

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2605_11539/TreeGame.lean` | Infinite $d$-ary tree $\mathbb{T}_d$, parity isoperimetry (`lem:parity-iso`, `lem:parity-iso*`, `lem:parity-iso**`), rooted connected animal bound $\le (ed)^k$ |
| `Papers/arxiv_2605_11539/TreeGameValues.lean` | I.i.d. uniform $\{-1, 1\}$ edge cookie measure, recursive values $V_n(v)$ and boundary variants $V_n^\tau(v)$, two-player minimax saddle-point theorem |
| `Papers/arxiv_2605_11539/CdfFixedPoints.lean` | Integer/even CDFs (`IsIntCdf`, `IsEvenIntCdf`), `ProbabilityMeasure ℝ` weak-convergence bridges, operators $\Phi, \Phi', \Psi, S, R$, Section 2 fixed-point theorems (`thm:fixed-points`(i)–(ii), Remark 2.1) |
| `Papers/arxiv_2605_11539/Tightness.lean` | Distributional recursion $F_{2n} = \Psi^n F_0$, Section 3 double-exponential tails (`prop:double-exp-tails`), skew-symmetry (`lem:symmetry-relation`, `cor:skew-symmetry`, `lem:skew-symmetry`), and $d = 2$ tightness (`prop:tightness`) |
| `Papers/arxiv_2605_11539/DefectSets.lean` | Defect sets $S_n^\pm$, boundary values (`cl:boundary-values`), and stabilization criterion (`lem:stabilization`) |
| `Papers/arxiv_2605_11539/LargeDegree.lean` | Root defect cluster probability bounds (`lem:K-prob-bound`) and almost-sure convergence of $V_n$ for $d \ge 15$ (`thm:almost-sure-convergence`) |
| `Papers/arxiv_2605_11539/LargeDegreeSymmetry.lean` | Reflection symmetry (`thm:R-symmetry`), $R$-symmetric fixed point (`thm:fixed-points`(iii)), invariant min-max RTP, and endogeny Corollary (`minmax_tree.tex`, lines 223–225) |
| `Papers/arxiv_2605_11539/Stability.lean` | Perturbed Bernoulli boundary stability for $d \ge 15$ (`thm:stability2`) |
| `Papers/arxiv_2605_11539/StabilityBootstrap.lean` | Basin of attraction (`thm:stability`), bootstrapped atom thresholds (`thm:bootstrap`), sup-norm stability (`rem:stability`, `thm:fixed-points`(iii)), and $\{0, 2\}$-boundary phase transition (`rem:random-boundary`) |
| `Papers/arxiv_2605_11539/AsymptoticsDefect.lean` | Limiting defect sets $S_\infty^\pm$, root component $K_\infty$, boundary rules for $V_\infty$, and $|K_\infty| \ge 3$ bounds |
| `Papers/arxiv_2605_11539/Asymptotics.lean` | Exact $\Pr(|K_\infty| \in \{1, 2\})$, super-exponential $\Pr(|V_\infty| \ge 4)$ tails, integrability of $V_\infty$, and large-$d$ asymptotics (`thm:asymptotics`) |
| `Papers/arxiv_2605_11539/DerivativeBounds.lean` | Fréchet derivative $D\Psi|_x$ on $\ell_\infty(2\mathbb{Z})$, interval derivative enclosures (`lem:upper_bound_derivative`), and outer row-sum bounds (`lem:row_sum_outside`) |
| `Papers/arxiv_2605_11539/ConjugationContraction.lean` | Counterexample to unpatched `lem:conjugation_condition`, repaired sharp block-conjugation norm bound, and contraction-to-weak-convergence theorem |
| `Papers/arxiv_2605_11539/LowDegreeInterval.lean` | Verified integer-scaled interval arithmetic for $3 \le d \le 15$ (`fact:conjugation_existence`, `cl:conjugation_existence`, `prop:derivative`, low-degree weak convergence) |
| `Papers/arxiv_2605_11539/ConvergenceMain.lean` | Unified headline theorems (`thm:tightness`, `thm:distributional-convergence`, `thm:almost-sure-convergence`, `thm:fixed-points`, `prop:double-exp-tails`), universal source-claim counterexamples, Figure 1 (`fig:tree_eg`), and non-degenerate witness theorems |

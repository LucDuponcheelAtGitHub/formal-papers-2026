# Poisson Approximations of the Number of Fixed Points in Random Multiset Permutations (`arXiv:2608.00710`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) of:

> Dudley Stark, *Poisson approximations of the number of fixed points in random multiset
> permutations*, arXiv math.CO (`arXiv:2608.00710`, 2026).

## Formalization Notes

Formalization notes for the compiled LaTeX source
`multiset_fixed-f2.tex` (`arXiv:2608.00710`, up to `\end{document}`
at line 806).

---

### 1. Missing Factorial in Ordinary Derangement Formula (Eq. (1))

1. **Source location**:
   `multiset_fixed-f2.tex` (`arXiv:2608.00710`), Section 1,
   Eq. (1) (lines 215–218):
   > $$D(n) = n! \sum_{j=0}^n \frac{(-1)^j}{j}.$$
2. **Note**:
   The denominator writes $j$ instead of $j!$. At $n = 3$, the true derangement count is $D(3) = 2$,
   whereas the printed formula yields $3! (1 - 1 + 1/2 - 1/3) = 1$ if the $j = 0$ term is read as
   $1/0! = 1$, or $3! (0 - 1 + 1/2 - 1/3) = -5$ if $1/0$ is totalized to $0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2608_00710/Derangements.lean`):
   - `Papers.arxiv_2608_00710.printed_incexc_standard_three_eq` and
     `Papers.arxiv_2608_00710.printed_incexc_standard_three_ne_numDerangements`: prove that at
     $n = 3$, $3! (1 + \sum_{j=1}^3 (-1)^j / j) = 1 \ne 2 = D(3)$.
   - `Papers.arxiv_2608_00710.printed_incexc_totalized_three_eq` and
     `Papers.arxiv_2608_00710.printed_incexc_totalized_three_ne_numDerangements`: prove that at
     $n = 3$, $3! \sum_{j=0}^3 (-1)^j / j = -5 \ne 2 = D(3)$.
4. **Amended theorem in Lean** (`Papers/arxiv_2608_00710/Derangements.lean`):
   - `Papers.arxiv_2608_00710.MultisetPerm.derangementCount_ones_eq_factorial_mul_altSum_real`:
     proves $D(1,\dots,1) = n! \sum_{j=0}^n (-1)^j / j!$ for all $n \in \mathbb{N}$ via
     `Nat.numDerangements_eq_factorial_mul_altSum_real`.

---

### 2. Growth Exponent in the Section 2 Cube-Root Example

1. **Source location**:
   `multiset_fixed-f2.tex` (`arXiv:2608.00710`), Section 2,
   lines 499–501:
   > *"An example for where $\lambda$ grows faster than $o(n^{1/3})$ is
   > $a_1 = \lceil n^{1/3} \rceil, a_2 = 1, a_3 = 1, \ldots, a_{n - \lceil n^{1/3} \rceil + 1} = 1$
   > for which $\sigma^2 \sim \lambda \sim n^{1/3}$."*
2. **Note**:
   For $a_1 = \lceil n^{1/3} \rceil$ and all remaining multiplicities equal to $1$,
   $$\lambda_n = \frac{\lceil n^{1/3} \rceil^2 + (n - \lceil n^{1/3} \rceil)}{n} = 1 + O(n^{-1/3}) \to 1,$$
   so $\lambda_n$ converges to $1$ rather than growing asymptotically as $n^{1/3}$. Choosing
   $a_1 = \lceil n^{2/3} \rceil$ with remaining entries equal to $1$ gives
   $\sigma^2 \sim \lambda \sim n^{1/3}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2608_00710/MeanVarianceExamples.lean`):
   - `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq_at_8`: verifies positivity and total sum $8$
     for `cbrtLiteralExampleSeq 8`, with $\lambda_8 = 5/4 \ne 2 = 8^{1/3}$.
   - `Papers.arxiv_2608_00710.tendsto_multisetFixedMean_cbrtLiteralExampleSeq` and
     `Papers.arxiv_2608_00710.not_isEquivalent_multisetFixedMean_cbrtLiteralExampleSeq_rpow`:
     prove $\lambda_n \to 1$ and $\neg (\lambda_n \sim n^{1/3})$.
4. **Amended theorems in Lean** (`Papers/arxiv_2608_00710/MeanVarianceExamples.lean`):
   - `Papers.arxiv_2608_00710.cbrtMeanExampleSeq` ($a_0 = \lceil n^{2/3} \rceil$, remaining
     entries $1$): `Papers.arxiv_2608_00710.multisetFixedMean_cbrtMeanExampleSeq_isEquivalent`
     and `Papers.arxiv_2608_00710.variance_cbrtMeanExampleSeq_isEquivalent` prove
     $\sigma^2 \sim \lambda \sim n^{1/3}$.

---

### 3. Right-Hand Side Index in Monotone Coupling Condition (Eq. (18))

1. **Source location**:
   `multiset_fixed-f2.tex` (`arXiv:2608.00710`), Section 3,
   Eq. (18) (lines 535–541) and Theorem 1 (lines 545–554):
   > *$J_{\beta\alpha} \ge I_\alpha \text{ if } \beta \in \Gamma_\alpha^+;\qquad
   >   J_{\beta\alpha} \le I_\alpha \text{ if } \beta \in \Gamma_\alpha^-$.*
2. **Note**:
   The monotonicity condition of Theorem 2.C of Barbour–Holst–Janson compares $J_{\beta\alpha}$
   against $I_\beta$ rather than $I_\alpha$ on the right-hand side. With $I_\alpha$ literally on
   the right-hand side, Theorem 1 fails even for a two-indicator uniform probability space.
3. **Compiling Lean counterexample** (`Papers/arxiv_2608_00710/PoissonErratum.lean`):
   - `Papers.arxiv_2608_00710.literal_mono_counterexample`: constructs an explicit uniform space
     on `Fin 18` with `Bool`-indexed indicators (`π false = 1/3`, `π true = 2/3`,
     `E[I false I true] = 1/9`), couplings `J β α`, and partition `ΓPos false = {true}`,
     `ΓNeg true = {false}` satisfying the exact conditional law equality (17) and
     every literal (18) inequality (`J β α ≤ I α` on `ΓNeg` and `I α ≤ J β α` on
     `ΓPos`), while `tvDist (L(W), Po(1)) / 2 ≥ 7/9 - exp(-1) > (1 - exp(-1)) * (5/9) = rhs`.
4. **Amended theorems in Lean** (`PaperLib/Probability/SteinMethod/ChenStein/MonotoneCoupling.lean`
   and `Papers/arxiv_2608_00710/PoissonApprox.lean`):
   - `ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling`
     proves Theorem 1 using $I_\beta$ on the right-hand sides (`J β α ≤ I β` on
     `ΓNeg α`, `I β ≤ J β α` on `ΓPos α`), and
     `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le` establishes
     Theorem 2 (Eq. (19)) from the multiset switching coupling.

---

### 4. Upper-Bound Remark on $\lambda = o(n^{2/3})$ in Corollary 1

1. **Source location**:
   `multiset_fixed-f2.tex` (`arXiv:2608.00710`), Section 3,
   line 621:
   > *"When $\lambda = o(n^{2/3})$ the bound (21) is $o(1)$."*
2. **Note**:
   In Eq. (21), the third asymptotic term is $O(\lambda^{3/2} n^{-1/2})$, which vanishes as
   $o(1)$ when $\lambda = o(n^{1/3})$, whereas for $\lambda = \Theta(n^{1/2}) = o(n^{2/3})$ one has
   $\lambda^{3/2} n^{-1/2} \asymp n^{1/4} \to \infty$. The Poisson approximation convergence
   $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n)) \to 0$ still holds for all
   $\lambda = o(n)$ (and in particular for $\lambda = o(n^{2/3})$) because retaining the magic
   factor $(1 - e^{-\lambda})/\lambda \le \lambda^{-1}$ in Theorem 2 cancels the
   factor $\lambda$ in $O(\theta\lambda/n)$ to yield $O(\theta/n) = O(\sqrt{\lambda/n})$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2608_00710/LowerBounds.lean`):
   - `Papers.arxiv_2608_00710.not_tendsto_corbound_of_rpow_half`: for the explicit multiset
     sequence $a_0 = \lceil n^{3/4} \rceil$, $a_1 = \dots = a_{n - \lceil n^{3/4} \rceil} = 1$,
     proves $\sum_i a_n(i) = n$ eventually, $\lambda_n = o(n^{2/3})$,
     $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n)) \to 0$, and yet
     $\lambda_n^{3/2} n^{-1/2} \to \infty$.
4. **Amended theorems in Lean** (`Papers/arxiv_2608_00710/PoissonApprox.lean`):
   - `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le_four_maxBlock_div`
     proves $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(\lambda)) \le 4\theta / n$, and
     `Papers.arxiv_2608_00710.tendsto_tvDist_fixedPointCount_zero_of_isLittleO` proves
     $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n)) \to 0$ whenever
     $\lambda_n = o(n^{2/3})$.

---

### 5. Optimization Argument and Exponent Comparison in Proof of Theorem 4

1. **Source location**:
   `multiset_fixed-f2.tex` (`arXiv:2608.00710`), Section 4,
   lines 681–688 (inside the proof of Theorem 4):
   > *"A Lagrange multiplier argument shows that the only extremal solution to this problem with
   > $x_i > 0\ \forall i \in [k]$ is $\tilde x_i = \sqrt{c/k}\ \forall i \in [k]$, for which
   > $\sum_{i=1}^k \tilde x_i^3 = k^{-1/2} c^{3/2}$. Thus, $\sum_{i=1}^k x_i^3 \le c^{3/2}$ for
   > all $k$ and all $x_i$ satisfying $\sum_{i=1}^k x_i^2 = c$. ... As a result of $c^{3/2} \le c^2$,
   > if (24) holds, then it must be the case that $\lambda = o(n)$."*
2. **Discrepancies**:
   - The interior Lagrange critical point $\tilde{x}_i = \sqrt{c/k}$ on $(0, \infty)^k$ minimizes
     rather than maximizes $\sum_{i=1}^k x_i^3$ subject to $\sum_{i=1}^k x_i^2 = c$ (giving
     $k^{-1/2} c^{3/2}$ by power-mean monotonicity, whereas the maximum $c^{3/2}$ is attained at
     boundary vectors $(c^{1/2}, 0, \dots, 0)$ when $x_i \ge 0$, or generally via $\ell^3$–$\ell^2$
     norm monotonicity $\sum x_i^3 \le \sum |x_i|^3 \le (\sum x_i^2)^{3/2}$).
   - For $c \in (0, 1]$, one has $c^2 \le c^{3/2}$ rather than $c^{3/2} \le c^2$; nevertheless, the
     theorem conclusion $\lambda = o(n)$ follows directly because $\lambda^2 = o(\frac{1}{n}\sum
     a_i^3)$ and $\frac{1}{n}\sum a_i^3 \le n^{1/2} \lambda^{3/2}$ divide out $\lambda^{3/2}$ to
     give $\lambda^{1/2} = o(n^{1/2})$, hence $\lambda = o(n)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2608_00710/LowerBounds.lean`):
   - `Papers.arxiv_2608_00710.exists_pos_sum_sq_eq_one_and_sum_cube_gt_div_sqrt`: exhibits the
     interior positive point $x = (4/5, 3/10, 3/10, 3/10, 3/10) \in (0, \infty)^5$ with
     $\sum x_i^2 = 1$ and $\sum x_i^3 = 31/50 > 1/\sqrt{5}$, giving a counterexample to that $\tilde{x}$ maximizes
     $\sum x_i^3$.
   - `Papers.arxiv_2608_00710.rpow_two_lt_rpow_three_halves_quarter`: proves at
     $c = 1/4 \in (0, 1]$ that $(1/4)^2 = 1/16 < 1/8 = (1/4)^{3/2}$.
4. **Amended theorem in Lean** (`Papers/arxiv_2608_00710/LowerBounds.lean`):
   - `Papers.arxiv_2608_00710.sum_cube_le_sum_sq_rpow` proves
     $\sum_i a_i^3 \le (\sum_i a_i^2)^{3/2}$ directly, and
     `Papers.arxiv_2608_00710.multisetFixedMean_isLittleO_of_sq_isLittleO_sum_cube` proves
     $\lambda = o(n)$ under Eqs. (5) and (24) without qualification, from
     which `Papers.arxiv_2608_00710.le_tvDist_fixedPointCount_of_sq_isLittleO_sum_cube` and
     `Papers.arxiv_2608_00710.eps_multiset_isEquivalent` prove Theorem 4.

## Source & Attribution

- **Title**: *Poisson approximations of the number of fixed points in random multiset permutations*
- **Author(s)**: Dudley Stark
- **Copyright**: Copyright © 2026 Dudley Stark (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00710 (`arXiv:2608.00710v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`multiset_fixed-f2.tex`, up to `\end{document}` at line 806; five source statement/proof discrepancies are preserved via compiling counterexamples and proved in repaired form in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled-TeX coverage**: All formalizable definitions, examples, lemmas, theorems,
  and corollaries across Sections 1–4 of `multiset_fixed-f2.tex`
  (`arXiv:2608.00710`, stopping strictly at `\end{document}` on line 806; uncompiled TeX comments
  are excluded) are proved under standard Lean axioms, including both abstract Chen–Stein pillars
  (the Barbour–Holst–Janson monotone coupling bound, Theorem 2.C, in
  `PaperLib.Probability.SteinMethod.ChenStein.MonotoneCoupling` and the underdispersed
  total-variation lower bound, Theorem 3.A, in
  `PaperLib.Probability.SteinMethod.ChenStein.LowerBound`).
- **Total-variation normalization (`tvDist / 2`)**: Mathlib's `MeasureTheory.tvDist μ ν` measures
  signed-measure total variation norm $\lVert \mu - \nu \rVert_{\mathrm{TV}} = \sum_{j=0}^\infty
  \lvert \mu(\{j\}) - \nu(\{j\}) \rvert = 2\sup_A \lvert \mu(A) - \nu(A) \rvert \in [0, 2]$, so the
  paper's probability-scale distance $\mathrm{d}_{\mathrm{TV}}(\mu, \nu) = \sup_A \lvert \mu(A) -
  \nu(A) \rvert \in [0, 1]$ is faithfully represented everywhere by `tvDist μ ν / 2` (equivalently
  established in `Papers.arxiv_2608_00710.tvDist_div_two_eq_iSup_abs_measureReal` and
  `Papers.arxiv_2608_00710.tvDist_div_two_eq_half_tsum_singleton`).
- **Abstract vs. Section 4 slow-rate wording**: In the abstract (`lines 199–200`), the paper
  remarks informally that for $c > 1$, *"the rate of convergence in total variation distance can be
  as slow as $n^{-1/2}$"*, whereas Section 4 itself (`lines 720–721`) proves the explicit lower
  bound $c' n^{-1/2} / (\log n)^2 \le \mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(\lambda_n))$
  (retaining the $(\log n)^{-2}$ factor from Theorem 4 / Theorem 3.A and comparison
  to $\mathrm{Po}(\lambda_n)$ alongside $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W_n), \mathrm{Po}(c)) \to 0$).
  Both `Papers.arxiv_2608_00710.eventually_le_tvDist_sqrtExampleSeq_div_log_sq` and
  `Papers.arxiv_2608_00710.exists_seq_tendsto_poissonMeasure_and_lower_rpow_neg_half_div_log_sq`
  formalize Section 4's exact proven statement.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2608_00710.lean` | Umbrella module re-exporting all seven formalization modules. |
| `Papers/arxiv_2608_00710/MultisetPerm.lean` | Lexicographically ordered position type `Papers.arxiv_2608_00710.MultisetPos`, multiset permutation carrier `Papers.arxiv_2608_00710.MultisetPerm`, discrete measurable structure, equivalences with `Fin n → Fin k`, `List.Perm`, and `Equiv.Perm (Fin n)`, multinomial/`Multiset.countPerms` cardinalities, fixed-point counts, derangements, and Section 1 concrete examples. |
| `Papers/arxiv_2608_00710/Derangements.lean` | Ordinary derangement inclusion–exclusion (Eq. (1)) and `n = 3` disproofs, event-supremum and singleton-$\ell^1$ characterizations of `tvDist / 2`, super-exponential `2^n / (n + 1)!` Poisson rate (Eq. (3)), multiset inclusion–exclusion, and Stanley's multivariate generating function identity (Eq. (6)). |
| `Papers/arxiv_2608_00710/MeanVariance.lean` | Pretransitive `Equiv.Perm (MultisetPos a)` action, uniform probability measure `multisetUniformMeasure`, fixed-point indicators (Eqs. (9)–(10)), exact mean (Lemma 1 / Eq. (7)), exact variance (Lemma 2) via Eqs. (12)–(14), maximal block bound (Eq. (15)), asymptotic variance equivalence (Lemma 3), and `sqrtExampleSeq`. |
| `Papers/arxiv_2608_00710/MeanVarianceExamples.lean` | Section 2 asymptotic examples (`lines 499–512`): literal `⌈n^(1/3)⌉` construction (`λ_n → 1` disproof), repaired `⌈n^(2/3)⌉` construction (`σ^2 ~ λ ~ n^(1/3)`), and linear-proportion families `a_i(n) = c_i n` / `a_i(n) - c_i n = O(1)` with `linearPropWitnessSeq`. |
| `Papers/arxiv_2608_00710/PoissonApprox.lean` | Switching monotone coupling on `multisetCouplingSpace`, Theorem 2 (Eq. (19)), Eq. (2), Corollary 1 (Eq. (21)), total-variation convergence under `λ = o(n^{2/3})` and `λ → c` (`c ≥ 1 ∧ d_TV → 0`), and `O(n^{-1/2})` upper rate for `sqrtExampleSeq c`. |
| `Papers/arxiv_2608_00710/PoissonErratum.lean` | Finite `Fin 18` disproof of the literal Eq. (18) inequalities (`J_{βα} ≥ I_α` / `J_{βα} ≤ I_α`). |
| `Papers/arxiv_2608_00710/LowerBounds.lean` | Exact identity (26), $\ell^3$–$\ell^2$ proof of Eq. (24) `⇒ λ = o(n)`, Theorem 4 and Eq. (25), $n^{-1/2} / (\log n)^2$ lower bound for `sqrtExampleSeq c` and abstract slow-rate theorem (`lines 198–200`), plus Lean witnesses for the `line 621` and `lines 681–688` notes. |

## Source-to-Lean Correspondence

| Source item (`multiset_fixed-f2.tex`, `arXiv:2608.00710`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Abstract (`lines 198–200`): `λ_n → c ⇒ c ≥ 1 ∧ d_TV(W_n, Po(c)) → 0`, and slow rate `c' n^{-1/2} / (log n)^2` for `c > 1` | `PoissonApprox.lean`, `LowerBounds.lean` | `Papers.arxiv_2608_00710.ge_one_and_tendsto_tvDist_fixedPointCount_const`, `Papers.arxiv_2608_00710.exists_seq_tendsto_poissonMeasure_and_lower_rpow_neg_half_div_log_sq` |
| Section 1 (Eq. (1), `lines 213–218`): ordinary derangements $D(n) = n! \sum_{j=0}^n (-1)^j / j!$ (with `1/j` formalization note disproved at `n = 3`) | `Derangements.lean` | `Papers.arxiv_2608_00710.MultisetPerm.derangementCount_ones_eq_factorial_mul_altSum_real`, `Papers.arxiv_2608_00710.printed_incexc_standard_three_ne_numDerangements`, `Papers.arxiv_2608_00710.printed_incexc_totalized_three_ne_numDerangements` |
| Section 1 (`lines 224–231`): total variation distance $\mathrm{d}_{\mathrm{TV}}(\mu_1, \mu_2) = \sup_A \lvert \mu_1(A) - \mu_2(A) \rvert = \frac{1}{2}\sum_j \lvert \mu_1(j) - \mu_2(j) \rvert$ | `Derangements.lean` | `Papers.arxiv_2608_00710.tvDist_div_two_eq_iSup_abs_measureReal`, `Papers.arxiv_2608_00710.tvDist_div_two_eq_half_tsum_singleton`, `Papers.arxiv_2608_00710.iSup_abs_measureReal_eq_half_tsum_singleton` |
| Section 1 (Eq. (2), `lines 234–236`): $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(1)) \le 2(1 - e^{-1})/n$ | `PoissonApprox.lean` | `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_ones_poissonMeasure_one_div_two_le`, `Papers.arxiv_2608_00710.tvDist_perm_fixedPointCount_poissonMeasure_one_div_two_le` |
| Section 1 (Eq. (3), `lines 237–241`): $\mathrm{d}_{\mathrm{TV}}(\mathcal{L}(W), \mathrm{Po}(1)) \sim 2^n / (n + 1)!$ | `Derangements.lean` | `Papers.arxiv_2608_00710.map_fixedPointCount_uniformOn_perm_real_singleton`, `Papers.arxiv_2608_00710.sum_abs_map_fixedPointCount_sub_poissonMeasure_one`, `Papers.arxiv_2608_00710.tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one`, `Papers.arxiv_2608_00710.isEquivalent_tvDist_perm_fixedPointCount_poissonMeasure_one`, `Papers.arxiv_2608_00710.isEquivalent_tvDist_multisetPerm_ones_fixedPointCount` |
| Section 1 (`lines 243–296`) & Section 2 (Eq. (8), `line 330`): multiset $M_{\mathbf{a}}$, positions $\Gamma$, permutations $S_{\mathbf{a}}$, fixed points, derangements, and `{1, 2^2, 3}`, `231121` examples | `MultisetPerm.lean` | `Papers.arxiv_2608_00710.MultisetPos`, `Papers.arxiv_2608_00710.multisetPosOrderIsoFin`, `Papers.arxiv_2608_00710.MultisetPerm`, `Papers.arxiv_2608_00710.card_multisetPerm`, `Papers.arxiv_2608_00710.card_multisetPerm_eq_countPerms`, `Papers.arxiv_2608_00710.multisetPermOnesEquivPerm`, `Papers.arxiv_2608_00710.MultisetPerm.fixedPointCount`, `Papers.arxiv_2608_00710.MultisetPerm.derangementCount`, `Papers.arxiv_2608_00710.derangementCount_example_1_2_1`, `Papers.arxiv_2608_00710.fixedPointCount_example_3_2_1` |
| Section 1 (Eq. (6), `lines 266–278`): Stanley Exercise 2.12 generating function and multiset inclusion–exclusion | `Derangements.lean` | `Papers.arxiv_2608_00710.derangementCount_eq_sum_piFinset`, `Papers.arxiv_2608_00710.derangementPowerSeriesInt_mul_eq_one`, `Papers.arxiv_2608_00710.derangementPowerSeries_mul_eq_one`, `Papers.arxiv_2608_00710.derangementPowerSeries_eq_inv` |
| Section 2 (Lemma 1, Eqs. (7), (9), (10), `lines 321–363`): uniform measure, $\lambda = \mathbb{E}W = \sum_i a_i^2 / n$, extrema `1 ≤ λ ≤ n`, and `sqrtExampleSeq c` | `MeanVariance.lean` | `Papers.arxiv_2608_00710.multisetUniformMeasure`, `Papers.arxiv_2608_00710.fixedInd`, `Papers.arxiv_2608_00710.integral_fixedInd`, `Papers.arxiv_2608_00710.multisetFixedMean`, `Papers.arxiv_2608_00710.integral_fixedPointCount`, `Papers.arxiv_2608_00710.one_le_multisetFixedMean`, `Papers.arxiv_2608_00710.multisetFixedMean_eq_one_iff`, `Papers.arxiv_2608_00710.multisetFixedMean_le_sum`, `Papers.arxiv_2608_00710.multisetFixedMean_eq_sum_iff`, `Papers.arxiv_2608_00710.sqrtExampleSeq`, `Papers.arxiv_2608_00710.isBigO_multisetFixedMean_sqrtExampleSeq_sub`, `Papers.arxiv_2608_00710.tendsto_multisetFixedMean_sqrtExampleSeq` |
| Section 2 (Lemma 2, Eqs. (11)–(14), `lines 366–424`): variance formula $\sigma^2 = \mathrm{Var}(W)$ | `MeanVariance.lean` | `Papers.arxiv_2608_00710.sum_variance_fixedInd`, `Papers.arxiv_2608_00710.sum_covariance_fixedInd_same_block`, `Papers.arxiv_2608_00710.sum_covariance_fixedInd_ne_block`, `Papers.arxiv_2608_00710.multisetFixedVar`, `Papers.arxiv_2608_00710.variance_fixedPointCount`, `Papers.arxiv_2608_00710.variance_fixedPointCount_eq_zero_of_sum_le_one` |
| Section 2 (Eq. (15), Lemma 3, `lines 440–497`): $\theta \le \sqrt{n\lambda}$, $\lambda = o(n) \Rightarrow \sigma^2 \sim \lambda$, and $\lambda = O(1) \Rightarrow \theta = O(n^{1/2})$ | `MeanVariance.lean` | `Papers.arxiv_2608_00710.multisetMaxBlock`, `Papers.arxiv_2608_00710.multisetMaxBlock_le_sqrt_sum_mul_mean`, `Papers.arxiv_2608_00710.abs_multisetFixedVar_sub_mean_le`, `Papers.arxiv_2608_00710.multisetMaxBlock_isLittleO_of_mean_isLittleO`, `Papers.arxiv_2608_00710.variance_fixedPointCount_isEquivalent_mean`, `Papers.arxiv_2608_00710.multisetMaxBlock_isBigO_sqrt_of_mean_isBigO` |
| Section 2 examples (`lines 499–512`): cube-root example (literal & repaired) and linear-proportion asymptotics $a_i(n) = c_i n$ | `MeanVarianceExamples.lean` | `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq`, `Papers.arxiv_2608_00710.not_isEquivalent_multisetFixedMean_cbrtLiteralExampleSeq_rpow`, `Papers.arxiv_2608_00710.cbrtLiteralExampleSeq_at_8`, `Papers.arxiv_2608_00710.cbrtMeanExampleSeq`, `Papers.arxiv_2608_00710.variance_cbrtMeanExampleSeq_isEquivalent`, `Papers.arxiv_2608_00710.multisetFixedMean_eq_mul_sum_sq_of_eq_mul`, `Papers.arxiv_2608_00710.isBigO_multisetFixedMean_sub_mul_of_sub_isBigO`, `Papers.arxiv_2608_00710.isBigO_variance_sub_mul_of_sub_isBigO`, `Papers.arxiv_2608_00710.isBigO_variance_sub_mul_of_eq_mul`, `Papers.arxiv_2608_00710.exactLinearPropWitnessSeq`, `Papers.arxiv_2608_00710.isBigO_variance_exactLinearPropWitnessSeq`, `Papers.arxiv_2608_00710.linearPropWitnessSeq`, `Papers.arxiv_2608_00710.isBigO_variance_linearPropWitnessSeq` |
| Section 3 (Theorem 1, Eqs. (17)–(18), `lines 520–554`): Barbour–Holst–Janson Theorem 2.C and Eq. (18) formalization note disproof | `PaperLib` (`ChenStein/MonotoneCoupling.lean`), `PoissonErratum.lean` | `ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling`, `Papers.arxiv_2608_00710.literal_mono_counterexample` |
| Section 3 (Theorem 2, Eq. (19), `lines 557–593`): switching coupling Poisson approximation bound | `PoissonApprox.lean` | `Papers.arxiv_2608_00710.multisetCouplingSpace`, `Papers.arxiv_2608_00710.multisetCoupledPerm`, `Papers.arxiv_2608_00710.multisetCoupledPerm_of_eq`, `Papers.arxiv_2608_00710.multisetCoupledPerm_at_alpha`, `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le` |
| Section 3 (Corollary 1, Eq. (21), `lines 595–633`): polynomial rate bounds, Poisson convergence, and $O(n^{-1/2})$ bound for `sqrtExampleSeq c` | `PoissonApprox.lean`, `LowerBounds.lean` | `Papers.arxiv_2608_00710.tvDist_map_fixedPointCount_poissonMeasure_div_two_le_sum_cube`, `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_sum_cube`, `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_maxBlock_mul_mean`, `Papers.arxiv_2608_00710.isBigO_tvDist_fixedPointCount_mean_rpow`, `Papers.arxiv_2608_00710.mean_sq_div_sub_one_isLittleO_mean_rpow`, `Papers.arxiv_2608_00710.tendsto_tvDist_fixedPointCount_zero_of_isLittleO`, `Papers.arxiv_2608_00710.isBigO_sum_cube_div_sq_sqrtExampleSeq_sub`, `Papers.arxiv_2608_00710.isBigO_tvDist_sqrtExampleSeq_rpow_neg_half`, `Papers.arxiv_2608_00710.not_tendsto_corbound_of_rpow_half` |
| Section 4 (Theorem 3, Eqs. (22)–(23), `lines 641–654`): Barbour–Holst–Janson Theorem 3.A underdispersed lower bound | `PaperLib` (`ChenStein/LowerBound.lean`) | `ProbabilityTheory.le_tvDist_map_poissonMeasure_div_two_of_variance_lt`, `ProbabilityTheory.exists_pos_le_tvDist_map_poissonMeasure_div_two_of_variance_lt` |
| Section 4 (Theorem 4, Eqs. (24)–(26), `lines 657–721`): $\lambda = o(n)$, $\lambda - \sigma^2 \sim \frac{2}{n^2}\sum a_i^3$, $\sigma^2 < \lambda$, lower bound for `sqrtExampleSeq c` | `LowerBounds.lean` | `Papers.arxiv_2608_00710.sum_cube_le_sum_sq_rpow`, `Papers.arxiv_2608_00710.multisetFixedMean_isLittleO_of_sq_isLittleO_sum_cube`, `Papers.arxiv_2608_00710.multisetFixedMean_sub_var_isEquivalent`, `Papers.arxiv_2608_00710.underdispersed_of_sq_isLittleO_sum_cube`, `Papers.arxiv_2608_00710.le_tvDist_fixedPointCount_of_sq_isLittleO_sum_cube`, `Papers.arxiv_2608_00710.eps_multiset_isEquivalent`, `Papers.arxiv_2608_00710.sqrtExampleSeq_sq_isLittleO_sum_cube`, `Papers.arxiv_2608_00710.sqrtExampleSeq_eps_isEquivalent`, `Papers.arxiv_2608_00710.eventually_le_tvDist_sqrtExampleSeq_div_log_sq`, `Papers.arxiv_2608_00710.exists_pos_sum_sq_eq_one_and_sum_cube_gt_div_sqrt`, `Papers.arxiv_2608_00710.rpow_two_lt_rpow_three_halves_quarter` |

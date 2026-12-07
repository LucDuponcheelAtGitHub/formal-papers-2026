# On the Diameter and Distribution of Sidon Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Daniel Carter, Kevin O'Bryant, and Terence Tao
- **Title**: *On the diameter and distribution of Sidon sets*
- **Source**: https://arxiv.org/abs/2610.36207 (`arXiv:2610.36207v1`, 2026-10-26, `main.tex`)
- **Lean Namespace**: `Papers.arxiv_2610_36207` (`Papers/arxiv_2610_36207/*.lean`)

## Formalization Notes

Source version: Daniel Carter, Kevin O'Bryant, and Terence Tao, *On the diameter and distribution
of Sidon sets*, `arXiv:2610.36207` (2026-10-26, `main.tex`).

All counterexamples cited below are formally verified under standard Lean axioms on canonical
carriers (`Finset ℤ` and `ℝ → ℝ`) inside `namespace Papers.arxiv_2610_36207` in
`Papers/arxiv_2610_36207/ErrataWitnesses.lean`, alongside the unconditional verbatim and repaired
statements in `MainDiameter.lean`, `SidonCorollaries.lean`, `GapBounds.lean`, `LargestGap.lean`,
`StepEnsemble.lean`, and `WTTripleTransforms.lean`.

---

### 1. Finite-$N$ Constant Offsets in the Algebraic Proof Deductions of Corollaries 1, 2, and 3

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Section 2.3:
  - Proof of Corollary 1 (`cor:Sidon`), line 484 (deriving $|\mathcal{A}| \le N^{1/2} + 0.945 N^{1/4} + 0.447$ from Eq. (4)).
  - Proofs of Corollaries 2 and 3 (`cor:asymptotic` and `cor:Golomb`), lines 490–492 (deriving $k \le \sqrt{\gamma N} + 0.94304 \sqrt[4]{\gamma N} + 0.44466$ for $k \ge \max\{483, \gamma + 1\}$ after replacing $k - \gamma$ with $k$).

#### Proof-Step Discrepancy and Unconditional Verbatim Resolution
The asymptotic constant term in the inverse Puiseux expansion Eq. (3) of Theorem 2.1 is
$\frac{\alpha\beta}{2} + O(N^{-1/4})$, where the $O(N^{-1/4})$ term has a positive coefficient
$\frac{5\alpha\beta - 4\gamma}{4\sqrt{\alpha\beta}}(\gamma N)^{-1/4}$ when $\gamma = 1$ and
$\alpha\beta > \frac{4}{5}$ (`main.tex`, line 743).

1. **Corollary 1 (line 484)**: Line 484 states that substituting
   $k = N^{1/2} + 0.945 N^{1/4} + 0.447$ into Eq. (4) yields an inequality with no solutions for
   $N \ge 4$. In fact, Eq. (4) (where $k - 1$ has been replaced by $k$) admits integer solutions such
   as $(k, N) = (4, 4)$ (which has no $4$-element Sidon realization in $[1, 4]$) and $(30, 613)$.
   Even if one retains the stronger unweakened bound Eq. (1) with the exact Appendix A parameters
   `(3, smallK0Alpha, smallK0Beta)` ($2\sqrt{\alpha\beta} \approx 1.8898801$), the integer pair
   $(k, N) = (30, 617)$ satisfies both $k \ge k_0$ and the exact diameter inequality
   $\mathrm{diam}(\mathcal{A}) \le N - 1$, while $N^{1/2} + 0.945 N^{1/4} + 0.447 \approx 29.996 < 30$.
   These witnesses refute only the algebraic *proof deduction* on line 484 from Eq. (4)/Eq. (1).
2. **Corollaries 2 and 3 (lines 490–492)**: Lines 490–492 replace $k - \gamma$ with $k$, round
   $\sqrt{\alpha_0\beta_0}$ up to $c = 0.94304$, and state that
   $k = \sqrt{\gamma N} + 0.94304 (\gamma N)^{1/4} + 0.44466$ never satisfies the resulting
   inequality for $\gamma N \ge 2 \cdot 10^5$. Because $\frac{0.94304^2}{2} = 0.4446622208 > 0.44466$,
   that relaxed inequality admits integer solutions $(k, N)$ for arbitrarily large $k$ and $N$
   (for example $(k, N) = (483, 213681)$ and $k = r^2$ for every $r \ge 1000$). Even retaining
   $k - \gamma$ in Eq. (1) with `(10, bestBAlpha, bestBBeta)`, at $\gamma = 1$ the positive
   $(\gamma N)^{-1/4}$ coefficient causes $(k, N) = (483, 213700)$ to satisfy both $k \ge k_0$ and
   Eq. (1), while $\sqrt{213700} + 0.94304 \cdot 213700^{1/4} + 0.44466 \approx 482.9976 < 483$.
   For $\gamma \ge 2$, $\frac{5\alpha_0\beta_0 - 4\gamma}{4\sqrt{\alpha_0\beta_0}} < 0$, so the
   deduction from Eq. (1) already succeeds directly.
3. **Unconditional verbatim proofs of Corollaries 1, 2, and 3**: While the fixed witness scaling
   $\tau = \gamma \sqrt{\alpha / \beta}$ (with $s = k^{3/2}$) used to derive Eq. (1) leaves small
   deficits at $(30, 617)$ and $(483, 213700)$, choosing the optimal scaling ratio
   $\tau / s = \sqrt{\gamma \alpha / ((k - \gamma) \beta (\mathrm{diam}(\mathcal{A}) + 1))}$
   inside the Cauchy--Schwarz--Bunyakovsky proof of Theorem 2.1 yields the sharper inequality
   $$k \le \sqrt{\gamma (\mathrm{diam}(\mathcal{A}) + 1)} + \sqrt{\alpha\beta (k - \gamma)}$$
   (`card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple` and
   `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple` in `MainDiameter.lean`). Writing $s = \sqrt{k - \gamma}$
   reduces the $+ 0.447$ and $+ 0.44466$ interval bounds to globally nonnegative quadratics in $s$
   (even for the rounded Table 1 triples), establishing **Corollary 1** (`+ 0.447` for all $N$ and
   all `#A` via `card_le_sidon_of_le_32` and optimal scaling for `#A ≥ 30`), **Corollary 2**
   (`+ 0.44466` for $\gamma = 1$ and `#A ≥ 483`), and **Corollary 3** (`+ 0.44466` for all
   $\gamma \ge 1$ and `#A ≥ max 483 (γ + 1)`) unconditionally and verbatim.

#### Lean Counterexamples and Formalized Theorems (`Papers.arxiv_2610_36207`)
- **Proof-Step Counterexamples** (`ErrataWitnesses.lean`):
  - `sidon_bound_line484_counterexample` (`(4, 4)`), `sidon_bound_line484_counterexample_thirty`
    (`(30, 613)`), and `sidon_explicit_counterexample_thirty` (`(k, N) = (30, 617)` on unweakened
    Eq. (1) with `smallK0Alpha`, `smallK0Beta`).
  - `golomb_line492_relaxed_counterexample`, `golomb_line492_relaxed_asymptotic_disproof`
    (unbounded family of integer pairs refuting the line-492 relaxed inequality), and
    `golomb_explicit_counterexample_483` (`(k, N) = (483, 213700)` on unweakened Eq. (1) with
    `bestBAlpha`, `bestBBeta`).
- **Unconditional Verbatim Theorems** (`MainDiameter.lean`, `SidonCorollaries.lean`):
  - `card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple` and
    `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple` (optimal-scaling CSB bound).
  - `card_le_sidon_of_isWTTriple` and `card_le_golomb_one_of_isWTTriple` (Corollary 1 verbatim:
    `+ 0.447` for all `N` and all `#A`).
  - `card_le_sidon_asymptotic_of_isWTTriple` (Corollary 2 verbatim: `+ 0.44466` for `#A ≥ 483`) and
    `card_le_golomb_asymptotic_of_one_le` (Corollary 3 verbatim: `+ 0.44466` for all `γ ≥ 1` and
    `#A ≥ max 483 (γ + 1)`).
  - Preserved auxiliary variants from the fixed-scaling Eq. (1) analysis:
    `card_le_sidon_repaired`, `card_le_sidon_repaired_of_thirty_le`, `card_le_sidon_exact_of_large`,
    `card_le_sidon_exact_of_le_32_or_large`, `card_le_golomb_asymptotic_of_isWTTriple`,
    `card_le_sidon_asymptotic_repaired`, `card_le_sidon_asymptotic_of_exact`,
    `card_le_sidon_asymptotic_of_table`, and `card_le_golomb_asymptotic_repaired`.

---

### 2. Sign of $g$ in $m_1 + m_2$ and the $k > \gamma$ Condition in the Proof of Theorem 2.3

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Section 4,
  proof of Theorem 2.3 (`thm:Largest Gap`), lines 943–954.

#### Proof-Step Discrepancy
When $m_1 = 2\upsilon' - \frac{a_\ell + 1}{k^{3/2}} > 0$ and
$m_2 = 2\upsilon' - \frac{a_k + 1 - a_{\ell + 1}}{k^{3/2}} > 0$ with $a_{\ell + 1} = a_\ell + g$,
adding the two expressions gives
$$m_1 + m_2 = 4\upsilon' - \frac{2 + a_k - g}{k^{3/2}},$$
whereas line 948 writes $m_1 + m_2 = 4\upsilon' - \frac{2 + a_k + g}{k^{3/2}}$ and lines 949–954
use $\frac{k^2 - 2k^{3/2}}{\gamma} < 2 + a_k + g < 2\upsilon' k^{3/2}$ to rule out the case
$m_1 + m_2 > 2\upsilon'$. Because $a_k - g = \mathrm{diam}(\mathcal{A}_1) + \mathrm{diam}(\mathcal{A}_2)$
can be small while $g$ is large, the case $m_1 + m_2 > 2\upsilon'$ occurs on Sidon sets satisfying
all hypotheses of Theorem 2.3: on the $9$-element Sidon set
$\mathcal{A} = \{0, 1, 6, 8, 108, 111, 120, 124, 134\}$ ($\gamma = 1$, strong WT-triple
$(1, 1, 1)$, $\tau = \sqrt{2}$, $\upsilon' = \frac{1}{\sqrt{2}}$, threshold
$4(1 + \frac{1}{2})^2 = 9 \le k$), the maximum gap is $g = 108 - 8 = 100$, both $m_1 > 0$ and
$m_2 > 0$, and $m_1 + m_2 = 2\sqrt{2} - \frac{36}{27} > \sqrt{2} = 2\upsilon'$. In addition, line
949 invokes Theorem 2.4 (`thm:ET`) without assuming $k > \gamma$ (for example
$\mathcal{A} = \{0, \dots, 8\}$ with $\gamma = 9$ satisfies $k = 9 \ge k_0$ and $k \le \gamma$).

The statement of Theorem 2.3 (and hence Corollary 5)
nevertheless holds unconditionally as written: combining the two-table Caicedo--Martos--Trujillo
bound $(\mathrm{maxGap}(A) : \mathbb{R}) \le (2\sqrt{2} - b)\frac{k^{3/2}}{\gamma} + 2$ with
Theorem 5.3 ($\beta(\alpha + \upsilon) \ge 2$, so
$\sqrt{8\beta(\alpha + \upsilon)} \ge 4 > 2\sqrt{2}$) establishes Theorem 2.3
for every WT-triple without needing to exclude $m_1 + m_2 > 2\upsilon'$.

#### Lean Counterexamples and Unconditional Proofs (`Papers.arxiv_2610_36207`)
- **Counterexamples** (`ErrataWitnesses.lean`):
  `largestGapErratumSet_counterexample` and `largestGap_small_gamma_not_et`.
- **Unconditional Proofs** (`GapBounds.lean`, `LargestGap.lean`):
  `maxGap_le_two_mul_sqrt_two_sub`, `maxGap_le_of_isWTTriple`,
  `maxGap_le_of_isStrongWTTriple`, and `maxGap_le_four_sub`.

---

### 3. Piecewise Convolution Formula in Appendix A.1 (Claim 4)

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Appendix A.1,
  proof of Claim 4 (`claim:ET`), lines 1365–1371.

#### Note
For $w = \mathbf{1}_{[0, 1]}$ and $t = \mathbf{1}_{[-1, 2]}$, lines 1365–1371 display $w \ast t(x)$
as $x$ on $[-1, 0]$, $1$ on $[0, 2]$, $4 - x$ on $[2, 3]$, and $0$ for $x \ge 4$ (with $(3, 4)$
omitted). Direct integration of
$\int_0^1 \mathbf{1}_{[-1, 2]}(x - y)\,dy = \max(0, \min(1, x + 1) - \max(0, x - 2))$ gives
$x + 1$ on $[-1, 0)$, $1$ on $[0, 2]$, $3 - x$ on $(2, 3]$, and $0$ outside $(-1, 3)$ (for example,
$(w \ast t)(-\frac{1}{2}) = \frac{1}{2} \ne -\frac{1}{2}$,
$(w \ast t)(\frac{5}{2}) = \frac{1}{2} \ne \frac{3}{2}$, and $(w \ast t)(\frac{7}{2}) = 0$).
Because $w \ast t(x) = 1$ on $[0, 2]$, Claim 4 itself holds without change.

#### Lean Counterexample and Exact Formula (`Papers.arxiv_2610_36207`)
- **Counterexample** (`ErrataWitnesses.lean`): `claimET_tex_formula_counterexamples`.
- **Exact Formula and Witness** (`WTTripleTransforms.lean`):
  `realConv_stepIndicator_zero_one_neg_one_two`, `isStrongWTTripleWitness_one_one_one`, and
  `isStrongWTTriple_one_one_one`.

---

### 4. Reflected Gridpoint Index in the Discrete Convolution Explanation (Eq. (25))

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Section 6, Subsection "Constraints", line 1154.

#### Note
With $w_i(x) = \sum_{r=0}^{N-1} g_r^{(i)} \mathbf{1}_{[r\delta, (r+1)\delta)}(x)$ and the mirrored
table $t_i(x) = \sum_{s=0}^{3N-1} h_{3N-1-s}^{(i)} \mathbf{1}_{[s\delta, (s+1)\delta)}(x + \upsilon)$,
evaluating $w_i \ast t_i$ at $m\delta$ ($0 \le m \le 2N$) selects bin $s = N + m - 1 - r$, whose
coefficient in $\vec{h}^{(i)}$ is $h_{3N - 1 - s}^{(i)} = h_{2N - m + r}^{(i)}$, giving
$$w_i \ast t_i(m\delta) = \delta \sum_{r=0}^{N-1} g_r^{(i)} h_{2N - m + r}^{(i)}$$
rather than $\delta \, \vec{g}^{(i)} \cdot \vec{h}^{(i)}[m, m + N - 1]$ at $j = m$ (`main.tex`,
line 1154). Because the map $j \mapsto 2N - j$ permutes $\{0, 1, \dots, 2N\}$, the full system of
inequalities Eq. (25) over $0 \le j \le 2N$ is nevertheless equivalent to
$\mathbf{E}[w \ast t(m\delta)] \ge 1$ for all $0 \le m \le 2N$.

#### Lean Counterexample and Soundness Theorems (`Papers.arxiv_2610_36207`)
- **Counterexample** (`ErrataWitnesses.lean`): `stepEnsemble_mirrored_index_counterexample`.
- **Reflected Formula and Soundness** (`StepEnsemble.lean`):
  `realConv_stepWindow_stepTable_grid`, `isWTTriple_of_discrete_matrices`, and
  `isStrongWTTriple_of_discrete_matrices`.

---

### 5. Adjoint Inequality Outside $(0, \sigma)$ in the Proof of Theorem 5.1

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Section 5,
  proof of Theorem 5.1 (`thm:lower bound`), lines 977–991.

#### Proof-Step Discrepancy
Theorem 5.1 assumes that $f$ is nonnegative and satisfies
$\langle f, \mathbf{1}_{(0, \sigma)}\rangle \ge \mu$ and
$\|f \ast \tilde{W}\|_2^2 \le \nu + \|W\|_2^2$ for all unit-mass windows $W$ supported on
$[0, \upsilon]$, without assuming $\mathrm{supp}(f) \subseteq [0, \sigma]$ or
$\mathbf{E}[w \ast t] \ge 0$ outside $(0, \sigma)$. On line 991, the proof writes
$\mathbf{E}[\langle f, t \ast w\rangle] \ge \langle f, \mathbf{1}_{(0, \sigma)}\rangle$. When
$f$ puts mass outside $[0, \sigma]$ where $\mathbf{E}[w \ast t]$ is negative, that step fails: for
$\upsilon = 2$, $N = 2$ ($\sigma = 4$), the deterministic WT-triple witness
$p = (1)$, $g = (\frac{1}{2}, \frac{1}{2})$, $h = (-4, 6, 1, 1, 1, 1)$ for $(2, 52, \frac{1}{2})$
and $f = \mathbf{1}_{[0, 4)} + 150\,\mathbf{1}_{[5, 11/2)}$ satisfy
$\langle f, \mathbf{1}_{(0, 4)}\rangle = 4$, yet $\mathbf{E}[\langle f, w \ast t\rangle] \le -19 < 4$.

The theorem statement itself holds verbatim without extra hypotheses on $f$: restricting $f$ to
$f_0 = \mathbf{1}_{(0, \sigma)} f$ gives $0 \le f_0 \le f$ (hence
$0 \le f_0 \ast \tilde{f}_0 \le f \ast \tilde{f}$ and, using $\mathbf{E}[w \ast \tilde{w}] \ge 0$,
$\mathbf{E}[\|f_0 \ast \tilde{w}\|_2^2] \le \mathbf{E}[\|f \ast \tilde{w}\|_2^2] \le \nu + \beta$),
while $\mathrm{supp}(f_0) \subseteq (0, \sigma)$ ensures
$\mathbf{E}[\langle f_0, t \ast w\rangle] \ge \langle f_0, \mathbf{1}_{(0, \sigma)}\rangle \ge \mu$.

#### Lean Counterexample and Unconditional Proof (`Papers.arxiv_2610_36207`)
- **Counterexample** (`ErrataWitnesses.lean`): `lowerBound_line991_adjoint_counterexample`.
- **Unconditional Proof** (`LowerBounds.lean`): `wtTriple_sum_ge_of_lowerBound`.

---

### 6. Window-Only Nonnegativity Constraint Eq. (24) in Section 6

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Section 6, Subsection "Constraints", lines 1146–1149.

#### Statement and Constraint Discrepancy
Definition 2 (`def:WT-triple`, line 416) requires a *strong* WT-triple to admit a witness whose
window $w$ and table $t$ are both nonnegative. In Subsection "Constraints" (lines 1146–1149),
Eq. (24) enforces only $G_{ij} \ge 0$ (ensuring $w \ge 0$) while stating that "we
will only find strong WT-triples with our optimization." Because Eq. (22) through
Eq. (27) impose no nonnegativity constraint on the outer bins of $H$, a step-function
ensemble can satisfy $G_{ij} \ge 0$ and all discrete constraints Eq. (22)--Eq. (27)
while $t$ takes negative values on $[-\upsilon, 0) \cup (\sigma - \upsilon, \sigma)$: for
$\upsilon = 2$, $N = 2$, the data $p = (1)$, $g = (\frac{2}{3}, \frac{1}{3})$, and
$h = (1, 1, 1, 1, 3, -1)$ satisfy Eq. (22)--Eq. (27) and witness the
WT-triple $(2, 10, \frac{5}{9})$, yet $t = -1$ on $[-2, -1)$. Adding $H_{ij} \ge 0$ yields strong
WT-triples (`IsStrongWTTriple`).

#### Lean Counterexample and Soundness Theorems (`Papers.arxiv_2610_36207`)
- **Counterexample** (`ErrataWitnesses.lean`):
  `stepEnsemble_eq_condition2_nonneg_table_counterexample`.
- **Soundness Theorems** (`StepEnsemble.lean`):
  `isWTTriple_of_discrete_matrices` and `isStrongWTTriple_of_discrete_matrices`.

---

### 7. Strong vs. General WT-Triple Phrasing in Claim 6

#### Compiled Source Location
- `main.tex` (`arXiv:2610.36207`), Lemma 1
  (lines 421–425), Table 1 (line 436), Remark after Theorem 2.3 (line 516), and Appendix Claim 6
  (`claim:bestb`, lines 1427–1445).

#### Statement Note
Lemma 1 and Table 1 list $(10, 0.944814, 0.941259)$
as a *strong* WT-triple (used for Corollary 4 via Theorem 2.2), whereas
Appendix Claim 6 (line 1430) states only that $(10, \alpha_0, \beta_0)$ is a
WT-triple (while Figure 8 plots nonnegative table values for the $6$-atom witness).
To cover both uses cleanly, `SidonCorollaries.lean` provides discrete step-ensemble bridges and
Table 1 monotonicity reductions for both `IsWTTriple` (`isWTTriple_bestB_of_discrete_matrices`,
`IsWTTriple.table_bestb_of_exact`) and `IsStrongWTTriple`
(`isStrongWTTriple_bestB_of_discrete_matrices`, `IsStrongWTTriple.table_bestb_of_exact`,
`lem_wtTriples_strong`).

## Source & Attribution

- **Title**: *On the diameter and distribution of Sidon sets*
- **Author(s)**: Daniel Carter, Kevin O'Bryant, Terence Tao
- **Copyright**: Copyright © 2026 Daniel Carter, Kevin O'Bryant, Terence Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36207 (`arXiv:2610.36207`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization develops the analytic Window-and-Table (`WT-triple`) framework, explicit matrix certificates, and combinatorial bounds of Carter, O'Bryant, and Tao (`arXiv:2610.36207`) unconditionally inside `namespace Papers.arxiv_2610_36207` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems, zero open-conjecture assumptions on proved theorems, and zero external computational assumptions.

### Unconditionally Proved Results

1. **Analytic Convolution, Window-Table Theory, and Verified Step-Function Certificates** (`RealConvolution.lean`, `WTTriple.lean`, `WTTripleTransforms.lean`, `StepEnsemble.lean`, `MatrixVerifier.lean`, `SmallK0Witness.lean`, `BestBWitness.lean`):
   - Spatial reversal `tilde`, half-open step indicators `stepIndicator`, unit tent `tent`, normalized symmetric box mollifiers `boxMollifier`, Fubini integration, adjoint identities, $L^2$ autocorrelation identities, continuity of $L^2$ convolutions without uniform boundedness (`continuous_realConv_of_sq_integrable`), and probability-weighted Cauchy--Schwarz--Bunyakovsky bounds.
   - WT-triples and strong WT-triples (`IsWTTriple`, `IsStrongWTTriple`), table stretching (`IsWTTripleWitness.stretch`, `IsStrongWTTriple.exists_pair_witness_of_two_mul_le`), scale-slide invariance (`IsWTTriple.rescale`, `IsStrongWTTriple.rescale`), and the classic Erdős--Turán strong WT-triple `(1, 1, 1)` (`isStrongWTTriple_one_one_one`).
   - Full soundness of the Section 6 discrete step-function matrix verification criteria (`isWTTriple_of_discrete_matrices`, `isStrongWTTriple_of_discrete_matrices`) and the log-depth `NatVec` verifier (`isStrongWTTriple_of_natVec_checks`), yielding unconditionally:
     - the `(2, 16 / 9, 5 / 9)` witness (`isStrongWTTriple_two_sixteen_ninths_five_ninths`) beating `(1, 1, 1)` and giving the global Sidon diameter bound `(#A)^2 - (8 * √5 / 9) * (#A)^(3/2) ≤ addDiam A` (`8 * √5 / 9 < 2`) for all `1 ≤ #A` (`addDiam_ge_sidon_lt_two_unconditional`),
     - the `K = 5, N = 128` certificate `isStrongWTTriple_smallK0_rational` proving `isStrongWTTriple_smallK0` and `isStrongWTTriple_smallK0_rounded` (`(3, 1.630563, 0.547610)`), and
     - the `K = 6, N = 192` certificate `isStrongWTTriple_bestB_rational` proving `isStrongWTTriple_bestB` and `isStrongWTTriple_bestB_rounded` (`(10, 0.944814, 0.941259)`) and completing Lemma 1 (`lem_wtTriples_strong`).

2. **$\gamma$-Golomb Rulers, Caicedo--Martos--Trujillo, Lindström Small-Sidon Bounds, and Cilleruelo's Theorem** (`GolombRuler.lean`, `FatIndicator.lean`, `GapBounds.lean`, `SmallSidon.lean`, `Cilleruelo.lean`):
   - Finite-fiber-guarded $\gamma$-Golomb rulers (`IsAddGolomb`), equivalence at $\gamma = 1$ with `Set.IsAddSidon` (`isAddGolomb_one_iff_isAddSidon`), additive diameter `addDiam`, maximum adjacent gap `maxGap`, fattened step indicators `fatIndicator`, and the autocorrelation tent inequality (`realConv_fatIndicator_tilde_le`).
   - Unconditional Caicedo--Martos--Trujillo diameter bound `addDiam_ge_caicedoMartosTrujillo` and strict Erdős--Turán form `addDiam_gt_erdosTuran`.
   - Two-table Caicedo--Martos--Trujillo prefix-suffix bound `two_part_addDiam_sum_ge` and the unconditional $(2\sqrt{2} - b) k^{3/2} / \gamma + 2$ maximum-gap bound `maxGap_le_two_mul_sqrt_two_sub` for all $\gamma \ge 1$ and `#A ≥ 2`.
   - Lindström's boundary-telescoping inequality `lindstrom_addDiam_bound` proving the small-cardinality Sidon bounds for `1 ≤ #A ≤ 32` (`addDiam_ge_sidon_of_le_32`, `card_le_sidon_of_le_32`) and `1 ≤ #A ≤ 82` (`addDiam_ge_sidon_weak_of_le_82`) unconditionally in Lean without external Distributed.net optimal-Golomb-ruler computations.
   - Unconditional proof of Cilleruelo's explicit Sidon discrepancy theorem `cilleruelo_sidon_discrepancy` via discrete sliding-window moment bounds and Beurling--Selberg sandwiching, together with an infinite parabola-Sidon non-vacuity family `exists_cilleruelo_sidon_witness`.

3. **Main Diameter, Puiseux, Sidon/Golomb Corollaries, Uniform Distribution, and Largest-Gap Theorems** (`MainDiameter.lean`, `SidonCorollaries.lean`, `UniformDistribution.lean`, `LargestGap.lean`):
   - Theorem 2.1: explicit WT-triple diameter lower bound `addDiam_ge_of_isWTTriple`, Puiseux expansion `addDiam_ge_puiseux_of_isWTTriple`, inverse Puiseux interval-cardinality bound `card_le_inverse_puiseux_of_isWTTriple`, and sharp optimal-scaling bounds `card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple` and `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple`.
   - Unconditional verbatim headline Corollaries 1, 2, and 3: `addDiam_ge_sidon_of_isWTTriple`, `addDiam_ge_sidon_weak_of_isWTTriple`, `card_le_sidon_of_isWTTriple` (`+ 0.447` for all `N` and `#A`), `card_le_golomb_one_of_isWTTriple`, `addDiam_ge_golomb_asymptotic_of_isWTTriple`, `addDiam_ge_sidon_asymptotic_of_isWTTriple`, `card_le_golomb_asymptotic_of_one_le` (`+ 0.44466` for all `1 ≤ γ` and `max 483 (γ + 1) ≤ #A`), and `card_le_sidon_asymptotic_of_isWTTriple` (`+ 0.44466` for `γ = 1, 483 ≤ #A`), along with preserved fixed-scaling variants (`card_le_sidon_repaired`, `card_le_sidon_exact_of_le_32_or_large`, `card_le_golomb_asymptotic_of_isWTTriple`, `card_le_sidon_asymptotic_repaired`, `card_le_sidon_asymptotic_of_exact`).
   - Theorem 2.2 and Corollary 4: unconditional uniform distribution of dense $\gamma$-Golomb rulers from any strong WT-triple (`uniform_distribution_of_isStrongWTTriple`), unconditional `(1, 1, 1)` specialization (`uniform_distribution_one_one_one`), and unconditional explicit `2.668` corollary (`uniform_distribution_asymptotic`).
   - Theorem 2.3 and Corollary 5: `maxGap_le_of_isStrongWTTriple`, `maxGap_le_of_isWTTriple`, and the unconditional `(4 - b) k^{3/2} / γ + 2` bound `maxGap_le_four_sub`.

4. **Analytic Lower Bounds on WT-Triples, Optimal Infima, and Open Conjectures** (`LowerBounds.lean`, `WTTripleInfima.lean`, `LargestGap.lean`):
   - General test-function lower bound `wtTriple_sum_ge_of_lowerBound`.
   - Universal strict lower bound $\alpha\beta > 1 / 2$ (`IsWTTriple.one_half_lt_mul`), using automatic continuity of $\mathbf{E}[w \ast t]$ for square-integrable compactly supported witnesses.
   - Tight bounds $(\alpha + 2\upsilon)\beta \ge 3$ and $(\alpha + \upsilon)\beta \ge 2$ (`IsWTTriple.three_le_add_two_mul_mul`, `IsWTTriple.two_le_add_mul`, `isWTTriple_delta_bounds_tight`).
   - Coincidence $\inf(\alpha + \beta) = \inf(2\sqrt{\alpha\beta})$ (`wtTripleInfSum_eq_wtTripleInfProd`), strict bound `wtTripleInfProd < 2` (`wtTripleInfProd_lt_two`), deterministic/symmetric infimum comparisons, and `Prop` formulations of the open WT-triple and distribution conjectures from Section 4 and Section 7.

### Non-Theorem Graphics, Open-Ended Research Prompts, and Formalization Notes

1. **Illustrative plots and algorithm flowchart**: Figures 1, 2, 3, and 4--9 are empirical/illustrative plots and an optimization workflow diagram rather than mathematical theorem statements; the exact mathematical constraints and verified rational matrix certificates appear in `StepEnsemble.lean`, `MatrixVerifier.lean`, `SmallK0Witness.lean`, `BestBWitness.lean`, and `SidonCorollaries.lean`.
2. **Open-ended research prompts in Section 7**: While all formal conjectures across Section 4 and Section 7 are formalized as `Prop` predicates, the open-ended Question 1 (`main.tex` lines 1309--1311, asking for denser-at-endpoints constructions), Question 2 (`main.tex` lines 1314--1316, asking for the asymptotic size of a $\gamma$-Golomb ruler in $(N \cdot X) \cap \mathbb{Z}$), and Problem 1 (`main.tex` lines 1328--1330, calling for algebraic methods for dense Sidon sets) are open research prompts rather than formal theorem statements.

See `## Formalization Notes` and `ErrataWitnesses.lean` for formalization notes and compiling counterexamples covering: (1) finite-$N$ interval-cardinality constant offsets in the algebraic proof deductions of Corollaries 1, 2, and 3; (2) the stretching-deficit sign and `k > γ` condition in the proof of Theorem 2.3; (3) the piecewise convolution formula in Claim 4; (4) the reflected gridpoint index in Eq. (25); (5) the adjoint inequality outside $(0, \sigma)$ in the proof of Theorem 5.1; (6) the window-only nonnegativity constraint Eq. (24); and (7) strong vs. general WT-triple wording between Lemma 1 and Claim 6.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Key Declarations (`Papers.arxiv_2610_36207`) |
|:--- |:--- |:--- |
| §1.1--1.2 Sidon sets and $\gamma$-Golomb rulers | `GolombRuler.lean`, `SmallSidon.lean`, `SidonCorollaries.lean` | `IsAddGolomb`, `isAddGolomb_one_iff_isAddSidon`, `lindstrom_addDiam_bound`, `addDiam_ge_sidon_lt_two_unconditional`, `addDiam_ge_sidon_of_isWTTriple`, `card_le_sidon_of_isWTTriple`, `card_le_golomb_one_of_isWTTriple`, `addDiam_ge_golomb_asymptotic_of_isWTTriple`, `card_le_golomb_asymptotic_of_one_le`, `card_le_sidon_asymptotic_of_isWTTriple` |
| §1.3 Distribution and Cilleruelo's bound | `Cilleruelo.lean`, `UniformDistribution.lean`, `LargestGap.lean` | `cilleruelo_sidon_discrepancy`, `exists_cilleruelo_sidon_witness`, `uniform_distribution_asymptotic`, `maxGap_le_four_sub` |
| §2.1 Notation and convolution | `RealConvolution.lean`, `WTTriple.lean` | `tilde`, `stepIndicator`, `tent`, `boxMollifier`, `integral_realConv`, `integral_realConv_tilde_mul_of_sq_integrable`, `continuous_realConv_of_sq_integrable` |
| §2.2 WT-triples | `WTTriple.lean`, `WTTripleTransforms.lean`, `SidonCorollaries.lean` | `IsWTTripleWitness`, `IsStrongWTTripleWitness`, `IsWTTriple`, `IsStrongWTTriple`, `isStrongWTTriple_one_one_one`, `lem_wtTriples_strong` |
| §2.3 & §3 Main diameter theorem | `MainDiameter.lean` | `expected_sq_realConv_fatIndicator_le`, `addDiam_ge_of_isWTTriple`, `addDiam_ge_puiseux_of_isWTTriple`, `card_le_inverse_puiseux_of_isWTTriple`, `card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple`, `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple` |
| §2.4 Caicedo--Martos--Trujillo | `FatIndicator.lean`, `GapBounds.lean` | `fatIndicator`, `realConv_fatIndicator_tilde_le`, `addDiam_ge_caicedoMartosTrujillo`, `addDiam_gt_erdosTuran`, `two_part_addDiam_sum_ge` |
| §2.5 Witness transformations | `WTTripleTransforms.lean` | `stretchTable`, `IsWTTripleWitness.stretch`, `IsWTTriple.rescale`, `IsStrongWTTriple.rescale` |
| §4 Uniform distribution and largest gap | `UniformDistribution.lean`, `LargestGap.lean`, `GapBounds.lean` | `uniform_distribution_of_isStrongWTTriple`, `uniform_distribution_one_one_one`, `maxGap_le_of_isStrongWTTriple`, `maxGap_le_two_mul_sqrt_two_sub`, `StrongWTTripleUniformDistribConjecture`, `StrongWTTripleMaxGapConjecture` |
| §5 Lower bounds on WT-triples | `LowerBounds.lean`, `WTTripleInfima.lean` | `wtTriple_sum_ge_of_lowerBound`, `IsWTTriple.one_half_lt_mul`, `IsWTTriple.three_le_add_two_mul_mul`, `IsWTTriple.two_le_add_mul`, `wtTripleInfSum_eq_wtTripleInfProd`, `WTTripleSumLowerBound`, `WTTripleProdLowerBound`, `wtTripleSumLowerBound_iff_prod` |
| §6 Optimization problem and `NatVec` verifier | `StepEnsemble.lean`, `MatrixVerifier.lean` | `stepWindow`, `stepTable`, `realConv_stepWindow_stepTable_grid`, `isWTTriple_of_discrete_matrices`, `isStrongWTTriple_of_discrete_matrices`, `isStrongWTTriple_two_sixteen_ninths_five_ninths`, `NatVec`, `isStrongWTTriple_of_natVec_checks` |
| §7 Unresolved questions | `WTTripleInfima.lean`, `LargestGap.lean` | `sqrt_two_le_wtTripleInfProd`, `wtTripleInfProd_lt_two`, `detWTTripleInfProd_le_eight_mul_sqrt_five_div_nine`, `RandomBeatsDeterministicWTTripleConjecture`, `RandomBeatsSymmAtomWTTripleConjecture`, `RandomBeatsSymmExpWTTripleConjecture`, `randomBeatsSymmExpWTTripleConjecture_imp_symmAtom`, `DenseGolombMaxGapLowerBoundConjecture` |
| Appendix A & Formalization Notes | `WTTripleTransforms.lean`, `SmallK0Witness.lean`, `BestBWitness.lean`, `SidonCorollaries.lean`, `ErrataWitnesses.lean` | `realConv_stepIndicator_zero_one_neg_one_two`, `isStrongWTTriple_smallK0_rational`, `isStrongWTTriple_smallK0`, `isStrongWTTriple_bestB_rational`, `isStrongWTTriple_bestB`, `isStrongWTTriple_bestB_rounded`, `sidon_explicit_counterexample_thirty`, `golomb_explicit_counterexample_483`, `largestGapErratumSet_counterexample`, `stepEnsemble_mirrored_index_counterexample`, `lowerBound_line991_adjoint_counterexample`, `stepEnsemble_eq_condition2_nonneg_table_counterexample` |

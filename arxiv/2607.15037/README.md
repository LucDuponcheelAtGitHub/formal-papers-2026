# Double $L$-Values of Negative Weight Admitting Series Representations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daiki Iju and Takashi Nakamura, *Double $L$-values of Negative Weight
Admitting Series Representations* (`arXiv:2607.15037`). Every definition, lemma, example, cited
preliminary result, and theorem in the preprint is formalized and proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven
assumptions.

## Formalization Notes

The notes below record minor formula and proof-step discrepancies observed while formalizing
Daiki Iju and Takashi Nakamura, *Double $L$-values of Negative Weight Admitting Series
Representations* (`arXiv:2607.15037`, `IN_paper.tex`). None of these items affect the validity of
the paper's main theorems or lemmas (all of which hold unconditionally for every $l \in \mathbb{N}$
as stated).

*(Note: Proposition A (`\label{prop1}`, lines 125–127) is cited from Arakawa and Kaneko (2004) specifically to record its refutation in depth $\ge 2$ by Ageji, Iju, and Nakamura (Theorem B); this refutation is formalized in `Papers.arxiv_2607_15037.arakawa_kaneko_prop_A_counterexample` and `Papers.arxiv_2607_15037.not_forall_double_L_converges_iff_sum_eq_zero`, and is not a discrepancy of `arXiv:2607.15037`.)*

---

### 1. Normalization Factor in the Character-Sum Formula for $f_1(m)$

- **Source location**: `IN_paper.tex`, Section 3, lines 201–206 (`arXiv:2607.15037`).
- **Source formula**:
  $$f_1(m) := \sum_{k=0}^{2^{l+3}-1} \xi_{2^{l+3}}^{km} = \begin{cases} 1 & m \equiv 0 \pmod{2^{l+3}}, \\ 0 & \text{otherwise}. \end{cases}$$
- **Note**: Under the standing definition $\xi_{2^{l+3}} = \exp(2\pi i / 2^{l+3})$ and $l \in \mathbb{N}_{\ge 0}$, the unnormalized sum $\sum_{k=0}^{2^{l+3}-1} \xi_{2^{l+3}}^{km}$ evaluates at $m \equiv 0 \pmod{2^{l+3}}$ to $2^{l+3} \ge 8$ rather than $1$; the factor $\frac{1}{2^{l+3}}$ before the sum was omitted (compare equations (3.1)–(3.3) on lines 211–217, and line 401 where $f_1(2^{l+3} n) = 1$ is used).
- **Lean counterexample & amended statements**:
  - Counterexample at $m = 0$ for every $l \in \mathbb{N}$: `Papers.arxiv_2607_15037.unnormalized_char_sum_ne_seqF1_zero` (`ThueMorseConstruction.lean`).
  - Normalized character-sum identity for the indicator sequence `seqF1`: `Papers.arxiv_2607_15037.seqF1_eq_normalized_char_sum` and `Papers.arxiv_2607_15037.seqF1_intCast_eq_normalized_exp_sum` (`ThueMorseConstruction.lean`).
  - Convergence of $L_\ast(-l, 2; f_1, f_2)$ holds both for the indicator sequence (`Papers.arxiv_2607_15037.multipleLStarConverges_seqF1Field_seqF2Field`) and for the unnormalized character sum (`Papers.arxiv_2607_15037.multipleLStarConverges_unnormalized_seqF1_seqF2` in `NegativeWeightConvergence.lean`).

---

### 2. Boundary Case $l = 0$ in the Proof Step of Lemma 3.1

- **Source location**: `IN_paper.tex`, Section 3, proof of Lemma 3.1, lines 265–268 (`arXiv:2607.15037`).
- **Source formula**:
  $$f_2(1) = (-1)^{t_1} (-h_1(1)) = 1/2.$$
- **Note**: Under the standing parameter domain $l \in \mathbb{N}_{\ge 0}$ (lines 138 and 200), the index $j = 1$ appears in $f_2 = \sum_{j=0}^{2^l - 1} (-1)^{t_j} (g_{j1} + g_{j2} - h_j)$ whenever $l \ge 1$. At the boundary value $l = 0$, the upper summation index is $2^0 - 1 = 0$, so only $j = 0$ occurs; since $1 \not\equiv 0 \pmod{2}$, $g_{01}(1) = g_{02}(1) = h_0(1) = 0$ and therefore $f_2(1) = 0 \ne 1/2$. Evaluating instead at $m = 2^{l+1}$ gives $f_2(2^{l+1}) = (-1)^{t_0}(i + (-i) - (-1/2)) = 1/2$ uniformly for all $l \in \mathbb{N}_{\ge 0}$ (including $f_2(2) = 1/2$ at $l = 0$), so the statement of Lemma 3.1 holds unconditionally for every $l \in \mathbb{N}_{\ge 0}$.
- **Lean counterexample & amended statements**:
  - Counterexample at $l = 0, m = 1$: `Papers.arxiv_2607_15037.seqF2_zero_one` and `Papers.arxiv_2607_15037.seqF2_zero_one_ne_half` (`ThueMorseConstruction.lean`).
  - Evaluation $f_2(1) = 1/2$ for $l \ge 1$: `Papers.arxiv_2607_15037.seqF2_one_of_one_le` and `Papers.arxiv_2607_15037.seqF2_one_add_mul_period_of_one_le` (`ThueMorseConstruction.lean`).
  - Uniform evaluation $f_2(2^{l+1}) = 1/2$ and Lemma 3.1 for all $l \in \mathbb{N}$: `Papers.arxiv_2607_15037.seqF2_two_pow_succ`, `Papers.arxiv_2607_15037.seqF2_ne_zero`, and `Papers.arxiv_2607_15037.infinite_support_seqF2` (`ThueMorseConstruction.lean`).

---

### 3. Intermediate Lower Summation Limit in Equation (3.11)

- **Source location**: `IN_paper.tex`, Section 3, equation (3.11), line 355 (`arXiv:2607.15037`).
- **Source formula**:
  $$\sum_{m=4N}^\infty \frac{(-1)^m}{m^{l+2}} = \sum_{m=N}^\infty \left(\frac{1}{(2m)^{l+2}} - \frac{1}{(2m+1)^{l+2}}\right) = \sum_{m=2N}^\infty \frac{1}{(2m)^{l+2}}\left(1 - \left(1 + \frac{1}{2m}\right)^{-(l+2)}\right).$$
- **Note**: Pairing even and odd indices $2m, 2m + 1$ starting at $2m = 4N$ begins at $m = 2N$ (as written immediately on line 356) rather than $m = N$ as printed in the middle expression on line 355. Because $(2m)^{-(l+2)} - (2m+1)^{-(l+2)} > 0$ for every $m \ge 1$, the sum starting at $m = N$ strictly exceeds $\sum_{m=4N}^\infty (-1)^m / m^{l+2}$ for all $l \ge 0$ and $N \ge 1$ (in particular for all $N \ge 2$).
- **Lean counterexample & amended statements**:
  - Strict inequality for the $m = N$ lower limit (`1 ≤ N`): `Papers.arxiv_2607_15037.tsum_alternating_tail_ne_pair_sum_from_N` (`NegativeWeightConvergence.lean`).
  - Exact parity-paired identity starting at $2N$: `Papers.arxiv_2607_15037.tsum_alternating_tail_eq_pair_sum` (`NegativeWeightConvergence.lean`).

*(Typographical note: in equation (1.1), line 96, $\hat{f}(a) = \frac{1}{m}\sum_{y \in \mathfrak{R}} f(y)\xi^{-ax}$ prints $\xi^{-ax}$ in place of $\xi^{-ay}$ for the dummy summation variable $y$; `Papers.arxiv_2607_15037.fourierCoeff` uses $\xi^{-ay}$.)*

## Source & Attribution

- **Title**: *Double $L$-values of Negative Weight Admitting Series Representations*
- **Author(s)**: Daiki Iju, Takashi Nakamura
- **Copyright**: Copyright © 2026 Daiki Iju, Takashi Nakamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15037 (`arXiv:2607.15037v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2607_15037` and are verified in Lean with
standard axioms:

- **Finite Fourier expansion and Arakawa–Kaneko multiple $L$-values (`MultipleLValues.lean`)**:
  Models $\mathfrak{R}_m = \mathbb{Z}/m\mathbb{Z}$ via `ZMod m`, $\xi_m = \exp(2\pi i / m)$ via
  `primitiveRootExp m`, the character basis $\varphi_a(x) = \xi_m^{ax}$ via `fourierBasisFun` and
  `fourierBasis` (`Module.Basis (ZMod m) ℂ (ZMod m → ℂ)`), and finite Fourier inversion
  (`fourier_expansion`). Defines $L_\ast(k_1, \dots, k_n; f_1, \dots, f_n)$ and
  $L_{\shuffle}(k_1, \dots, k_n; f_1, \dots, f_n)$ for arbitrary depth $n$ and integer weights
  $k : \mathrm{Fin}\,n \to \mathbb{Z}$ as limits as $R \to \infty$ of bounded partial sums over
  $R \ge m_1 > \cdots > m_n > 0$. Proves absolute convergence when $k_1 \ge 2$ and $k_i \ge 1$,
  proves the $k_1 = 1$ convergence equivalence in depth $1$, proves the Ageji–Iju–Nakamura
  existence theorem (`exists_convergent_double_L_star_of_le_one`, Theorem B) unconditionally, and
  deduces an explicit depth-$2$ counterexample (`arakawa_kaneko_prop_A_counterexample`) refuting
  the $k_1 = 1$ necessity claim of Proposition A.
- **Thue–Morse preliminaries and cyclotomic coefficient sequences (`ThueMorseConstruction.lean`)**:
  Defines the odious and evil sets $O, E \subseteq \mathbb{N}$, the $\{0, 1\}$-valued Thue–Morse
  sequence `thueMorseSeq`, and Prouhet's equal-power-sum partition sets `prouhetSetA` and
  `prouhetSetB`, proving Theorem C (`sum_prouhetSetA_pow_eq_sum_prouhetSetB_pow` and
  `sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero`), degree sharpness at $k = l$, and the numerical
  identities of Example 2.1 at $l = 2, 3$. Identifies `Complex.cyclotomicIntermediateField
  (2 ^ (l + 2))` with $\mathbb{Q}(\exp(2\pi i / 2^{l+2}))$, constructs $f_1, g_{j1}, g_{j2}, h_j,
  f_2$ and their cyclotomic-field-valued lifts `seqF1Field`–`seqF2Field`, derives their closed-form
  piecewise evaluations on $\mathbb{Z}$ and $\mathbb{N}$, and proves Lemma 3.1
  (`seqF2_ne_zero`, `infinite_support_seqF2`, `infinite_support_seqF2Field`) and the infinite
  support of $f_1$ for all $l \in \mathbb{N}$.
- **Weight-two cancellation, asymptotic tail bounds, and negative-weight convergence
  (`NegativeWeightConvergence.lean`)**:
  Establishes the weight-$2$ progression identities, proves $L_\ast(2; g_{j1} + g_{j2} - h_j) = 0$
  and $L_\ast(2; f_2) = 0$, decomposes the tail $\sum_{m \ge 2^{l+3} N} f_2(m)/m^2 = H(N) + G_1(N)
  + G_2(N)$, proves explicit $O(N^{-(l+2)})$ bounds (`norm_tail_seqF2_le`, `isBigO_tail_seqF2`) via
  Prouhet moment cancellation and alternating/quartic character summation, and proves Theorem 3.2
  (`multipleLStarConverges_seqF1Field_seqF2Field`) and Theorem 1.1
  (`exists_cyclotomic_multipleLStarConverges_neg_two` and
  `exists_nontrivial_cyclotomic_multipleLStarConverges_neg_two`), together with non-summability of
  the ungrouped two-variable family (`not_summable_multipleLStarTerm_seqF1Field_seqF2Field`).

## Section-to-Module Mapping

| Paper Section (`IN_paper.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2607_15037.lean` | Re-exports all three paper modules |
| §1 Introduction and Main result (fourier basis, $L_{\shuffle}$, $L_\ast$, Prop. A, Thm. B) | `Papers/arxiv_2607_15037/MultipleLValues.lean` | `primitiveRootExp`, `fourierBasis`, `fourier_expansion`, `multipleLStar`, `multipleLShuffle`, `MultipleLStarConverges`, `summable_norm_multipleLStarTerm`, `exists_convergent_double_L_star_of_le_one`, `arakawa_kaneko_prop_A_counterexample` |
| §2 Preliminaries ($O$, $E$, $t_j$, Thm. C, Example 2.1) & §3 Construction + Lemma 3.1 | `Papers/arxiv_2607_15037/ThueMorseConstruction.lean` | `odiousSet`, `evilSet`, `thueMorseSeq`, `sum_prouhetSetA_pow_eq_sum_prouhetSetB_pow`, `sum_neg_one_pow_thueMorseSeq_mul_pow_eq_zero`, `seqF1Field`, `seqG1Field`, `seqG2Field`, `seqHField`, `seqF2Field`, `seqG1_intCast`, `seqG2_intCast`, `seqH_intCast`, `infinite_support_seqF2` |
| §3 Proof of Thm. 3.2 & §1 Main result Thm. 1.1 | `Papers/arxiv_2607_15037/NegativeWeightConvergence.lean` | `multipleLStar_two_seqDiff_eq_zero`, `multipleLStar_two_seqF2_eq_zero`, `tailH`, `tailG1`, `tailG2`, `coeffX`, `coeffY`, `isBigO_tail_seqF2`, `multipleLStarConverges_seqF1Field_seqF2Field`, `exists_cyclotomic_multipleLStarConverges_neg_two`, `exists_nontrivial_cyclotomic_multipleLStarConverges_neg_two` |

See `## Formalization Notes` for minor formula and boundary-step notes in `IN_paper.tex`.

# Bohr Type Inequalities with One Parameter for Self-Analytic Maps on the Unit Disc

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint `arXiv:2608.09172v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Goutam Haldar, Rakesh
Sarkar, Sujoy Majumder, and Abhijit Banerjee, *Bohr type inequalities with one parameter for the
class of self analytic maps on unit disc*, `arXiv:2608.09172v1`
(`BohrGHRS10.08.26.tex`). Each entry cites the compiled TeX
location, exhibits a compiling Lean 4 counterexample on genuine holomorphic self-maps of the open
unit disc $\mathcal{B}(\mathbb{D})$, and points to the sharp amended theorem.

---

### 1. Lower Summation Index in Theorem 1.3 (Eq. (1.6))

- **Source location**: `arXiv:2608.09172v1`, Section 1, Theorem 1.3 (Eq. (1.6),
  `BohrGHRS10.08.26.tex` line 542), compared with Theorem B (line 283) and Section 3,
  Proof of Theorem 1.3 (lines 994, 1000, and 1003).
- **Note**: Eq. (1.6) writes the quadratic series starting at $k = 0$:
  $$\sum_{k=0}^{\infty} |a_k| r^k + \lambda \sum_{k=0}^{\infty} |a_k|^2 r^k \le 1 \qquad \left(r \le \frac{1}{3}\right).$$
  By contrast, the motivating Kayumov–Ponnusamy inequality (Theorem B, line 283) and every step of
  the proof of Theorem 1.3 (lines 994, 1000, and 1003) sum the quadratic terms over $j \ge 1$.
  Retaining the $k = 0$ term adds $\lambda |a_0|^2$, causing the left-hand side of Eq. (1.6) to
  exceed $1$ at $r = 1 / 3$ on non-constant disc automorphisms $\varphi_a(z) = (a - z) / (1 - a z) \in \mathcal{B}(\mathbb{D})$
  in both parameter regimes:
  - In regime (a) ($0 \le \lambda \le 1 / 2$ and $|a_0| \in [1 / 3, 1)$), taking $a = 3 / 4$,
    $\lambda = 1 / 2$, and $r = 1 / 3$ yields $148 / 117 > 1$.
  - In regime (b) ($0 \le \lambda \le (8 - 3\sqrt{2}) / 4$ and $|a_0| \in [0, 1 / 3)$), taking
    $a = 8 / 25$, $\lambda = (8 - 3\sqrt{2}) / 4$, and $r = 1 / 3$ also yields a sum strictly
    greater than $1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_09172.one_lt_bohrMajorant_add_half_tsum_all_sq_bohrExtremal_three_fourths`
    (`Papers/arxiv_2608_09172/AreaQuadratic.lean`)
  - `Papers.arxiv_2608_09172.one_lt_bohrMajorant_add_tsum_all_sq_bohrExtremal_eight_twentyfifths`
    (`Papers/arxiv_2608_09172/AreaQuadratic.lean`)
- **Formalized statement**: Summing the quadratic term over $k \ge 1$,
  $$\sum_{k=0}^{\infty} |a_k| r^k + \lambda \sum_{k=1}^{\infty} |a_k|^2 r^k \le 1 \qquad \left(0 \le r \le \frac{1}{3}\right),$$
  holds sharply under both conditions (a) and (b), formalized as
  `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.bohrMajorant_add_mul_tsum_succ_sq_le_one` and
  `Papers.arxiv_2608_09172.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_tsum_succ_sq` in
  `Papers/arxiv_2608_09172/AreaQuadratic.lean`.

---

### 2. Parameter Range for the Two-Sided Alternating Bound in Theorem 1.5

- **Source location**: `arXiv:2608.09172v1`, Section 1, Theorem 1.5
  (`BohrGHRS10.08.26.tex` lines 554–556), and Section 3, Proof of Theorem 1.5 (line 1022).
- **Note**: Theorem 1.5 asserts that for every $f \in \mathcal{B}(\mathbb{D})$ and every
  $\lambda \in (0, \infty)$,
  $$\Bigl||a_0| + \lambda \sum_{k=1}^{\infty} (-1)^k |a_k| r^k\Bigr| \le 1 \qquad \text{for all } r \le \frac{1}{\sqrt{2\lambda + 1}}.$$
  The one-sided upper inequality $|a_0| + \lambda \sum_{k=1}^\infty (-1)^k |a_k| r^k \le 1$ holds
  sharply up to $r \le (2\lambda + 1)^{-1/2}$ for all $\lambda > 0$. However, in the lower-bound
  chain on line 1022, $-\lambda \sum_{k=1}^\infty |a_{2k-1}| r^{2k-1}$ is bounded below by
  $-|a_0| - \sum_{k=1}^\infty |a_{2k-1}| r^{2k-1}$ (omitting $\lambda$, which does not hold in
  general for $\lambda > 1$) and then $r^{2k-1}$ is replaced by $r^{2k}$ (which reverses the
  inequality for $0 < r < 1$). Consequently, for every $\lambda > 1 + \sqrt{2}$, the identity
  self-map $f(z) = z \in \mathcal{B}(\mathbb{D})$ ($a_0 = 0$, $a_1 = 1$, $a_k = 0$ for $k \ge 2$)
  satisfies
  $$\Bigl||a_0| + \lambda \sum_{k=1}^{\infty} (-1)^k |a_k| r^k\Bigr| = \lambda r = \frac{\lambda}{\sqrt{2\lambda + 1}} > 1 \qquad \text{at } r = \frac{1}{\sqrt{2\lambda + 1}}$$
  (for example, $4 / 3 > 1$ when $\lambda = 4$ and $r = 1 / 3$).
- **Lean counterexamples**:
  - `Papers.arxiv_2608_09172.one_lt_abs_bohrAlternatingSum_id_of_one_add_sqrt_two_lt`
    (`Papers/arxiv_2608_09172/AlternatingConvex.lean`)
  - `Papers.arxiv_2608_09172.one_lt_abs_bohrAlternatingSum_id_four_one_third`
    (`Papers/arxiv_2608_09172/AlternatingConvex.lean`)
- **Amended statements**:
  1. For every $\lambda > 0$, the sharp one-sided upper inequality
     $|a_0| + \lambda \sum_{k=1}^\infty (-1)^k |a_k| r^k \le 1$ holds for all
     $0 \le r \le (2\lambda + 1)^{-1/2}$
     (`Papers.arxiv_2608_09172.IsUnitDiscSelfMap.bohrAlternatingSum_le_one` and
     `Papers.arxiv_2608_09172.exists_isUnitDiscSelfMap_one_lt_bohrAlternatingSum`).
  2. For every $\lambda > 0$, the sharp two-sided inequality
     $\bigl||a_0| + \lambda \sum_{k=1}^\infty (-1)^k |a_k| r^k\bigr| \le 1$ holds up to the exact
     sharp radius $\min\bigl((2\lambda + 1)^{-1/2},\, \lambda^{-1}\bigr)$
     (`Papers.arxiv_2608_09172.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one` and
     `Papers.arxiv_2608_09172.exists_isUnitDiscSelfMap_one_lt_abs_bohrAlternatingSum`), which coincides with
     $(2\lambda + 1)^{-1/2}$ precisely on $0 < \lambda \le 1 + \sqrt{2}$
     (`Papers.arxiv_2608_09172.min_inv_sqrt_eq_iff` and
     `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two`).

---

### 3. Wording of $R_{\lambda,n}$ in Theorem 1.4

- **Source location**: `arXiv:2608.09172v1`, Section 1, Theorem 1.4
  (`BohrGHRS10.08.26.tex` line 551), compared with Table 2 (line 660) and Section 3, Proof of
  Theorem 1.4 (line 1011).
- **Note**: Line 551 describes $R_{\lambda,n} \in (0, 1)$ as "a positive integer of the
  equation $(2\lambda + 1) r^n - 1 = 0$". For $\lambda > 0$ and $n \ge 1$, $(2\lambda + 1) k^n > 1$
  for every positive integer $k$, and no integer lies in $(0, 1)$; as confirmed by Table 2 (line 660)
  and line 1011 of the proof, the intended phrase is "positive root".
- **Lean non-existence proof**: `Papers.arxiv_2608_09172.not_exists_int_pos_mul_pow_sub_one_eq_zero`
  (`Papers/arxiv_2608_09172/SparseBohr.lean`).
- **Formalized statement**: $R_{\lambda,n} = (2\lambda + 1)^{-1/n} \in (0, 1)$ is formalized as the
  unique positive real root of $(2\lambda + 1) r^n - 1 = 0$
  (`Papers.arxiv_2608_09172.existsUnique_bohrSymmetricRadius`), with sharp $n$-symmetric Bohr inequality
  `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.norm_zero_add_mul_tsum_nsymmetric_le_one` and sharpness
  `Papers.arxiv_2608_09172.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_mul_tsum_nsymmetric`.

---

### 4. Minor Typographical and Presentation Notes

- **Theorem 1.7 (lines 570–571 & Figure 6, line 1208)**: On $0 < \lambda < 1 / 3$ (and throughout
  $(0, 1 / 2)$), the positive quadratic root $r_+(\lambda)$ satisfies
  $r_+(\lambda) < \sqrt{\lambda / (1 - 2\lambda)}$ (`Papers.arxiv_2608_09172.bohrConvexRadius_lt_sqrt`),
  so $\min\{\sqrt{\lambda / (1 - 2\lambda)}, r_+(\lambda)\} = r_+(\lambda)$ identically
  (`Papers.arxiv_2608_09172.min_sqrt_bohrConvexRadius_eq`), whereas Figure 6's caption reverses the
  two branches on $(0, 1 / 3]$. Moreover, because $|f(z)|^2 \le 1$ and
  $\sum_{k=1}^\infty |a_k|^2 |z|^{2k} \le 1 - |a_0|^2 \le 1$ throughout $\mathbb{D}$, their convex
  combination $\lambda |f(z)|^2 + (1 - \lambda) \sum_{k=1}^\infty |a_k|^2 |z|^{2k} \le 1$ holds on
  the entire open unit disc for all $\lambda \in [0, 1]$
  (`Papers.arxiv_2608_09172.IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball`).
- **Remark 1.1 (line 320) & Proof of Theorem 1.6 (line 1122)**: Remark 1.1 writes $a_k$ without
  absolute value bars at $a = 1 / 4$, whereas lines 317–318 and 322 evaluate the Bohr majorant
  $\sum_{k=0}^\infty |a_k| r^k$ (`Papers.arxiv_2608_09172.bohrMajorant_add_area_bohrExtremal_one_fourth_le_one`).
  In the proof of Theorem 1.6 (line 1122), solving $1 / 3 + \lambda / \sqrt{8} + 1 / 8 \le 1$ is
  printed as $\lambda \le 13\sqrt{2} / 24$, whereas $\sqrt{8} = 2\sqrt{2}$ yields the bound
  $\lambda \le 13\sqrt{2} / 12$ stated in Theorem 1.6 (line 560) and Table 2 (line 687)
  (`Papers.arxiv_2608_09172.IsUnitDiscSelfMap.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one`).
- **Theorem F survey statement (line 299)**: The second displayed inequality writes $r \le R_N$
  immediately before defining $R'_N$ as the positive root of $r^N(1 + r) - (1 - r)^2 = 0$; the sharp
  radius for $|f(z)|^2 + \sum_{k=N}^\infty |a_k| r^k \le 1$ is $r \le R'_N$, matching the
  $\lambda = m = n = 1$ specialization of Theorem 1.2
  (`Papers.arxiv_2608_09172.IsUnitDiscSelfMap.norm_sq_add_tsum_tail_le_one`).

## Source & Attribution

- **Title**: *Bohr type inequalities with one parameter for the class of self analytic maps on unit disc*
- **Author(s)**: Goutam Haldar, Rakesh Sarkar, Sujoy Majumder, and Abhijit Banerjee
- **Copyright**: Copyright © 2026 Goutam Haldar, Rakesh Sarkar, Sujoy Majumder, and Abhijit Banerjee (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.09172 (`arXiv:2608.09172v1`, `math.CV`, 2026-08-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2608_09172.lean`, `Papers/arxiv_2608_09172/*.lean`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint; mathematical definitions, theorems, and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, key auxiliary lemmas (Section 2), motivating literature
theorems surveyed in Section 1, and main one-parameter Bohr-type theorems and proofs (Sections 1
and 3) of `arXiv:2608.09172v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiom declarations and no conditional conjecture hypotheses:

- **Carriers on the complex unit disc**: Holomorphic self-maps of $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$
  are modeled directly on `ℂ → ℂ` via `Complex.IsUnitDiscSelfMap` (`DifferentiableOn ℂ f (Metric.ball 0 1)`
  and `Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)`) together with the closed-disc class
  `Complex.IsBoundedByOneOnDisc`, Maclaurin coefficients
  `Complex.taylorCoeffAtZero f k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0`, the Bohr majorant
  `Complex.bohrMajorant`, and the genuine 2D Lebesgue multiplicity-counted subdisk area functional
  `Complex.discSubdiskArea f r = ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2` together with its
  proved Parseval power-series identity $\frac{S_r(f)}{\pi} = \sum_{k=1}^\infty k |a_k|^2 r^{2k}$.
- **Statement discrepancies**: Two parameter/index discrepancies and one wording slip in
  `arXiv:2608.09172v1` (the $k = 0$ vs. $k = 1$ lower summation index in Theorem 1.3 Eq. (1.6),
  the $\lambda \le 1 + \sqrt{2}$ threshold for the two-sided alternating bound at
  $r = (2\lambda + 1)^{-1/2}$ in Theorem 1.5, and the wording of $R_{\lambda,n}$ in
  Theorem 1.4) are accompanied by compiling counterexamples on self-analytic maps of
  $\mathbb{D}$ and sharp amended theorems; see `## Formalization Notes`. In Theorem 1.7, the
  positive quadratic root $R_\lambda = \frac{-2(1 - \lambda) + \sqrt{4 + \lambda - 4\lambda^2}}{9 - 8\lambda}$
  satisfies $R_\lambda < \sqrt{\lambda / (1 - 2\lambda)}$ throughout $(0, 1 / 2)$
  (`Papers.arxiv_2608_09172.min_sqrt_bohrConvexRadius_eq`), reconciling both branches of the piecewise display and
  extending across $\lambda \in (0, 1)$.

## Section-to-Module Mapping

| Source item (`arXiv:2608.09172v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Classical Bohr inequality (Eq. (1.1)), Theorems A–D (Section 1) | `PaperLib/Analysis/Complex/BohrInequality/KayumovPonnusamy.lean` | `Complex.IsUnitDiscSelfMap.bohrMajorant_le_one`, `bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one`, `norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one`, `norm_zero_add_tsum_add_half_sq_le_one`, `norm_sub_zero_sq_add_bohrMajorant_le_one`, `norm_sq_add_tsum_sq_le_one` |
| Lemmas 2.1–2.3, Parseval area, Schwarz–Pick | `PaperLib/Analysis/Complex/BohrInequality/Basic.lean`, `KayumovPonnusamy.lean` | `Complex.IsUnitDiscSelfMap.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_ite`, `norm_taylorCoeffAtZero_le`, `tsum_norm_taylorCoeffAtZero_succ_sq_mul_rpow_le`, `discSubdiskArea_div_pi_eq_tsum_succ`, `norm_apply_le` |
| Remark 1.1, Theorem 1.1, Theorem 1.3, Theorem 1.6 | `Papers/arxiv_2608_09172/AreaQuadratic.lean` | `Papers.arxiv_2608_09172.bohrMajorant_add_area_bohrExtremal_one_fourth_le_one`, `Papers.arxiv_2608_09172.IsBoundedByOneOnDisc.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one`, `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.bohrMajorant_add_mul_tsum_succ_sq_le_one`, `norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one` |
| Theorems E, F (sparse), G, Theorem 1.2, Theorem 1.4 | `Papers/arxiv_2608_09172/SparseBohr.lean` | `Papers.arxiv_2608_09172.bohrSparseLinearRadius`, `bohrSparseQuadRadius`, `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.norm_pow_add_mul_tsum_sparse_le_one`, `tendsto_bohrSparseLinearRadius_atTop_N`, `tendsto_bohrSparseLinearRadius_atTop_m`, `norm_pow_sq_add_mul_tsum_sparse_le_one`, `norm_zero_add_mul_tsum_nsymmetric_le_one`, `norm_zero_sq_add_mul_tsum_nsymmetric_le_one` |
| Theorem F (alternating), Theorem 1.5, Theorem 1.7 | `Papers/arxiv_2608_09172/AlternatingConvex.lean` | `Papers.arxiv_2608_09172.IsUnitDiscSelfMap.bohrAlternatingSum_le_one`, `abs_bohrAlternatingSum_le_one`, `abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two`, `bohrConvexRadius`, `convex_norm_sq_add_tsum_sq_le_one` |
| Paper umbrella | `Papers/arxiv_2608_09172.lean` | Re-exports all modules above |

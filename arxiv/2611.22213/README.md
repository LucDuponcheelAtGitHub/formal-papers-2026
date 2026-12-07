# Formalization of arXiv:2611.22213v1 — *On continuous unitriangular matrices on $\mathbb{R}^2$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Jürgen Leiterer,
*On continuous unitriangular matrices on $\mathbb{R}^2$* (`arXiv:2611.22213v1`), built over
`Mathlib` and `TauCeti` (`TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`) in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Umbrella Target**: `Papers.arxiv_2611_22213` (`Papers/arxiv_2611_22213.lean`)
- **Compiled Source**: `Sept2026.tex` (`arXiv:2611.22213v1`, all
  sections 1–11)
- **Scope & Formalization notes**: Every definition, lemma, proposition, theorem, and corollary in
  Sections 1–11 (together with the abstract and introductory $\mathbb{R}^2$ results) is formalized.
  One typographical discrepancy in Section 10 Theorem `\label{7.10.2611--}` (`\eqref{8.10.26**}`)
  is formalized in its amended form (`{a = 0} ∩ {b = 0} = ∅`); all other theorems hold as written,
  and all three source discrepancies have machine-checked counterexamples documented in
  `## Formalization Notes`.

---

## Formalization Notes

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`,
*On continuous unitriangular matrices on $\mathbb{R}^2$* by Jürgen Leiterer).

---

### 1. Non-intersection sign in Theorem `\label{7.10.2611--}`, equation `\eqref{8.10.26**}`

- **Source Location**: `Sept2026.tex` (`arXiv:2611.22213v1`),
  Section 10, Theorem `\label{7.10.2611--}`, `\eqref{8.10.26**}`, line 1382
  (together with a minor typographical slip at line 1390).
- **Note**:
  Equation `\eqref{8.10.26**}` prints
  $$\{a = 0\} \cap \{b = 0\} \ne \emptyset$$
  instead of $\{a = 0\} \cap \{b = 0\} = \emptyset$. If $a$ and $b$ vanish simultaneously at some
  $z_0 \in \mathbb{C}$, then $g(z_0)(a(z_0) + f(z_0) b(z_0)) + b(z_0) = 0$ for every pair of
  continuous functions $g, f : \mathbb{C} \to \mathbb{C}$, so `\eqref{7.10.2611---}` cannot hold.
  (In addition, line 1390 in the proof prints $a + fg \ne 0$ where $a + fb \ne 0$ is intended,
  consistent with lines 1393, 1402, and 1408.)
- **Machine-Checked Counterexample**:
  `Complex.exists_continuous_add_mul_ne_zero_complex_counterexample` in
  `Papers/arxiv_2611_22213/MainTheorem.lean`, taking $a \equiv 0$ and $b \equiv 0$ on $\mathbb{C}$.
- **Resolution & Amended Theorem**:
  Replacing `\eqref{8.10.26**}` with $\{a = 0\} \cap \{b = 0\} = \emptyset$ restores validity
  and matches the hypothesis satisfied in Section 11 (line 1418), where $(a, b)$ is the top row
  of a matrix $A : \mathbb{C} \to \mathrm{SL}_2(\mathbb{C})$. The amended theorem is formalized
  as `Complex.exists_continuous_add_mul_ne_zero_complex` in
  `Papers/arxiv_2611_22213/MainTheorem.lean`.

---

### 2. Left-multiplication order in the proof of Theorem `\label{11.10.2613'}` (ii)

- **Source Location**: `Sept2026.tex` (`arXiv:2611.22213v1`),
  Section 6, Proof of Theorem `\label{11.10.2613'}` (ii), lines 583–589.
- **Proof-Step Discrepancy**:
  The proof multiplies $A$ on the left by $L(-g_4) = \begin{pmatrix} 1 & 0 \\ -g_4 & 1 \end{pmatrix}$
  to write
  $$L(-g_4) A = U(g_1) L(g_2) U(g_3)$$
  and asserts that this implies `\eqref{30.11.13a'26}`:
  $$A = U(g_1) L(g_2) U(g_3) L(g_4).$$
  Because matrix multiplication is non-commutative, multiplying $L(-g_4) A = U(g_1) L(g_2) U(g_3)$
  on the left by $L(g_4)$ yields $A = L(g_4) U(g_1) L(g_2) U(g_3)$, not
  $U(g_1) L(g_2) U(g_3) L(g_4)$. (Equivalently, right-multiplying $A$ by $L(-g_4)$ modifies the
  $(1, 0)$-entry to $c - g_4 d$ using $\{c = 0\} \cap \{d = 0\} = \emptyset$, rather than the
  top-left pair $(a, c)$.)
- **Machine-Checked Counterexample**:
  `Matrix.SpecialLinearGroup.sl2_left_mul_step_counterexample` in
  `Papers/arxiv_2611_22213/MainTheorem.lean`, taking $A = L(1) U(1)$ and constant maps
  $g_1 = g_4 = 1$, $g_2 = g_3 = 0$, which satisfies $L(-g_4) A = U(g_1) L(g_2) U(g_3)$ while
  the $(0, 0)$-entry of $A$ is $1 \ne 2$.
- **Resolution & Formalized Theorem**:
  Theorem `\label{11.10.2613'}` (ii) itself holds as stated and is proved directly in
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper` in
  `Papers/arxiv_2611_22213/RealLine.lean` (via right-multiplication by $L(-g_4)$ on the bottom
  row $(c, d)$, and also derived from part (i) via $A^{-1}$ per Remark `\label{21.10.26*}` in
  `Matrix.SpecialLinearGroup.sl2_factor_four_real_upper_of_lower`).

---

### 3. Case-split gap in the proof of Lemma `\label{17.8.26-}`

- **Source Location**: `Sept2026.tex` (`arXiv:2611.22213v1`),
  Section 9, Proof of Lemma `\label{17.8.26-}`, lines 1022–1045.
- **Proof-Step Discrepancy**:
  The proof splits into Case 1 (`\eqref{6.9.26}`): $|b(0)| \ge \frac{3}{4}\varepsilon(0)$, and
  Case 2 (`\eqref{18.8.2616}`): $|b(0)| \le \frac{3}{4}\varepsilon(t_1)$. Because $\varepsilon$ is
  monotonically decreasing (`\eqref{4.9.2614''}`), $\varepsilon(t_1) \le \varepsilon(0)$. Whenever
  $\varepsilon(t_1) < \varepsilon(0)$ and
  $$\frac{3}{4}\varepsilon(t_1) < |b(0)| < \frac{3}{4}\varepsilon(0),$$
  neither case condition holds.
- **Machine-Checked Counterexample**:
  `Complex.lem_17_8_26_case_split_counterexample` in `Papers/arxiv_2611_22213/MainTheorem.lean`,
  taking $a(z) = \frac{10}{32} - \min(\|z\|, \frac{2}{32})$ and $b(z) = \frac{26}{32}$. Here
  $\{a = 0\} \cap \{b = 0\} = \emptyset$, $\varepsilon(0) = \frac{36}{32}$, $t_1 = 1$,
  $\varepsilon(t_1) = \frac{34}{32}$, and $|b(0)| = \frac{26}{32}$ satisfies
  $\frac{3}{4}\varepsilon(t_1) = \frac{102}{128} < \frac{104}{128} < \frac{108}{128} =
  \frac{3}{4}\varepsilon(0)$.
- **Resolution & Formalized Lemma**:
  Lemma `\label{17.8.26-}` itself holds as stated. By Lemma `\label{5.9.269-n}`
  (`Complex.omegaEps_sub_le`), we have $\varepsilon(0) - \varepsilon(t_1) \le \frac{1}{8}\varepsilon(t_1)$,
  so $\varepsilon(0) \le \frac{9}{8}\varepsilon(t_1)$ and hence
  $\frac{1}{2}\varepsilon(0) \le \frac{9}{16}\varepsilon(t_1) < \frac{5}{8}\varepsilon(t_1)$.
  Splitting instead on $|b(0)| \ge \frac{5}{8}\varepsilon(t_1)$ versus
  $|b(0)| < \frac{5}{8}\varepsilon(t_1)$ is exhaustive while yielding both needed conclusions:
  1. When $|b(0)| \ge \frac{5}{8}\varepsilon(t_1)$, $\frac{1}{2}\varepsilon(0) < |b(0)|$ gives
     $\mathbb{T}_1^{bb} = \emptyset$, and oscillation on $\overline{\mathbb{A}}_0$ (`\eqref{20.9.26'}`)
     gives $|b(z)| \ge \frac{9}{16}\varepsilon(t_1) > \frac{1}{2}\varepsilon(t_1)$ on
     $\overline{\mathbb{A}}_0$, so $\mathbb{T}_1^b = \emptyset$ and $f = (1 - a)/b$ is valid.
  2. When $|b(0)| < \frac{5}{8}\varepsilon(t_1)$, $|a(0)| = \varepsilon(0) - |b(0)| >
     \frac{3}{8}\varepsilon(t_1)$ gives $|a(z)| > \frac{5}{16}\varepsilon(t_1) > 0$ on
     $\overline{\mathbb{A}}_0$, so $f \equiv 0$ works.

  Formalized in `Complex.exists_continuousOn_annulusClosed_zero` in
  `Papers/arxiv_2611_22213/Preparation.lean`.

## Source & Attribution

- **Title**: *On continuous unitriangular matrices on $\mathbb{R}^2$*
- **Author**: Jürgen Leiterer (Humboldt-Universität zu Berlin)
- **Categories & Submission**: `math.RA`, submitted 2026-11-17 (`staged = latest = v1`)
- **Source Hyperlink**: [https://arxiv.org/abs/2611.22213](https://arxiv.org/abs/2611.22213) (`arXiv:2611.22213v1`)
- **Copyright Notice**: Copyright © 2026 Jürgen Leiterer (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2611_22213.lean` and
  `Papers/arxiv_2611_22213/*.lean`), and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original author or copyright holder is implied.

---

## Highlights & Main Results

- **Unitriangular Factorization & Minimal Length Invariant $V_{\min}(M)$** (`Basic.lean`):
  - Upper and lower unitriangular matrices `sl2Upper`, `sl2Lower` in `SL(2, ℂ)` and continuous
    maps `sl2UpperMap`, `sl2LowerMap : C(M, ℂ) → C(M, SL(2, ℂ))`.
  - Predicate `IsUnitriangularMap` and minimal factorization length `vMin M : WithTop ℕ` over
    nullhomotopic maps in `C(M, SL(2, ℂ))`.
  - Universal lower bound `four_le_vMin` ($4 \le V_{\min}(M)$ for nonempty $M$) and folklore
    factorizations (`sl2_factor_three_lower_of_b_ne_zero`, `sl2_factor_three_upper_of_c_ne_zero`,
    `sl2_factor_four_of_a_ne_zero`, `sl2_factor_four_of_opNorm_sub_one_lt_one`, and
    `sl2_factor_finite_of_compact_contractible`).
  - Obstruction on the closed unit disk via Brouwer's fixed-point theorem
    (`no_four_unitriangular_counterexampleMatrix`) yielding $5 \le V_{\min}(M)$ for any normal
    space containing a closed homeomorphic copy of $\overline{\mathbb{D}}(1)$
    (`five_le_vMin_of_isClosed_homeomorph`).
- **Continuous Logarithms & Open Annulus Sectors** (`ContinuousLog.lean`):
  - Continuous logarithms on open subsets of locally path-connected spaces with simply connected
    components (`exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components`, specialized to
    $\mathbb{R}^n$ in `exists_continuousOn_exp_eq_of_isOpen_rn`) and on closed subsets of $\mathbb{R}$
    (`exists_continuousOn_exp_eq_of_isClosed_real`).
  - Normal-space Tietze/logarithmic extension `exists_continuous_add_mul_eq_exp_of_isClosed`.
  - Open annulus sectors `annulusSector`, product homeomorphism `annulusSectorHomeomorph`, and
    simple connectedness `isSimplyConnected_annulusSector`.
- **One-Dimensional Spaces: $V_{\min}(\mathbb{R}) = V_{\min}(\mathbb{T}) = 4$** (`RealLine.lean`,
  `Circle.lean`):
  - Bass stable rank `1` for $C(\mathbb{R}, \mathbb{C})$ (`exists_continuous_add_mul_ne_zero_real`),
    4-factor decompositions `sl2_factor_four_real_lower`, `sl2_factor_four_real_upper`, and
    `vMin_real_eq_four`.
  - Bass stable rank `1` and logarithmic extension with prescribed vanishing on a proper closed
    subset $\Gamma \subset \mathbb{T}$ (`exists_continuous_add_mul_ne_zero_sphere`,
    `exists_continuous_add_mul_eq_exp_sphere`), 4-factor decompositions on circles
    (`sl2_factor_four_sphere_lower`, `sl2_factor_four_sphere_upper`), and `vMin_sphere_eq_four`.
- **$\Omega$-Partition & Preparation Functions** (`OmegaPartition.lean`, `Preparation.lean`):
  - Minimum modulus `omegaEps` ($\varepsilon$), oscillation-radius set `omegaSet` ($\Omega$),
    extended-real supremum `supOmega`, step size `omegaStep`, radial increment estimate
    `omegaEps_sub_le`, and strictly increasing divergent partition `omegaPart` ($\{t_j\}$).
  - Wall function on $\mathbb{W} = \overline{\mathbb{A}}_0 \cup \bigcup_{j \ge 2} \mathbb{T}_j$
    (`exists_wallFun`), local preparation functions on annuli $\overline{\mathbb{A}}_j$
    (`exists_isPreparationOnAnnulus`), and global preparation function on $\mathbb{C}$
    (`exists_isPreparationOnComplex`).
- **Main Five-Factor Theorem on $\mathbb{C}$ and $\mathbb{R}^2$** (`MainTheorem.lean`):
  - Repaired Section 10 theorem `Complex.exists_continuous_add_mul_ne_zero_complex`: for
    $a, b : C(\mathbb{C}, \mathbb{C})$ with no common zeros, there exist $g, f : C(\mathbb{C}, \mathbb{C})$
    with $g(a + fb) + b \ne 0$ on $\mathbb{C}$.
  - Five-factor alternating unitriangular decompositions on $\mathbb{C}$ and
    `EuclideanSpace ℝ (Fin 2)` (`sl2_factor_five_complex_lower`, `sl2_factor_five_complex_upper`,
    `sl2_factor_five_r2_upper`, `sl2_factor_five_r2_lower`).
  - Exact invariants `vMin_complex_eq_five` ($V_{\min}(\mathbb{C}) = 5$) and
    `vMin_r2_eq_five` ($V_{\min}(\mathbb{R}^2) = 5$).

---

## Module Architecture

| Module | Paper Sections | Contents & Key Theorems |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2611_22213/Basic.lean) | Sections 1–4 | Unitriangular matrices, `IsUnitriangularMap`, `vMin`, `four_le_vMin`, 3-/4-factor and near-identity folklore, disk obstruction, `five_le_vMin_of_isClosed_homeomorph`. |
| [`ContinuousLog.lean`](Papers/arxiv_2611_22213/ContinuousLog.lean) | Section 5 & Sec. 9 geom. | `exists_continuousOn_exp_eq_of_isOpen_rn`, `exists_continuousOn_exp_eq_of_isClosed_real`, `exists_continuous_add_mul_eq_exp_of_isClosed`, `annulusSector`, `isSimplyConnected_annulusSector`. |
| [`RealLine.lean`](Papers/arxiv_2611_22213/RealLine.lean) | Section 6 | Bass stable rank 1 on $\mathbb{R}$, `sl2_factor_four_real_lower`, `sl2_factor_four_real_upper`, `sl2_factor_four_lower_iff_inv_upper`, `vMin_real_eq_four`. |
| [`Circle.lean`](Papers/arxiv_2611_22213/Circle.lean) | Section 7 | Punctured circles, open circle-arc decomposition, `exists_continuous_add_mul_ne_zero_sphere`, `exists_continuous_add_mul_eq_exp_sphere`, `sl2_factor_four_sphere_*`, `vMin_sphere_eq_four`. |
| [`OmegaPartition.lean`](Papers/arxiv_2611_22213/OmegaPartition.lean) | Section 8 | `omegaEps`, `omegaSet`, `supOmega`, `omegaStep`, `omegaEps_sub_le`, `omegaPart`, `strictMono_omegaPart`, `tendsto_omegaPart_atTop`. |
| [`Preparation.lean`](Papers/arxiv_2611_22213/Preparation.lean) | Section 9 | `circlePart`, `circleBSet`, `circleBBSet`, `annulusClosed`, `exists_wallFun`, `IsPreparationOnAnnulus`, `exists_isPreparationOnAnnulus`, `exists_isPreparationOnComplex`. |
| [`MainTheorem.lean`](Papers/arxiv_2611_22213/MainTheorem.lean) | Sections 10–11 & Abstract | `exists_continuous_add_mul_ne_zero_complex`, `sl2_factor_five_complex_*`, `sl2_factor_five_r2_*`, `vMin_complex_eq_five`, `vMin_r2_eq_five`, and 3 formalization notes counterexamples. |

---

# Formalization of *Separable surfaces that are critical points of the Dirichlet energy*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Separable surfaces that are critical points of the Dirichlet energy*
- **Author(s)**: Rafael López (Departamento de Geometría y Topología, Universidad de Granada)
- **Copyright**: Copyright © 2026 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13033 (`arXiv:2605.13033v1`, dated 2026-05-13, `separable-harmonic-for-arxiv.tex`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope & Verification Status

This directory formalizes the mathematical definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, and examples in `separable-harmonic-for-arxiv.tex` (`arXiv:2605.13033v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations residing strictly inside `namespace Papers.arxiv_2605_13033`.

- **Verified as stated**: The variational and PDE formulations (Eqs. (1) and (2)), the Wulff shape map $\xi(\nu) = DF(\nu) + F(\nu)\nu$ for the isotropic ($F \equiv 1$) and Dirichlet ($F(\nu) = \nu_3^{-1} - \nu_3$) energies, Definition 1.1, signed normal correspondence, and local implicit-graph theorem, Proposition 1.2 (for translation, homothetical, and rotational graphs), Remark 1.3 and the $\Lambda = 0$ complex representations (Remark 2.1), the general Section 3 reduction (Eq. (12), Eq. (14), Lemma 3.1, Eqs. (16)–(19)), the Section 4.2 trigonometric branch ($m = -k^2 < 0$), and the Section 5 Schwarz reflection principles (both $180^\circ$ rotation about a horizontal line and reflection across an orthogonal vertical plane) are formalized faithfully.
- **Sharp repairs with explicit counterexamples**: Where literal classification statements in `arXiv:2605.13033v1` omit valid solution branches or scale/sign factors (Theorem 1.4, Corollary 1.5, Sections 3, 4.1, 4.3, and 5.1), this formalization commits explicit standard-Lean-axioms counterexamples together with sharp repaired classifications (`theorem_1_4_repaired`, `corollary_1_5_repaired`, `corollary_1_5_repaired_of_convex`, `classification_step2_m_eq_zero`, `classification_step2_m_gt_zero`, and corrected horizontal lines / pole asymptotics for $\Sigma_1$).
- **Refuted claims in Section 5.2–5.3 propositions**: Two global claims in the propositions of Sections 5.2 and 5.3 — namely that the extended surfaces $\Sigma_2$ and $\Sigma_3$ are single-valued global graphs on $\mathbb{R}^2 \setminus S$ for a discrete set $S$, and that $\Sigma_3$ is doubly periodic — do not hold under the paper's definitions; they are formally refuted under standard Lean axioms (`not_exists_global_harmonic_graph_sigma₂`, `not_periodic_y_z₃Fun`, `not_exists_global_harmonic_graph_sigma₃`) alongside full proofs of the valid spatial extension of $\Sigma_2$ (`exists_global_doubly_periodic_extension_sigma₂`) and local harmonic extensions of $\Sigma_3$ (`exists_harmonic_extension_sigma₃_L₁`–`L₃`).
- **Illustrative figures and remarks**: Figures 1–6 (Mathematica 3D surface plots) and bibliographic survey remarks in the introduction serve as geometric illustrations and literature context rather than theorem statements.

---

## Formalization Notes

Each note below concerns a compiled statement in `separable-harmonic-for-arxiv.tex` (`arXiv:2605.13033v1`), holds under all standing assumptions of the paper, and is backed by an explicit compiling theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omission of Oblique Parabolic Cylinders when $\Lambda \ne 0$ (Theorem 1.4, Corollary 1.5, Section 3)

- **Source location**: `separable-harmonic-for-arxiv.tex:172`–`200`, `278`, `325`–`342` (`arXiv:2605.13033v1`).
- **Mathematical note**: Section 3 item (1) (`line 278`) discards all cases in which any of $X$, $Y$, or $Z$ is constant as "cylindrical or translation surfaces", and the subsequent $X'' = 0$ analysis assumes $a_1 \ne 0$ (`line 327`). When $X(u) = X_0 > 0$ and $Y(v) = Y_0 > 0$ are both constant and $\Lambda \ne 0$, Eq. (14) reduces to $(X_0 + Y_0) Z'(w) + \Lambda Z(w)^{3/2} = 0$, whose non-constant solutions give oblique parabolic cylinders
  $$z = \varphi(x,y) = \frac{\Lambda}{4(a^2+b^2)}(ax+by)^2 + \alpha(ax+by) + \beta \qquad (a, b \ne 0).$$
  Because of the mixed term $\frac{\Lambda ab}{2(a^2+b^2)} x y$, such a surface is neither a translation surface Eq. (5), nor a coordinate-aligned cylindrical homothetical surface Eq. (7), nor a rotational surface Eq. (8).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2605_13033.exists_counterexample_oblique_parabolic_cylinder` constructs $\Lambda = 1$, $f(x) = x$, $g(y) = y$, $h(z) = -2\sqrt{2z}$ on $(0,\infty)^3$, giving the regular separable solution $\varphi(x,y) = (x+y)^2/8$ of $\Delta \varphi = 1/2$, and proves it fails `IsTranslationGraphOn`, `IsHomotheticalGraphOn`, `IsRotationalGraphOn`, `IsFirstIntegralTrigOn`, and `IsFirstIntegralHypOn` on every nonempty open subrectangle.
  - Repaired theorems: `Papers.arxiv_2605_13033.bridge_oblique_cylinder_of_const_X_Y`, `Papers.arxiv_2605_13033.theorem_1_4_repaired`, `Papers.arxiv_2605_13033.corollary_1_5_repaired`, and `Papers.arxiv_2605_13033.corollary_1_5_repaired_of_convex`.

### 2. Omission of Shifted Rotational Axes $(x_0, y_0)$ in Eq. (8) (Section 1, Section 3)

- **Source location**: `separable-harmonic-for-arxiv.tex:150`–`153`, `172`–`200`, `280`, `333` (`arXiv:2605.13033v1`).
- **Mathematical note**: Eq. (8) is written only for rotational surfaces centered at $(0, 0)$, namely $z = c_1 \log(x^2+y^2) + \frac{\Lambda}{8}(x^2+y^2) + c_2$. In Section 3 Case 1 (`line 333`), $X(u) = a_1 u + a_2$ and $Y(v) = a_1 v + b_2$ ($a_1 \ne 0$) integrates to quadratic functions $f(x) = \frac{a_1}{4}(x-x_0)^2 + c_x$ and $g(y) = \frac{a_1}{4}(y-y_0)^2 + c_y$, yielding rotational surfaces about an arbitrary vertical axis $(x_0, y_0) \in \mathbb{R}^2$:
  $$z(x,y) = c_1 \log\bigl((x-x_0)^2 + (y-y_0)^2\bigr) + \frac{\Lambda}{8}\bigl((x-x_0)^2 + (y-y_0)^2\bigr) + c_2.$$
  (Line 280 also contains a minor misprint `X(u) = a_1 u + a_2 u` for `a_1 u + a_2`.)
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2605_13033.exists_counterexample_shifted_rotational_axis` constructs $\Lambda = 0$, $f(x) = (x-1)^2$, $g(y) = y^2$, $h(z) = -e^z$ on $(1,\infty) \times (0,\infty) \times \mathbb{R}$, giving $\varphi(x,y) = \log((x-1)^2 + y^2)$, which satisfies `IsRotationalGraphOn` about $(1,0)$ while refuting `IsCenteredRotationalGraphOn`, `IsTranslationGraphOn`, `IsHomotheticalGraphOn`, `IsFirstIntegralTrigOn`, and `IsFirstIntegralHypOn` on every nonempty open subrectangle.
  - Repaired theorems: `Papers.arxiv_2605_13033.prop1_rotational_axis`, `Papers.arxiv_2605_13033.bridge_rotational_of_linear_X_Y`, `Papers.arxiv_2605_13033.theorem_1_4_repaired`, and `Papers.arxiv_2605_13033.corollary_1_5_repaired_of_convex`.

### 3. Omission of Vertically Shifted Homothetical Surfaces $z = z_0 + p(x) q(y)$ (Proposition 1.2, Section 3, Theorem 1.4)

- **Source location**: `separable-harmonic-for-arxiv.tex:112`, `134`–`148`, `279`, `335`–`342` (`arXiv:2605.13033v1`).
- **Mathematical note**: Item (2) (`line 279`) identifies $Z(w) = e^{c_1 w}$ ($c_1 \ne 0$) with unshifted homothetical surfaces $z = p(x)q(y)$ ($h(z) = -\log z$). In general, $(h'(z))^2 = c_1 e^{-k h(z)}$ ($k \ne 0, c_1 > 0$) integrates to $h(z) = \frac{2}{k}\log|z - z_0| + c_0$, producing vertically shifted homothetical surfaces $z = z_0 + p(x)q(y)$ with arbitrary vertical offset $z_0 \in \mathbb{R}$. Likewise, when $X$ is constant ($a_1 = 0$) with $Y(v) = \alpha e^{kv} - X_0$ and $Z(w) = c_1 e^{-kw}$ ($\Lambda = 0$), Eq. (14) yields vertically shifted trig-exp homothetical solutions $z = z_0 + e^{\mu x}(b_1\cos(\mu y)+b_2\sin(\mu y))$.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2605_13033.exists_counterexample_shifted_homothetical` constructs $\Lambda = 0$, $f(x) = x$, $g(y) = \log(\cos y)$, $h(z) = -\log(z-1)$ on $\mathbb{R} \times (-\pi/2, \pi/2) \times (1,\infty)$, giving $\varphi(x,y) = 1 + e^x \cos y$, which refutes `IsHomotheticalGraphOn` ($p(x)q(y)$ without vertical shift), `IsTranslationGraphOn`, `IsRotationalGraphOn`, `IsFirstIntegralTrigOn`, and `IsFirstIntegralHypOn` on every nonempty open subrectangle.
  - Repaired theorems: `Papers.arxiv_2605_13033.bridge_shifted_homothetical_of_exp_Z`, `Papers.arxiv_2605_13033.bridge_shifted_homothetical_of_const_X_exp_Z`, `Papers.arxiv_2605_13033.bridge_exp_same_branch_to_shifted_homothetical`, and `Papers.arxiv_2605_13033.theorem_1_4_repaired`.

### 4. Section 4.1 ($m = 0$): Coefficient $A_0$ and Opposite-Sign Quadratic Branch

- **Source location**: `separable-harmonic-for-arxiv.tex:371`, `376`–`378` (`arXiv:2605.13033v1`).
- **Mathematical note**:
  1. On lines 371 and 378, the constant term $A_0$ of Eq. (18) includes a stray `- b_4` (`a_3 - b_3 - b_4` and `b_4 + b_3 - a_3`). Since Eq. (18) involves only derivatives $X', X'', X''', Y', Y'', Y'''$, it is independent of $a_4$ and $b_4$; the exact coefficient is $A_0 = 4(a_2^2 - b_2^2) - 6(a_1 + b_1)(a_3 - b_3)$.
  2. On line 376 (Case 1: $a_1 = b_1 = 0$, $b_2 = \pm a_2 \ne 0$), the paper reduces Eq. (17) to $\pm 4 a_2 Z' = 0$ and rules out both signs. When $b_2 = -a_2$, however, $X'' + Y'' = 2a_2 - 2a_2 = 0$, so Eq. (17) vanishes identically. Solving Eq. (16) and Eq. (14) yields a valid $\Lambda = 0$ solution family: $a_3^2 - b_3^2 = 4a_2(a_4 + b_4)$, $X(u) = a_2 u^2 + a_3 u + a_4$, $Y(v) = -a_2 v^2 + b_3 v + b_4$, and $Z(w) = c_1(-2a_2 w + a_3 - b_3)^2$ ($c_1 > 0$).
- **Formal verification**:
  - Identity and classification: `Papers.arxiv_2605_13033.eq33_cubic_identity`, `Papers.arxiv_2605_13033.classification_step2_m_eq_zero`, and `Papers.arxiv_2605_13033.planeSectionZero_m_eq_zero_quad_witness`.
  - Counterexample: `Papers.arxiv_2605_13033.exists_counterexample_m_eq_zero_quad` constructs $\Lambda = 0$, $f(x) = \cosh x$, $g(y) = \sin y$, $h(z) = -e^{-z}$ on $(0,\infty) \times (-\pi/2, \pi/2) \times \mathbb{R}$, giving the harmonic graph $\varphi(x,y) = -\log(\cosh x + \sin y)$ with $X(u) = u^2 - 1$, $Y(v) = 1 - v^2$, $Z(w) = w^2$, refuting `IsTranslationGraphOn`, `IsHomotheticalGraphOn`, `IsRotationalGraphOn`, `IsFirstIntegralTrigOn`, and `IsFirstIntegralHypOn` on every nonempty open subrectangle.

### 5. Section 4.3 ($m = k^2 > 0$): Five Omitted Hyperbolic and Exponential Branches

- **Source location**: `separable-harmonic-for-arxiv.tex:172`–`193`, `458`–`470` (`arXiv:2605.13033v1`).
- **Mathematical note**: Subsection 4.3 states that the $m = k^2 > 0$ case proceeds analogously to $m = -k^2 < 0$ and retains only Eq. (10) ($X(u) = r\cosh(ku - d_1) + a_4$, $Y(v) = r\cosh(kv - d_2) - a_4$, $Z(w) = c_1(1 + \cosh(kw + d_1 + d_2))$). Because the real hyperbolic space $\mathbb{R}\cosh \oplus \mathbb{R}\sinh$ carries an indefinite quadratic form $\alpha_1\alpha_2$ (unlike $\mathbb{R}\cos \oplus \mathbb{R}\sin$), integrating $X'''' = k^2 X''$ and $Y'''' = k^2 Y''$ under Eq. (18) produces five further valid $\Lambda = 0$ solution families in addition to Eq. (10):
  1. `cosh`-opposite: $X = r\cosh(ku - d_1) + a_4$, $Y = -r\cosh(kv - d_2) - a_4$, $Z = c_1(\cosh(kw + d_1 + d_2) - 1)$;
  2. `sinh`-same: $X = r\sinh(ku - d_1) + a_4$, $Y = r\sinh(kv - d_2) - a_4$, $Z = c_1(\cosh(kw + d_1 + d_2) - 1)$;
  3. `sinh`-opposite: $X = r\sinh(ku - d_1) + a_4$, $Y = -r\sinh(kv - d_2) - a_4$, $Z = c_1(1 + \cosh(kw + d_1 + d_2))$;
  4. `exp`-opposite: $X = \alpha e^{k' u} + a_4$, $Y = \beta e^{-k' v} - a_4$, $Z = c_1(\alpha e^{-k' w / 2} + \beta e^{k' w / 2})^2$;
  5. `exp`-same: $X = \alpha e^{k' u} + a_4$, $Y = \beta e^{k' v} - a_4$, $Z = c_1 e^{-k' w}$ (which yields vertically shifted homothetical graphs).
- **Formal verification**:
  - Classification & witnesses: `Papers.arxiv_2605_13033.classification_step2_m_gt_zero` and `Papers.arxiv_2605_13033.exists_planeSectionZero_{cosh_opp,sinh_same,sinh_opp,exp_opp,exp_same}_witness`.
  - Counterexample: `Papers.arxiv_2605_13033.exists_counterexample_m_gt_zero_exp_opp` constructs $\Lambda = 0$, $f(x) = -\log x$, $g(y) = \log y$, $h(z) = \operatorname{arsinh}(\tan z)$ on $(0,\infty)^2 \times (-\pi/2, \pi/2)$, giving the harmonic graph $\varphi(x,y) = \arctan((x^2-y^2)/(2xy))$, which realizes the `exp`-opposite branch and refutes `IsTranslationGraphOn`, `IsHomotheticalGraphOn`, `IsRotationalGraphOn`, `IsFirstIntegralTrigOn`, and `IsFirstIntegralHypOn` on every nonempty open subrectangle.

### 6. Section 5.1 ($\Sigma_1$): Quarter-Period Factor $x_0$ in $L_m, L^m$ and Pole Asymptotic Signs

- **Source location**: `separable-harmonic-for-arxiv.tex:520`, `534`, `536`–`538` (`arXiv:2605.13033v1`).
- **Mathematical note**:
  1. Line 520 defines the horizontal lines in the plane $z = 0$ as
     $$L_m := \{(x, -x + 4m, 0) : x \in \mathbb{R}\}, \qquad L^m := \{(x, x + 4m - 2, 0) : x \in \mathbb{R}\},$$
     omitting the quarter-period factor $x_0 = \frac{1}{\sqrt{2}} K(1/\sqrt{2}) \approx 1.31103$. Since $f_1(x) = M(x, 2)$ satisfies $f_1(x + 2x_0) = -f_1(x)$ and has period $4x_0$, the horizontal lines lying on $\Sigma_1$ are $\{(x, -x + 4 m x_0, 0)\}$ and $\{(x, x + (4 m - 2) x_0, 0)\}$ (matching the factor $x_0$ retained on line 534 for the vertical planes $x = (2n-1)x_0$).
  2. Line 534 states that $z \to +\infty$ at $\{((4m+1)x_0,(4n+1)x_0)\}$ and $z \to -\infty$ at $\{((4m-1)x_0,(4n-1)x_0)\}$. Because $f_1(x_0) = +\pi/4$ and $h_1(z) = \arcsin(\tanh(\sqrt{2}z)) = -(f_1(x)+f_1(y))$, the signs are reversed: $z_1 \to -\infty$ at $((4m+1)x_0,(4n+1)x_0)$ and $z_1 \to +\infty$ at $((4m-1)x_0,(4n-1)x_0)$.
- **Formal verification**:
  - Corrected lines and counterexample: `Papers.arxiv_2605_13033.mem_sigma₁_line_Lm`, `Papers.arxiv_2605_13033.mem_sigma₁_line_Lpowm`, and `Papers.arxiv_2605_13033.not_mem_sigma₁_literal_L0`.
  - Exact pole asymptotics: `Papers.arxiv_2605_13033.tendsto_z₁_at_pos_pole` ($z_1 \to -\infty$) and `Papers.arxiv_2605_13033.tendsto_z₁_at_neg_pole` ($z_1 \to +\infty$).

### 7. Section 5.2 ($\Sigma_2$): Sign Branch of $f, g$ vs. $L_1$–$L_4$ and Multi-Valued Extension

- **Source location**: `separable-harmonic-for-arxiv.tex:565`–`566`, `576`, `583`–`586`, `589`–`592` (`arXiv:2605.13033v1`).
- **Mathematical note**:
  1. Lines 565–566 take $f(x) = i M(ix, 2)$, whose branch on line 576 satisfies $\lim_{x \to \pm x_1} f(x) = \mp \infty$ so that $\lim_{t \to x_1^-} z(t,t) = +z_1$. Under Eq. (24) ($f(x)+g(y)+\sinh^{-1}(\tan(\sqrt{2}z)) = 0$), this branch has limits $z \to -z_1$ on $x = -x_1$ and $y = -y_1$ ($L_1, L_2$), and $z \to +z_1$ on $x = x_1$ and $y = y_1$ ($L_3, L_4$), opposite to the $z$-coordinates printed for $L_1$–$L_4$ on lines 583–586. Choosing the negated sign $f_2(x) = -i M(ix, 2)$ ($\lim_{x \to \pm x_1} f_2(x) = \pm\infty$) matches the segment heights $L_1, L_2$ at $+z_1$ and $L_3, L_4$ at $-z_1$ (with corner limit $(x_1, y_1, -z_1)$).
  2. Proposition 5.2 (lines 589–592) asserts that the extended surface $\Sigma_2$ is doubly periodic and "a graph on $\mathbb{R}^2$ except for a discrete set of points". Rotating around $L_1$ ($z = z_1$) and then $L_3$ ($z = -z_1$) produces a non-horizontal spatial period $(4x_0, 0, -4z_1)$, and continuing around the boundary loop of $L_1, L_2, L_3, L_4$ yields a nonzero vertical monodromy jump $(0, 0, 8z_1)$ ($8z_1 > 0$). Thus the analytic continuation in $\mathbb{R}^3$ is doubly periodic as a spatial surface (`sigma₂Extended`) but multi-valued over $\mathbb{R}^2$, and cannot extend to a single-valued harmonic graph on $\mathbb{R}^2 \setminus S$ for any discrete $S$. No downstream results depend on this claim.
- **Formal verification**:
  - Sign-branch analysis and standing-domain non-vacuity: `Papers.arxiv_2605_13033.sigma₂_sign_erratum` and `Papers.arxiv_2605_13033.sigma₂_implicit`.
  - Spatial extension and vertical boundary segments: `Papers.arxiv_2605_13033.exists_global_doubly_periodic_extension_sigma₂` and `Papers.arxiv_2605_13033.mem_closure_graph_z₂Fun_vertical_segments`.
  - Monodromy disproof: `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma2` (ASCII alias of `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma₂`).

### 8. Section 5.3 ($\Sigma_3$): Domain of $L_1, L_2$, Non-Periodicity in $y$, and Monodromy Obstruction

- **Source location**: `separable-harmonic-for-arxiv.tex:622`–`623`, `629`–`630` (`arXiv:2605.13033v1`).
- **Mathematical note**:
  1. Lines 622–623 write $L_1 = \{(x_1, y, z_2) : 0 < y < \infty\}$ and $L_2 = \{(x_2, y, 0) : 0 < y < \infty\}$, whereas line 615 already restricted the domain of $g$ to $(y_1, \infty)$ ($y_1 \approx 0.995$). On $(0, y_1)$, the argument of $\log$ in $g(y)$ is strictly negative, so $g$ and $\Sigma_3$ are not defined for $0 < y \le y_1$, and the horizontal boundary segments lie on $y > y_1$.
  2. Proposition 5.3 (line 629) claims $\Sigma_3$ (printed as $\Sigma_2$) is "doubly periodic". However, for every fixed $x \in (x_1, x_2)$, $y \mapsto z_3(x,y)$ is strictly increasing on $(y_1, \infty)$ with finite horizontal asymptote $\sqrt{2}\arctan(\exp(-f_3(x) + 1/2))$ as $y \to +\infty$, so $\Sigma_3$ is not periodic in $y$.
  3. Lines 629–630 also assert that $\Sigma_3$ is "a global graph on $\mathbb{R}^2$ except for a discrete set points". Because $L_1$ lies at height $z_2 = \pi/\sqrt{2} > 0$ while $L_3$ lies at height $0$, analytic continuation around $(x_1, y_1)$ across $L_1$ and $L_3$ accumulates monodromy $4 z_2 > 0$, preventing any single-valued harmonic extension to $\mathbb{R}^2 \setminus S$ for discrete $S$. No downstream results depend on these claims.
- **Formal verification**:
  - Domain analysis and standing-domain non-vacuity: `Papers.arxiv_2605_13033.g₃Arg_neg_on_Ioo_zero_y₁` and `Papers.arxiv_2605_13033.sigma₃_implicit`.
  - Non-periodicity in $y$: `Papers.arxiv_2605_13033.z₃Fun_strictMono_y`, `Papers.arxiv_2605_13033.tendsto_z₃Fun_atTop_y`, and `Papers.arxiv_2605_13033.not_periodic_y_z₃Fun` (ASCII alias: `Papers.arxiv_2605_13033.not_periodic_y_sigma3`).
  - Local harmonic extensions and monodromy disproof: `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₁`, `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₂`, `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₃`, and `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma₃` (ASCII alias: `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma3`).

### 9. Section 1 (Wulff Shape Paraboloid Normalization)

- **Source location**: `separable-harmonic-for-arxiv.tex:92`, `161` (`arXiv:2605.13033v1`).
- **Mathematical note**: For the Dirichlet energy density $F(\nu) = \nu_3^{-1} - \nu_3$, the Wulff shape map $\xi(\nu) = DF(\nu) + F(\nu)\nu$ evaluates to $\xi(\nu) = (2\nu_1/\nu_3, 2\nu_2/\nu_3, -(\nu_1^2 + \nu_2^2)/\nu_3^2)$, which traces the paraboloid $\xi_3 = -\frac{1}{4}(\xi_1^2 + \xi_2^2)$ (and $(-\xi)_3 = \frac{1}{4}((-\xi)_1^2 + (-\xi)_2^2)$), homothetic (up to sign/scale) to the unit paraboloid $z = x^2 + y^2$ cited on line 92 (which satisfies Eq. (8) with $c_1 = c_2 = 0$, $\Lambda = 8$). Both are verified in `Papers.arxiv_2605_13033.wulffShapeMap_dirichlet` and `Papers.arxiv_2605_13033.rem1_wulff_shape`.

---

## Module Map

Root umbrella module: [`Papers/arxiv_2605_13033.lean`](Papers/arxiv_2605_13033/) (`Papers.arxiv_2605_13033`).

| Module | Contents & Key Declarations | Source Correspondence |
| :--- | :--- | :--- |
| [`Definitions.lean`](Papers/arxiv_2605_13033/Definitions.lean) | Planar calculus (`pt`, `pdX`, `pdY`, `pdXX`, `pdYY`), Dirichlet PDE `Δφ = Λ/2` (`SatisfiesDirichletPDE`), unconstrained & volume-preserving Euler–Lagrange equivalences (`exists_satisfiesDirichletPDE_iff_forall_anisotropic_critical`), Definition 1.1 (`IsSeparableFunctions`, `separableSurface`, `IsRegularSeparable`, `separableUnitNormal`, `exists_localGraph_of_deriv_h_ne_zero`), witness | Section 1 (lines 73–106) |
| [`WulffAndNormals.lean`](Papers/arxiv_2605_13033/WulffAndNormals.lean) | Degree-one support extension (`supportExt1`), spherical gradient (`sphericalGrad`), Wulff shape map (`wulffShapeMap`, `wulffShapeMap_eq_sphericalGrad_add`), isotropic (`wulffShapeMap_isotropic`) and Dirichlet (`wulffShapeMap_dirichlet`) Wulff shapes, signed normal correspondence (`separableUnitNormal_eq_sign_smul_graphUpwardNormal`) | Section 1 (lines 79–93, 105), Remark 1.3(3) |
| [`SpecialSurfaces.lean`](Papers/arxiv_2605_13033/SpecialSurfaces.lean) | Proposition 1.2 classifications (`prop1_translation`, `prop1_homothetical_zero`, `prop1_homothetical_ne_zero`, `prop1_rotational_axis`, `prop1_rotational`, `prop1_rotational_origin_pde`), Remark 1.3 (`rem1_cylindrical`, `rem1_rotational_special`, `rem1_wulff_shape`, `rem1_entire_domains`), complex representations (`complex_translation_repr`, `complex_homothetical_repr`) | Section 1 (lines 123–164), Section 2 (lines 206–251) |
| [`ClassificationStep1.lean`](Papers/arxiv_2605_13033/ClassificationStep1.lean) | Reduction to Eq. (12) (`eq2_of_implicit_pde`) and Eq. (14) (`eq0_of_eq2`), plane-section lemma (`planeSection_deriv_eq`), differential system Eqs. (16)–(19) (`PlaneSectionZero`, `eq3_of_planeSectionZero`–`eq4_of_planeSectionZero`), ODE analysis of `X' = 0` and `X'' = 0` (`step1_of_deriv_X_eq_zero`, `step1_of_deriv_deriv_X_eq_zero`) | Section 3 (lines 253–342) |
| [`ClassificationStep1Bridge.lean`](Papers/arxiv_2605_13033/ClassificationStep1Bridge.lean) | Geometric PDE bridges back to `(f, g, h, φ)` (`bridge_cylindrical_of_deriv_f_eq_zero`, `bridge_cylindrical_of_deriv_g_eq_zero`, `bridge_translation_of_deriv_Z_eq_zero`, `bridge_oblique_cylinder_of_const_X_Y`, `bridge_shifted_homothetical_of_exp_Z`, `bridge_rotational_of_linear_X_Y`, `classification_step1_of_deriv_deriv_zero`) | Section 1 (Prop. 1.2) & Section 3 (lines 253–342) |
| [`ClassificationStep2Zero.lean`](Papers/arxiv_2605_13033/ClassificationStep2Zero.lean) | Separation ODE Eq. (21) (`eq_mm_of_planeSectionZero`), cubic algebraic identity (`eq33_cubic_identity`), impossibility of cubic and same-sign quadratic branches, complete `m = 0` classification (`classification_step2_m_eq_zero`), quadratic witness (`planeSectionZero_m_eq_zero_quad_witness`) | Section 4 & Subsection 4.1 (lines 344–396) |
| [`ClassificationStep2Hyp.lean`](Papers/arxiv_2605_13033/ClassificationStep2Hyp.lean) | Trigonometric classification for `m = -k² < 0` (`classification_step2_m_lt_zero`), complete 6-branch hyperbolic/exponential classification for `m = k² > 0` (`classification_step2_m_gt_zero`), and non-vacuous `PlaneSectionZero` witnesses for all 6 branches | Subsections 4.2–4.3 (lines 397–471) |
| [`PlanarReflections.lean`](Papers/arxiv_2605_13033/PlanarReflections.lean) | Coordinate/line reflections and isometric frames (`reflectX`, `reflectY`, `reflectLine`, `lineFrameAffine`, `rot180HorizLine`, `reflectVertPlane`), odd Schwarz reflection (`oddExtendLine`, `harmonicOnNhd_oddExtend_line`, `graph_oddExtendLine_rot180_invariant`), witness | Section 5, item (1) (lines 478–480) |
| [`SchwarzReflection.lean`](Papers/arxiv_2605_13033/SchwarzReflection.lean) | Even Schwarz reflection (`evenExtendLine`, `harmonicOnNhd_evenExtend_line`), normal-orthogonality equivalence (`inner_graphUpwardNormal_vertNormal_eq_zero_iff`), unique continuation & global symmetries (`eqOn_of_harmonicOnNhd_of_eqOn_nonempty_open`, `reflectLine_odd_of_harmonicOnNhd`, `reflectLine_even_of_harmonicOnNhd`), witness | Section 5, items (1)–(2) (lines 478–482) |
| [`ExampleOne.lean`](Papers/arxiv_2605_13033/ExampleOne.lean) | Surface `Σ₁`: quarter-period `x₀`, profiles `f₁, g₁, h₁`, discrete lattice `poleSet₁`, harmonic graph `z₁` (`harmonicOnNhd_z₁`), double periodicity (`z₁_add_period_x`, `z₁_add_period_y`), symmetries (`z₁_rot_Lm`, `z₁_rot_Lpowm`, `z₁_reflect_x`, `z₁_reflect_y`), and literal-line counterexample (`not_mem_sigma₁_literal_L0`) | Subsection 5.1 (lines 488–544) |
| [`ExampleTwo.lean`](Papers/arxiv_2605_13033/ExampleTwo.lean) | Shared planar harmonic continuation helpers; surface `Σ₂`: `f₂, g₂, h₂`, graph `z₂Fun` (`harmonicOnNhd_z₂Fun`), horizontal segment limits (`tendsto_z₂Fun_L₁`–`tendsto_z₂Fun_L₄`), doubly periodic space extension (`exists_global_doubly_periodic_extension_sigma₂`), monodromy obstruction (`not_exists_global_harmonic_graph_sigma₂`), sign analysis (`sigma₂_sign_erratum`) | Subsection 5.2 (lines 548–598) |
| [`ExampleThree.lean`](Papers/arxiv_2605_13033/ExampleThree.lean) | Surface `Σ₃`: `f₃, g₃, h₃`, harmonic graph `z₃Fun` (`harmonicOnNhd_z₃Fun`), boundary limits (`tendsto_z₃Fun_L₁`–`tendsto_z₃Fun_L₃`), domain analysis (`g₃Arg_neg_on_Ioo_zero_y₁`), non-periodicity in `y` (`not_periodic_y_z₃Fun`), monodromy obstruction (`not_exists_global_harmonic_graph_sigma₃`) | Subsection 5.3 (lines 602–636) |
| [`ExampleCompletions.lean`](Papers/arxiv_2605_13033/ExampleCompletions.lean) | Pole asymptotics for `Σ₁` (`tendsto_z₁_at_pos_pole`, `tendsto_z₁_at_neg_pole`), vertical cuboid boundary segments for `Σ₂` (`mem_closure_graph_z₂Fun_vertical_segments`), and local `180°`-rotation harmonic extensions across `L₁, L₂, L₃` for `Σ₃` (`exists_harmonic_extension_sigma₃_L₁`–`L₃`) | Subsections 5.1–5.3 (lines 534, 580–589, 627) |
| [`MainClassification.lean`](Papers/arxiv_2605_13033/MainClassification.lean) | Repaired local Theorem 1.4 (`theorem_1_4_repaired`), `exp`-same bridge (`bridge_exp_same_branch_to_shifted_homothetical`), repaired local Corollary 1.5 (`corollary_1_5_repaired`), and global convex-domain Corollary 1.5 (`corollary_1_5_repaired_of_convex`) | Section 1, Theorem 1.4 & Corollary 1.5 (lines 172–200) |
| [`Counterexamples.lean`](Papers/arxiv_2605_13033/Counterexamples.lean) | Predicates for literal families (`IsTranslationGraphOn`, `IsHomotheticalGraphOn`, `IsRotationalGraphOn`, `IsCenteredRotationalGraphOn`, `IsFirstIntegralTrigOn`, `IsFirstIntegralHypOn`) and 5 explicit regular counterexamples (`exists_counterexample_*`) | Sections 1, 3, and 4 |

---

## Building and Checking

Run scoped verification from the repository root (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_13033
```

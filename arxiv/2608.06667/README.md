# Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean Domains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the complex-analytic results of `arXiv:2608.06667v2` (`FINAL.tex`, submitted 2026-09-18, updated 2026-09-21), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on holomorphic functions over the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ (`Metric.ball (0 : ℂ) 1`).

## Formalization Notes

All entries below refer to the compiled LaTeX source `FINAL.tex` of `arXiv:2608.06667v2` (submitted 2026-09-18, updated 2026-09-21). None of the headline Schippers bounds in Theorems 3.1, 3.2, and 3.3 or the upper-bound inequalities in Section 4 is affected; each item below records a localized typographical or sharpness discrepancy together with a compiling Lean counterexample on holomorphic functions on `Metric.ball (0 : ℂ) 1` and the corresponding amended statement.

---

### 1. Missing Modulus Bars on $\tau_1$ in Equation (2.4) of Lemma 2.1

- **Source location**: `FINAL.tex`, Section 2, Lemma 2.1, Equation (2.4) and the third-order boundary uniqueness clause, in `arXiv:2608.06667v2` (citing Cho, Kowalczyk, and Lecko, *Bull. Aust. Math. Soc.* **100** (2019), no. 1, 86–96).
- **Note**: Equation (2.4) prints the final term of $c_3$ as $+ 2(1 - \tau_1^2)(1 - |\tau_2|^2)\tau_3$ rather than $+ 2(1 - |\tau_1|^2)(1 - |\tau_2|^2)\tau_3$ (note that the authors use the intended $(1 - |\tau_1|^2)$ factor when applying Lemma 2.1 in the proofs of Theorem 3.1(ii), Equation (3.3), and Theorem 3.3(ii), Equation (3.15)). While the existential parametrization over $\tau_1, \tau_2, \tau_3 \in \overline{\mathbb{D}}$ remains valid because $|1 - \tau_1^2| \ge 1 - |\tau_1|^2$, the third-order boundary uniqueness statement in Lemma 2.1 fails for non-real $\tau_1 \in \mathbb{D}$: for $\tau_1 = \frac{i}{2} \in \mathbb{D}$, $\tau_2 = 0 \in \mathbb{D}$, and $\tau_3 = 1 \in \partial\mathbb{D}$, Equations (2.2)–(2.4) yield $(c_1, c_2, c_3) = (i, -\frac{1}{2}, -\frac{i}{4} + \frac{5}{2})$, whereas every $p \in \mathcal{P}$ with $c_1 = i$ and $c_2 = -\frac{1}{2}$ satisfies $|c_3 + \frac{i}{4}| \le 2(1 - |\frac{i}{2}|^2) = \frac{3}{2} < \frac{5}{2}$, and the rational function displayed in that clause has $c_3 = -\frac{i}{4} + \frac{3}{2}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_06667.caratheodoryExtremalThree_coeff_three_ne_unbarred` (`CaratheodoryLemmas.lean`)
  - `Papers.arxiv_2608_06667.not_exists_isNormalizedCaratheodory_unbarred_coeff_three` (`CaratheodoryLemmas.lean`)
- **Amended statements**:
  - `Papers.arxiv_2608_06667.exists_caratheodory_coeff_one_two_three` (`CaratheodoryLemmas.lean`)
  - `Papers.arxiv_2608_06667.caratheodory_coeff_one_two_three_eq_iff_eqOn_caratheodoryExtremalThree` (`CaratheodoryLemmas.lean`)

---

### 2. Interior-Maximum Regime $x \in (0, 1 / 2)$ in Case (a) of the Proof of Theorem 3.1(ii)

- **Source location**: `FINAL.tex`, Section 3.1, proof of Theorem 3.1(ii), Case (a), in `arXiv:2608.06667v2`.
- **Note**: For $A = \frac{x^3}{2(1 - x^2)}$, $B = -2 x$, and $C = -x$ ($x \in (0, 1)$), Case (a) applies the boundary branch $R(A, B, C) = -|A| + |B| + |C|$ of Lemma 2.2(ii) across the entire interval $x \in (0, \sqrt{2 / 5}]$ to write $|\sigma_4(f)(0)| \le 24 x - 28 x^3$. On the subinterval $x \in (0, 1 / 2)$, however, $|B| = 2 x < 2(1 - x) = 2(1 - |C|)$ and $-4 A C (C^{-2} - 1) = 2 x^2 \le 4 x^2 = B^2$, so the first (interior-maximum) branch of Lemma 2.2(ii) applies instead and yields the sharp fixed-$x$ bound $8(1 - x^2) Y(A, B, C) = 8 + 4 x^3$. In particular, at $x = \frac{1}{4} \in (0, \sqrt{2 / 5}]$ with Carathéodory parameters $(\tau_1, \tau_2, \tau_3) = (\frac{1}{4}, \frac{1}{3}, -1)$, the associated function $f \in \mathcal{S}_{\leftmoon}^*$ has $a_2 = \frac{1}{4}$ and $|\sigma_4(f)(0)| = \frac{129}{16} = 8.0625 > \frac{89}{16} = 5.5625 = 24(\frac{1}{4}) - 28(\frac{1}{4})^3$. Because $\sup_{x \in (0, 1 / 2)} (8 + 4 x^3) = \frac{17}{2} = \sqrt{\frac{2023}{28}} < \sqrt{\frac{2048}{28}} = 16\sqrt{\frac{2}{7}}$, the theorem statement $|\sigma_4(f)(0)| \le 16\sqrt{\frac{2}{7}}$ itself holds without modification.
- **Lean counterexample**:
  - `Papers.arxiv_2608_06667.isLuneStarlike_luneStarlikeCaseAWitness`, `Papers.arxiv_2608_06667.taylorCoeffZero_luneStarlikeCaseAWitness_two`, `Papers.arxiv_2608_06667.norm_schippersDeriv_four_luneStarlikeCaseAWitness_zero`, and `Papers.arxiv_2608_06667.luneStarlikeCaseAWitness_gt_caseA_poly` (`LuneBounds.lean`)
- **Amended proof and theorem**:
  - `Papers.arxiv_2608_06667.IsLuneStarlike.norm_schippersDeriv_four_zero_le` (`LuneBounds.lean`), partitioning $[0, 1]$ at $0$, $1 / 2$, $\sqrt{2 / 5}$, and $1$.

---

### 3. Printed Integrand of the Third-Order Extremal Function $f_5$ in Theorem 3.3

- **Source location**: `FINAL.tex`, Section 3.3, statement of Theorem 3.3 versus the sharpness proof of part (i), in `arXiv:2608.06667v2`.
- **Note**: The statement of Theorem 3.3 writes the extremal function for $|\sigma_3(f)(0)| = 1$ in $\mathcal{BT}_{\mathfrak{B}}$ as $f_5(z) = \int_0^z \sqrt{1 + \tanh(\frac{\zeta^2}{1 + \zeta^2})}\,d\zeta$, whereas the sharpness proof of part (i) defines $f_5'(z) = \mathfrak{B}(\omega(z)) = \sqrt{1 + \tanh(z^2)}$ with Schwarz map $\omega(z) = z^2$. Because $\zeta \mapsto \frac{\zeta^2}{1 + \zeta^2}$ does not map $\mathbb{D}$ into $\mathbb{D}$, at $z_0 = \frac{9}{10} i \in \mathbb{D}$ one has $\frac{z_0^2}{1 + z_0^2} = -\frac{81}{19}$ and $|\sqrt{1 + \tanh(-\frac{81}{19})}|^2 = \frac{2}{1 + e^{162 / 19}} < \frac{2}{1 + e^2} < |\mathfrak{B}(w)|^2$ for all $w \in \mathbb{D}$. Consequently, $\zeta \mapsto \sqrt{1 + \tanh(\frac{\zeta^2}{1 + \zeta^2})}$ is not subordinate to $\mathfrak{B}$ on $\mathbb{D}$, and its radial primitive does not belong to $\mathcal{BT}_{\mathfrak{B}}$. Using the integrand $\sqrt{1 + \tanh(\zeta^2)}$ from the proof gives $f_5 \in \mathcal{BT}_{\mathfrak{B}}$ with $|\sigma_3(f_5)(0)| = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_06667.not_isSubordinate_beanPrintedIntegrand` (`BeanBounds.lean`)
  - `Papers.arxiv_2608_06667.not_exists_isBeanBoundedTurning_deriv_eq_printed` (`BeanBounds.lean`)
  - `Papers.arxiv_2608_06667.not_isBeanBoundedTurning_beanPrintedCandidateThree` (`BeanBounds.lean`)
- **Amended extremal and theorem**:
  - `Papers.arxiv_2608_06667.beanExtremalThree`, `Papers.arxiv_2608_06667.isBeanBoundedTurning_beanExtremalThree`, `Papers.arxiv_2608_06667.norm_schippersDeriv_three_beanExtremalThree_zero`, and `Papers.arxiv_2608_06667.beanBoundedTurning_schippersDeriv_sharp_bounds` (`BeanBounds.lean`)

---

### 4. Univariate Axis Terms ($p = 0$ and $q = 0$) in the Section 4 Grunsky Generating-Series Display

- **Source location**: `FINAL.tex`, Section 4, unnumbered Grunsky generating-series display, in `arXiv:2608.06667v2`.
- **Note**: The unnumbered generating-series display in Section 4 writes $\log\left(\frac{f(z) - f(\zeta)}{z - \zeta}\right) = \sum_{p, q = 1}^{\infty} g_{p, q} z^p \zeta^q$ on $\mathbb{D} \times \mathbb{D}$, omitting the univariate $q = 0$ and $p = 0$ logarithmic-coefficient margins $\log\frac{f(z)}{z} + \log\frac{f(\zeta)}{\zeta}$ (equivalently, starting the double sum at $p, q = 1$ rather than $p, q = 0$ with $g_{0, 0} = 0$). For instance, for the univalent Möbius function $f(z) = \frac{z}{1 - z} \in \mathcal{S}$ at $(z, \zeta) = (\frac{1}{2}, 0) \in \mathbb{D} \times \mathbb{D}$, $\log\left(\frac{f(1/2) - f(0)}{1/2 - 0}\right) = \log 2 \ne 0$, whereas every term with $q \ge 1$ vanishes at $\zeta = 0$. All mixed Grunsky coefficients $g_{p, q}$ with $p, q \ge 1$ (in particular $g_{1, 1}$ and $g_{1, 2}$ in Equations (4.1)–(4.2)) are unaffected.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_06667.grunskyLocalLog_div_one_sub_half_zero` (`Grunsky.lean`)
  - `Papers.arxiv_2608_06667.grunskyGlobalLog_div_one_sub_half_zero_ne_zero` (`Grunsky.lean`)
- **Amended generating-series theorems**:
  - `Papers.arxiv_2608_06667.hasSum_grunskyGlobalLog` (full $p, q \ge 0$ expansion on $\mathbb{D} \times \mathbb{D}$, `Grunsky.lean`)
  - `Papers.arxiv_2608_06667.hasSum_grunskyGlobalLog_mixed` (pure $p, q \ge 1$ expansion of $\log\frac{f(z) - f(\zeta)}{z - \zeta} - \log\frac{f(z)}{z} - \log\frac{f(\zeta)}{\zeta}$ on $\mathbb{D} \times \mathbb{D}$, `Grunsky.lean`)

---

### 5. Non-Sharpness of the Triangle-Inequality Upper Bounds for $|g_{1, 2}|$ in Section 4 and Table 1

- **Source location**: `FINAL.tex`, Section 4 and Table 1, in `arXiv:2608.06667v2`.
- **Note**: Applying the triangle inequality to $g_{1, 2} = \frac{1}{24}\sigma_4(f)(0) + a_2 g_{1, 1}$ gives the valid upper bounds $|g_{1, 2}| \le \frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$ on $\mathcal{S}_{\leftmoon}^*$, $|g_{1, 2}| \le \frac{1}{6}$ on $\mathcal{C}_{\leftmoon}$, and $|g_{1, 2}| \le \frac{1}{6}$ on $\mathcal{BT}_{\mathfrak{B}}$. Section 4 and Table 1 additionally state that all of these bounds are sharp. While all three $|g_{1, 1}|$ bounds ($\frac{1}{2}$, $\frac{1}{6}$, and $\frac{1}{6}$) are sharp, the maxima of $|\sigma_4(f)(0)|$, $|a_2|$, and $|g_{1, 1}|$ occur on disjoint Carathéodory parameter loci, and direct Carathéodory–Schur optimization establishes strictly smaller exact maxima for $|g_{1, 2}|$:
  - On $\mathcal{S}_{\leftmoon}^*$: $g_{1, 2} = \frac{1}{6}\left(c_3 - \frac{5}{4} c_1 c_2 + \frac{5}{16} c_1^3\right)$, so $\max_{f \in \mathcal{S}_{\leftmoon}^*} |g_{1, 2}(f)| = \frac{1}{3} < \frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$ (attained at $\omega(z) = z^3$).
  - On $\mathcal{C}_{\leftmoon}$: $g_{1, 2} = \frac{1}{24}\left(c_3 - \frac{3}{4} c_1 c_2 + \frac{1}{16} c_1^3\right)$, so $\max_{f \in \mathcal{C}_{\leftmoon}} |g_{1, 2}(f)| = \frac{1}{12} < \frac{1}{6}$ (attained at $f_4$, $\omega(z) = z^3$).
  - On $\mathcal{BT}_{\mathfrak{B}}$: $g_{1, 2} = \frac{1}{16}\left(c_3 - \frac{19}{12} c_1 c_2 + \frac{9}{16} c_1^3\right)$, so $\max_{f \in \mathcal{BT}_{\mathfrak{B}}} |g_{1, 2}(f)| = \frac{1}{8} < \frac{1}{6}$ (attained at $f_6$, $\omega(z) = z^3$).
- **Lean non-attainment proofs**:
  - `Papers.arxiv_2608_06667.not_exists_isLuneStarlike_norm_grunskyCoeff_one_two_eq_paper_bound` (`Grunsky.lean`)
  - `Papers.arxiv_2608_06667.not_exists_isLuneConvex_norm_grunskyCoeff_one_two_eq_one_sixth` (`Grunsky.lean`)
  - `Papers.arxiv_2608_06667.not_exists_isBeanBoundedTurning_norm_grunskyCoeff_one_two_eq_one_sixth` (`Grunsky.lean`)
- **Valid triangle-inequality bounds and repaired sharp theorems**:
  - Valid paper upper bounds: `IsLuneStarlike.norm_grunskyCoeff_one_two_le`, `IsLuneConvex.norm_grunskyCoeff_one_two_le`, and `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le` (`Grunsky.lean`).
  - Exact sharp bounds and `IsGreatest`/`sSup` characterizations: `IsLuneStarlike.norm_grunskyCoeff_one_two_le_sharp`, `IsLuneConvex.norm_grunskyCoeff_one_two_le_sharp`, `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le_sharp`, and `initial_grunsky_table_one_sharp_bounds` (`Grunsky.lean`).

## Source & Attribution

- **Title**: *Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean Domains*
- **Author(s)**: Hari M. Srivastava, Pradip Das, Firdoshi Parveen
- **Copyright**: Copyright © 2026 Hari M. Srivastava, Pradip Das, Firdoshi Parveen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06667 (`arXiv:2608.06667v2`, submitted 2026-09-18, updated 2026-09-21); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, auxiliary lemmas, main theorems, explicit integral extremal functions, symmetry properties, and initial Grunsky coefficient applications from Sections 1–4 of `FINAL.tex` (`arXiv:2608.06667v2`) are formalized under standard Lean axioms (with zero external megatheorems and zero conditional assumptions). All paper-specific declarations reside in `namespace Papers.arxiv_2608_06667`.

### Main Formalized Results

1. **Schippers Higher-Order Schwarzian Derivatives and Geometric Subclasses (`Defs.lean`)**
   - Recursive higher-order Schwarzian operators $\sigma_n(f)$ ($n \ge 3$, `schippersDeriv`) anchored at the classical Schwarzian $\sigma_3(f) = S_f$ (`TauCeti.schwarzian`), holomorphy on locally univalent and schlicht maps (`differentiableOn_schippersDeriv`, `differentiableOn_schippersDeriv_of_isSchlicht`), Möbius invariance of $\sigma_3$ (`schippersDeriv_three_moebius`), and origin formulas $\sigma_3(f)(0) = 6(a_3 - a_2^2)$ (`schippersDeriv_three_zero`) and $\sigma_4(f)(0) = 24(a_4 - 3 a_2 a_3 + 2 a_2^3)$ (`schippersDeriv_four_zero`) for every normalized analytic function $f \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic`).
   - Raina–Sokół lune map $q(z) = z + \sqrt{1 + z^2}$ (`luneDomFun`), its Carathéodory positivity, univalence, and lune inequality $|q(z)^2 - 1| < 2|q(z)|$, together with the lune-starlike class $\mathcal{S}_{\leftmoon}^*$ (`IsLuneStarlike`) and lune-convex class $\mathcal{C}_{\leftmoon}$ (`IsLuneConvex`), Ma–Minda equivalences, Alexander duality, and explicit integral realizations (`luneStarlikeRealize`, `luneConvexRealize`).
   - Nandhini–Sruthakeerthi bean map $\mathfrak{B}(z) = \sqrt{1 + \tanh z}$ (`beanDomFun`), its slit-plane holomorphy, Carathéodory positivity, univalence, and lower modulus bound on $\mathbb{D}$, together with the bean bounded-turning class $\mathcal{BT}_{\mathfrak{B}}$ (`IsBeanBoundedTurning`), Noshiro–Warschawski univalence (`IsBeanBoundedTurning.isSchlicht`), and radial integral realization (`beanRealize`).

2. **Auxiliary Carathéodory–Schur and Choi–Kim–Sugawa Theory (`CaratheodoryLemmas.lean`, `ChoiKimSugawa.lean`)**
   - **Lemma 2.1**: Cho–Kowalczyk–Lecko third-order Carathéodory parametrization (`exists_caratheodory_coeff_one_two_three`), the third-order rational extremal family `caratheodoryExtremalThree`, and bidirectional uniqueness on $\mathbb{D}$ in all three boundary regimes (`caratheodory_coeff_one_eq_iff_eqOn_caratheodoryExtremalOne`, `caratheodory_coeff_one_two_eq_iff_eqOn_caratheodoryExtremalTwo`, `caratheodory_coeff_one_two_three_eq_iff_eqOn_caratheodoryExtremalThree`).
   - **Lemma 2.2**: Choi–Kim–Sugawa closed-disk maximum formula $Y(A, B, C)$ (`choiKimSugawaMax`) over $\overline{\mathbb{D}}$ for both $A C \ge 0$ (`choiKimSugawaMax_of_mul_nonneg`) and $A C < 0$ (`choiKimSugawaMax_of_mul_neg`), with compactness attainment (`isGreatest_choiKimSugawaObj`) and unit-circle boundary maximum $R(A, B, C)$ (`isGreatest_sphere_choiKimSugawaObj`).
   - **Lemma 2.3**: Ma–Minda real Fekete–Szegö inequality $|c_2 - v c_1^2| \le \mathrm{maMindaFeketeBound}(v)$ (`norm_caratheodory_feketeSzego_real_le`) and bidirectional rotational equality characterizations for $v < 0 \lor v > 1$ and $0 < v < 1$.

3. **Sharp Higher-Order Schippers Bounds on $\mathcal{S}_{\leftmoon}^*$, $\mathcal{C}_{\leftmoon}$, and $\mathcal{BT}_{\mathfrak{B}}$ (`LuneBounds.lean`, `BeanBounds.lean`)**
   - **Theorem 3.1**: For $f \in \mathcal{S}_{\leftmoon}^*$, $|\sigma_3(f)(0)| \le 3$ (`IsLuneStarlike.norm_schippersDeriv_three_zero_le`) and $|\sigma_4(f)(0)| \le 16\sqrt{2 / 7}$ (`IsLuneStarlike.norm_schippersDeriv_four_zero_le`), attained respectively by the odd-symmetric extremal $f_1$ (`luneStarlikeExtremalThree`, $\omega(z) = z^2$) and the non-odd Blaschke extremal $f_2$ (`luneStarlikeExtremalFour`, $\omega_*(z) = z(\sqrt{2 / 7} + z)/(1 + \sqrt{2 / 7}\, z)$), packaged in `luneStarlike_schippersDeriv_sharp_bounds`.
   - **Theorem 3.2**: For $f \in \mathcal{C}_{\leftmoon}$, $|\sigma_3(f)(0)| \le 1$ (`IsLuneConvex.norm_schippersDeriv_three_zero_le`) and $|\sigma_4(f)(0)| \le 2$ (`IsLuneConvex.norm_schippersDeriv_four_zero_le`), attained by the convex extremals $f_3$ (`luneConvexExtremalThree`, $\omega(z) = z^2$) and $f_4$ (`luneConvexExtremalFour`, $\omega(z) = z^3$), packaged in `luneConvex_schippersDeriv_sharp_bounds`.
   - **Theorem 3.3**: For $f \in \mathcal{BT}_{\mathfrak{B}}$, $|\sigma_3(f)(0)| \le 1$ (`IsBeanBoundedTurning.norm_schippersDeriv_three_zero_le`) and $|\sigma_4(f)(0)| \le 3$ (`IsBeanBoundedTurning.norm_schippersDeriv_four_zero_le`), with vanishing initial coefficients $a_2 = a_3 = 0$ at fourth-order equality and attainment by $f_5(z) = \int_0^z \sqrt{1 + \tanh(\zeta^2)}\,d\zeta$ (`beanExtremalThree`) and $f_6(z) = \int_0^z \sqrt{1 + \tanh(\zeta^3)}\,d\zeta$ (`beanExtremalFour`), packaged in `beanBoundedTurning_schippersDeriv_sharp_bounds`.

4. **Applications to Initial Grunsky Coefficients (`Grunsky.lean`)**
   - Analytic bivariate difference quotient `grunskyDiffQuot`, local and global holomorphic logarithms `grunskyLocalLog` and `grunskyGlobalLog` on $\mathbb{D} \times \mathbb{D}$, bivariate Maclaurin coefficients `grunskyCoeff` with symmetry $g_{p, q} = g_{q, p}$ (`grunskyCoeff_symm`), and convergent bivariate generating series (`hasSum_grunskyGlobalLog`, `hasSum_grunskyGlobalLog_mixed`).
   - Exact identities $g_{1, 1} = a_3 - a_2^2 = \frac{1}{6}\sigma_3(f)(0)$ (`grunskyCoeff_one_one`, `grunskyCoeff_one_one_eq_schippersDeriv`) and $g_{1, 2} = a_4 - 2 a_2 a_3 + a_2^3 = \frac{1}{24}\sigma_4(f)(0) + a_2 g_{1, 1}$ (`grunskyCoeff_one_two`, `grunskyCoeff_one_two_eq_schippersDeriv`).
   - Sharp $|g_{1, 1}|$ bounds ($1 / 2$ on $\mathcal{S}_{\leftmoon}^*$, $1 / 6$ on $\mathcal{C}_{\leftmoon}$, $1 / 6$ on $\mathcal{BT}_{\mathfrak{B}}$), the manuscript's valid triangle-inequality $|g_{1, 2}|$ upper bounds ($\frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$, $1 / 6$, $1 / 6$), and the exact sharp $|g_{1, 2}|$ maxima ($1 / 3$ on $\mathcal{S}_{\leftmoon}^*$, $1 / 12$ on $\mathcal{C}_{\leftmoon}$, $1 / 8$ on $\mathcal{BT}_{\mathfrak{B}}$; `initial_grunsky_table_one_sharp_bounds`).

## Module Layout

| Source Section (`FINAL.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2608_06667.lean` | Public re-export of all paper modules |
| Section 1 | `Papers/arxiv_2608_06667/Defs.lean` | Schippers operators, `diskIntegralZero`, lune/bean kernels, subclasses $\mathcal{S}_{\leftmoon}^*$, $\mathcal{C}_{\leftmoon}$, $\mathcal{BT}_{\mathfrak{B}}$, realizations |
| Section 2 (Lemmas 2.1 & 2.3) | `Papers/arxiv_2608_06667/CaratheodoryLemmas.lean` | Carathéodory–Schur parametrization, third-order extremal uniqueness, Cayley–Schwarz bridge, Ma–Minda Fekete–Szegö theorem |
| Section 2 (Lemma 2.2) | `Papers/arxiv_2608_06667/ChoiKimSugawa.lean` | Choi–Kim–Sugawa closed-disk maximum formula $Y(A, B, C)$ and unit-circle boundary maximum $R(A, B, C)$ |
| Sections 3.1 & 3.2 (Theorems 3.1 & 3.2) | `Papers/arxiv_2608_06667/LuneBounds.lean` | Sharp $|\sigma_3(f)(0)|$ and $|\sigma_4(f)(0)|$ bounds and extremals $f_1, f_2, f_3, f_4$ for $\mathcal{S}_{\leftmoon}^*$ and $\mathcal{C}_{\leftmoon}$ |
| Section 3.3 (Theorem 3.3) | `Papers/arxiv_2608_06667/BeanBounds.lean` | Sharp $|\sigma_3(f)(0)|$ and $|\sigma_4(f)(0)|$ bounds, equality rigidity, and extremals $f_5, f_6$ for $\mathcal{BT}_{\mathfrak{B}}$ |
| Section 4 (and Table 1) | `Papers/arxiv_2608_06667/Grunsky.lean` | Holomorphic Grunsky generating function, initial Grunsky identities, and upper and sharp bounds for $|g_{1, 1}|$ and $|g_{1, 2}|$ |

## Formalization Notes on Compiled Source Statements

See `## Formalization Notes` for understated mathematical notes, exact section and equation references in `FINAL.tex` (`arXiv:2608.06667v2`), compiling counterexamples on genuine holomorphic carriers, and sharp amended statements covering: (1) the modulus bars in $(1 - |\tau_1|^2)$ in Lemma 2.1, Equation (2.4), (2) the interior-maximum regime $x \in (0, 1 / 2)$ inside the proof of Theorem 3.1(ii), (3) the typographical $\zeta^2 / (1 + \zeta^2)$ vs $\zeta^2$ integrand for $f_5$ in Theorem 3.3, (4) the $p = 0$ and $q = 0$ logarithmic axis terms in the unnumbered Grunsky generating-series display in Section 4, and (5) the exact sharp maxima $1 / 3$, $1 / 12$, and $1 / 8$ for $|g_{1, 2}|$ in Section 4 and Table 1.

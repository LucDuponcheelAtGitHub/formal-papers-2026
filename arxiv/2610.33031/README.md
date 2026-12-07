# Estimates for a Parameterized Hankel Functional of Starlike Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces (`arXiv:2610.33031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Estimates for a Parameterized Hankel Functional of Starlike Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces* by Sujoy Majumder, Abhijit Banerjee, Shantanu Panja, and Debabrata Pramanik (`arXiv:2610.33031`, version `arXiv:2610.33031v1`).

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing `arXiv:2610.33031v1`, together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2610_33031`.

---

### 1. Missing Factor of `2` in the Displayed Statement of Lemma 2.1

- **Compiled source location (`arXiv:2610.33031v1`)**: Section 2.1, Lemma 2.1, citing Libera and Złotkiewicz (1982, 1983).
- **Note**: For a normalized Carathéodory function $h(z) = 1 + \sum_{n=1}^\infty h_n z^n \in \mathcal{P}$ with $h_1 \ge 0$, Lemma 2.1 displays
  $$h_2 = h_1^2 + x(4 - h_1^2)$$
  for some $|x| \le 1$, omitting the factor of $2$ on the left-hand side of the Libera–Złotkiewicz identity $2 h_2 = h_1^2 + x(4 - h_1^2)$. Notably, the proof of Theorem 2.1 in Section 2 substitutes $h_2 = \frac{1}{2}\bigl(h_1^2 + x(4 - h_1^2)\bigr)$ when applying Lemma 2.1, so Theorem 2.1 itself is unaffected.
- **Counterexample on $\mathcal{P}$**: For the Cayley kernel $h(z) = \frac{1+z}{1-z} = 1 + 2z + 2z^2 + \cdots \in \mathcal{P}$ (`Complex.cayleyCaratheodoryKernel`), one has $h_1 = 2 \ge 0$ and $h_2 = 2$, whereas $h_1^2 + x(4 - h_1^2) = 4 \neq 2$ for every $x \in \mathbb{C}$.
  - Lean counterexample: `Papers.arxiv_2610_33031.not_forall_liberaZlotkiewicz_unscaled` ([`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean)).
- **Formalized statement**: Replacing $h_2$ by $2 h_2$ yields the sharp Libera–Złotkiewicz parameterization for $2 h_2$ and $4 h_3$.
  - Lean theorem: `Papers.arxiv_2610_33031.exists_liberaZlotkiewicz_taylorCoeffZero` ([`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean)).

---

### 2. Omitted Modulus and Conjugation Bars for Non-Real $u_1$ in Lemma 3.1

- **Compiled source location (`arXiv:2610.33031v1`)**: Section 3.1, Lemma 3.1, Eqs. (3.2)–(3.4), citing Cho, Kowalczyk, and Lecko (2019, Lemma 2.4).
- **Note**: For general $h(z) = 1 + \sum_{n=1}^\infty h_n z^n \in \mathcal{P}$ without a reality assumption on $h_1$, Eqs. (3.3)–(3.4) write
  $$h_2 = 2 u_1^2 + 2(1 - u_1^2) u_2, \qquad h_3 = 2 u_1^3 + 4(1 - u_1^2) u_1 u_2 - 2(1 - u_1^2) u_1 u_2^2 + 2(1 - u_1^2)(1 - |u_2|^2) u_3$$
  for $u_1, u_2, u_3 \in \overline{\mathbb{U}}$, whereas Lemma 2.4 of Cho–Kowalczyk–Lecko (2019) has $1 - |u_1|^2$ in place of $1 - u_1^2$ and $-2(1 - |u_1|^2)\overline{u_1} u_2^2$ in place of $-2(1 - u_1^2) u_1 u_2^2$. When $u_1 \in [0, 1]$ is real (after applying rotational invariance of $\mathcal{P}$, as in the proof of Theorem 3.1 in Section 3), $u_1^2 = |u_1|^2$ and $\overline{u_1} = u_1$, so the proof and statement of Theorem 3.1 are unaffected.
- **Counterexamples on $\mathcal{P}$**:
  1. For $h = \mathrm{caratheodoryExtremalTwo}\!\left(-\frac{1}{2} + \frac{i}{4}, -1\right) \in \mathcal{P}$ ($h_1 = -1 + \frac{i}{2}$, $h_2 = -1 - \frac{i}{2}$, $h_3 = 2$), Eqs. (3.2)–(3.3) uniquely determine $u_1 = -\frac{1}{2} + \frac{i}{4}$ and $u_2' = \frac{-11}{13 + 4i} \in \mathbb{U}$ ($|u_2'|^2 = \frac{121}{185} < 1$), after which Eq. (3.4) forces $|u_3'| = \frac{11}{8} > 1$; hence no triple $(u_1, u_2', u_3') \in \overline{\mathbb{U}}^3$ satisfies the joint system (3.2)–(3.4) (`Papers.arxiv_2610_33031.not_forall_choKowalczykLecko_unconjugated` in [`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean)).
  2. At the fixed parameter pair $u_1 = \frac{i}{2} \in \mathbb{U}$ and $u_2 = 1 \in \mathbb{T}$, the second boundary extremal rational function in Lemma 3.1 (`Complex.caratheodoryExtremalTwo (I / 2) 1`) has $h_1 = 2 u_1 = i$ and $h_2 = 1 \neq 2 = 2 u_1^2 + 2(1 - u_1^2) u_2$, mismatching Eq. (3.3) for that $(u_1, u_2)$ (`Papers.arxiv_2610_33031.caratheodoryExtremalTwo_coeff_two_ne_unconjugated` in [`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean)).
- **Amended statements**: Restoring $1 - |u_1|^2$ and $\overline{u_1} u_2^2$ gives the general parameterization on $\mathcal{P}$, while restricting to real $u_1 \ge 0$ recovers Eqs. (3.2)–(3.4) verbatim.
  - Lean theorems: `Papers.arxiv_2610_33031.exists_choKowalczykLecko_taylorCoeffZero` and `Papers.arxiv_2610_33031.exists_choKowalczykLecko_real_u1` ([`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean)).

---

### 3. Homogeneity Exponent $\|z\|_\infty^5$ vs. $\|z\|_\infty^6$ on $\mathbb{U}^n$ in Theorems 2.2 & 3.2 and Corollaries 2.2 & 3.2

- **Compiled source location (`arXiv:2610.33031v1`)**: Section 2 (Theorem 2.2 and its proof; Corollary 2.2) and Section 3 (Theorem 3.2 and its proof; Corollary 3.2).
- **Note**: On the unit polydisk $\mathbb{U}^n = (\mathbb{C}^n, \|\cdot\|_\infty)$, the vector-valued Hankel expression
  $$\mathcal{H}_\mu(F)(z) := \frac{1}{3!} D^3 F(0)\!\left(z^2, \frac{D^3 F(0)(z^3)}{3!}\right) - \mu \frac{1}{4!} D^4 F(0)\!\left(z^3, \frac{D^2 F(0)(z^2)}{2!}\right)$$
  is homogeneous of degree $2 + 3 = 3 + 2 = 5$ in $z$ (`polydiskHankelVec_smul_id` shows $\mathcal{H}_\mu(F)(z) = -H_{2,2}^\mu(F; z, l_z) \|z\|^4 z$ for $F(w) = f(w) w$). In the proof of Theorem 2.2, the maximum-modulus step establishes the unscaled bound $\|\mathcal{H}_\mu(F)(z_0)\|_\infty \le (1-\alpha)^2(9-8\mu)$ for unit vectors $z_0 \in \partial \mathbb{U}^n$, but rescaling $z = \|z\|_\infty z_0$ at the end of the proof writes $\|z\|_\infty^6$ instead of $\|z\|_\infty^5$ (and likewise in Corollaries 2.2 & 3.2 and Theorem 3.2). Because $\|z\|_\infty^6 < \|z\|_\infty^5$ whenever $0 < \|z\|_\infty < 1$, the $\|z\|_\infty^6$ inequality does not hold on $\mathbb{U}^n$.
- **Counterexamples on $\mathbb{U}^n$ ($n \ge 1$, including $n = 2$)**:
  1. *Starlike case*: On the preprint's extremal mapping $F(w) = w (1 - w_1^2)^{-(1-\alpha)} \in \mathcal{S}^*_\alpha(\mathbb{U}^n)$ at $\alpha = 0$, $\mu = 1$, and $z = (1/2, 0, \dots, 0) \in \mathbb{U}^n$, one has $\|\mathcal{H}_1(F)(z)\|_\infty = \frac{1}{32} = \|z\|_\infty^5 > \frac{1}{64} = \|z\|_\infty^6$.
     - Lean counterexamples: `Papers.arxiv_2610_33031.not_forall_polydiskHankelVec_starlike_pow_six` and `Papers.arxiv_2610_33031.exists_polydisk_two_starlike_gt_pow_six` ([`StarlikeBounds.lean`](Papers/arxiv_2610_33031/StarlikeBounds.lean)).
  2. *Quasi-convex type-$B$ case*: On the preprint's extremal mapping $F(w) = \frac{f_1(w_1)}{w_1} w \in \mathcal{K}_B(\mathbb{U}^n)$ at $\mu = 1$ and $z = (1/2, 0, \dots, 0) \in \mathbb{U}^n$, one has $\|\mathcal{H}_1(F)(z)\|_\infty = \frac{1}{256} = \frac{1}{8}\|z\|_\infty^5 > \frac{1}{512} = \frac{1}{8}\|z\|_\infty^6$.
     - Lean counterexamples: `Papers.arxiv_2610_33031.not_forall_polydiskHankelVec_quasiConvex_pow_six` and `Papers.arxiv_2610_33031.exists_polydisk_two_quasiConvex_gt_pow_six` ([`QuasiConvexBounds.lean`](Papers/arxiv_2610_33031/QuasiConvexBounds.lean)).
- **Amended statements**: Replacing $\|z\|_\infty^6$ by $\|z\|_\infty^5$ yields the sharp bounds and ray-sharpness equalities on $\mathbb{U}^n$ (and the unscaled bounds on $\mathbb{U}^n$ established prior to rescaling also hold as stated).
  - Lean theorems: `Papers.arxiv_2610_33031.norm_polydiskHankelVec_starlike_smul_id_le`, `Papers.arxiv_2610_33031.norm_polydiskHankelVec_starlike_smul_id_le_on_ball`, `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_starlike_smul_id_le`, and `Papers.arxiv_2610_33031.polydisk_starlike_hankelVec_one_sharp` ([`StarlikeBounds.lean`](Papers/arxiv_2610_33031/StarlikeBounds.lean)); `Papers.arxiv_2610_33031.norm_polydiskHankelVec_quasiConvex_smul_id_le`, `Papers.arxiv_2610_33031.norm_polydiskHankelVec_quasiConvex_smul_id_le_of_mem_ball`, `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_quasiConvex_smul_id_le`, and `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_radialLift_convexExtremal1D_eq` ([`QuasiConvexBounds.lean`](Papers/arxiv_2610_33031/QuasiConvexBounds.lean)).

---

### Minor Proof-Construction Note (Not a Statement Discrepancy)

- In the sharpness discussion following Corollary 3.1 and Corollary 3.2 (Section 3), the text writes $\omega = (1 + i\sqrt{3})/2$ while immediately using $(1 + \omega z)(1 + \omega^2 z) = 1 - z + z^2$ to obtain $1 + z f_1''(z)/f_1'(z) = (1 - z^2)/(1 - z + z^2)$ and $f_1(z) = z + z^2/2 - z^4/4 - \cdots$. That factorization corresponds to the primitive cube root of unity $\omega = (-1 + i\sqrt{3})/2$ (`primitiveCubeRoot` in [`QuasiConvexBounds.lean`](Papers/arxiv_2610_33031/QuasiConvexBounds.lean)), for which $f_1'(z) = (1 - z + z^2)^{-1}$ and $|H_{2,2}(f_1)| = |{-1/8}| = 1/8$. The statements of Corollary 3.1 and Theorem B require no adjustment.

## Source & Attribution

- **Title**: *Estimates for a Parameterized Hankel Functional of Starlike Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces*
- **Author(s)**: Sujoy Majumder, Abhijit Banerjee, Shantanu Panja, Debabrata Pramanik
- **Copyright**: Copyright © 2026 Sujoy Majumder, Abhijit Banerjee, Shantanu Panja, Debabrata Pramanik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33031 (`arXiv:2610.33031`, version `arXiv:2610.33031v1`); arXiv `math.CV` (2026-10-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, auxiliary lemmas, main theorems, corollaries, sharpness constructions, and figure properties in `arXiv:2610.33031v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero unproved conditional hypotheses:

- **Arbitrary complex Banach spaces**: Theorems 2.1 and 3.1 and Corollaries 2.1 and 3.1 are proved for general complex Banach spaces `[NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]` without finite-dimensionality restrictions, using genuine Fréchet derivatives (`fderiv`, `iteratedFDeriv`) and Hahn–Banach unit-norm support functionals $T(z)$.
- **Infinite-dimensional and polydisk sharpness**: Extremal radial lifts from the unit disk $\mathbb{U}$ to arbitrary nontrivial complex Banach spaces $X$ are proved globally biholomorphic (`IsNormalizedBiholomorphic`) and instantiated explicitly on both the infinite-dimensional Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`) and the $\ell^\infty$ unit polydisk $\mathbb{U}^n = (\mathrm{Fin}\;n \to \mathbb{C})$.
- **Statement discrepancies & amended theorems**: Three minor typographical/exponent discrepancies in the preprint (a missing factor of $2$ in the statement of Lemma 2.1, omitted modulus/conjugation bars for non-real $u_1$ in Lemma 3.1, and homogeneity degree $\|z\|_\infty^5$ vs $\|z\|_\infty^6$ in the polydisk vector inequalities of Theorems 2.2 & 3.2 and Corollaries 2.2 & 3.2) are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2610_33031` and are re-exported by [`Papers/arxiv_2610_33031.lean`](Papers/arxiv_2610_33031/):

| Preprint Section / Result (`arXiv:2610.33031v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: 1D Hankel functional $H_{2,2}^\mu(f)$, support functionals $T(z)$, Pfaltzgraff class $\mathcal{M}$, and mapping classes $\mathcal{S}(\mathbb{B}), \mathcal{S}^*_\alpha(\mathbb{B}), \mathcal{K}_B(\mathbb{B})$ (Eqs. (1.1), (1.3), (2.1), (3.1)) | [`Defs.lean`](Papers/arxiv_2610_33031/Defs.lean) | `paramHankel22`, `hankel22`, `supportFunctionals`, `mem_supportFunctionals_pi_iff`, `IsNormalizedBiholomorphic`, `IsPfaltzgraffClassM`, `IsStarlikeOfOrderBall`, `IsConvexMappingOn`, `IsQuasiConvexTypeBLoc`, `IsQuasiConvexTypeB`, `banachHankel22`, `polydiskHankelVec`, `radialLift` |
| Section 1: Classical 1D bounds (Theorem A / Eq. (1.2), Theorem B, Figure 1) | [`StarlikeBounds.lean`](Papers/arxiv_2610_33031/StarlikeBounds.lean), [`QuasiConvexBounds.lean`](Papers/arxiv_2610_33031/QuasiConvexBounds.lean) | `norm_hankel22_starlike_le`, `norm_paramHankel22_starlike_le`, `norm_hankel22_starlikeExtremal1D`, `norm_hankel22_convex_le`, `norm_paramHankel22_convex_le`, `norm_hankel22_convexExtremal1D` |
| Section 2.1: Auxiliary Carathéodory parameterization (Lemma 2.1) & scalar starlike Hankel bound | [`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean) | `not_forall_liberaZlotkiewicz_unscaled`, `exists_liberaZlotkiewicz_taylorCoeffZero`, `exists_rotation_taylorCoeffZero_im_zero_nonneg`, `norm_starlike_caratheodory_hankel_le` |
| Section 2: Banach-space & polydisk starlike Hankel bounds and sharpness (Theorem 2.1, Corollary 2.1, Theorem 2.2, Corollary 2.2, Remark 2.1, Figures 2–4) | [`StarlikeBounds.lean`](Papers/arxiv_2610_33031/StarlikeBounds.lean) | `starlikeHankelBound`, `norm_banachHankel22_starlike_smul_id_le`, `norm_banachHankel22_one_starlike_smul_id_le`, `starlikeExtremal1D`, `banach_starlike_hankel22_one_sharp`, `lp_two_starlike_banachHankel22_one_sharp`, `not_forall_polydiskHankelVec_starlike_pow_six`, `norm_polydiskHankelVec_starlike_smul_id_le`, `norm_polydiskHankelVec_one_starlike_smul_id_le`, `polydisk_starlike_hankelVec_one_sharp` |
| Section 3.1: Auxiliary Carathéodory third-order parameterization & boundary uniqueness (Lemma 3.1, Eqs. (3.2)–(3.4)) | [`CaratheodoryRepr.lean`](Papers/arxiv_2610_33031/CaratheodoryRepr.lean) | `caratheodoryExtremalThree`, `not_forall_choKowalczykLecko_unconjugated`, `exists_choKowalczykLecko_taylorCoeffZero`, `exists_choKowalczykLecko_real_u1`, `eqOn_caratheodoryExtremalOne_of_taylorCoeffZero`, `eqOn_caratheodoryExtremalTwo_of_taylorCoeffZero`, `eqOn_caratheodoryExtremalThree_of_coeff` |
| Section 3.1: Choi–Kim–Sugawa quadratic-modulus maximum on $\overline{\mathbb{U}}$ (Lemma 3.2) | [`ChoiKimSugawa.lean`](Papers/arxiv_2610_33031/ChoiKimSugawa.lean) | `choiKimSugawaObj`, `choiKimSugawaPsi`, `choiKimSugawaR`, `choiKimSugawaPsi_of_mul_nonneg`, `choiKimSugawaPsi_of_mul_neg` |
| Section 3: Banach-space & polydisk quasi-convex type-$B$ Hankel bounds and sharpness (Theorem 3.1, Corollary 3.1, Theorem 3.2, Corollary 3.2, Figures 5–8) | [`QuasiConvexBounds.lean`](Papers/arxiv_2610_33031/QuasiConvexBounds.lean) | `quasiConvexHankelBound`, `norm_quasiConvex_caratheodory_hankel_le`, `norm_banachHankel22_quasiConvex_smul_id_le`, `norm_banachHankel22_one_quasiConvex_smul_id_le`, `convexExtremal1D`, `re_one_sub_sq_div_one_sub_add_sq_pos`, `exists_quasiConvex_smul_id_norm_banachHankel22_eq`, `exists_lp_two_quasiConvex_smul_id_norm_banachHankel22_eq`, `not_forall_polydiskHankelVec_quasiConvex_pow_six`, `norm_polydiskHankelVec_quasiConvex_smul_id_le`, `norm_polydiskHankelVec_one_quasiConvex_smul_id_le`, `norm_polydiskHankelVec_one_radialLift_convexExtremal1D_eq` |

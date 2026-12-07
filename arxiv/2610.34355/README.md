# Formalization of `arXiv:2610.34355v1` — *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc* ([arXiv:2610.34355](https://arxiv.org/abs/2610.34355), `arXiv:2610.34355v1`)
- **Root module**: [`Papers/arxiv_2610_34355.lean`](Papers/arxiv_2610_34355/) (`Papers.arxiv_2610_34355`)
- **Axioms**: Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom axioms.
- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems, and mathematical remarks in Sections 1–3 of `arXiv:2610.34355v1`: complex geodesics and Lempert left inverses on open domains, the complete classification of Lempert left inverses of the royal geodesic $f_r(\lambda) = (2\lambda, \lambda^2)$ via the Schur class $\mathcal{S}$, the complete classification of Lempert left inverses of the normalized flat geodesic $f_0(\lambda) = (0, \lambda)$ and general flat geodesics $f_\beta(\lambda) = (\beta + \overline{\beta}\lambda, \lambda)$ via the closed disc $\lvert c \rvert \le 1/2$ and symmetrized bidisc automorphisms, and path connectedness of all three collections in both the compact-open topology on $C(\mathbb{G}_2, \mathbb{D})$ and the pointwise topology.

## Formalization Notes

All declarations below reside in `namespace Papers.arxiv_2610_34355`.

### 1. Section 2, Royal Geodesic Formula (`Lempert_inverse_royal_geodesic_classification.tex`, line 135)

- **Source location (`arXiv:2610.34355v1`)**: Section 2, line 135 (`Lempert_inverse_royal_geodesic_classification.tex`), in comparison with lines 29–30, Lemma 2.2 (lines 143–185), Theorem 2.4 (lines 232–246), and Theorem 2.5 (line 259).
- **Note**: Line 135 writes the royal geodesic $f_r : \mathbb{D} \to \mathbb{G}_2$ as
  $$f_r(\lambda) := (\lambda, \lambda^2),$$
  omitting the factor $2$ in the first coordinate. Everywhere else in the preprint — including the macro definitions `\Gs = \partial_s G(2\lambda, \lambda^2)` and `\Gp = \partial_p G(2\lambda, \lambda^2)` on lines 29–30, the evaluation $\ell(\lambda^2) = (2\lambda, \lambda^2)$ and chain-rule identity $2\partial_s G(2\lambda, \lambda^2) + 2\lambda\partial_p G(2\lambda, \lambda^2) = 1$ in Lemma 2.2 (lines 162, 168–183), and the fibre displacement $(s - 2\lambda, p - \lambda^2)$ in Theorem 2.5 (line 259) — the paper uses the standard royal geodesic $f_r(\lambda) = (2\lambda, \lambda^2) = (\lambda + \lambda, \lambda \cdot \lambda)$ (J. Agler and N. J. Young, *J. Geom. Anal.* 14 (2004), 375–403).
- **Lean counterexample to the literal formula**: `not_isHolomorphicLeftInverse_royalGeodesicLiteral_zero` in [`RoyalClassification.lean`](Papers/arxiv_2610_34355/RoyalClassification.lean) shows that although $\lambda \mapsto (\lambda, \lambda^2)$ (`royalGeodesicLiteral`) maps $\mathbb{D}$ into $\mathbb{G}_2$, the map $H_0(s, p) = s / 2$ corresponding to $\varphi \equiv 0 \in \mathcal{S}$ in Theorem 2.4 satisfies $H_0(1/2, (1/2)^2) = 1/4 \neq 1/2$, and therefore is not a left inverse of $\lambda \mapsto (\lambda, \lambda^2)$.
- **Formalized statement**: `royalGeodesic` in [`BidiscDefs.lean`](Papers/arxiv_2610_34355/BidiscDefs.lean) defines $f_r(\lambda) = (2\lambda, \lambda^2)$, under which Lemma 2.2, Proposition 2.3, Theorem 2.4 (`isLempertLeftInverse_royalLeftInverse`), Theorem 2.5 (`existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic`), and Theorem 2.8 (`isPathConnected_lempertLeftInverses_royalGeodesic`) hold as stated.

### 2. Section 3, Proof of Lemma 3.1, Equation (3.1) (`Lempert_inverse_royal_geodesic_classification.tex`, lines 314, 321–322)

- **Source location (`arXiv:2610.34355v1`)**: Section 3, proof of Lemma 3.1, displayed Equation (3.1) (line 314) and lines 321–322.
- **Proof-step discrepancy**: After deriving $\lvert f(\zeta)^2 + \zeta \rvert \le \frac{1 + \lvert \zeta \rvert^2}{2} - \lvert f(\zeta) \rvert^2$ on line 311 for $f(\zeta) = \partial_s G(0, \zeta)$, Equation (3.1) on line 314 prints a minus sign:
  $$\lvert f(\zeta) - \zeta\overline{f(\zeta)} \rvert \le \frac{1 - \lvert \zeta \rvert^2}{2}.$$
  Expanding $\left(\frac{1 + \lvert \zeta \rvert^2}{2} - \lvert a \rvert^2\right)^2 - \lvert a^2 + \zeta \rvert^2 = \left(\frac{1 - \lvert \zeta \rvert^2}{2}\right)^2 - \lvert a + \zeta\overline{a} \rvert^2$ yields a plus sign $\lvert f(\zeta) + \zeta\overline{f(\zeta)} \rvert \le \frac{1 - \lvert \zeta \rvert^2}{2}$, which matches the numerator $f(\zeta) + \zeta\overline{f(\zeta)}$ integrated three lines later on line 317. In addition, lines 321–322 omit the conjugation bar on $\overline{f(0)}$ when taking $r \uparrow 1$ in $f(\lambda) + \lambda\overline{f(0)} + r^2\overline{f'(0)}$; retaining $\overline{f(0)}$ yields $f(\lambda) + \lambda\overline{f(0)} + \overline{f'(0)} = 0$, hence $\overline{f'(0)} = -f(0)$ at $\lambda = 0$ and $f(\lambda) = f(0) - \overline{f(0)}\lambda$, matching the statement of Lemma 3.1.
- **Lean counterexample to the literal minus sign in Eq. (3.1)**: `not_norm_partialS_sub_mul_conj_le_flatLeftInverse` in [`FlatNormalized.lean`](Papers/arxiv_2610_34355/FlatNormalized.lean) verifies on the Lempert left inverse $G_{i/2}$ of $f_0$ ($\lvert i/2 \rvert = 1/2 \le 1/2$, so $f(\zeta) = \partial_s G_{i/2}(0, \zeta) = \frac{i}{2}(1 + \zeta)$) that at $\zeta = 1/2 \in \mathbb{D}$,
  $$\lvert f(1/2) - (1/2)\overline{f(1/2)} \rvert = \frac{9}{8} > \frac{3}{8} = \frac{1 - \lvert 1/2 \rvert^2}{2}.$$
- **Formalized statement**: `norm_partialS_flatGeodesicZero_add_mul_conj_le` in [`FlatDerivative.lean`](Papers/arxiv_2610_34355/FlatDerivative.lean) proves the sharp plus-sign bound $\lvert f(\zeta) + \zeta\overline{f(\zeta)} \rvert \le \frac{1 - \lvert \zeta \rvert^2}{2}$ for every holomorphic left inverse $G$ of $f_0$, and `existsUnique_norm_le_half_partialS_flatGeodesicZero` proves Lemma 3.1 as stated.

### 3. Section 3, Proposition 3.6 (`Lempert_inverse_royal_geodesic_classification.tex`, lines 389–403)

- **Source location (`arXiv:2610.34355v1`)**: Section 3, lines 389–403 (definition of $\phi_a$ and $T$, and unlabelled Proposition 3.6).
- **Note**: Lines 389–391 introduce a disc automorphism $\phi_a$ with $\phi_a(a) = 0$ for $a \in \mathbb{D}$ and define $T(z + w, zw) := (\phi_a(z) + \phi_a(w), \phi_a(z)\phi_a(w))$. Proposition 3.6 then fixes $\beta \in \mathbb{D}$ and characterizes Lempert left inverses of $f_\beta(\lambda) = (\beta + \overline{\beta}\lambda, \lambda)$ as $K = \phi_{a^2}^{-1} \circ G_c \circ T$ ($\lvert c \rvert \le 1/2$) without stating in the proposition how $a \in \mathbb{D}$ depends on $\beta$ (and up to unimodular rotation in $\phi_a(a) = 0$). As shown by line 402 ($T(f_\beta(\lambda)) = (0, \phi_{a^2}(\lambda))$) and Section 2, line 156, $\phi_a$ is the standard Möbius map $\phi_a(z) = \frac{z - a}{1 - \overline{a}z}$ and $a \in \mathbb{D}$ is the unique point satisfying $\beta = \frac{2a}{1 + \lvert a \rvert^2}$, namely $a = \frac{\beta}{1 + \sqrt{1 - \lvert \beta \rvert^2}}$.
- **Lean counterexample for uncoupled $a$**: `not_isHolomorphicLeftInverse_flatGeodesic_of_ne` in [`FlatGeneral.lean`](Papers/arxiv_2610_34355/FlatGeneral.lean) verifies that for $\beta = 0 \in \mathbb{D}$, $a = 1/2 \in \mathbb{D}$, and $c = 0$, the composite $\phi_{a^2}^{-1} \circ G_0 \circ T_a$ sends $f_0(0) = (0, 0)$ to $8/17 \neq 0$, so it is not a left inverse of $f_0$.
- **Formalized statements**: `existsUnique_two_mul_div_one_add_norm_sq_eq` in [`BidiscAutomorphism.lean`](Papers/arxiv_2610_34355/BidiscAutomorphism.lean) proves that every $\beta \in \mathbb{D}$ admits a unique $a \in \mathbb{D}$ (`flatGeodesicParam β`) with $\beta = \frac{2a}{1 + \lvert a \rvert^2}$; Proposition 3.6 is formalized in [`FlatGeneral.lean`](Papers/arxiv_2610_34355/FlatGeneral.lean) both for any $a \in \mathbb{D}$ satisfying $\beta = \frac{2a}{1 + \lvert a \rvert^2}$ (`isLempertLeftInverse_flatGeodesic_iff_of_eq`, `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic_of_eq`) and unconditionally in terms of $\beta \in \mathbb{D}$ alone (`isLempertLeftInverse_flatGeodesic_iff`, `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesic`).

## Source & Attribution

- **Title**: *Lempert left inverses of the Royal and Flat geodesics of the symmetrized bidisc*
- **Author(s)**: Naveen Gupta
- **Copyright**: Copyright © 2026 Naveen Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34355 (`arXiv:2610.34355`, formalized version `arXiv:2610.34355v1`); arXiv math.CV (2026)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

1. **Holomorphic Calculus on $\mathbb{D}$ and Open Domains (`DiscCalculus.lean`)**:
   - Defines holomorphicity and complex derivatives on `Complex.UnitDisc` (`Disc.IsHolomorphic`, `Disc.cderiv`) and on subsets $D \subseteq E$ of complex normed spaces (`IsHolomorphicOnDomain`, `domainFDeriv`), together with algebraic closure laws and chain rules (`cderiv_comp_domain`, `domainFDeriv_comp`).
2. **Complex Geodesics and Lempert Left Inverses (`Defs.lean`)**:
   - Defines complex geodesics (`IsComplexGeodesic`) with Carathéodory-distance isometry (`caratheodoryDistOn_complexGeodesic`), complex affine hyperplanes (`IsComplexHyperplane`), and Lempert left inverses (`IsLempertLeftInverse`).
   - Proves the tangent-kernel characterization (`isLempertLeftInverse_iff_fibre_eq_ker`): on any open domain $D \subseteq E$, a holomorphic left inverse $G : D \to \mathbb{D}$ of a holomorphic disc $f : \mathbb{D} \to D$ has complex affine hyperplane fibres in $D$ if and only if $G^{-1}(\{\lambda\}) = \{q \in D : dG(f(\lambda))(q - f(\lambda)) = 0\}$ for every $\lambda \in \mathbb{D}$.
3. **Symmetrized Bidisc Calculus, Schur Class, and Geodesics (`BidiscDefs.lean`)**:
   - Defines coordinate partial derivatives $\partial_s G$ (`partialS`) and $\partial_p G$ (`partialP`) on `Complex.symmetrizedBidisc`, the Schur class $\mathcal{S}$ (`schurClass`) and its convexity (`convex_schurClass`), the royal geodesic $f_r(\lambda) = (2\lambda, \lambda^2)$ (`royalGeodesic`), and the flat geodesics $f_\beta(\lambda) = (\beta + \overline{\beta}\lambda, \lambda)$ (`flatGeodesic`) and $f_0 = f_{\beta = 0}$ (`flatGeodesicZero`).
4. **Royal Geodesic Boundary Estimates, Implicit Construction, and Classification (`RoyalSchur.lean`, `RoyalImplicit.lean`, `RoyalClassification.lean`)**:
   - Proves the unit-circle inequality $\lvert 2p - s\zeta \rvert < \lvert 2\zeta - s \rvert$ on $\mathbb{G}_2$ (Lemma 2.1) and the Schwarz–Pick derivative estimate along $f_r$, constructing $\varphi_G \in \mathcal{S}$ for any holomorphic left inverse $G$ of $f_r$ (Lemma 2.2, `RoyalSchur.lean`).
   - Uses Rouché's theorem (`TauCeti.rouche_add`) and the holomorphic implicit function theorem to show that for every $\varphi \in \mathcal{S}$ and $(s, p) \in \mathbb{G}_2$, the equation $2\lambda - s + (2p - s\lambda)\varphi(\lambda) = 0$ has a unique, simple root $H_\varphi(s, p) \in \mathbb{D}$ varying holomorphically on $\mathbb{G}_2$ (Proposition 2.3, `RoyalImplicit.lean`).
   - Proves that $G : \mathbb{G}_2 \to \mathbb{D}$ is a Lempert left inverse of $f_r$ if and only if $G = H_\varphi$ for a unique $\varphi \in \mathcal{S}$ (Theorems 2.4 and 2.5), establishes the constant-$\varphi$, identity-$\varphi$ quadratic, and Zwonek forms (Remarks 2.6 and 2.7), and proves path connectedness of $\mathcal{L}_r$ in both the compact-open topology on $C(\mathbb{G}_2, \mathbb{D})$ and the pointwise topology (Theorem 2.8, `RoyalClassification.lean`).
5. **Normalized and General Flat Geodesics (`FlatDerivative.lean`, `FlatNormalized.lean`, `BidiscAutomorphism.lean`, `FlatGeneral.lean`)**:
   - Proves the polydisc Schwarz–Pick slice inequality at $(\mu, -\mu) \in \mathbb{D}^2$, deduces $\lvert \partial_s G(0, \zeta) + \zeta\overline{\partial_s G(0, \zeta)} \rvert \le (1 - \lvert \zeta \rvert^2)/2$, and proves via Cauchy/Fourier circle coefficients that $\partial_s G(0, \lambda) = c - \overline{c}\lambda$ with $c = \partial_s G(0, 0)$ and $\lvert c \rvert \le 1/2$ for any holomorphic left inverse $G$ of $f_0$ (Lemma 3.1, `FlatDerivative.lean`).
   - Proves that $G : \mathbb{G}_2 \to \mathbb{D}$ is a Lempert left inverse of $f_0$ if and only if $G = G_c$ where $G_c(s, p) = (p + cs)/(1 + \overline{c}s)$ for a unique $c \in \mathbb{C}$ with $\lvert c \rvert \le 1/2$, verifies $G_c = \Psi_{-2c}$, and proves path connectedness (Proposition 3.2, Remark 3.3, Theorems 3.4 and 3.5, `FlatNormalized.lean`).
   - Constructs the symmetrized bidisc automorphisms $T_a(z + w, zw) = (\phi_a(z) + \phi_a(w), \phi_a(z)\phi_a(w))$ and the unique parameter $a \in \mathbb{D}$ with $\beta = 2a / (1 + \lvert a \rvert^2)$ (`BidiscAutomorphism.lean`), proving that $K$ is a Lempert left inverse of $f_\beta$ if and only if $K = \phi_{a^2}^{-1} \circ G_c \circ T_a$ for a unique $\lvert c \rvert \le 1/2$ (Proposition 3.6) and that $\mathcal{L}_\beta$ is path connected (Remark 3.7, `FlatGeneral.lean`).

## Paper-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2610_34355`.

| Paper Item (`arXiv:2610.34355v1`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (lines 63–92), complex geodesics & Lempert left inverses | `DiscCalculus.lean`, `Defs.lean` | `IsHolomorphicLeftInverse`, `IsComplexGeodesic`, `caratheodoryDistOn_complexGeodesic`, `IsLempertLeftInverse`, `isLempertLeftInverse_iff_fibre_eq_ker`, `lempertLeftInverses`, `lempertLeftInversesContinuous` |
| Sec. 2, Lemma 2.1 (lines 107–129) | `RoyalSchur.lean` | `norm_two_mul_snd_sub_fst_mul_lt`, `norm_two_mul_mul_sub_add_mul_lt` |
| Sec. 2 (lines 130–141), $\partial_s G$, $\partial_p G$, $\mathcal{S}$, $f_r$, $f_\beta$, $f_0$ | `BidiscDefs.lean` | `partialS`, `partialP`, `schurClass`, `royalGeodesic`, `flatGeodesic`, `flatGeodesicZero` |
| Sec. 2, Lemma 2.2 (lines 143–185) | `RoyalSchur.lean` | `norm_partialP_royalGeodesic_le`, `royalSchurOfLeftInverse`, `royalSchurOfLeftInverse_mem_schurClass`, `partialS_royalGeodesic_eq`, `partialP_royalGeodesic_eq` |
| Sec. 2, Proposition 2.3 (lines 187–230) | `RoyalImplicit.lean` | `royalImplicitEq`, `existsUnique_royalImplicitEq_eq_zero`, `cderiv_royalImplicitEq_ne_zero_of_eq_zero`, `royalLeftInverse`, `isHolomorphicToDisc_royalLeftInverse` |
| Sec. 2, Theorem 2.4 (lines 232–246) | `RoyalClassification.lean` | `royalLeftInverse_royalGeodesic`, `royalLeftInverse_preimage_singleton`, `isLempertLeftInverse_royalLeftInverse`, `isComplexGeodesic_royalGeodesic` |
| Sec. 2, Theorem 2.5 (lines 247–268) & Remarks 2.6–2.7 (lines 270–282) | `RoyalClassification.lean` | `existsUnique_schurClass_eq_of_isLempertLeftInverse_royalGeodesic`, `isLempertLeftInverse_royalGeodesic_iff`, `coe_royalLeftInverse_const`, `royalLeftInverse_coe_quadratic`, `isLempertLeftInverse_royalGeodesic_iff_zwonekForm` |
| Sec. 2, Theorem 2.8 (lines 283–294) | `RoyalClassification.lean` | `isPathConnected_compactOpen_lempertLeftInverses_royalGeodesic`, `isPathConnected_lempertLeftInverses_royalGeodesic` |
| Sec. 3, Lemma 3.1 (lines 297–324) | `FlatDerivative.lean` | `norm_partialS_flatGeodesicZero_sub_add_le`, `norm_partialS_flatGeodesicZero_add_mul_conj_le`, `existsUnique_norm_le_half_partialS_flatGeodesicZero` |
| Sec. 3, Proposition 3.2 (lines 326–351) & Remark 3.3 (lines 353–358) | `FlatNormalized.lean` | `flatLeftInverse`, `isLempertLeftInverse_flatLeftInverse`, `flatLeftInverse_preimage_singleton`, `partialS_flatLeftInverse`, `partialP_flatLeftInverse`, `coe_flatLeftInverse_eq_zwonek` |
| Sec. 3, Theorem 3.4 (lines 360–378) | `FlatNormalized.lean` | `existsUnique_norm_le_half_eq_of_isLempertLeftInverse_flatGeodesicZero`, `isLempertLeftInverse_flatGeodesicZero_iff` |
| Sec. 3, Theorem 3.5 (lines 380–388) | `FlatNormalized.lean` | `isPathConnected_compactOpen_lempertLeftInverses_flatGeodesicZero`, `isPathConnected_lempertLeftInverses_flatGeodesicZero` |
| Sec. 3, Automorphism $T$, Proposition 3.6 & Remark 3.7 (lines 389–430) | `BidiscAutomorphism.lean`, `FlatGeneral.lean` | `symmetrizedBidiscAut`, `flatGeodesicParam`, `isLempertLeftInverse_flatGeodesic_iff_of_eq`, `isLempertLeftInverse_flatGeodesic_iff`, `isPathConnected_compactOpen_lempertLeftInverses_flatGeodesic`, `isPathConnected_lempertLeftInverses_flatGeodesic` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_34355
lake exe axioms --module Papers.arxiv_2610_34355
```

# Formalization of *An algebraic proof of Colombo's difference-power determinant conjecture* (`arXiv:2608.28274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An algebraic proof of Colombo's difference-power determinant conjecture*
- **Author(s)**: Kun Li, Li Tie, Peng Wang, Zihan Liu
- **Copyright**: Copyright © 2026 Kun Li, Li Tie, Peng Wang, Zihan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28274 (`arXiv:2608.28274v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and
worked examples in `main.tex` (`arXiv:2608.28274v1`) are
formalized inside `namespace Papers.arxiv_2608_28274` with zero `sorry` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Key scope and formalization notes:

- **Statement discrepancy repaired in `thm:reznick` (Theorem 2.4, `main.tex:390`)**: The literal
  phrasing "not a $d$-th power of a real linear form" ($F \ne L^d$) admits counterexamples of the
  form $F = -L^d$ in even degree; `Papers.arxiv_2608_28274.counterexample_thm_reznick_neg_sq`
  constructs an explicit counterexample for $F = -X^2$. The sharp form requiring
  $F \ne c L^d$ (`∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ d`) is proved
  unconditionally in `Papers.arxiv_2608_28274.sylvester_reznick`, and every downstream theorem
  in Sections 3 and 4 is proved in full. See [Formalization Notes](#formalization-notes).
- **Unconditional proofs of all cited external pillars**: Rather than assuming external axioms for
  Reznick's cyclic sign-variation theorem (Reznick 2013, Theorem 3.2) or the even-exponent
  distance-power classification (Dyn–Goodman–Micchelli 1986; Auer 1998), this formalization proves
  Reznick's cyclic sign-variation inequality (`realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar`),
  the even-exponent nonsingularity (`even_nonsingular`, which in fact holds without assuming
  `Even n`), and the even-exponent determinant sign `(-1)^{n/2}` (`det_diffPowerMatrix_even_sign_of_forall_ne_zero`
  and `colombo_det_sign_even`) unconditionally under standard Lean axioms.
- **Shared mathematical foundations**: Waring rank and linear forms reuse
  `PaperLib.RingTheory.MvPolynomial.Apolarity`; Pfaffian identities (`Pf(M)^2 = det M` and
  odd-dimensional vanishing) reuse `PaperLib.LinearAlgebra.Determinant.Pfaffian`; Cauchy–Binet
  expansion uses `PaperLib.LinearAlgebra.Matrix.Adjugate`; Vandermonde and rectangular
  Vandermonde matrices (`Matrix.rectVandermonde`), univariate homogenization (`Polynomial.homogenize`),
  and linear changes of variables (`MvPolynomial.linearSubst`) use Mathlib and TauCeti.
- **Appendix A (`app:lean-map`)**: Appendix A of `main.tex` describes the authors' external
  Lean 4.32.1 formalization of Section 3 (`OddBranch`). The corresponding mathematical results
  (`prop_odd_nonsingular`, `det_diffPowerMatrix_pred_ne_zero`, and the real Waring support bound)
  are all proved here.

## Module Structure

- `Papers/arxiv-2608.28274.lean` — Root module re-exporting all submodules below.
- `Papers/arxiv-2608.28274/Defs.lean` — `diffPowerMatrix`, normalized coordinates `binNormCoeff`,
  apolar pairing `apolarPairing`, affine linear forms `affineLinearForm`, `dehomogenizeY`,
  `realFactorCount` (`\tau`), and `realWaringLength` (`L_{\mathbb{R}}`).
- `Papers/arxiv-2608.28274/ColomboThreshold.lean` — Vandermonde–binomial factorization
  `A_d = V D_d Vᵀ` via `Matrix.rectVandermonde`, threshold positivity (`d = n - 1`, Property VI),
  subcritical vanishing and exact rank `d + 1` (`d < n - 1`, Property VII), and odd-`d` Pfaffian
  positivity (Property III).
- `Papers/arxiv-2608.28274/Apolarity.lean` — `Lemma 2.2` (`lem:apolar-identities`), `Lemma 2.3`
  (`lem:pure-power-independence`), `Example 2.1` (`ex:tau-length`), homogenization of `x^2 - 1`
  in degree `3` via `Polynomial.homogenize`, and `Remark 2.5` (`rem:multiplicity`).
- `Papers/arxiv-2608.28274/ProjectiveFactors.lean` — factorization characterization and `GL₂(ℝ)`
  invariance of `\tau(F)` via `MvPolynomial.linearSubst`, and projective Rolle's inequality
  `realFactorCount_le_dirDerivX_succ`.
- `Papers/arxiv-2608.28274/SylvesterReznick.lean` — `twistedSign`, `cyclicSignVar`, Reznick's
  cyclic sign-variation bound `\tau(F) \le \sigma_d(c)`, `sylvester_reznick` (`Theorem 2.4`),
  and `counterexample_thm_reznick_neg_sq`.
- `Papers/arxiv-2608.28274/OddBranch.lean` — linear factor extraction, odd-degree real roots,
  worked example `X^3 + Y^3`, and `prop_odd_nonsingular` (`Proposition 3.1`).
- `Papers/arxiv-2608.28274/EvenSign.lean` — path-connectedness of `StrictMono` tuples,
  asymptotic Cauchy–Binet sign on geometric nodes `i ↦ R^i`, and even-exponent sign bridge.
- `Papers/arxiv-2608.28274/EvenBranch.lean` — unconditional proof of `even_nonsingular` for
  `n ≥ 2` and even `d ≥ n`.
- `Papers/arxiv-2608.28274/Main.lean` — `colombo_det_ne_zero` (`Theorem 1.1`),
  `colombo_rank_formula` (`Corollary 1.2`), `colombo_det_sign` (`Proposition 4.1`), and concrete
  `n = 2`, `n = 4`, and cubic non-vacuity checks.

## Key Theorem Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Eq. (1.1) (`eq:colombo-system`), Eq. (1.2) (`eq:Ad-definition`), `d = 0` | `colombo_system_iff`, `diffPowerMatrix`, `diffPowerMatrix_zero` |
| Colombo Property II, III, VI, VII | `diffPowerMatrix_transpose`, `det_diffPowerMatrix_nonneg_of_even_of_odd`, `det_diffPowerMatrix_pred_pos`, `det_diffPowerMatrix_eq_zero_of_lt`, `rank_diffPowerMatrix_of_le` |
| `Theorem 1.1` (`thm:main`) | `colombo_det_ne_zero` |
| `Corollary 1.2` (`cor:rank-formula`) | `colombo_rank_formula` |
| `Example 2.1` (`ex:tau-length`), Eq. (2.5) (`eq:homogenization`, degree-3 homogenization) | `example_X_sq_sub_Y_sq`, `example_X_sq_add_Y_sq`, `example_homogenize_x_sq_sub_one` |
| `Lemma 2.2` (`lem:apolar-identities`) | `apolarPairing_affineLinearForm_pow`, `apolarPairing_affineLinearForm_pow_left` |
| `Lemma 2.3` (`lem:pure-power-independence`) | `linearIndependent_affineLinearForm_pow`, `linearIndependent_linearForm_pow` |
| `Theorem 2.4` (`thm:reznick`, sharp & counterexample) | `sylvester_reznick`, `counterexample_thm_reznick_neg_sq` |
| `Remark 2.5` (`rem:multiplicity`) | `remark_multiplicity_example` |
| `Proposition 3.1` (`prop:odd-nonsingular`), `X^3 + Y^3` | `prop_odd_nonsingular`, `example_X_cube_add_Y_cube` |
| `Proposition 4.1` (`prop:det-sign`), Eq. (4.1) (`eq:det-sign`, determinant sign formula) | `colombo_det_pos_of_odd`, `colombo_det_sign_even`, `colombo_det_sign` |

## Verification

Run from repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_28274'
lake exe axioms --module 'Papers.arxiv_2608_28274'
```

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source
`main.tex` (`arXiv:2608.28274v1`) and the Lean 4 formalization.

### 1. Theorem 2.4 (`thm:reznick`, `main.tex:389–395`): missing scalar factor in the exceptional locus

- **Compiled statement (`main.tex:390–395`, `arXiv:2608.28274v1`)**:
  > *Let $F \in \mathbb{R}[X, Y]_d$ be nonzero and not a $d$-th power of a real linear form. Then $\tau(F) \le L_{\mathbb{R}}(F)$.*
- **Statement discrepancy**:
  For even degrees $d$ (e.g. $d = 2$), a negative scalar multiple of a $d$-th power, such as
  $$F(X, Y) = -X^2 \in \mathbb{R}[X, Y]_2,$$
  is nonzero and cannot equal $L^2 = (\alpha X + \beta Y)^2$ for any real linear form $L$ (since
  $L(1, 0)^2 = \alpha^2 \ge 0 > -1 = F(1, 0)$). However, $-X^2$ factors over $\mathbb{R}$ as
  $-1 \cdot X \cdot X$, giving $\tau(-X^2) = 2$, whereas its representation $-1 \cdot X^2$ gives
  $L_{\mathbb{R}}(-X^2) = 1$, so $\tau(F) \le L_{\mathbb{R}}(F)$ fails as literally stated. The
  adjacent source proof note (`main.tex:397–405`) already points to Reznick (2013, Theorem 3.2),
  whose hypothesis applies to minimal representations of length $r \ge 2$ (equivalently, $F$ is
  not a scalar multiple $c L^d$ of a $d$-th power of a real linear form, i.e., $L_{\mathbb{R}}(F)
  \ge 2$).
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2608_28274.counterexample_thm_reznick_neg_sq` in
  `Papers/arxiv-2608.28274/SylvesterReznick.lean` proves for $F = -X^2$ that $F$ is homogeneous
  of degree $2$, $F \ne 0$, $\forall v \in \mathbb{R}^2,\; F \ne (\text{linearForm } v)^2$,
  `realFactorCount F = 2`, `realWaringLength F 2 = 1`, and `¬ (realFactorCount F ≤ realWaringLength F 2)`.
- **Sharp repair and downstream impact**:
  Replacing $F \ne L^d$ with the intended projective exclusion
  `∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ d`
  yields the sharp inequality formalized unconditionally in
  `Papers.arxiv_2608_28274.sylvester_reznick` (via the cyclic sign-variation bound
  `realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar`). Every downstream claim in the
  paper (`Proposition 3.1`, `Theorem 1.1`, `Corollary 1.2`, and `Proposition 4.1`) applies Theorem
  2.4 to a binary form $F$ with at least two nonproportional real linear factors, which therefore
  cannot equal $c L^d$, and all downstream proofs are carried through in full.

## Related formalizations

- **ttieli/Colombo1928 (Lean 4 formalization by Kun Li, Li Tie, Peng Wang, and Zihan Liu)** ([https://github.com/ttieli/Colombo1928](https://github.com/ttieli/Colombo1928)) — Authors' original Lean 4 formalization accompanying arXiv:2608.28274 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.

# On the Natural Density of Monic Integer Polynomials with Roots in a Fixed Number Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Amirali Fatehizadeh
- **Source:** `arXiv:2605.21513v1` ([https://arxiv.org/abs/2605.21513](https://arxiv.org/abs/2605.21513))
- **Namespace:** `Papers.arxiv_2605_21513`
- **Umbrella Module:** `Papers/arxiv-2605.21513.lean`

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2605.21513v1`. For a fixed
number field $K$ and an integer $n \ge 2$, let $\mathcal{P}_n$ denote the set of monic integer
polynomials of degree $n$, identified with $\mathbb{Z}^n$ via the non-leading coefficient vector
$(a_0, a_1, \dots, a_{n-1})$ of $P(x) = x^n + a_{n-1}x^{n-1} + \cdots + a_0$. In the finite box
$\mathcal{B}_n(H) = \{P \in \mathcal{P}_n : \max_{0 \le i < n} |a_i| \le H\}$ of cardinality
$(2H + 1)^n$, let $M_K(H)$ denote the subset of polynomials having at least one root in $K$.
Splitting $M_K(H) = \mathrm{red}_n(H) \sqcup \mathrm{irr}_n(H)$ into reducible and irreducible
polynomials over $\mathbb{Q}$, the formalization establishes:

1. **Reducible bound (Section 3, Remark 3.2, Corollaries 4.1–4.2):** By Gauss's Lemma and the
   Landau-Mignotte coefficient inequality (Lemma 2.1), every $P \in \mathrm{red}_n(H)$ factors in
   $\mathbb{Z}[X]$ as $P(x) = m_\alpha(x) Q(x)$ with $1 \le d = \deg m_\alpha \le \min(n-1, [K:\mathbb{Q}])$
   and $H(m_\alpha) H(Q) \le C_n H$ where $C_n = 2^n \sqrt{n+1}$. Summing over dyadic height intervals
   yields the explicit finite-height bound (Corollary 4.2) and the asymptotics
   $\#\mathrm{red}_2(H) = O(H \log H)$ and $\#\mathrm{red}_n(H) = O(H^{n-1})$ for $n > 2$. A minor
   discrepancy in the final remark of Section 3 (Remark 3.2, `main.tex:250`) concerning $D < n - 1$
   is resolved via an explicit counterexample on $K = \mathbb{Q}(i)$, $n = 4$ and an adjusted formulation in
   `## Formalization Notes`.
2. **Irreducible bound (Section 3, Corollary 4.3):** Every $P \in \mathrm{irr}_n(H)$ is the minimal
   polynomial $m_\alpha$ of a root $\alpha \in \mathcal{O}_F$ generating one of the finitely many
   intermediate subfields $F \subseteq K$ of degree $[F : \mathbb{Q}] = n$. Since
   $|N_{F/\mathbb{Q}}(\alpha)| = |P(0)| \le H$, the principal ideal $(\alpha)\mathcal{O}_F$ has
   absolute norm at most $H$, while Cauchy's root bound $|\sigma(\alpha)| \le 1 + H \le 2H$ traps
   the logarithmic embedding of any unit factor inside the convex bounded region
   $S_H(F) = \bigl(2 n^2 \log(2H)\bigr) \cdot \mathcal{B}_F$ of volume
   $(2 n^2 \log(2H))^{r_1 + r_2 - 1} \mathrm{Vol}(\mathcal{B}_F)$ in the Dirichlet logarithmic
   unit space. Combining Weber-Landau ideal counting with Dirichlet unit-lattice counting yields the
   explicit finite-height bound (Corollary 4.3) and $\#\mathrm{irr}_n(H) = O(H (\log H)^{n-1})$.
3. **Zero natural density and convergence rate (Theorem 3.1, Corollary 4.1):** Dividing by
   $\#\mathcal{B}_n(H) = (2H+1)^n$ yields $\#M_K(H)/\#\mathcal{B}_2(H) = O(H^{-1} \log H)$ for
   $n = 2$ and $\#M_K(H)/\#\mathcal{B}_n(H) = O(H^{-1})$ for $n > 2$, and hence the natural density
   of monic integer polynomials of degree $n$ with a root in $K$ exists and equals $0$.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2605.21513/Defs.lean` | Parameter spaces (`monicIntPolys`, `coeffVec`, `ofCoeffVec`, `coeffVecSupNorm`, `paramBox`, `ncard_paramBox`), natural density functionals (`densityRatio`, `upperNaturalDensity`, `lowerNaturalDensity`, `HasNaturalDensity`), partition of target polynomials (`polysWithRootIn`, `targetPolys`, `redPolys`, `irrPolys`, `ncard_targetPolys_eq_add`), and finite degree-$n$ subfields (`subfieldsOfDeg`, `finite_subfieldsOfDeg`). |
| `Papers/arxiv-2605.21513/Preliminaries.lean` | Root integrality and Gauss's Lemma factorization in $\mathbb{Z}[X]$ (`isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero`, `exists_minpoly_factorization_of_mem_polysWithRootIn`, `exists_minpoly_factorization_of_mem_redPolys`), Mahler measure inequalities, **Lemma 2.1 (`lem:landau`)** (`landauMignotteConst`, `landau_mignotte_bound`), Dedekind zeta residue formula and Weber-Landau ideal counting (`idealCountLE`, `dedekindZeta_residue_formula`, `isBigO_idealCountLE_sub_dedekindZeta_residue`, `exists_idealCountLE_le_add_rpow`), and Cauchy conjugate-root bounds (`norm_embedding_le_of_mem_paramBox`, `inv_two_mul_pow_le_place_and_place_le`, `neg_sub_one_mul_log_le_log_place_and_le`). |
| `Papers/arxiv-2605.21513/ReducibleExplicit.lean` | Factorization counting for reducible polynomials (`redExplicitTerm`, `redDegreeSum`, `redExplicitBound`) and **Corollary 4.2** (`ncard_redPolys_le_explicit`). |
| `Papers/arxiv-2605.21513/ReducibleBounds.lean` | Three-case exponent analysis ($p < -1$, $p = -1$, $p > -1$), reducible asymptotics (`isBigO_ncard_redPolys_two`, `isBigO_ncard_redPolys_of_two_lt`), and **Remark 3.2** (`max_deg_sub_le_pred`, `max_deg_sub_eq_pred_of_eq_one`, `isBigO_redDegreeSum_of_two_mul_lt`). |
| `Papers/arxiv-2605.21513/IrreducibleBounds.lean` | Cauchy logarithmic box and volume (`cauchyLogBox`, `cauchyLogBoxVol`, `cauchyLogBoxVol_eq`, `torsionOrder_div_regulator_mul_cauchyLogBoxVol`, `mulHeight₁_unit_le_exp_of_roots_in_paramBox`), subfield decomposition (`irrPolysInSubfield`, `irrPolys_subset_biUnion_subfieldsOfDeg`), **Corollary 4.3** (`exists_ncard_irrPolys_le_explicit`), and irreducible asymptotic (`isBigO_ncard_irrPolys`). |
| `Papers/arxiv-2605.21513/MainResults.lean` | **Corollary 4.1** (`isLittleO_ncard_irrPolys_of_two_lt`, `isBigO_densityRatio_two`, `isBigO_densityRatio_of_two_lt`), **Theorem 3.1 (`thm:main`)** (`tendsto_densityRatio_polysWithRootIn_zero`, `upperNaturalDensity_polysWithRootIn_eq_zero`, `hasNaturalDensity_polysWithRootIn_zero`), joint non-vacuity witnesses (`main_theorems_rat_witness`, `main_theorems_quadratic_witness`), and the Remark 3.2 counterexample (`remark_three_two_counterexample`). |
| `Papers/arxiv-2605.21513.lean` | Top-level umbrella re-exporting all modules above. |

## Paper-to-Lean Fidelity Table

| Paper reference | Paper item | Lean declaration(s) | File | Kind | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2, p. 3, ll. 100–108 | Parameter space $\mathcal{P}_n \cong \mathbb{Z}^n$, coefficient supremum norm $\|(a_0,\dots,a_{n-1})\|_\infty$, finite box $\mathcal{B}_n(H)$ of size $(2H+1)^n$ | `monicIntPolys`, `coeffVec`, `ofCoeffVec`, `coeffVecSupNorm`, `paramBox`, `ncard_paramBox` | `Defs.lean` | def + theorem | Formalized | Proven via explicit equivalence `paramBox ≃ ([-H, H] \cap \mathbb{Z})^n`. |
| Section 2, p. 3, ll. 108–112 | Finite-box density ratio, upper density $\overline{d}(S)$, lower density $\underline{d}(S)$, natural density $d(S)$, and subadditivity $\overline{d}(S \cup T) \le \overline{d}(S) + \overline{d}(T)$ | `densityRatio`, `upperNaturalDensity`, `lowerNaturalDensity`, `HasNaturalDensity`, `upperNaturalDensity_union_le`, `hasNaturalDensity_zero_of_upperNaturalDensity_eq_zero` | `Defs.lean` | def + theorem | Formalized | Formulated on `Filter.limsup`/`Filter.liminf`/`Filter.Tendsto`. |
| Section 2, p. 3 & Section 3, p. 5, ll. 186–192 | Target set $M_K(H)$ and partition $M_K(H) = \mathrm{red}_n(H) \sqcup \mathrm{irr}_n(H)$ | `polysWithRootIn`, `targetPolys`, `redPolys`, `irrPolys`, `targetPolys_eq_redPolys_union_irrPolys`, `disjoint_redPolys_irrPolys`, `ncard_targetPolys_eq_add` | `Defs.lean` | def + theorem | Formalized | Disjoint union and cardinality identity proven unconditionally. |
| Section 2, p. 3, ll. 114–115 | Integrality of roots ($\alpha \in \mathcal{O}_K$) and Gauss's Lemma factorization $P(x) = m_\alpha(x) Q(x)$ in $\mathbb{Z}[X]$ | `isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero`, `exists_minpoly_factorization_of_mem_polysWithRootIn`, `exists_minpoly_factorization_of_mem_redPolys` | `Preliminaries.lean` | theorem | Formalized | Uses `minpoly.isIntegrallyClosed_eq_field_fractions'` and `minpoly.isIntegrallyClosed_dvd`. |
| Section 2, p. 3, l. 118 | Mahler measure inequalities $H(P) 2^{-n} \le M(P) \le H(P)\sqrt{n+1}$ | `intMahlerMeasure`, `supNorm_div_two_pow_le_intMahlerMeasure`, `supNorm_le_two_pow_mul_intMahlerMeasure`, `intMahlerMeasure_le_supNorm_mul_sqrt` | `Preliminaries.lean` | def + theorem | Formalized | Built on `Polynomial.mahlerMeasure` and `Polynomial.supNorm`. |
| Section 2, Lemma 2.1 (`lem:landau`), p. 3, ll. 122–128 | Landau-Mignotte coefficient bound $H(m) \cdot H(Q) \le C_n H(P)$ with $C_n = 2^n \sqrt{n+1}$ | `landauMignotteConst`, `landau_mignotte_bound` | `Preliminaries.lean` | def + theorem | Formalized | Follows the paper's multiplicativity proof $M(P) = M(m) M(Q)$ (generalized to all degrees `n : ℕ`). |
| Section 2, p. 4, ll. 132–145 | Dedekind zeta residue / class number formula $\kappa_K = \lim_{s \to 1^+} (s-1)\zeta_K(s) = \frac{2^{r_1}(2\pi)^{r_2} h_K R_K}{w_K \sqrt{|D_K|}}$ and Weber-Landau ideal counting $I_K(X) = \kappa_K X + O(X^{1 - 1/[K:\mathbb{Q}]})$ | `idealCountLE`, `dedekindZeta_residue_formula`, `isBigO_idealCountLE_sub_dedekindZeta_residue`, `exists_idealCountLE_le_add_rpow` | `Preliminaries.lean` | def + theorem | Formalized | Instantiates `NumberField.dedekindZeta_residue` and `TauCeti.GlobalNumberFields.isBigO_rayClassIdealCountingFunction_sub` at modulus $\mathfrak{m} = \top$. |
| Section 2, p. 4, ll. 158–172 | Cauchy root bound $|\sigma(\alpha)| \le 1 + H \le 2H$, conjugate product bound $(2H)^{-(n-1)} \le |\sigma(\alpha)| \le 2H$, and logarithmic interval $[-(n-1)\log(2H), \log(2H)]$ | `norm_embedding_le_of_mem_paramBox`, `place_le_of_mem_paramBox`, `inv_two_mul_pow_le_place_and_place_le`, `neg_sub_one_mul_log_le_log_place_and_le` | `Preliminaries.lean` | theorem | Formalized | Proven across all infinite places $w \in \mathrm{InfinitePlace}\,F$ using $\prod_w w(\alpha)^{n_w} = |N_{F/\mathbb{Q}}(\alpha)| \ge 1$. |
| Section 3, Remark 3.2, p. 6, ll. 248–250 | $\max_{1 \le d \le n-1}(n - d)$ is attained at $d = 1$ with value $n - 1$; degree-$D$ summand order $O(H^{n-D})$ vs unquantified $D < n - 1$ claim | `max_deg_sub_le_pred`, `max_deg_sub_eq_pred_of_eq_one`, `isBigO_redDegreeSum_of_two_mul_lt`, `remark_three_two_counterexample` | `ReducibleBounds.lean`, `MainResults.lean` | theorem | Repaired (`## Formalization Notes`) | Unquantified $O(H^{n-D})$ remark refuted on $K = \mathbb{Q}(i)$, $n = 4$ (`remark_three_two_counterexample`); adjusted formulation proved for `redDegreeSum n H D` under $2D < n$. |
| Section 3, Theorem 3.1 (`thm:main`), pp. 5–6, ll. 181–246 | For any fixed number field $K$ and integer $n \ge 2$, the natural density of monic integer polynomials of degree $n$ with at least one root in $K$ is $0$; reducible and irreducible bounds | `isBigO_ncard_redPolys_two`, `isBigO_ncard_redPolys_of_two_lt`, `isBigO_ncard_irrPolys`, `tendsto_densityRatio_polysWithRootIn_zero`, `upperNaturalDensity_polysWithRootIn_eq_zero`, `hasNaturalDensity_polysWithRootIn_zero` | `ReducibleBounds.lean`, `IrreducibleBounds.lean`, `MainResults.lean` | theorem | Formalized | Unconditional over any `[Field K] [NumberField K]` and `2 ≤ n`. |
| Section 4, Corollary 4.1, p. 6, ll. 253–255 | $\#\mathrm{irr}_n(H) = o(\#\mathrm{red}_n(H))$ / $o(H^{n-1})$ for $n > 2$, and $\#M_K(H)/\#\mathcal{B}_n(H)$ vanishes at rate $O(H^{-1} \log H)$ for $n = 2$ and $O(H^{-1})$ for $n > 2$ | `isLittleO_ncard_irrPolys_of_two_lt`, `isBigO_densityRatio_two`, `isBigO_densityRatio_of_two_lt` | `MainResults.lean` | theorem | Formalized | Full three-part formalization of Corollary 4.1. |
| Section 4, Corollary 4.2, p. 6, ll. 257–264 | Explicit finite-height bound $\#\mathrm{red}_n(H) \le \sum_{d=1}^{\min(n-1,[K:\mathbb{Q}])} \sum_{k=1}^{C_n H} [(2k+1)^d - (2k-1)^d](2\lfloor C_n H/k\rfloor + 1)^{n-d}$ | `redExplicitTerm`, `redDegreeSum`, `redExplicitBound`, `ncard_redPolys_le_explicit` | `ReducibleExplicit.lean` | def + theorem | Formalized | Holds for every $H \ge 1$ and $n \ge 2$. |
| Section 4, Corollary 4.3, pp. 6–7, ll. 266–285 | Explicit finite-height bound $\#\mathrm{irr}_n(H) \le \sum_{F \in \mathrm{Sub}_n(K)} (\kappa_F H + C_{1,F} H^{1 - 1/n}) (\frac{w_F}{R_F} \mathrm{Vol}(S_H(F)) + C_{2,F})$ | `cauchyLogBox`, `cauchyLogBoxVol`, `cauchyLogBoxVol_eq`, `mulHeight₁_unit_le_exp_of_roots_in_paramBox`, `exists_ncard_irrPolys_le_explicit` | `IrreducibleBounds.lean` | def + theorem | Formalized | $S_H(F) = (2n^2 \log(2H)) \cdot \mathcal{B}_F$ in `dirichletUnitTheorem.logSpace F`, with $\mathrm{Vol}(S_H(F)) = (2n^2\log(2H))^{\mathrm{rank}(F)}\mathrm{Vol}(\mathcal{B}_F)$. |

## Non-Vacuity Verification

Two concrete joint witnesses in `Papers/arxiv-2605.21513/MainResults.lean` verify that the
hypotheses of Theorem 3.1 and Corollaries 4.1–4.3 are jointly inhabited on genuine number fields:

1. `Papers.arxiv_2605_21513.main_theorems_rat_witness` ($K = \mathbb{Q}$): verifies
   $(X^2 - 1 : \mathbb{Z}[X]) \in \mathrm{redPolys}\,\mathbb{Q}\,2\,1$,
   `0 < (targetPolys ℚ 2 1).ncard`, `irrPolys ℚ 2 1 = ∅`, Corollary 4.2, Theorem 3.1
   (`HasNaturalDensity 2 (polysWithRootIn ℚ 2) 0`, `HasNaturalDensity 3 (polysWithRootIn ℚ 3) 0`),
   and Corollary 4.1 rates $O(H^{-1} \log H)$ and $O(H^{-1})$.
2. `Papers.arxiv_2605_21513.main_theorems_quadratic_witness` ($K = \mathbb{Q}(i)$ via
   `ℚ⟮Complex.I⟯`): verifies `[K : ℚ] = 2`, `(subfieldsOfDeg K 2).Nonempty` (satisfying the
   hypotheses of Corollary 4.3 non-vacuously),
   $(X^2 + 1 : \mathbb{Z}[X]) \in \mathrm{irrPolys}\, K\, 2\, 1$ (`0 < (irrPolys K 2 1).ncard`),
   $(X^2 - 1 : \mathbb{Z}[X]) \in \mathrm{redPolys}\, K\, 2\, 1$ (`0 < (redPolys K 2 1).ncard`),
   Corollaries 4.2 and 4.3, Theorem 3.1 for $n = 2, 3$, and Corollary 4.1 rates simultaneously.

## Formalization Notes

**Title:** On the Natural Density of Monic Integer Polynomials with Roots in a Fixed Number Field
**Author:** Amirali Fatehizadeh
**Source version:** `arXiv:2605.21513v1`

### 1. Remark 3.2: Asymptotic Order of `#red_n(H)` When `D < n - 1` (`main.tex:250`)

- **Compiled source statement (`main.tex:250`, `arXiv:2605.21513v1`):**
  The final sentence of Remark 3.2 states: *"Furthermore, it should be noted that if the degree of
  the base field is smaller than the degree of the polynomial ($D < n-1$), our bound is markedly
  improved and becomes of the order $O(H^{n-D})$."*
- **Discrepancy:** For any number field $K$ of degree $D \ge 2$ and any polynomial degree $n$ with
  $D < n - 1$ (for instance $K = \mathbb{Q}(i)$, $D = 2$, $n = 4$), $\mathbb{Q}$ remains a
  subfield of $K$, so the rational-root summand $d = 1$ always appears in the sum over
  $1 \le d \le \min(n - 1, D)$. Consequently, both `#red_n(H)` and the explicit reducible bound of
  Corollary 4.2 grow at least at order $\Omega(H^{n-1})$ (specifically $\Omega(H^3)$ when
  $n = 4$), rather than $O(H^{n-D}) = O(H^2)$.
- **Formalized counterexample:** `Papers.arxiv_2605_21513.remark_three_two_counterexample`
  (`Papers/arxiv-2605.21513/MainResults.lean`) proves under standard Lean axioms that for
  $K = \mathbb{Q}(i)$ (`ℚ⟮Complex.I⟯`, $D = 2$) and $n = 4$ ($D < n - 1$), neither
  `(redPolys K 4 H).ncard` nor `redExplicitBound 4 2 H` is $O(H^{4 - 2})$.
- **Adjusted formulation:** Theorem 3.1 and Corollaries 4.1–4.3 are unaffected. The $O(H^{n-D})$ order
  holds for the individual degree-$D$ factor summand `redDegreeSum n H D` under the sharper
  condition $2D < n$ (`Papers.arxiv_2605_21513.isBigO_redDegreeSum_of_two_mul_lt` in
  `Papers/arxiv-2605.21513/ReducibleBounds.lean`), as well as for `#red_n(H)` when $D = 1$
  ($K = \mathbb{Q}$, $n > 2$, where $n - D = n - 1$).

## Source & Attribution

- **Title:** On the Natural Density of Monic Integer Polynomials with Roots in a Fixed Number Field
- **Author / Creator:** Amirali Fatehizadeh
- **Source:** [https://arxiv.org/abs/2605.21513](https://arxiv.org/abs/2605.21513) (`arXiv:2605.21513v1`)
- **Copyright Notice:** Copyright © 2026 Amirali Fatehizadeh.
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/);
  full legal code and Section 5 disclaimer of warranties and limitation of liability at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Modification Notice:** This directory and `Papers/arxiv-2605.21513.lean` contain an
  AI-generated Lean 4 formalization and accompanying documentation adapted from the original
  `arXiv:2605.21513v1` e-print. Mathematical definitions, lemmas, propositions, theorems,
  corollaries, and proofs have been translated into Lean 4 syntax on `Mathlib`, `TauCeti`, and
  `PaperLib` carriers.
- **Non-Endorsement Notice:** Nothing in this adaptation constitutes or implies permission to assert
  or imply that the original author endorses this formalization or any use of the adapted material.

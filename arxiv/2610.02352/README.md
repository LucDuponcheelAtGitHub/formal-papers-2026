# The Proportion of Polynomials over $\mathbb{F}_2$ with Positive Orthogonal Multiplicity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Entrypoint**: `Papers/arxiv-2610.02352.lean` (`namespace Papers.arxiv_2610_02352`)
- **Formalized Version**: `arXiv:2610.02352v1` (submitted `2026-10-01`, updated `2026-10-05`)

## Formalization Notes

All numbered theorems, propositions, and corollaries in `arXiv:2610.02352v1` (Theorems 1–3,
Proposition 5, and conditional Corollary 6) hold as stated. We record one boundary clarification
concerning the auxiliary criterion displayed in Section 4.

### 1. Linear-Place Divisibility Condition in Section 4, Equation (4) (`eq:crit`)

- **Location**: `main.tex`, Section 4 (`sec:num`,
  paragraph *The criterion*, Equation (4) `eq:crit`, lines 319–327 of `arXiv:2610.02352v1`).
- **Source statement**: Equation (4) writes
  $$m(f) > 0 \iff \psi_P(f) = 0 \quad \text{for every non-linear } P \mid f,$$
  noting that this equivalence was checked numerically *"for every squarefree $f$ of degree at
  most $14$, both for $f$ prime to $T(T+1)$ ($7\,276$ cases) and for $f$ divisible by $T$
  ($3\,641$ cases)"*.
- **Clarification**: Letting $c_0(d)$ denote the number of squarefree monic polynomials of
  degree $d$ coprime to $T(T+1)$, the count $3\,641 = \sum_{d=3}^{13} c_0(d)$ corresponds to
  squarefree monic polynomials $f$ of degree $4 \le d \le 14$ with $T \mid f$ and $(T + 1) \nmid f$.
  When **both** linear places divide $f$ (i.e., $T(T + 1) \mid f$), an additional local condition
  arises at $\{T, T + 1\}$, so Equation (4) as displayed without $T(T + 1) \nmid f$ does not hold on
  the divisible-by-$T(T+1)$ locus, even for squarefree monic $f$ of degree $d \le 14$:
  - **Degree $d = 2$ (`Papers.arxiv_2610_02352.counterexample_residueCriterion_deg_two` in
    `ResidueCriterion.lean`)**: $f = T(T + 1)$ is monic, squarefree, of degree $2 \le 14$, and
    divisible by $T$; it has no nonlinear irreducible divisors (so $\psi_P(f) = 0$ holds vacuously
    for every nonlinear $P \mid f$), whereas $m(T(T + 1)) = 0$ (consistent with $N(2) = 3$ in
    Table 1).
  - **Degree $d = 7 \in [4, 14]$ with a nonlinear irreducible divisor
    (`Papers.arxiv_2610_02352.counterexample_residueCriterion_deg_seven` in
    `ResidueCriterion.lean`)**: for the degree-$5$ monic irreducible
    $P_5 = T^5 + T^4 + T^3 + T^2 + 1$, the polynomial $f = T(T + 1) P_5$ is monic, squarefree, of
    degree $7 \le 14$, and divisible by $T$; its unique nonlinear monic irreducible divisor $P_5$
    satisfies $\psi_{P_5}(f) = 0$, whereas $m(f) = 0$.
- **Sharp formalized theorem**: Under the sharp hypothesis $T(T + 1) \nmid f$ (which includes all
  $7\,276$ squarefree polynomials of degree $4 \le d \le 14$ prime to $T(T+1)$ and all $3\,641$
  squarefree polynomials of degree $4 \le d \le 14$ divisible by $T$ and prime to $T + 1$), the
  equivalence $m(f) > 0 \iff \forall\text{ nonlinear } P \mid f,\ \psi_P(f) = 0$ holds
  **unconditionally** for every monic $f \in \mathbb{F}_2[T]$ of degree $d \ge 1$ and arbitrary
  prime-power multiplicities, proved under standard Lean axioms in
  `Papers.arxiv_2610_02352.orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd`
  (`ResidueCriterion.lean`). Note that Corollary 6 (`posOrthoProp_isEquivalent_of_conjecture` in
  `EulerProduct.lean`) follows directly from Conjecture 4 at $x = 1/2$ combined with Blackburn's
  dichotomy, and is unaffected by the $T(T + 1) \mid f$ locus (whose local density is already
  reflected in the prefactor $\frac{9}{2}\, 4^{-x}$ of $H(x)$).

## Source & Attribution

- **Title**: *The proportion of polynomials over F_2 with positive orthogonal multiplicity*
- **Author(s)**: David Niedbala Giraudin
- **Copyright**: Copyright © 2026 David Niedbala Giraudin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02352 (`arXiv:2610.02352`, `arXiv:2610.02352v1`, submitted `2026-10-01`, updated `2026-10-05`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations in `Papers/arxiv-2610.02352/` compile under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms:

- **Unconditionally proved results**:
  - Classical foundations over $\mathbb{A} = \mathbb{F}_2[T]$: Niederreiter's degree-slice sum
    identity $\sum_{\deg f = d} m(f) = 2^d$ (`eq:sum`) and Blackburn's dichotomy
    $m(f) \in \{0, 2^{\omega_0(f)}\}$ (`eq:bl`).
  - **Theorem 1 (`thm:A`)**: exact word-sum identity
    $p(d) = 2^{-d} \sum_{w \in \{T, T+1\}^d} 2^{-\omega_0(K(w))}$ for all $d \ge 1$.
  - **Equation (3) (`eq:psi1`) & Theorem 2 (`thm:B`, Reciprocity)**: exact
    algebraic residue $\mathrm{Res}_P(\omega_f) \in \mathbb{F}_P$ of
    $\omega_f = dT / (T(T+1)f)$ at every monic irreducible $P \in \mathbb{F}_2[T]$, trace invariant
    $\psi_P(f) \in \mathbb{F}_2$, simple-pole trace formula, and reciprocity
    $\sum_{P \mid f} \psi_P(f) = 0$ for monic $f$ coprime to $T(T+1)$.
  - **Remark 3 & Section 4 Residue Criterion (`eq:crit`)**: unconditional proof that
    $m(f) > 0 \iff \forall\text{ nonlinear } P \mid f,\ \psi_P(f) = 0$ whenever $T(T+1) \nmid f$
    (covering all polynomials prime to $T(T+1)$ and all polynomials divisible by exactly one of
    $T, T+1$, without requiring squarefreeness), together with unconditional proofs of the
    theorems of Mesirov–Sweet ($m(P) = 2$) and Lauder ($m(P^e) = 2$) for nonlinear irreducibles
    $P$, and explicit squarefree counterexamples when $T(T+1) \mid f$ (see `## Formalization Notes`).
  - **Theorem 3 (`thm:C`, Local distribution)**: exact counts and proportions
    $(Q - 2)/(2(Q - 1))$ ($e = 1$, $n \ge j$) and $1/2$ ($e \ge 2$, $n \ge ej$) for
    $\psi_P(P^e h) = 0$, plus the sharpness witness showing that $n \ge ej$ cannot be weakened.
  - **Euler Product Convergence & Proposition 5 (`prop:H1`)**: absolute convergence of
    the Euler product defining $H(x)$ for $x > -4$, function-field zeta evaluation
    $\zeta_{\mathbb{A}}(2) = 2$, exact normalization $H(1) = 1$, and unconditional verification of
    Conjecture 4 at $x = 1$.
- **Conditional result & open conjecture**:
  - **Conjecture 4 (`conj`)** is formulated as the predicate
    `OrthogonalMomentConjecture : Prop` (`∀ x > 0, OrthogonalMomentConjectureAt x`).
  - **Corollary 6 (`cor`)** ($p(d) \sim L\, d^{-1/2}$ and $p(d) \to 0$) is proved under
    standard Lean axioms conditionally on an explicit `(hconj : OrthogonalMomentConjecture)`
    hypothesis, matching `"Granting Conjecture 4"` (Section 4's scope paragraph also mentions
    Equation (4) (`eq:crit`), which is not mathematically required given Equation (2) and Conjecture 4 and
    is itself proved unconditionally on $T(T+1) \nmid f$).
- **Computational tables & ancillary scripts (Sections 4–5)**:
  - Initial exact counts $N(1) = 2, N(2) = 3, N(3) = 6, N(4) = 9$ from Table 1 (`tab`) are
    verified in Lean; exhaustive bit-array enumerations up to $d = 33$, finite-degree ratio checks,
    12-digit floating-point evaluation of $L = 1.2116120743\ldots$, and the external `anc/count.c`
    and `anc/verify.py` scripts in Sections 4–5 are numerical/computational evidence outside the
    theorem statements.

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.02352/Basic.lean` | §1–§3 carriers & polynomial helpers | `F2Poly`, `F2RatFunc`, `ResidueFieldPoly`, `derivative_ne_zero_of_irreducible`, `not_dvd_iff_isUnit_quot_mk_pow` |
| `Papers/arxiv-2610.02352/UnitDegWords.lean` | §1 continued fractions & continuants | `IsUnitDegWord`, `unitDegWords`, `AllEuclidPQsDegOne`, `hasAllDegOnePartialQuotients_iff_euclid`, `hasAllDegOnePartialQuotients_iff_convs` |
| `Papers/arxiv-2610.02352/OrthoMultiplicity.lean` | §1 $m(f)$, $\omega_0(f)$, Eq. (1) (`eq:sum`) | `orthoMultiplicity`, `omega0`, `orthoMultiplicity_eq_card_unitDegWords`, `sum_orthoMultiplicity_monicPolysOfNatDegree` |
| `Papers/arxiv-2610.02352/OrthoFunctionals.lean` | §1 orthogonal functionals for Eq. (2) | `QuotF2`, `DualF2`, `IsOrthoFunctional`, `orthoPolySeq`, `orthoMultiplicity_eq_natCard_isOrthoFunctional` |
| `Papers/arxiv-2610.02352/BlackburnDichotomy.lean` | §1 Eq. (2) (`eq:bl`), Theorem 1 (`thm:A`), Table 1 | `orthoMultiplicity_mem_zero_or_two_pow_omega0`, `posOrthoCount`, `posOrthoProp`, `posOrthoProp_eq_sum_unitDegWords`, `posOrthoCount_one`..`posOrthoCount_four` |
| `Papers/arxiv-2610.02352/ResidueInvariant.lean` | §1–§2 $\omega_f$, $\mathrm{Res}_P(\omega_f)$, $\psi_P(f)$, Eq. (3) (`eq:psi1`) | `omegaDiff`, `adjoinRootEquivQuotient`, `resFieldEquiv`, `p1Uniformizer`, `resAtPrime`, `psiPrime`, `resAtPrime_X`, `resAtPrime_X_add_one`, `psiPrime_of_exact_dvd`, `psiPrime_eq_coeff_of_rem_mod_pow` |
| `Papers/arxiv-2610.02352/Reciprocity.lean` | §1–§2 Theorem 2 (`thm:B`) via residue theorem & Remark 3 | `sum_psiPrime_dvd_eq_zero`, `psiPrime_prime_pow_eq_zero`, `psiPrime_X_of_isCoprime`, `psiPrime_X_add_one_of_isCoprime` |
| `Papers/arxiv-2610.02352/ResidueCriterion.lean` | §2 Remark 3 & §4 Eq. (4) (`eq:crit`) | `ResidueCriterion`, `orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd`, `orthoMultiplicity_irreducible`, `orthoMultiplicity_prime_pow`, `counterexample_residueCriterion_deg_two`, `counterexample_residueCriterion_deg_seven` |
| `Papers/arxiv-2610.02352/LocalUniformity.lean` | §3 residue uniformity & trace fibers | `monicCongrClass`, `admissiblePolys`, `card_monicCongrClass`, `card_admissiblePolys_prime_pow`, `card_trace_eq_fiber` |
| `Papers/arxiv-2610.02352/LocalDistribution.lean` | §1 & §3–§4 Theorem 3 (`thm:C`) & sharpness | `psiZeroPolys`, `card_psiZeroPolys_simple`, `prop_psiZeroPolys_simple`, `card_psiZeroPolys_higher`, `prop_psiZeroPolys_higher`, `not_half_psiZeroPolys_below_threshold` |
| `Papers/arxiv-2610.02352/EulerProduct.lean` | §1 $H(x)$, Conjecture 4, Prop. 5, Corollary 6 | `eulerFactor`, `momentConstantH`, `summable_abs_log_eulerFactor`, `momentConstantH_one`, `OrthogonalMomentConjecture`, `orthogonalMomentConjectureAt_one`, `blackburnConstantL`, `posOrthoProp_isEquivalent_of_conjecture` |

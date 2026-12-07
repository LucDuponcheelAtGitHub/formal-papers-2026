# Formalization of *Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings* (`arXiv:2608.09136v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement and proof discrepancies identified while
formalizing A. Telveenus, *Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings*
(`arXiv:2608.09136v2`, `T-quaternions.tex`). Each item cites the
exact compiled LaTeX location, explains the discrepancy, and points to the compiling Lean 4
counterexample and sharp amended statement in `Papers/arxiv_2608_09136/`.

---

### 1. Scalar Parameter $a$ vs. $w$ in the $2 \times 2$ Pure-Unit Power Matrix

- **Compiled source location (`arXiv:2608.09136v2`)**: `T-quaternions.tex`, Section 2, Theorem 3,
  lines 77–81:
  $$\begin{pmatrix} q_n \\ q_n' \end{pmatrix} = \begin{pmatrix} a & -1 \\ 1 & a \end{pmatrix}^{n-1} \begin{pmatrix} a \\ 1 \end{pmatrix}.$$
- **Note**: Theorem 3 writes $q = w + x i + y j + z k = w + u \in \mathcal{H}_{\mathbf{R}}$
  with $\|u\| = 1$, and then uses an unbound parameter $a$ in place of the scalar part $w$ inside
  the $2 \times 2$ transition matrix and initial vector. The identity holds universally once $a$
  is replaced by $w = q.\mathrm{re}$.
- **Lean counterexample (`QuaternionRings.lean`)**:
  `TQuaternion.exists_ne_pow_pureUnitPowMatrix_of_unbound_scalar` exhibits $q = i \in \mathbb{H}[\mathbb{Z}]$
  (satisfying $\|q.\mathrm{im}\| = 1$ and $q.\mathrm{re} = 0$) at $a = 1$ and $n = 1$, where the
  formula evaluated with $a = 1$ yields $1 + i \neq i = q^1$.
- **Amended statement (`QuaternionRings.lean`)**:
  `TQuaternion.pow_eq_pureUnitPowMatrix_mulVec` proves the identity for every commutative ring
  $R$, every $q \in \mathbb{H}[R]$ with $\mathrm{normSq}(q.\mathrm{im}) = 1$, and every $n > 0$ using
  `TQuaternion.pureUnitPowMatrix q.re` and initial vector `![q.re, 1]`.

---

### 2. Integral Domains of Characteristic $2$ in the Quaternion Commutativity Criterion

- **Compiled source location (`arXiv:2608.09136v2`)**: `T-quaternions.tex`, Section 2,
  Proposition 6, lines 128–130.
- **Note**: Proposition 6 asserts that if $\mathbf{R}$ is an integral domain or
  $2 \in U(\mathbf{R})$, then two quaternions $P, Q \in \mathcal{H}_{\mathbf{R}}$ commute if
  and only if $y_1 z_2 = z_1 y_2$, $z_1 x_2 = x_1 z_2$, and $x_1 y_2 = y_1 x_2$. In fact,
  $PQ - QP = 2\bigl((y_1 z_2 - z_1 y_2)i + (z_1 x_2 - x_1 z_2)j + (x_1 y_2 - y_1 x_2)k\bigr)$.
  Whenever $\mathbf{R}$ is an integral domain of characteristic $2$ (so $2 = 0$ in $\mathbf{R}$),
  $\mathcal{H}_{\mathbf{R}}$ is commutative, so $PQ = QP$ always holds even when the cross-product
  determinants are nonzero.
- **Lean counterexample (`QuaternionRings.lean`)**:
  `TQuaternion.commute_and_im_cross_ne_zmod_two` exhibits the field (hence integral domain)
  $\mathbb{Z}_2$ and basis elements $P = i, Q = j \in \mathbb{H}[\mathbb{Z}_2]$ satisfying
  $P Q = Q P$ while $x_1 y_2 = 1 \neq 0 = y_1 x_2$.
- **Amended statement (`QuaternionRings.lean`)**:
  `TQuaternion.mul_eq_mul_iff_im_cross_eq_of_isLeftRegular_two` establishes the equivalence whenever
  $2$ is left-regular in $R$, and `TQuaternion.mul_eq_mul_iff_im_cross_eq` states the sharp repaired
  paper hypothesis `(IsDomain R ∧ (2 : R) ≠ 0) ∨ IsUnit (2 : R)`.

---

### 3. Split-Prime Unit Count at $n = 2, 3$ in Theorem 8

- **Compiled source location (`arXiv:2608.09136v2`)**: `T-quaternions.tex`, Section 2,
  Theorem 8, lines 136–142.
- **Note**: The field characterization in Theorem 8 explicitly assumes $n > 3$,
  whereas the second branch of the unit-count formula writes
  $|U(\mathcal{S}_{\mathbb{Z}_n})| = (n - 1)^2$ *"if $n$ is a prime and $(n - 3)$ has square roots
  in $\mathbb{Z}_n$"* without repeating $n > 3$. At $n = 2$, $2 - 3 \equiv 1 = 1^2 \pmod 2$ is a
  square in $\mathbb{Z}_2$, yet $|U(\mathcal{S}_{\mathbb{Z}_2})| = 2 \neq (2 - 1)^2 = 1$. At
  $n = 3$, $3 - 3 \equiv 0 = 0^2 \pmod 3$ is a square in $\mathbb{Z}_3$, yet
  $|U(\mathcal{S}_{\mathbb{Z}_3})| = 6 \neq (3 - 1)^2 = 4$.
- **Lean counterexamples (`QuaternionRings.lean`)**:
  `TQuaternion.isSquare_and_natCard_units_ne_pred_sq_two` and
  `TQuaternion.isSquare_and_natCard_units_ne_pred_sq_three`.
- **Amended statements (`QuaternionRings.lean`)**:
  `TQuaternion.natCard_units_zmod_two` ($= 2$),
  `TQuaternion.natCard_units_zmod_three` ($= 6$), and
  `TQuaternion.natCard_units_zmod_prime_of_isSquare` (assuming $3 < n$ together with
  `n.Prime` and `IsSquare ((n : ZMod n) - 3)`).

---

### 4. Constant-Term Factor in Linear Complete Permutation Polynomial Counts over $\mathcal{S}_{\mathbb{Z}_{3^t}}$ and $\mathcal{S}_{\mathbb{Z}_{p^e}}$

- **Compiled source location (`arXiv:2608.09136v2`)**: `T-quaternions.tex`, Section 4,
  Proposition 18 (lines 219–224), Conjecture 19 (lines 227–229), and Remark 2 (lines 230–248).
- **Note**: For a linear polynomial $f(X) = AX + B \in \mathcal{S}_{\mathbb{Z}_n}[X]$, both
  $f$ and $f + X = (A + 1)X + B$ are permutation polynomials if and only if $A$ is a twin unit
  ($A, A + 1 \in U(\mathcal{S}_{\mathbb{Z}_n})$), while the constant term $B \in \mathcal{S}_{\mathbb{Z}_n}$
  ranges freely over all $n^2$ elements (as proved for general linear permutation polynomials in
  lines 208–212). Proposition 18 counts only the $3^{2t-1}$ twin units $(w, a)$ (equivalently,
  homogeneous linear complete permutation polynomials $AX$ with $B = 0$), omitting the $n^2 = 3^{2t}$
  choices of $B$; the full count of all linear complete permutation polynomials $AX + B$ is
  $3^{4t - 1}$. Likewise, Conjecture 19 and Remark 2 assert proportionality to $p^{2e-2}$ with prime
  constants $C_p \in \{23, 25, 119, \dots\}$ (which equal the number of twin units over
  $\mathcal{S}_{\mathbb{Z}_p}$); including the free constant term $B$ multiplies the count by
  $n^2 = p^{2e}$, so twin units (and homogeneous linear complete permutation polynomials) equal
  $C_p \cdot p^{2e - 2}$ while all affine linear complete permutation polynomials equal
  $C_p \cdot p^{4e - 2}$.
- **Lean counterexamples (`TQuaternionLinearPerm.lean`)**:
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_three_eq_and_ne`
  (showing `27 ≠ 3^(2*1 - 1)` at $t = 1$) and
  `TQuaternion.natCard_linear_isCompletePermutation_zmod_five_and_twentyFive`
  (showing `575` at $n = 5$ and `359375 = 575 * 5^4 ≠ 575 * 5^2` at $n = 25$).
- **Amended statements (`TQuaternionLinearPerm.lean`)**:
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_three_pow` ($= 3^{2t-1}$),
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_three_pow` ($= 3^{2t-1}$),
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_three_pow` ($= 3^{4t-1}$),
  `TQuaternion.natCard_twinUnits_tQuaternion_zmod_prime_pow`
  ($= \mathrm{twinUnitConst}(p) \cdot p^{2e-2}$),
  `TQuaternion.natCard_homog_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`
  ($= \mathrm{twinUnitConst}(p) \cdot p^{2e-2}$), and
  `TQuaternion.natCard_linear_isCompletePermutation_tQuaternion_zmod_prime_pow`
  ($= \mathrm{twinUnitConst}(p) \cdot p^{4e-2}$).

---

### 5. Quadratic Permutation Polynomials over $\mathcal{S}_{\mathbb{Z}_2}$ and $\mathcal{S}_{\mathbb{Z}_n}$ ($n > 2$)

- **Compiled source location (`arXiv:2608.09136v2`)**: `T-quaternions.tex`, Section 4,
  Proposition 20 (lines 251–258) and Proposition 21 (lines 259–265).
- **Note**:
  1. **Coordinate expansion and $\mathcal{S}_{\mathbb{Z}_2}$ counts (Proposition 20)**:
     For $X = (w, a)$, $A = (w_1, a_1)$, and $B = (w_2, a_2)$ in $\mathcal{S}_{\mathbb{Z}_n}$, the
     true evaluation is
     $$A X^2 + B X = \bigl(w_1(w^2 - 3a^2) - 6 a_1 w a + w_2 w - 3 a_2 a,\; a_1(w^2 - 3a^2) + 2 w_1 w a + a_2 w + w_2 a\bigr).$$
     Lines 257 and 263 omit the cross-terms $-6a_1wa - 3a_2a$ and $2w_1wa + w_2a$. Over
     $\mathcal{S}_{\mathbb{Z}_2}$, evaluating $AX^2 + BX$ at $X = (1, 1)$ gives
     $A(1, 1)^2 + B(1, 1) = A(0, 0) + B(1, 1) = B(1, 1)$ rather than $A + B$, and evaluating at
     $X = (1, 0)$ gives $A + B$. Consequently, the two polynomials exhibited on line 257—namely
     $(1, 0) X^2 + (1, 1) X$ and $(1, 0) X^2 + (0, 1) X$—are not permutation polynomials at all
     (since $(1, 1)^2 = (0, 0)$ and $(0, 1)^2 = (1, 0)$ in $\mathcal{S}_{\mathbb{Z}_2}$, creating
     collisions with $X = (0, 0)$). Only the two homogeneous quadratic polynomials $(1, 1) X^2 + (1, 0) X$
     and $(1, 1) X^2 + (0, 1) X$ are permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$,
     yielding $2 \times 4 = 8$ quadratic permutation polynomials in total (not $24$), of which $0$
     are complete permutation polynomials (not $8$).
  2. **Nonexistence criterion for $n > 2$ (Proposition 21)**:
     The collision argument on line 264 relies on evaluating $X = (0, a)$ under the truncated
     formula lacking $w_2 a$ and $a_2 a$. Whenever $\mathcal{S}_{\mathbb{Z}_n}$ contains a nonzero
     square-zero nilpotent element $\eta$ (which occurs precisely when $n$ is not squarefree or
     $n$ is not coprime to $6$, i.e., $2 \mid n$, $3 \mid n$, or $p^2 \mid n$), the polynomial
     $\eta X^2 + X$ is a quadratic permutation polynomial with inverse $Y \mapsto Y - \eta Y^2$.
     For instance, $(0, 1) X^2 + X$ over $\mathcal{S}_{\mathbb{Z}_3}$ ($n = 3 > 2$), $(2, 0) X^2 + X$
     over $\mathcal{S}_{\mathbb{Z}_4}$ ($n = 4 > 2$), and $(5, 0) X^2 + X$ over
     $\mathcal{S}_{\mathbb{Z}_{25}}$ ($n = 25 > 2$, $\gcd(25, 6) = 1$) are all quadratic
     permutation polynomials. Conversely, when $n$ is squarefree and $\gcd(n, 6) = 1$,
     $\mathcal{S}_{\mathbb{Z}_n}$ factors as a product of fields $\mathbb{F}_p$ and $\mathbb{F}_{p^2}$
     ($p > 3$), none of which admit quadratic permutation polynomials.
- **Lean counterexamples (`TQuaternionLowDegPerm.lean`)**:
  `TQuaternion.not_isPermutation_paper_quad_one_zmod_two`,
  `TQuaternion.not_isPermutation_paper_quad_two_zmod_two`,
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_two_ne_24`,
  `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_three`,
  `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_four`, and
  `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_25`.
- **Amended statements (`TQuaternionLowDegPerm.lean`)**:
  `TQuaternion.eval_quadratic_homog_re`,
  `TQuaternion.eval_quadratic_homog_imDiag`,
  `TQuaternion.isHomogQuadraticPerm_tQuaternion_zmod_two_iff`,
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_two` ($= 8$),
  `TQuaternion.natCard_quadratic_isCompletePermutation_tQuaternion_zmod_two` ($= 0$),
  `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff` (establishing that
  $\mathcal{S}_{\mathbb{Z}_n}$ admits no quadratic permutation polynomials if and only if
  `Squarefree n ∧ Nat.Coprime n 6`), and
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_eq_zero` ($= 0$).

## Source & Attribution

- **Title**: *Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings*
- **Author**: A. Telveenus
- **Source**: https://arxiv.org/abs/2608.09136 (`arXiv:2608.09136v2`, submitted 2026-08-11)
- **Copyright**: Copyright © 2026 A. Telveenus, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of
  Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without
  warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2608_09136.lean` and
  `Papers/arxiv_2608_09136/*.lean`) together with `README.md` constitute an
  AI-generated mathematical formalization adapted from the `arXiv:2608.09136v2` LaTeX manuscript
  (`T-quaternions.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval,
  or sponsorship by the original author or licensors.

---

## Scope

Every declaration in `Papers.«arxiv_2608_09136»` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or
unproven conjecture hypotheses. In particular, the paper's two conjectures (Conjecture 9 on
$|U(\mathcal{S}_{\mathbb{Z}_{p^e}})|$ and Conjecture 19, the prime-power proportionality conjecture
for linear complete permutation polynomials over $\mathcal{S}_{\mathbb{Z}_{p^e}}$) and the
conditional factorization Theorem 10 are proved unconditionally.

- **Formalized mathematical content**:
  - **Sections 1–2 (Theorem 4, Proposition 6, Theorem 8–Theorem 10)**: Pure unit quaternion powers
    ($u^2 = -1, u^4 = 1$); norm-unit invertibility criterion and explicit inverses in $\mathbb{H}[R]$;
    opposite-orientation quaternion ring $\mathbb{H}[R]^{\mathrm{op}}$ and algebra isomorphism
    $\mathbb{H}[R] \simeq_R \mathbb{H}[R]^{\mathrm{op}}$; $2 \times 2$ matrix power formula for
    $w + u$ ($w = q.\mathrm{re}$, $\|u\| = 1$); finite-ring unit torsion and $4 \times 4$
    right-multiplication recurrence (Theorem 4); $|\mathbb{H}[\mathbb{Z}_{2^t}]^\times| = \varphi(2^{4t})$;
    quaternion commutator characterization (Proposition 6); construction of the commutative
    non-ideal T-quaternion subring $\mathcal{S}_R = \{w + a(i + j + k) \mid w, a \in R\} \subseteq \mathbb{H}[R]$
    with $R$-algebra equivalence $\mathcal{S}_R \simeq_R \mathrm{QuadraticAlgebra}(R, -3, 0)$; field
    criterion and prime-modulus unit counts (Theorem 8); unconditional proofs of the
    prime-power unit-reduction formula (Conjecture 9), multiplicative prime-factorization formula
    (Theorem 10), and the $2^s 3^t$ and split-prime $\varphi(n)^2$ corollaries.
  - **Section 3 (Theorem 13)**: Hensel reduction and exact characterization of degree-$\le 3$
    permutation and complete permutation polynomials over $\mathbb{Z}_{p^e}$ ($p > 3$ prime, $e > 1$);
    exact counts of linear, quadratic, and cubic permutation polynomials (Theorem 13) and
    complete permutation polynomials (Theorem 15); vanishing of quadratic permutation polynomials
    over $\mathbb{Z}_p$ ($p > 2$ prime); general linear permutation polynomial count $n \varphi(n)$;
    and worked $n = 25 = 5^2$ benchmark verification.
  - **Section 4 (Propositions 20–22)**: Unconditional closed-form enumeration of linear
    permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$; nonexistence of linear complete
    permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$ for all even $n$; exact $3^{2t-1}$
    (twin-unit / homogeneous) and $3^{4t-1}$ (all affine) counts over $\mathcal{S}_{\mathbb{Z}_{3^t}}$;
    closed-form proof of the prime-power linear complete permutation polynomial proportionality
    conjecture via `TQuaternion.twinUnitConst p` ($(p - 2)^2$ in the split case, $p^2 - 2$ in the
    inert case); verification of the first 10 prime constants $C_p$ ($5 \le p \le 37$); repaired
    $\mathcal{S}_{\mathbb{Z}_2}$ quadratic (`8` PPs, `0` CPPs, Proposition 20) and cubic (`16` PPs,
    `0` CPPs, Proposition 22) classifications; sharp `Squarefree n ∧ Nat.Coprime n 6`
    characterization of when $\mathcal{S}_{\mathbb{Z}_n}$ admits no quadratic permutation
    polynomials; $n^2$-divisibility of cubic permutation and complete permutation polynomial counts;
    and an explicit cubic complete permutation polynomial over $\mathcal{S}_{\mathbb{Z}_3}$.
- **Outside formalization scope**: The two appendix C++ brute-force enumeration scripts
  (`Programme-1` and `Programme-2`) and the open problem asking for an explicit formula or
  relation for cubic permutation and complete permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$
  for $n > 2$ (`T-quaternions.tex`, lines 325, 331–417).

---

## Section-to-Module Mapping

| Manuscript Section (`arXiv:2608.09136v2`) | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Section 2 & 4 carrier infrastructure (lines 67–135, 250) | `Papers.«arxiv_2608_09136».Defs` | `TQuaternion.diagImag`, `TQuaternion`, coordinate API, norm/unit characterization, `QuadraticAlgebra` & CRT equivalences |
| Sections 3–4 polynomial infrastructure (lines 159–167, 194–203, 250–258, 324) | `Papers.«arxiv_2608_09136».CompletePermutation` | `TQuaternion.IsCompletePermutation`, degree-1/2/3 coefficient equivalences, affine & homogeneous linear counts, constant-term $|R|$-divisibility |
| Sections 1–2 (lines 57–158, Theorem 4, Proposition 6, Theorem 8–Theorem 10) | `Papers.«arxiv_2608_09136».QuaternionRings` | Pure unit powers, norm-unit invertibility, opposite algebra $\mathbb{H}[R]^{\mathrm{op}}$, $2 \times 2$ and $4 \times 4$ matrix power recurrences, $|\mathbb{H}[\mathbb{Z}_{2^t}]^\times|$, commutator criterion, non-ideal $\mathcal{S}_R$, field criterion, prime-power reduction and factorization formulas |
| Section 3 (lines 159–204, Theorem 13) | `Papers.«arxiv_2608_09136».ZModPermPoly` | Vanishing of quadratic PPs over $\mathbb{Z}_p$, Hensel reduction and degree-$\le 3$ characterizations over $\mathbb{Z}_{p^e}$, Theorems 13 & 15 counts, Remark 1 linear count, $n = 25$ benchmarks |
| Section 4 (lines 205–249, 388–417) | `Papers.«arxiv_2608_09136».TQuaternionLinearPerm` | Unconditional linear PP count over $\mathcal{S}_{\mathbb{Z}_n}$, nonexistence of linear CPPs for even $n$, $\mathcal{S}_{\mathbb{Z}_{3^t}}$ counts ($3^{2t-1}$ / $3^{4t-1}$), closed-form prime-power proportionality theorem (`TQuaternion.twinUnitConst`), Remark 2 table for $5 \le p \le 37$ |
| Section 4 (lines 250–326, Propositions 20–22) | `Papers.«arxiv_2608_09136».TQuaternionLowDegPerm` | Exact quadratic/cubic coordinate expansions, repaired $\mathcal{S}_{\mathbb{Z}_2}$ quadratic (`8` PPs, `0` CPPs) and cubic (`16` PPs, `0` CPPs) counts, sharp `Squarefree n ∧ n.Coprime 6` characterization for quadratic PPs, $n^2$-divisibility of cubic counts |

See `## Formalization Notes` for details on the five compiled-source statement
discrepancies, their Lean counterexamples, and their sharp amended formulations.

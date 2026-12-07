# Sharp Hankel and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic Coefficients for the Class $\mathcal{S}_{car}^*$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Nabadwip Sarkar, Pradip Das
- **Source:** `arXiv:2608.05915` (`https://arxiv.org/abs/2608.05915`), submitted 2026-08-06 (`NS_PD.tex`)
- **Lean root module:** `Papers.arxiv_2608_05915` (`Papers/arxiv_2608_05915.lean`)
- **Namespace:** `Papers.arxiv_2608_05915`
- **Axioms:** Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or `sorry`s.

## Formalization Notes

The items below document mathematical discrepancies encountered while formalizing the compiled
LaTeX source `NS_PD.tex` of Nabadwip Sarkar and Pradip Das,
*Sharp Hankel and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic
Coefficients for the class $\mathcal{S}_{car}^*$* (`arXiv:2608.05915`).

### 1. Theorem 3.1: Sharp bound for $|H_{2,1}(F_f/2)|$ (`NS_PD.tex`, lines 281--373)

- **Source statement (`NS_PD.tex`, lines 281--287):** Claims that $|H_{2,1}(F_f/2)| \le \frac{16}{27}$
  for all $f \in \mathcal{S}_{car}^*$ and that this bound is sharp, citing the extremal function
  $f_1(z) = z \exp(z^4/6 + 2z^2/3)$ (lines 364--372).
- **Discrepancy:**
  1. In Eq. (3.4) (lines 308--312), substituting the Carathéodory coefficient formulas
     (3.3) into $a_2 a_4 - a_3^2 + \frac{1}{12} a_2^4$ gives
     $\frac{1}{432}(-3 c_1^4 - 8 c_1^2 c_2 + 64 c_1 c_3 - 48 c_2^2)$; multiplying by the outer
     factor $\frac{1}{4}$ from line 310 yields a prefactor of $\frac{1}{1728}$ rather than
     $\frac{1}{432}$ on line 311 (`logHankelDet_two_one_eq_caratheodory`). This factor-of-4
     scaling propagates through Eq. (3.5) (lines 317--318) and Cases 1--3 (lines 325--340).
  2. On line 349, $|B| - 2(1 - |C|)$ simplifies to $\frac{3\tau_1^2 - 8\tau_1 + 6}{4\tau_1}$
     rather than $\frac{3\tau_1^2 + 4}{4\tau_1}$ (it remains strictly positive on $(0, 1)$).
  3. On lines 354--355, for $A = \frac{3\tau_1^3}{16(1-\tau_1^2)}$, $B = -\frac{1}{4}\tau_1$, and
     $C = \frac{3+\tau_1^2}{4\tau_1}$, the quantity $\tau_1(1-\tau_1^2)(|A|+|B|+|C|)$ equals
     $\frac{1}{16}(12 - 4\tau_1^2 - 5\tau_1^4)$ rather than $\frac{1}{4}(-\tau_1^4 + 2\tau_1^2 + 3)$.
     Multiplying by $\frac{4}{27}$ yields $\frac{12 - 4\tau_1^2 - 5\tau_1^4}{108} \le \frac{1}{9}$.
  4. For the stated extremal function $f_1(z) = z \exp(z^4/6 + 2z^2/3) \in \mathcal{S}_{car}^*$, the
     coefficients are $a_2 = 0$, $a_3 = \frac{2}{3}$, $a_4 = 0$, so $\gamma_1 = 0$,
     $\gamma_2 = \frac{1}{3}$, $\gamma_3 = 0$, and $|H_{2,1}(F_{f_1}/2)| = \frac{1}{9}$ rather than
     $\frac{16}{27}$.
- **Formalized counterexample and amended statement (`Papers/arxiv_2608_05915/LogHankel.lean`):**
  - `norm_logHankelDet_two_one_le` proves the sharp bound $|H_{2,1}(F_f/2)| \le \frac{1}{9}$
    for every $f \in \mathcal{S}_{car}^*$.
  - `norm_logHankelDet_two_one_logHankelExtremalFun` and
    `exists_isCardioidStarlike_norm_logHankelDet_two_one_eq` prove that the paper's function
    $f_1 \in \mathcal{S}_{car}^*$ attains $|H_{2,1}(F_{f_1}/2)| = \frac{1}{9}$.
  - `not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven`
    proves that no $f \in \mathcal{S}_{car}^*$ attains $|H_{2,1}(F_f/2)| = \frac{16}{27}$.
  - `norm_logHankelDet_two_one_le_sixteen_div_twentySeven` records the weaker non-sharp
    upper bound $\frac{16}{27}$ as an immediate corollary.

### 2. Theorem 3.2 proof: Intermediate coefficient identity and sharpness witness $f_2$ (`NS_PD.tex`, lines 385--494)

- **Source statement (`NS_PD.tex`, lines 375--381):** The theorem statement itself—that
  $|H_{2,1}(F_{f^{-1}}/2)| \le \frac{71}{324}$ for all $f \in \mathcal{S}_{car}^*$ and that this
  bound is sharp—is valid.
- **Discrepancy in the proof:**
  1. In Eq. (3.6) (line 387), the coefficient of $a_2^4$ is printed as $16$ instead of
     $13$: substituting Eq. (1.6) into $\Gamma_1\Gamma_3 - \Gamma_2^2$ gives
     $\frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$
     (`invLogHankelDet_two_one_eq_taylor`). Lines 388--389 recover the exact Carathéodory
     expansion $\frac{1}{5184}(167 c_1^4 - 216 c_1^2 c_2 + 192 c_1 c_3 - 144 c_2^2)$.
  2. On line 468, the formula for $g(t) = \psi^2(\tau_1)$ omits the constant factor $71$ in the
     denominator (it should read
     $\frac{1}{324^2}\frac{(36 - 24t + 59t^2)^2(360 - 76t)}{71(3+t)}$); this scaling does not change
     the sign of $g'(t)$ or the resulting bound.
  3. On lines 485--492, the sharpness witness is written as
     $f_2(z) = z + \frac{4}{3} z^2 + \frac{4}{3} z^3 + \frac{68}{81} z^4 + \cdots$ with
     $a_2 = \frac{4}{3}$ and $a_3 = \frac{4}{3}$. However, by Eq. (3.3) and Lemma 2.2
     (Eq. (2.3) and the uniqueness remark following it),
     $a_2 = \frac{4}{3}$ forces $c_1 = 2$ ($\tau_1 = 1$), which uniquely determines
     $p(z) = (1+z)/(1-z)$, $c_2 = 2$, and therefore $a_3 = \frac{1}{3} c_2 + \frac{5}{36} c_1^2 =
     \frac{11}{9} \neq \frac{4}{3}$. (In addition, evaluating $\frac{58}{486} - \frac{4}{9}$ on
     line 491 gives $-\frac{79}{243}$ rather than $-\frac{71}{324}$.)
- **Formalized counterexample and repaired witness (`Papers/arxiv_2608_05915/InvLogHankel.lean`):**
  - `not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds` proves that no function
    $f \in \mathcal{S}_{car}^*$ satisfies $a_2 = \frac{4}{3}$ and $a_3 = \frac{4}{3}$.
  - `invLogHankelExtremalFun` defines the actual $\tau_1 = 1$ extremal function
    $f_2(z) = z \exp(\frac{4}{3} z + \frac{1}{3} z^2)$, verified to lie in $\mathcal{S}_{car}^*$
    (`isCardioidStarlike_invLogHankelExtremalFun`) with Taylor coefficients $a_2 = \frac{4}{3}$,
    $a_3 = \frac{11}{9}$, $a_4 = \frac{68}{81}$ (`taylorCoeff_invLogHankelExtremalFun`), inverse
    logarithmic coefficients $\Gamma_1 = -\frac{2}{3}$, $\Gamma_2 = \frac{13}{18}$,
    $\Gamma_3 = -\frac{10}{9}$ (`invLogCoeff_invLogHankelExtremalFun`), and
    $H_{2,1}(F_{f_2^{-1}}/2) = \frac{71}{324}$
    (`invLogHankelDet_two_one_invLogHankelExtremalFun`).

### 3. Theorem 4.1 proof: Taylor expansion exponent in upper extremal function $f_3$ (`NS_PD.tex`, line 609)

- **Source statement (`NS_PD.tex`, lines 500--506):** The theorem statement
  $-\frac{841}{2295} \le T_{3,1}(f) \le 1$ and both sharpness claims are valid.
- **Discrepancy in the proof (`NS_PD.tex`, lines 599--610):** For $p_2(z) = (1+z^3)/(1-z^3)$, the
  defining equation $\frac{z f_3'(z)}{f_3(z)} = \phi\bigl((p_2(z)-1)/(p_2(z)+1)\bigr) =
  1 + \frac{4}{3} z^3 + \frac{2}{3} z^6$ (line 605) integrates to
  $f_3(z) = z \exp(\frac{4}{9} z^3 + \frac{1}{9} z^6) = z + \frac{4}{9} z^4 + \cdots$, whereas
  line 609 prints $z + \frac{4}{9} z^3 + \cdots$ (note that a normalized function with $a_2 = 0$
  and $a_3 = \frac{4}{9}$ would yield $T_{3,1}(f) = 1 - |a_3|^2 = \frac{65}{81} \neq 1$).
- **Formalized verification (`Papers/arxiv_2608_05915/HermitianToeplitz.lean`):**
  - `htUpperExtremalFun` defines $f_3(z) = z \exp(\frac{4}{9} z^3 + \frac{1}{9} z^6)$ satisfying
    the line 605 identity (`logDerivNormalized_htUpperExtremalFun`), proves
    $a_2 = 0$, $a_3 = 0$, and $a_4 = \frac{4}{9}$ (`taylorCoeff_htUpperExtremalFun`), and verifies
    $\mathrm{Re}\,T_{3,1}(f_3) = 1$ (`hermitianToeplitzDet_three_one_htUpperExtremalFun`).

## Source & Attribution

- **Title**: *Sharp Hankel and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic Coefficients for the class \(\mathcal{S}_{car}^*\)*
- **Author(s)**: Nabadwip Sarkar, Pradip Das
- **Copyright**: Copyright © 2026 Nabadwip Sarkar, Pradip Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05915 (`arXiv:2608.05915v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`NS_PD.tex`), translating the definitions, lemmas, theorems, and proofs into machine-checked Lean 4 and documenting the arithmetic and witness discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, foundational lemmas, main theorems, and sharpness
constructions from Sections 1--4 of `arXiv:2608.05915`, built directly on canonical `PaperLib`
carriers (`Complex.cardioidKernel`, `Complex.IsCardioidStarlike`, `Complex.logHankelDet`,
`Complex.invLogHankelDet`, `Complex.choiKimSugawaY`, `Complex.caratheodoryExtremalThree`):

- **Theorem 3.1 (repaired sharp bound):** Proves the sharp bound $|H_{2,1}(F_f/2)| \le \frac{1}{9}$
  (`norm_logHankelDet_two_one_le`) for all $f \in \mathcal{S}_{car}^*$, attained by the paper's
  extremal function $f_1(z) = z \exp(z^4/6 + 2 z^2/3)$ (`logHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_logHankelDet_two_one_eq`), and disproves sharpness of the bound
  $\frac{16}{27}$ stated in `NS_PD.tex` (lines 284--286) via
  `not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven` (see
  `## Formalization Notes`). The weaker inequality $|H_{2,1}(F_f/2)| \le \frac{16}{27}$ is also recorded as
  `norm_logHankelDet_two_one_le_sixteen_div_twentySeven`.
- **Theorem 3.2:** Proves the sharp bound $|H_{2,1}(F_{f^{-1}}/2)| \le \frac{71}{324}$
  (`norm_invLogHankelDet_two_one_le`) for all $f \in \mathcal{S}_{car}^*$, attained by the extremal
  function $f_2(z) = z \exp(\frac{4}{3} z + \frac{1}{3} z^2)$ (`invLogHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_invLogHankelDet_two_one_eq`), together with a disproof of the
  listed witness coefficient pair $a_2 = a_3 = \frac{4}{3}$ in `NS_PD.tex` (line 485) via
  `not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds` (see `## Formalization Notes`).
- **Theorem 4.1:** Proves the sharp bounds $-\frac{841}{2295} \le \mathrm{Re}\,T_{3,1}(f) \le 1$
  (with $\mathrm{Im}\,T_{3,1}(f) = 0$) for all $f \in \mathcal{S}_{car}^*$, together with both
  extremal functions $f_3$ (upper bound) and $f_4$ (lower bound), correcting the power-series
  exponent typo in the printed expansion of $f_3$ (see `## Formalization Notes`).

## Module Structure

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions) & Section 2 (Lemmas 2.1--2.3) | `Papers/arxiv_2608_05915/Defs.lean` | `cardioidCurve`, `isNormalizedCaratheodory_cardioidKernel`, `hermitianToeplitzMatrix`, `hermitianToeplitzDet`, `hermitianToeplitzDet_three_one_re_eq`, `cardioidStarlike_coeff_eq_of_logDerivNormalized_eq`, `lem_coeff1`, `lem_coeff2`, `lem_coeff2_unique_{one,two,three}`, `lem_max` |
| Section 3, Theorem 3.1 (Logarithmic Hankel determinant) | `Papers/arxiv_2608_05915/LogHankel.lean` | `logHankelDet_two_one_eq_{taylor,caratheodory,tau}`, `norm_logHankelDet_two_one_le`, `norm_logHankelDet_two_one_le_sixteen_div_twentySeven`, `logHankelExtremalFun`, `exists_isCardioidStarlike_norm_logHankelDet_two_one_eq`, `not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven` |
| Section 3, Theorem 3.2 (Inverse logarithmic Hankel determinant) | `Papers/arxiv_2608_05915/InvLogHankel.lean` | `invLogHankelDet_two_one_eq_{taylor,caratheodory,tau}`, `norm_invLogHankelDet_two_one_le`, `invLogHankelExtremalFun`, `exists_isCardioidStarlike_norm_invLogHankelDet_two_one_eq`, `not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds` |
| Section 4, Theorem 4.1 (Third Hermitian--Toeplitz determinant) | `Papers/arxiv_2608_05915/HermitianToeplitz.lean` | `htUpperPoly`, `htLowerPoly`, `hermitianToeplitzDet_three_one_eq_caratheodory`, `hermitianToeplitzDet_three_one_bounds`, `htUpperExtremalFun`, `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_one`, `htLowerCaratheodoryFun`, `exists_isCardioidStarlike_hermitianToeplitzDet_three_one_eq_lower` |
| Root export | `Papers/arxiv_2608_05915.lean` | Re-exports all four paper modules |

## Building

```bash
lake build
```

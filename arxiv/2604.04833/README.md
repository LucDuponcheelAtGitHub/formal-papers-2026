# Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2604.04833v3` by Daksh Pandey.

## Formalization Notes

### Source Statement Notes (`arXiv:2604.04833v3`)

This section records three minor statement discrepancies observed while formalizing Daksh Pandey, *"Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields"*, `arXiv:2604.04833v3` (`main.tex`), together with concrete finite-field counterexamples and the amended statements proved in Lean 4 under standard Lean axioms.

---

### 1. Non-Monic Scalar Multiples of Squares in the Extension-Field Weil Bound

- **Compiled location**: Subsection 2.2, Lemma 1 (`main.tex`, lines 106–112, `arXiv:2604.04833v3`).
- **Statement note**: Sentence 1 of Lemma 1 states the bound
  $$\left|\sum_{A \in \mathbb{F}_{p^r}} \chi(f(A))\right| \le (d - 1)\sqrt{p^r}$$
  for any polynomial $f(T) \in \mathbb{F}_{p^r}[T]$ of degree $d \ge 1$ that is "not a perfect square in $\mathbb{F}_{p^r}[T]$", before sentence 2 notes that the bound holds for squarefree $f$ of degree $d \ge 2$. Over a finite field of odd characteristic, a non-monic polynomial of the form $f(T) = c \cdot g(T)^2$ where $c \in \mathbb{F}_{p^r}^\times$ is a quadratic non-residue and $\deg g \ge 1$ is not a square in $\mathbb{F}_{p^r}[T]$ (it becomes a square only over $\mathbb{F}_{p^{2r}}[T]$), yet $\chi(c \cdot g(A)^2) = -1$ at every non-root of $g$. In particular, for $f(T) = (x + 1) T^2 \in \mathbb{F}_9[T]$ over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ ($p = 3$, $r = 2$, $d = 2$), $x + 1$ is a non-square so $f$ is not a square in $\mathbb{F}_9[T]$, while
  $$\left|\sum_{A \in \mathbb{F}_9} L(f(A))\right| = |-8| = 8 > 3 = (2 - 1)\sqrt{3^2}.$$
- **Counterexample declaration**: `Papers.arxiv_2604_04833.erratum_lemma_weil_not_isSquare_counterexample` in `Papers/arxiv_2604_04833/StatisticalSecurity.lean` (and the general odd-characteristic sharpness theorem `FiniteField.lt_abs_sum_quadraticChar_C_mul_X_sq_of_not_isSquare` in `PaperLib/NumberTheory/LegendreSymbol/QuadraticWeilBound.lean`).
- **Formalized statement**: Following Lidl and Niederreiter (*Finite Fields*, 1997, Theorem 5.41), excluding scalar multiples of squares (`¬ ∃ c g, f = C c * g ^ 2`, equivalently $f$ is not a square over $\overline{\mathbb{F}_{p^r}}$) yields the sharp $(d - 1)\sqrt{p^r}$ bound for all $d \ge 1$ (`Papers.arxiv_2604_04833.weil_bound_extField`), which specializes directly both to squarefree $f$ (`weil_bound_extField_of_squarefree`) and to monic non-square $f$ (`weil_bound_extField_of_monic_not_isSquare`). All character-sum polynomials arising in Theorem 2.1 are monic and squarefree, so Theorem 2.1 is unaffected.

---

### 2. Addition versus Subtraction Notation in the Asynchronous Carry Differential

- **Compiled location**: Subsection 3.1, Lemma 2 (`main.tex`, line 136, `arXiv:2604.04833v3`).
- **Statement note**: Line 136 writes the sequential encoding differential as $\Delta_n = X_{n+1} \oplus X_n \pmod p$ (coefficient-wise addition), whereas line 133 defines $\Delta_n = X_{n+1} - X_n$, Definition 2 (line 161) writes $X_{n+k} \ominus X_n$, and the proof of Lemma 2 (lines 146–149) computes the digit differences $0 - (p - 1) \equiv 1 \pmod p$ and $(d_k + 1) - d_k = 1$, which correspond to subtraction $X_{n+1} - X_n$. In characteristic $p > 2$, $X_{n+1} + X_n$ does not lie in $\left\{\sum_{i=0}^k x^i \;\middle|\; 0 \le k < r\right\}$: over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ at $n = 1$, $X_1 = 1$ and $X_2 = 2$, so $X_2 + X_1 = 0 \notin \{1, 1 + x\}$.
- **Counterexample declaration**: `Papers.arxiv_2604_04833.erratum_lemma_carry_add_counterexample` in `Papers/arxiv_2604_04833/PassiveAttack.lean`.
- **Formalized statement**: Defining `polyDifferential p I r n = polyEncode p I r (n + 1) - polyEncode p I r n` gives $\Delta_n = \sum_{i=0}^{\min(v_p(n + 1),\, r - 1)} x^i$ for all $n \in \mathbb{N}$ and $r \ge 1$ (`Papers.arxiv_2604_04833.polyDifferential_eq_carryPoly`), and $\Delta_n = \sum_{i=0}^{v_p(n + 1)} x^i$ whenever $v_p(n + 1) < r$ (`polyDifferential_eq_carryPoly_of_lt`).

---

### 3. Count of Distinct Differential Signatures in the Proof of Theorem 3.1

- **Compiled location**: Subsection 3.2, Proof of Theorem 3.1 (`main.tex`, line 176, `arXiv:2604.04833v3`).
- **Statement note**: Line 176 states that the number of unique differential signatures $\vec{\delta}_n$ for a window of length $U$ is bounded by $p^{\lceil \log_p U \rceil}$. Letting $k = \lceil \log_p U \rceil$ (so $U \le p^k$), windows with $n \bmod p^k \le p^k - U$ never cross a multiple of $p^k$ and are determined by $n \bmod p^k$, whereas each of the $U - 1$ residues $n \bmod p^k > p^k - U$ crosses a multiple of $p^k$ and branches according to the higher carry depth $\min(v_p(\lfloor n / p^k \rfloor + 1), r - k - 1)$ across the $r - k$ upper digits. For $p = 3$ and $\mathbb{F}_{81} = \mathbb{F}_3[x]/(x^4 + x^2 + 2)$ ($r = 4$, $p^r = 81$) with $U = 9$ (satisfying $2^U = 512 > 81 = p^r$) and $M = 36 < 81$, one has $3^{\lceil \log_3 9 \rceil} = 9$, yet $17 > 9$ distinct differential signatures already appear among windows in $\{1, \dots, M - U + 1\}$.
- **Counterexample declaration**: `Papers.arxiv_2604_04833.erratum_diffSignature_count_counterexample` in `Papers/arxiv_2604_04833/PassiveAttack.lean`.
- **Formalized statement**: The total number of distinct differential signatures of length $U \ge 1$ with $U \le p^k$ is bounded above by $p^k + (U - 1)(r - (k + 1))$ (`Papers.arxiv_2604_04833.card_diffSignatures_le`). Moreover, Theorem 3.1's $\mathcal{O}(U \cdot p^r / M)$ passive complexity bound holds without any extra factor of $r$ or $p$: restricting to carry-free sub-blocks (`diffSignature_mod_pow_of_no_carry`) guarantees an equivalence class of size at least $M / (6 U)$ whenever $3 U \le M$ (`exists_max_passiveBucket`), yielding expected random query count at most $6 U \cdot p^r / M$ (`passiveKeyRecovery_expected_operations`).

## Source & Attribution

- **Title**: *Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields*
- **Author(s)**: Daksh Pandey
- **Copyright**: Copyright © 2026 Daksh Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04833 (`arXiv:2604.04833v3`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) sections are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every mathematical definition, construction, proposition, lemma, and theorem in `arXiv:2604.04833v3` (`main.tex`, Sections 1–5) is formalized in Lean 4 inside `namespace Papers.arxiv_2604_04833` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

For Theorem 2.1 (`main.tex`, lines 116–125), `StatisticalSecurity.lean` proves both the fixed injective-offset pattern bound `statistical_indistinguishability_extField` (deviation $\le l \sqrt{p^r}$ for all $l \in \mathbb{N}$), the affine-subspace generalization `statistical_indistinguishability_affineSubspace` (via Moore polynomials), and the unconditional sequential counter-mode sliding-window bound `statistical_indistinguishability_counter` for all $r \ge 1$ and $l \ge 1$ (giving deviation $\le (l + (l - 1)(r l + 1))\sqrt{p^r}$ when $1 \le l \le p$ via `statistical_indistinguishability_counter_of_le_prime`, an explicit $p l^2 \sqrt{p^r}$ additional carry-strip term when $l > p$, and `counterSlidingPatternCount_le_one_of_le` when $l \ge p^r$).

The reusable Hasse–Weil character-sum bound for the quadratic character of a finite field of odd characteristic (`FiniteField.abs_sum_quadraticChar_eval_le_of_not_exists_eq_C_mul_sq` and specializations) is formalized independently in `PaperLib.NumberTheory.LegendreSymbol.QuadraticWeilBound` from the Riemann hypothesis for function fields over finite fields.

Three minor statement discrepancies in `arXiv:2604.04833v3` are recorded alongside concrete finite-field counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2604_04833.lean`: Top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2604_04833/Preliminaries.lean` (Section 1, Subsections 1.1–1.3):
  - Extension field `ExtField p I` ($\mathbb{F}_p[x]/(I(x))$) built on Mathlib's `AdjoinRoot` (with scoped typeclass instances), power basis `extBasis`, coordinate map `extCoeff`, carry-free polynomial addition/subtraction, and cardinality $p^r$ (`card_extField`).
  - Generalized Legendre symbol `genLegendre` via Mathlib's `quadraticChar`, Euler's criterion `euler_criterion_extField`, binary PRF output map `prfBit`, prime-field and extension-field single-degree Legendre PRFs (`primeLegendrePRF`, `legendrePRF`), degree-$1$ specialization `legendrePRF_extField_deg_one`, and $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ witnesses.
- `Papers/arxiv_2604_04833/Encoding.lean` (Section 2, Subsection 2.1):
  - Base-$p$ digit extraction `basePDigit`, base-$p$ polynomial input encoding `polyEncode` and bijection `polyEncodeEquiv : ZMod (p ^ r) ≃ ExtField p I` (Definition 1).
  - Sequential counter-mode keystream `counterKeystream` and the periodicity constraint (`polyEncode_least_period`, `counterKeystream_period_dvd`, `periodicity_constraint_wrap`, `periodicity_constraint_collision`; Proposition 1).
- `Papers/arxiv_2604_04833/StatisticalSecurity.lean` (Section 2, Subsection 2.2):
  - Extension-field Weil bound (`weil_bound_extField`, `weil_bound_extField_of_squarefree`, `weil_bound_extField_of_monic_not_isSquare`, `sum_genLegendre_add_key_eq_zero`; Lemma 1) and non-monic scalar-square counterexample `erratum_lemma_weil_not_isSquare_counterexample`.
  - Exact single-bit balance (`card_counterKeystream_bit`) and proof that $p^r$ is the exact minimal positive period of `counterKeystream` for every key (`counterKeystream_least_period_eq_pow`).
  - Statistical indistinguishability of $l$-bit window patterns (`statistical_indistinguishability_field`, `statistical_indistinguishability_affineSubspace`, `statistical_indistinguishability_extField`, `statistical_indistinguishability_relFreq`; Theorem 2.1), together with sequential counter-mode sliding-window bounds for $r = 1, 2$ and all $r \ge 1$, $l \ge 1$ (`statistical_indistinguishability_counter_deg_one`, `statistical_indistinguishability_counter_deg_two`, `statistical_indistinguishability_counter_of_le_prime`, `counterSlidingPatternCount_le_one_of_le`, `statistical_indistinguishability_counter`) and $\mathbb{F}_9, \mathbb{F}_{27}$ witnesses.
- `Papers/arxiv_2604_04833/PassiveAttack.lean` (Section 3, Subsections 3.1–3.2):
  - Carry polynomials `carryPoly`, input differential `polyDifferential`, $p$-adic carry cascade (`basePDigit_succ_carry`, `polyDifferential_eq_carryPoly`, `polyDifferential_eq_carryPoly_of_lt`; Lemma 2), sequence fracture `polyDifferential_fracture`, and addition-typo counterexample `erratum_lemma_carry_add_counterexample`.
  - Differential signatures `diffSignature` (Definition 2), counterexample `erratum_diffSignature_count_counterexample` on $\mathbb{F}_{81}$ with $U = 9$, repaired upper bound `card_diffSignatures_le`, carry-free sub-block bucketing (`diffSignature_mod_pow_of_no_carry`, `exists_max_passiveBucket`), and passive key recovery in expected $\le 6 U \cdot p^r / M$ operations (`passiveKeyRecovery_collision`, `passiveKeyRecovery_expected_operations`; Theorem 3.1).
- `Papers/arxiv_2604_04833/ActiveAttack.lean` (Section 4, Subsection 4.1 & Subsection 4.2 collision extraction):
  - Existence of primitive roots (`exists_primitiveRoot_extField`), geometric queries `geomQuery`, unique discrete logarithm of $K^{-1}$ (`existsUnique_discreteLog_inv`), $K = 0$ parity characterization (`legendrePRF_geomQuery_zero_key`), multiplicative factoring identity (`factoringIdentity_symbol`, `factoringIdentity_extField`, `factoringIdentity_prfBit`; Lemma 3), and deterministic collision key recovery (`activeKeyRecover_eq_key`, `activeKeyRecovery_collision`).
- `Papers/arxiv_2604_04833/ActiveComplexity.lean` (Section 4, Subsection 4.2 complexity & $\mathbb{F}_9$ witness):
  - Hitting reference exponent set `activeHitExponents`, lower bound $|S_{\mathrm{hit}}| \ge M / 3$ (`card_activeHitExponents_ge`), expected random query bound $\le 3 p^r / M$ (`activeKeyRecovery_expected_operations`; Theorem 4.1), partial-sum, pigeonhole, and $K$-independent deterministic strided $\mathcal{O}(p^r / M)$ search bounds, and concrete $\mathbb{F}_9$ witnesses.
- `Papers/arxiv_2604_04833/HigherDegreeBoundary.lean` (Section 5, Subsections 5.1–5.2):
  - Higher-degree monic polynomial Legendre PRF (`higherDegreePoly`, `higherDegreePRF`, `quadraticPRF`).
  - Impossibility of universal multiplicative geometric factoring at $d = 2$ over every finite field of odd characteristic, proved at both the generalized Legendre symbol level (`not_exists_universal_quadratic_factoring_symbol`) and the binary PRF output level (`not_exists_universal_quadratic_factoring_prfBit`).
  - Completing-the-square equivalence `completeSquareEquiv`, degree-$d$ Tschirnhaus shift (`higherDegreePoly_tschirnhaus`, `higherDegreePRF_tschirnhaus_shift`), and full $p^{dr}$ versus reduced $p^{\lfloor d/2 \rfloor r}$ key-space cardinalities (`card_higherDegreeKeySpace`, `card_mitmReducedKeySpace`).
- `PaperLib/NumberTheory/LegendreSymbol/QuadraticWeilBound.lean`:
  - Reusable Hasse–Weil bound for quadratic character sums $\sum_{a \in F} \chi_F(f(a))$ over arbitrary finite fields $F$ of odd characteristic.

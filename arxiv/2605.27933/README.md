# Good Integers: $(T,k)$-Subclasses and Applications to Galois Duality in Coding Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Somphong Jitman and Panthakan Boonsuriyatham, *"Good Integers: $(T,k)$-Subclasses and Applications to Galois Duality in Coding Theory"* (`arXiv:2605.27933v1`).

## Formalization Notes

The notes below record two minor discrepancies encountered while formalizing Somphong Jitman and
Panthakan Boonsuriyatham, *"Good Integers: $(T,k)$-Subclasses and Applications to Galois Duality in
Coding Theory"*, `arXiv:2605.27933v1`.

### 1. Multiplicative-Order Criterion for Composite Moduli (Lemma 2, `main.tex` lines 225–267)

- **Source statement (`arXiv:2605.27933v1`, Lemma 2, lines 225–230)**: For an integer
  $d \ge 3$ with $\gcd(d, ab) = 1$ and a positive integer $N$, $a^N + b^N \equiv 0 \pmod{d}$ holds
  if and only if $\mathrm{ord}_d(a b^{-1})$ is even and
  $N \equiv \frac{\mathrm{ord}_d(a b^{-1})}{2} \pmod{\mathrm{ord}_d(a b^{-1})}$.
- **Note**: The forward implication holds for all $d \ge 3$ coprime to $ab$. In the proof of
  the converse (lines 257–263), the text concludes $(a b^{-1})^{\mathrm{ord}_d(a b^{-1})/2} \equiv
  -1 \pmod{d}$ solely because $(a b^{-1})^{\mathrm{ord}_d(a b^{-1})/2}$ has multiplicative order $2$
  modulo $d$. That deduction requires $-1 \bmod d$ to be the unique element of order $2$ in the unit
  group $(\mathbb{Z}/d\mathbb{Z})^\times$, which holds whenever $(\mathbb{Z}/d\mathbb{Z})^\times$ is
  cyclic—and in particular for every odd prime power $d = p^e$ ($p$ odd prime, $e \ge 1$), the case
  actually invoked throughout Section 2—but does not hold for general composite odd moduli $d \ge 3$.
- **Concrete counterexample (`Papers/arxiv_2605_27933/GoodIntegers.lean`,
  `Papers.arxiv_2605_27933.not_dvd_pow_add_pow_counterexample_fifteen`)**: Take nonzero coprime
  integers $a = 4$ and $b = 1$, composite odd modulus $d = 15 \ge 3$ (with $\gcd(15, 4 \cdot 1) = 1$),
  and $N = 1 > 0$. Modulo $15$, $4^2 = 16 \equiv 1 \pmod{15}$ and $4 \not\equiv 1 \pmod{15}$, so
  $\mathrm{ord}_{15}(4 \cdot 1^{-1}) = 2$ is even and $N = 1 \equiv \frac{2}{2} \pmod{2}$, yet
  $a^N + b^N = 4^1 + 1^1 = 5 \not\equiv 0 \pmod{15}$ because $4 \bmod 15$ is a non-central involution
  distinct from $-1 \equiv 14 \pmod{15}$ in $(\mathbb{Z}/15\mathbb{Z})^\times \cong C_2 \times C_4$.
- **Formalized resolution**: `GoodIntegers.lean` proves the unconditional forward implication for all
  $d \ge 3$ (`even_modRatioOrder_and_modEq_of_dvd_pow_add_pow`), the full equivalence whenever
  `(ZMod d)ˣ` is cyclic (`dvd_pow_add_pow_iff_of_isCyclic_units`), and its specialization to all odd
  prime powers $p^e$ (`prime_pow_dvd_pow_add_pow_iff`), leaving all downstream prime-power and global
  results in `arXiv:2605.27933v1` unaffected.

### 2. Tabulated Type-$T'$ Counts on $\mathbb{Z}_{140}$ and $\mathbb{Z}_{280}$ (Example 5, `main.tex` lines 1963–1973)

- **Source statement (`arXiv:2605.27933v1`, Example 5, lines 1965–1972)**: In the
  second summary table for $q = 3$ and $k = 4$, the counts $\mathfrak{N}_{T'}(G, 3^4)$ for
  $T = 0, 1, 2, 3$ on $G = \mathbb{Z}_{140}$ and $G = \mathbb{Z}_{280}$ are listed as
  $(38, 28, 30, 28)$ and $(78, 68, 70, 68)$.
- **Note**: Since $3^4 = 81 \equiv 1 \pmod{40}$, $\mathrm{ord}_d(81) = 1$ for every divisor
  $d \mid 40$ and $\mathrm{ord}_d(81) = 3$ for every multiple of $7$ dividing $280$. Consequently,
  the total number of $81$-cyclotomic classes in $\mathbb{Z}_{140}$ is
  $\sum_{d \mid 20} \varphi(d) + \sum_{d \mid 20} \varphi(7d)/3 = 20 + 120/3 = 60$ (rather than
  $40$), and in $\mathbb{Z}_{280}$ is $40 + 240/3 = 120$ (rather than $80$). Subtracting the
  valid type-$T$ counts $(2, 12, 10, 12)$ from $60$ and $120$ yields $(58, 48, 50, 48)$ on
  $\mathbb{Z}_{140}$ and $(118, 108, 110, 108)$ on $\mathbb{Z}_{280}$.
- **Formalized verification (`Papers/arxiv_2605_27933/CyclotomicClasses.lean`,
  `Papers.arxiv_2605_27933.zmod_140_280_typeTPrime_counts`)**: `CyclotomicClasses.lean` proves the
  general divisor-sum formula Equation (5) (`card_typeTPrimeCyclotomicClasses` and
  `card_typeTPrimeCyclotomicClasses_zmod`) verbatim and establishes the exact class totals ($60$ and
  $120$) and type-$T'$ tuples $(58, 48, 50, 48)$ and $(118, 108, 110, 108)$ on `ZMod 140` and
  `ZMod 280`.

## Source & Attribution

- **Title**: *Good Integers: $(T,k)$-Subclasses and Applications to Galois Duality in Coding Theory*
- **Author(s)**: Somphong Jitman, Panthakan Boonsuriyatham
- **Copyright**: Copyright © 2026 Somphong Jitman, Panthakan Boonsuriyatham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27933 (`arXiv:2605.27933`, version `arXiv:2605.27933v1`); arXiv `math.NT` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, propositions, theorems, corollaries, remarks, and worked examples from Sections 1–5 of `arXiv:2605.27933v1` are formalized inside `namespace Papers.arxiv_2605_27933` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses. Two minor source discrepancies (the composite-modulus converse of Lemma 2 when $(\mathbb{Z}/d\mathbb{Z})^\times$ is non-cyclic, and two arithmetic rows in the second summary table of Example 5) are documented with formal counterexamples and verified resolutions in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2605_27933.lean`](Papers/arxiv_2605_27933/): Top-level umbrella re-exporting all modules of the formalization.
- [`GoodIntegers.lean`](Papers/arxiv_2605_27933/GoodIntegers.lean) (Sections 1, 2.1–2.3, and first part of Section 2.6): Classical, oddly-good, evenly-good, and $(T,k)$-good integer sets $G_{(T,k)}(a,b)$; coprimality (Lemma 1); multiplicative-order criterion (Lemma 2) with cyclic-unit equivalence, odd-prime-power specialization, and $d = 15$ counterexample; Moree's characterization of odd classical good integers (Theorem 3); prime-power order lifting and local $2$-adic criteria (Proposition 4, Theorem 5, Corollary 6); global $2$-adic characterization of odd $(T,k)$-good integers (Lemma 7, Lemma 8, Theorem 9); and structure/symmetry of $C_k(T)$ (Proposition 16, Lemma 17).
- [`EvenAndRelations.lean`](Papers/arxiv_2605_27933/EvenAndRelations.lean) (Sections 2.4, 2.5, and second part of Section 2.6): $2$-adic valuation of $a^N + b^N$ and characterization of powers of $2$ and general even $(T,k)$-good integers (Proposition 10, Proposition 11); specializations for odd $k$ and $k = 2^r$ (Corollary 12, Corollary 13, Corollary 14, Corollary 15); and propagation, reflection symmetry, and prime-$k$ identities for $G^O_{(T,k)}(a,b)$ (Proposition 18, Corollary 19, Corollary 20, Theorem 21).
- [`AlgorithmAndExamples.lean`](Papers/arxiv_2605_27933/AlgorithmAndExamples.lean) (Section 3): Executable decision and exponent-construction algorithm (Algorithm 1), soundness and completeness theorems with respect to $G_{(T,k)}(a,b)$, worked computations for $d \in \{7, 28\}$, and complete verification of $G_{(T,6)}(3,1) \cap \{1, \dots, 100\}$ for $0 \le T < 6$ (Table 1).
- [`CyclotomicClasses.lean`](Papers/arxiv_2605_27933/CyclotomicClasses.lean) (Section 4): $q^k$-cyclotomic classes $S_{q^k}(g)$ on finite abelian groups, class cardinalities (Lemma 22), type-$T$ and type-$T'$ characterizations via $G_{(T,k)}(q,1)$ (Theorem 23), $C_k(T)$ propagation and $k - T$ symmetry (Theorem 24, Corollary 25), divisor-sum enumeration formulas (Proposition 26), and explicit examples on $\mathbb{Z}_{35}$, $\mathbb{Z}_{70}$, $\mathbb{Z}_{140}$, and $\mathbb{Z}_{280}$ (Example 3, Example 5).
- [`SimpleRootReciprocal.lean`](Papers/arxiv_2605_27933/SimpleRootReciprocal.lean) (Sections 5.1–5.2): Galois automorphism $\theta(a) = a^{q^T}$ and $\theta$-duality bridge to `PaperLib.InformationTheory.Coding.GaloisCyclic`; irreducible cyclotomic factors $f_Q(x)$ of $x^n - 1$ over $\mathbb{F}_{q^k}$; Galois reciprocal action $f_Q^{\ast,\theta} = f_{-q^T Q}$ and arithmetic self-reciprocity criterion (Theorem 27); $\sigma$-orbit factorizations (Corollary 28, Corollary 29); and worked factorizations of $x^{17} - 1$ over $\mathbb{F}_{16}$ for $T = 0, 1, 2, 3$ (Section 5.2).
- [`GaloisLCDCodes.lean`](Papers/arxiv_2605_27933/GaloisLCDCodes.lean) (Section 5.3): Repeated-root factorizations of $x^{n_0 p^r} - 1$, $\theta$-self-reciprocal orbit polynomials $F_Q(x)$, generator-polynomial characterization and $2^{|\Omega_1| + |\Omega_2|}$ enumeration of Galois LCD cyclic codes (Theorem 30), and worked length-$34$ examples over $\mathbb{F}_{16}$.
- [`GaloisSelfDualCodes.lean`](Papers/arxiv_2605_27933/GaloisSelfDualCodes.lean) (Section 5.4): Even-characteristic and even-length existence criterion for Galois self-dual cyclic codes (Lemma 31), general repeated-root exponent characterization (Theorem 32), orbit-length parity analysis (Section 5.4), involutory generator formula and $(2^r + 1)^{|\Omega_2|}$ enumeration (Corollary 33), and worked length-$34$ examples over $\mathbb{F}_{16}$ for $T = 1$ and $T = 2$ (Section 5.4).

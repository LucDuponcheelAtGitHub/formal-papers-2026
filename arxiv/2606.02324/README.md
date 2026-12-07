# Cyclotomic Factors of Rational Necklace Functions (`arXiv:2606.02324v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cyclotomic factors of rational necklace functions* (`arXiv:2606.02324v1`),
isolated in `namespace Papers.arxiv_2606_02324` and exported via `Papers/arxiv-2606.02324.lean`.

## Formalization Notes

The notes below record minor statement discrepancies and boundary clarifications observed while
formalizing `arXiv:2606.02324v1` (`REU2025_arxiv.tex`) in Lean 4.
Each item below points to the corresponding Lean declarations in `namespace Papers.arxiv_2606_02324`.

---

### 1. Proposition 4.3(b) (label `prop:Galois-toy-example`, `REU2025_arxiv.tex`, line 1243)

- **Source statement (`arXiv:2606.02324v1`)**: For $f(x) \in \mathbb{Q}(x)$ satisfying
  $f(x) + f(1/x) = C$ (constant) and defined at $\zeta_{24}^a$ for $a \in \{1, 3, 7, 21\}$, part (a)
  (line 1242) states *"If $p \equiv 1 \pmod 8$ is a prime then $\Phi_{24}$ is a factor of
  $M_{3 \times 7 \times p}(f)$"*, while part (b) (line 1243) writes *"Suppose further that $f(x)$ is
  defined at $-\zeta_{24}^a$ for $a \in \{1, 3, 7, 21\}$ and $M_{21}(f(x) - f(-x))(\zeta_{24}) = 0$.
  If $p \equiv 1 \pmod 4$ then $\Phi_{24}$ is a factor of $M_{3 \times 7 \times p}(f)$"* without
  repeating that $p$ is prime. Line 1268 of the proof explicitly assumes *"Suppose that
  $p\equiv 1 \pmod 4$ is a prime"* so that $\psi_{3 \times 7 \times p} = \psi_{21}([1] - [p])$.
- **Counterexamples without primality**: Take $f_0(x) = x / (1 - x) \in \mathbb{Q}(x)$, which
  satisfies $f_0(x) + f_0(1/x) = -1$, is defined at $\pm \zeta_{24}^a$ for all
  $a \in \{1, 3, 7, 21\}$, and satisfies $M_{21}(f_0(x) - f_0(-x))(\zeta_{24}) = 0$. For the
  non-prime integers $p = 1$, $p = 9$, and the squarefree integer $p = 209 = 11 \times 19$
  (which satisfies $209 \equiv 1 \pmod 4$ and $\gcd(42, 209) = 1$, with
  $11 \equiv 19 \equiv 3 \pmod 4$), $\Phi_{24}$ is not a factor of $M_{3 \cdot 7 \cdot p}(f_0)$;
  for instance, $M_{3 \cdot 7 \cdot 209}(f_0)(\zeta_{24}) = 4 \zeta_{24}^6 \neq 0$.
- **Formalization**: `isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod4` in
  `GaloisLowering.lean` includes `p.Prime`, and
  `not_isCyclotomicFactor_24_necklaceRatFunc_fekete_counterexamples` verifies all hypotheses on
  $f_0$ together with the counterexamples at $p = 1$, $p = 9$, and $p = 209$.

---

### 2. Remark 2.2 (`REU2025_arxiv.tex`, line 335)

- **Source statement (`arXiv:2606.02324v1`)**: After noting $\psi_n = \mu(n) \varphi_n$ when $n$ is
  squarefree on line 324, Remark 2.2 defines the multiplicative necklace rational function
  $P_n(f) = \psi_n * f$ and writes $\Phi_n(x) = [P_n(x - 1)]^{\mu(n)}$ without restating that $n$
  is squarefree.
- **Discrepancy for non-squarefree $n$**: The identity $\Phi_n(x) = \varphi_n * (x - 1)$ holds for
  every $n \in \mathbb{N}$, whereas $[P_n(x - 1)]^{\mu(n)} = \Phi_n(x)$ requires $n$ to be
  squarefree. At $n = 4$, $\mu(4) = 0$ gives $[P_4(x - 1)]^{\mu(4)} = 1 \neq x^2 + 1 = \Phi_4(x)$.
- **Formalization**: `algebraMap_cyclotomic_eq_mahlerMulAction_mahlerPhi` in `NecklaceFekete.lean`
  proves $\Phi_n(x) = \varphi_n * (x - 1)$ for all $n$,
  `algebraMap_cyclotomic_eq_mulNecklaceRatFunc_zpow_moebius` proves
  $\Phi_n(x) = [P_n(x - 1)]^{\mu(n)}$ under `Squarefree n`, and
  `mulNecklaceRatFunc_four_zpow_moebius_ne_cyclotomic` proves the $n = 4$ counterexample.

---

### 3. Section 1 Modified Fekete Identity at $n = 1$ (`REU2025_arxiv.tex`, lines 244–253)

- **Source statement (`arXiv:2606.02324v1`)**: Section 1 defines the principal-character Fekete
  polynomial as $F_n(x) = \sum_{\substack{0 \le a \le n - 1 \\ \gcd(a, n) = 1}} x^a$ (line 244),
  sets $\tilde{F}_n(x) = F_n(x) / (1 - x^n)$, and writes
  $\tilde{F}_n(x) = \sum_{d \mid n} \mu(d) \frac{x^d}{1 - x^d} = M_n\!\left(\frac{x}{1 - x}\right)$
  (lines 247, 253).
- **Boundary case $n = 1$**: With $0 \le a \le n - 1$, at $n = 1$ the only summand is $a = 0$
  ($\gcd(0, 1) = 1$), so $F_1(x) = x^0 = 1$ and $\tilde{F}_1(x) = 1 / (1 - x)$, whereas
  $M_1(x / (1 - x)) = x / (1 - x)$. For every $n > 1$, $\gcd(0, n) = n > 1$ excludes $a = 0$ and the
  identity $\tilde{F}_n(x) = M_n(x / (1 - x))$ holds unconditionally.
- **Formalization**: `modifiedFekete_eq_sum_divisors` and `modifiedFekete_eq_necklaceRatFunc` in
  `NecklaceFekete.lean` prove $\tilde{F}_n(x) = M_n(x / (1 - x))$ for all $n > 1$ (with the dual
  squarefree sum in `modifiedFekete_eq_moebius_smul_sum_div_of_squarefree`), and
  `modifiedFekete_one_ne_necklaceRatFunc` records $\tilde{F}_1(x) \neq M_1(x / (1 - x))$.

---

### 4. Example 2.26 (label `ex:3x5x7`, `REU2025_arxiv.tex`, line 798)

- **Source statement (`arXiv:2606.02324v1`)**: In the example for $n = 3 \times 5 \times 7 = 105$
  and $d = 16$, line 798 states *"while for any divisor $N \mid 105$ with $N \neq 105$, one has
  $\phi_{12}(\psi_N) \notin \phi_{12}(\langle [1] + [-1] \rangle)$"*.
- **Subscript clarification**: The subscript $12$ on line 798 is a typographical slip for $16$.
  Indeed, line 791 of the preceding example just showed that the proper divisor $N = 35 \mid 105$
  satisfies $\phi_{12}(\psi_{35}) \in \phi_{12}(\langle [1] + [-1] \rangle)$, whereas for $d = 16$
  every proper divisor $N \mid 105$ satisfies
  $\phi_{16}(\psi_N) \notin \phi_{16}(\langle [1] + [-1] \rangle)$.
- **Formalization**: `example_divisorPairing_35_mod_12` in `DivisorPairing.lean` proves
  $\phi_{12}(\psi_{35}) \in \phi_{12}(\langle [1] + [-1] \rangle)$, while
  `example_divisorPairing_105_mod_16`, `not_mem_invSymmetryPlus_16_proper_dvd_105`, and
  `isCyclotomicFactor_16_necklaceRatFunc_105_cayley` establish the intended $d = 16$ statements on
  $n = 105$.

---

### 5. Theorem A.6, Case (4) (`REU2025_arxiv.tex`, line 1738)

- **Source statement (`arXiv:2606.02324v1`)**: Theorem A.6 decomposes $f \in \mathbb{Q}(x) \setminus
  \mathbb{Q}$ into $f_+(x) = (f(x) + f(1/x)) / 2$ and $f_-(x) = (f(x) - f(1/x)) / 2$ and lists five
  cases for $\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f)$, including Case (4): *"If $f_-$ is a
  nonzero constant, then $\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f) = \ker(\epsilon) \langle
  [1] - [-1] \rangle$."*
- **Vacuity of Case (4)**: Because $f_-(1/x) = -f_-(x)$, any rational function whose odd inversion
  part is a constant $c \in \mathbb{Q}$ satisfies $c = -c$ and therefore $c = 0$. Consequently, no
  $f \in \mathbb{Q}(x)$ has $f_-$ equal to a nonzero constant, and the remaining four cases (1),
  (2), (3), and (5) exhaust $\mathbb{Q}(x) \setminus \mathbb{Q}$.
- **Formalization**: `oddInvPart_eq_C_imp_eq_zero` in `RingProperties.lean` proves that
  $f_- = c \implies c = 0$, `mahlerAnnihilator_classification` proves the exhaustive four-case
  classification on $\mathbb{Q}(x) \setminus \mathbb{Q}$, and `mahlerAnnihilator_witness_case1`,
  `mahlerAnnihilator_witness_case2`, `mahlerAnnihilator_witness_case3`, and
  `mahlerAnnihilator_witness_case5` exhibit nonconstant witnesses for each of the four inhabited
  cases.

## Source & Attribution

- **Title**: *Cyclotomic factors of rational necklace functions*
- **Author(s)**: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran
- **Copyright**: Copyright © 2026 Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02324 (`arXiv:2606.02324v1`, submitted 2026-06-01); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2606.02324v1` (`REU2025_arxiv.tex`).
- **Coverage**: All definitions, lemmas, propositions, theorems, corollaries, remark calculations,
  and worked examples across Sections 1–4 and Appendix A of `arXiv:2606.02324v1`.
- **Shared mathematical carriers**: Stated on canonical carriers from `Mathlib`, `TauCeti`, and
  `PaperLib`, including `MonoidAlgebra ℤ ℕ+`, `MonoidAlgebra ℤ ℤ⁰`, `MonoidAlgebra ℤ (ZMod d)`,
  `MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)`, `RatFunc ℚ` (`RatFunc.num`, `RatFunc.denom`),
  `Polynomial.cyclotomic`, `Complex.cyclotomicIntermediateField`, `Complex.cyclotomicRingHom`,
  `ZMod.unitsMap`, `ArithmeticFunction.moebius`, `Nat.totient`,
  `ArithmeticFunction.jordanTotient`, `FreeGroup.wittRat`, and `Function.Exact`.

## Module Structure

| Module | Contents (`arXiv:2606.02324v1`) |
|:--- |:--- |
| `Papers/arxiv-2606.02324/MahlerAlgebra.lean` | Positive and full Mahler algebras $\mathbb{Z}[\mathbb{N}^\circ]$ and $\mathbb{Z}[\mathbb{Z}^\circ]$, modular reduction homomorphisms $\phi_d$, augmentation $\epsilon$, odd-integer submonoid $\mathbb{Z}^{\mathrm{odd}}$, and the Dirichlet/Möbius–Mahler elements $\varphi_n$ and $\psi_n$ (Section 2.1). |
| `Papers/arxiv-2606.02324/MahlerActions.lean` | Mahler module actions on $\mathbb{Z}[X]$ and $\mathbb{Q}(X)$, rational necklace functions $M_n(f) = \psi_n f$, annihilator ideals $\mathrm{Ann}_R(f)$, and inversion symmetry elements $[1] \pm [-1]$ (Sections 2.1–2.2). |
| `Papers/arxiv-2606.02324/Defs.lean` | Complex pole-freeness (`isDefinedAt`), complex evaluation (`evalComplex`), cyclotomic factor predicate (`isCyclotomicFactor`) with reduced-numerator and primitive-root equivalences, and Lemma 2.6 evaluation linearity (Section 2.1). |
| `Papers/arxiv-2606.02324/NecklaceFekete.lean` | Bridges to classical necklace polynomials (`FreeGroup.wittRat`), principal-character Fekete polynomials $F_n(x)$, modified Fekete rational functions $\tilde{F}_n(x) = M_n(x / (1 - x))$ ($n > 1$), and multiplicative necklace rational functions $P_n(f) = \psi_n * f$ (Section 1, Section 2.1, Remark 2.2). |
| `Papers/arxiv-2606.02324/CongruenceCriteria.lean` | Bracket congruence modulo $d$, Proposition 2.3 equivalences, Theorems 1.1/2.7 and 1.2/2.14, coefficient characterizations and support-controlled lifts for $\langle [1] \pm [-1] \rangle$ (Lemmas 2.15–2.16, Theorems 2.18 & 2.20), Remark 2.19, and Section 2 examples. |
| `Papers/arxiv-2606.02324/DivisorPairing.lean` | Combinatorial divisor-pairing characterizations (`HasDivisorPairing`) of $\phi_d(\psi_n) = 0$ (Proposition 2.8) and $\phi_d(\psi_n) \in \phi_d(\langle [1] \pm [-1] \rangle)$ (Propositions 2.22 & 2.27), Euler totient and Jordan totient $J_2$ divisibility corollaries (Corollaries 2.23–2.24 & 2.28–2.29), and Examples 2.25–2.26. |
| `Papers/arxiv-2606.02324/SignedMahler.lean` | Signed Mahler algebra $R^\pm = \mathbb{Z}[\{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}]$, signed substitutions $f(x) \mapsto f(\varepsilon x^m)$, signed Möbius–Mahler element $\psi_n$, complex signed evaluation, and Examples 3.2–3.3 (Section 3). |
| `Papers/arxiv-2606.02324/SignedCongruence.lean` | Signed modular homomorphism $\theta_d$ for $d = 2 d_0$ with $d_0$ even (Proposition 3.4), signed cyclotomic factor criteria (Proposition 3.5, Theorem 3.6), Example 3.7 ($\Phi_{24} \mid M_{35}(x / (1 + x^2))$), and odd/even signed symmetry criteria (Lemmas 3.8–3.9, Theorems 3.10–3.11). |
| `Papers/arxiv-2606.02324/GaloisLowering.lean` | Cyclotomic Galois action compatibility, Lemma 4.2 pole-freeness transport, Galois lowering criteria (Theorem 4.5(a)–(b)), modified Fekete families (Proposition 4.1), Proposition 4.3(a)–(b) with primality counterexamples, Remark 4.4, and Example 4.6 (Section 4). |
| `Papers/arxiv-2606.02324/RingProperties.lean` | Decomposition $\mathbb{Z}[\mathbb{Z}^\circ] \cong \mathbb{Z}[\mathbb{N}^\circ] \oplus [-1]\mathbb{Z}[\mathbb{N}^\circ]$, domain property of $\mathbb{Z}[\mathbb{N}^\circ]$, zero-divisor classification (Theorem A.1), exactness of $[1] \pm [-1]$ on $\mathbb{Q}(X)$ (Proposition A.3), faithfulness of $\mathbb{Z}[\mathbb{N}^\circ]$ on $\mathbb{Q}(X) \setminus \mathbb{Q}$ (Lemma A.4), Corollary A.5, and classification of $\mathrm{Ann}_{\mathbb{Z}[\mathbb{Z}^\circ]}(f)$ (Theorem A.6). |

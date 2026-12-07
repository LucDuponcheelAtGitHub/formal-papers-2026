# On $Z$-Noetherian Rings (`arXiv:2610.16178v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ambar Dubey, Tushar Singh, and Shiv Datt Kumar**, *On $Z$-Noetherian
Rings* (`arXiv:2610.16178v1`).

## Formalization Notes

The notes below record statement and proof-step discrepancies encountered while formalizing **Ambar
Dubey, Tushar Singh, and Shiv Datt Kumar**, *On $Z$-Noetherian Rings* (`arXiv:2610.16178v1`,
https://arxiv.org/abs/2610.16178) in Lean 4.

### 1. Converse of the Cohen-Type Criterion for ZD-Rings (Theorem 2.12)

* **Source location**: Section 2, Theorem 2.12
  (`Z-Noetherian_Ring.tex`, lines 197–206 of `arXiv:2610.16178v1`),
  referencing E. G. Evans, *Zero Divisors in Noetherian-Like Rings*, Trans. Amer. Math. Soc. **155**
  (1971), 505–512.
* **Source statement**: For a ZD-ring $R$, $R$ is $Z$-Noetherian if and only if every prime ideal
  $P$ of $R$ with $P \subseteq Z(R)$ is finitely generated.
* **Note**:
  1. The forward implication holds unconditionally for every commutative ring
     (`Ring.IsZNoetherian.fg_of_isPrime_of_subset_zeroDivisors`).
  2. In line 204 of the proof of the converse, to verify $P \subseteq Z_R(R/P)$ for $p \in P
     \subseteq Z(R)$, the argument picks $r \in R \setminus \{0\}$ with $p r = 0$ and treats both
     $r \in P$ ($r + P = 0$) and $r \notin P$ as witnessing $p \in Z_R(R/P)$. By the definition of
     $Z_R(R/P) = \{x \in R \mid \exists a \in R \setminus P,\; x a \in P\}$, a witness must lie in
     $R \setminus P$; for example, in $R = \mathbb{Z}/4\mathbb{Z}$ with $P = \langle 2 \rangle
     \subseteq Z(R)$ and $p = 2 \in P$, every nonzero $r$ satisfying $p r = 0$ equals $2 \in P$
     (`Ring.zdring_proof_step_annihilator_mem_ideal_witness`). Nevertheless, the inclusion $P
     \subseteq Z_R(R/P)$ itself holds for every proper ideal $P \neq R$ via the unit witness
     $a = 1 \in R \setminus P$ (`Ideal.subset_zeroDivisorsMod_of_ne_top`).
  3. In line 205, a maximal non-finitely-generated ideal $P \subseteq Z(R)$ is embedded by prime
     avoidance into one of the finitely many prime ideals $P_i$ satisfying $Z_R(R/P) =
     \bigcup_{i=1}^n P_i$, from which line 205 concludes $P = P_i$. However, $P \subseteq Z(R)$ does
     not ensure $Z_R(R/P) \subseteq Z(R)$, so $P_i$ need not lie in $Z(R)$ and need not be finitely
     generated; moreover, even when $P_i \subseteq Z(R)$, maximality of $P$ among
     non-finitely-generated ideals in $Z(R)$ implies that $P_i$ is finitely generated rather than
     $P = P_i$.
* **Counterexample in Lean**: Let $V$ be the valuation subring `Ring.LexValSubringRat` of the
  surjective rank-$2$ lexicographic monomial valuation on $\mathbb{Q}(X, Y)$ with value group
  $\mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}$, and let $R = V \times \mathbb{Q}$
  (`Ring.CohenZDCounterexample` in `Papers/arxiv_2610_16178/ZDRing.lean`):
  1. $R$ is a nontrivial commutative ring with identity satisfying all standing assumptions of the
     paper, and $R$ is a ZD-ring (`Ring.isZDRing_cohenZDCounterexample`), since every valuation ring
     and every Noetherian ring is a ZD-ring and ZD-rings are closed under binary products.
  2. Every prime ideal of $R$ contained in $Z(R) = (V \times \{0\}) \cup (\{0\} \times \mathbb{Q})$
     is principal and hence finitely generated (`Ring.forall_isPrime_fg_cohenZDCounterexample`): the
     only such prime ideals are $V \times \{0\} = \langle (1, 0) \rangle$ and
     $\{0\} \times \mathbb{Q} = \langle (0, 1) \rangle$.
  3. Nevertheless, $R$ is not $Z$-Noetherian (`Ring.not_isZNoetherian_cohenZDCounterexample`,
     bundled as `Ring.exists_isZDRing_forall_isPrime_fg_and_not_isZNoetherian`): $V$ admits a
     strictly ascending chain of principal ideals $\langle X_0 X_1^{-n} \rangle$ ($n \in \mathbb{N}$),
     and for the resulting non-finitely-generated ideal $J \subseteq V$, the product ideal
     $J \times \{0\}$ satisfies $J \times \{0\} \subseteq Z(R)$ without being finitely generated.
* **Amended statement in Lean**: Assuming in addition the sufficient closure condition that
  $Z_R(R/I) \subseteq Z(R)$ for every ideal $I \subseteq Z(R)$ (verified in Lean for integral
  domains such as the non-Noetherian valuation ring `Ring.LexValSubringRat` in
  `Ring.lexValSubringRat_zdring_cohen_witness`, local rings with maximal ideal $Z(R)$ such as
  $\mathbb{Z}/4\mathbb{Z}$ in `Ring.zmod_four_zdring_cohen_witness`, and reduced products of fields
  such as $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ in
  `Ring.zmod2_prod_zmod3_zdring_cohen_witness`), every ZD-ring $R$ satisfies: $R$ is $Z$-Noetherian
  if and only if every prime ideal $P \subseteq Z(R)$ is finitely generated
  (`Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`, proved via Zorn's lemma, prime avoidance,
  and Oka's lemma).

### 2. Proof-Step Note on Quotients by Nil Ideals (Proposition 2.4, Statement Valid)

* **Source location**: Section 2, Proposition 2.4 and proof
  (`Z-Noetherian_Ring.tex`, lines 85–96 of `arXiv:2610.16178v1`).
* **Source statement and status**: If $R$ is a $Z$-Noetherian ring and $I$ is a nil ideal of $R$,
  then $R/I$ is $Z$-Noetherian. **The proposition statement holds unconditionally as stated** and is
  proved in `Papers/arxiv_2610_16178/Defs.lean` (`Ring.IsZNoetherian.quotient_of_isNil`).
* **Proof-step discrepancy**: Given an ideal $J \subseteq Z(R/I)$ and its preimage
  $J' = \varphi^{-1}(J)$ under $\varphi : R \to R/I$, lines 90–93 argue from $a b \in I$ with
  $b \notin I$ that "$b^n \neq 0$ for any $n \in \mathbb{N}$" and conclude $J' \subseteq Z(R)$. When
  $I$ is a proper subideal of $\mathrm{Nil}(R)$, an element $b \notin I$ can still be nilpotent, and
  $J'$ need not lie in $Z(R)$.
* **Counterexample to intermediate proof step in Lean**: Over $R = (\mathbb{Z}/4\mathbb{Z})[X]$
  (Noetherian and hence $Z$-Noetherian), let $I = \langle 2 X \rangle$, which is a nil ideal since
  $(2 X)^2 = 0$ (`Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness` in
  `Papers/arxiv_2610_16178/SeparatingExamples.lean`):
  1. The constant polynomial $b = 2$ satisfies $b \notin I$ yet $b^2 = 0$.
  2. In $R/I$, the principal ideal $J = \langle \overline{X} \rangle$ satisfies
     $J \subseteq Z(R/I)$ (annihilated by $\overline{2} \neq 0$), whereas its preimage
     $J' = \varphi^{-1}(J)$ contains the monic indeterminate $X \notin Z(R)$, so
     $J' \not\subseteq Z(R)$.
* **Proof in Lean**: If $I = 0$, $R/I \cong R$ is $Z$-Noetherian; if $I \neq 0$, choosing a nonzero
  element $b \in I \subseteq \mathrm{Nil}(R) \subseteq Z(R)$ implies that $R$ is Noetherian
  (`Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors`), so $R/I$ is
  Noetherian and hence $Z$-Noetherian.

### 3. Proof-Step Note on Primary Decomposition (Theorem 2.8, Statement Valid)

* **Source location**: Section 2, Theorem 2.8
  (`Z-Noetherian_Ring.tex`, lines 163–172 of `arXiv:2610.16178v1`).
* **Source statement and status**: Let $R$ be a $Z$-Noetherian ring such that $Z(R)$ is an ideal of
  $R$; then every proper ideal $I$ of $R$ contained in $Z(R)$ is a finite intersection of primary
  ideals. **The theorem statement holds unconditionally as stated** and is proved in
  `Papers/arxiv_2610_16178/PrimaryDecomposition.lean`
  (`Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors`).
* **Proof-step discrepancy**: For a maximal counterexample $I \subseteq Z(R)$ written as
  $I = K \cap L$ with proper ideals $K, L$ satisfying $I \subsetneq K$ and $I \subsetneq L$, line
  171 sets $K_1 = K \cap Z(R)$ and asserts $I \subsetneq K_1$. In general, strict containment
  $I \subsetneq K$ does not persist after intersecting with $Z(R)$.
* **Counterexample to intermediate proof step in Lean**: Over
  $R = \mathbb{Q}[x, y]/(x^2, x y)$ (`Ring.DualXYQuot ℚ`, which is Noetherian and hence
  $Z$-Noetherian, with ideal $Z(R) = \langle \bar{x}, \bar{y} \rangle$), let
  $K = \langle \bar{x}, \bar{y} - 1 \rangle$, $L = Z(R)$, and $I = K \cap Z(R)$
  (`Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness` in
  `Papers/arxiv_2610_16178/SeparatingExamples.lean`): then $I \subseteq Z(R)$, $I$ is not primary,
  $K$ and $L$ are proper ideals with $I = K \cap L$, $I \subsetneq K$, and $I \subsetneq L$, yet
  $K_1 = K \cap Z(R) = I$.
* **Proof in Lean**: When $Z(R) = 0$, $R$ is an integral domain so $I = 0$ is prime and hence
  primary (`Ideal.isPrime_of_coe_eq_zeroDivisors`); when $Z(R) \neq 0$, choosing $0 \neq b \in Z(R)$
  implies that $R$ is Noetherian
  (`Ring.isNoetherianRing_of_isZNoetherian_of_exists_ne_zero_mem_zeroDivisors`), and the classical
  Lasker–Noether theorem yields a nonempty finite primary decomposition of $I$.

## Source & Attribution

* **Title**: On $Z$-Noetherian Rings
* **Authors**: Ambar Dubey, Tushar Singh, and Shiv Datt Kumar
* **Copyright**: Copyright © 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar (retained under the
  Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2610.16178 (`arXiv:2610.16178v1`, `math.AC`, October 2026)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of
  any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_16178/*.lean`,
  together with `README.md`, constitute an AI-generated formalization adapted from the source
  preprint by translating its mathematical definitions, examples, statements, and proofs into
  machine-checked Lean 4 (including a repaired hypothesis and counterexample for the Cohen-type
  ZD-ring criterion in `## Formalization Notes`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

Every compiled definition, remark, example, counterexample, proposition, lemma, and theorem in
`arXiv:2610.16178v1` (`Z-Noetherian_Ring.tex`) is formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorem axioms
or unproven conjecture hypotheses are used.

One compiled statement in `arXiv:2610.16178v1`—the converse direction of the Cohen-type theorem for
ZD-rings (Theorem 2.12, `Z-Noetherian_Ring.tex:197-206`)—requires an additional condition such as
$I \subseteq Z(R) \implies Z_R(R/I) \subseteq Z(R)$; `Papers/arxiv_2610_16178/ZDRing.lean` proves
the unconditional forward direction, constructs a counterexample $V \times \mathbb{Q}$ to the
unrestricted converse, and proves the repaired equivalence (see `## Formalization Notes`, which also records
proof-step formalization notes and counterexample witnesses for intermediate claims in lines 90–93,
line 171, and line 204 whose enclosing theorem statements hold unmodified). In Krull's Principal
Ideal Theorem (Theorem 2.16, `Z-Noetherian_Ring.tex:267-289`), the hypotheses $x \neq 0$ and $\neg \mathrm{IsUnit}(x)$ are shown to
be unneeded for the conclusion (with $\neg \mathrm{IsUnit}(x)$ already implied by minimal-prime
membership $P \in \mathrm{Min}((x))$), so the formalized theorem applies in strictly greater
generality.

## Module Structure & Source Mapping

| Source item (`Z-Noetherian_Ring.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 hierarchy (lines 60–64), Definition 2.1 (lines 68–70), Remark 2.2 (lines 78–80), Proposition 2.4 (lines 85–96), Proposition 2.5 (lines 99–108), Theorem 2.6 (lines 117–142) | `Papers/arxiv_2610_16178/Defs.lean` | `Ring.IsZNoetherian`, `Ring.IsNilStarNoetherian`, `Ring.IsZNoetherian.of_isNoetherianRing`, `Ring.IsZNoetherian.isNilStarNoetherian`, `Ring.isZNoetherian_iff_isNilStarNoetherian_of_zeroDivisors_eq_nilradical`, `Ring.isZNoetherian_iff_isNoetherianRing_or_isDomain`, `Ring.IsZNoetherian.quotient_of_isNil`, `Ideal.annihilator_ne_bot_of_subset_zeroDivisors`, `Ring.isZNoetherian_tfae` |
| Hierarchy separation (lines 61–64), Example 2.3 ($\prod_{\mathbb{N}} \mathbb{Z}_2$, lines 81–83), Counterexample to Proposition 2.5 (lines 110–113), Example 2.9 ($k[x, y]/(x^2, x y)$, lines 174–176), Proof-step witnesses (lines 90–93, 171) | `Papers/arxiv_2610_16178/SeparatingExamples.lean` | `Ring.isZNoetherian_mvPolynomial_nat`, `Ring.not_isNoetherianRing_mvPolynomial_nat`, `Ring.isNilStarNoetherian_pi_nat_zmod_two`, `Ring.not_isZNoetherian_pi_nat_zmod_two`, `Ring.SquareZeroVarQuot`, `Ring.annihilator_squareZeroVarMaxIdeal_eq_bot`, `Ring.DualXYQuot`, `Ring.nilradical_dualXYQuot`, `Ring.zeroDivisors_dualXYQuot`, `Ring.zeroDivisors_dualXYQuot_eq_poly`, `Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness`, `Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness` |
| Lemma 2.7 (lines 147–159), Theorem 2.8 (lines 163–172), Theorem 2.10 (lines 180–189) | `Papers/arxiv_2610_16178/PrimaryDecomposition.lean` | `Ideal.isPrimary_of_infIrred_of_subset_zeroDivisors`, `Ideal.isPrimary_of_inter_irred_of_subset_zeroDivisors`, `Ideal.exists_finset_inf_isPrimary_of_subset_zeroDivisors`, `Ideal.exists_primary_decomposition_of_subset_zeroDivisors`, `IsLocalization.zeroDivisors_eq`, `Localization.zeroDivisors_eq`, `IsLocalization.isZNoetherian`, `Localization.isZNoetherian`, `Localization.isZNoetherian_of_inter_eq_empty` |
| Definition 2.11 (lines 191–193), Theorem 2.12 (lines 197–206; see `## Formalization Notes`) | `Papers/arxiv_2610_16178/ZDRing.lean` | `Ideal.zeroDivisorsMod`, `Ring.IsZDRing`, `Ring.IsZNoetherian.fg_of_isPrime_of_subset_zeroDivisors`, `Ring.CohenZDCounterexample`, `Ring.exists_isZDRing_forall_isPrime_fg_and_not_isZNoetherian`, `Ring.isZNoetherian_iff_forall_isPrime_fg_of_isZDRing`, `Ring.zmod_four_zdring_cohen_witness`, `Ring.zdring_proof_step_annihilator_mem_ideal_witness` |
| Theorem 2.13 (lines 208–223), Lemma 2.14 (lines 225–227), Theorem 2.15 (lines 229–262), Theorem 2.16 (lines 267–289) | `Papers/arxiv_2610_16178/KrullHilbert.lean` | `Ideal.iInf_pow_eq_mul_iInf_pow_of_radical_subset_zeroDivisors`, `Ideal.exists_sub_one_mem_and_mul_iInf_pow_eq_zero`, `Polynomial.exists_ne_zero_C_mul_eq_zero_of_mem_zeroDivisors`, `Polynomial.isZNoetherian`, `Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors`, `Ideal.height_le_one_of_mem_minimalPrimes_span_singleton_of_subset_zeroDivisors`, `Ideal.isNoetherianRing_atPrime_and_height_le_one_of_mem_minimalPrimes`, `Ring.principal_ideal_theorem_dualXYQuot_height_eq_one` |

## Building & Verifying

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2610_16178.Defs Papers.arxiv_2610_16178.SeparatingExamples Papers.arxiv_2610_16178.PrimaryDecomposition Papers.arxiv_2610_16178.ZDRing Papers.arxiv_2610_16178.KrullHilbert
```

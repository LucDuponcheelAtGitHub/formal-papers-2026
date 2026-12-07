# Formalization of `arXiv:2606.11932v1`: *On $S$-prime and $S$-primary elements in multiplicative lattices*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled preprint
`On_S-prime_and_S-primary_elements_10June_2026.tex`
(`arXiv:2606.11932v1`, *On $S$-prime and $S$-primary elements in multiplicative lattices* by
Sachin Sarode, Chetan Patil, and Vinayak Joshi). Every counterexample and amended theorem below
is formalized in `namespace Papers.arxiv_2606_11932` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), satisfying all standing assumptions of Section 1 (in
particular, $S \subseteq L_*$ is multiplicatively closed with $1 \in S$ and $0 \notin S$).

### 1. Multi-Factor Converse for $S$-Primary Elements

- **Source location**: Section 3, Proposition 3.7 (`arXiv:2606.11932v1`).
- **Note**: The source states an equivalence between $q$ being $S$-primary and the
  existence of $s \in S$ such that whenever $i_1 i_2 \cdots i_n \le q$, there exist $j, k \in
  \{1, \dots, n\}$ with $s i_j \le q$ or $s i_k \le \sqrt{q}$. With unconstrained $j, k$ (allowing
  $j = k$ or arbitrary choices without pairing a distinct first index against the remaining indices),
  the converse does not hold—even in the classical ideal lattice with $S = \{1\}$—and the source
  proof establishes only the forward implication.
- **Counterexample (`SPrimary.lean`)**:
  `Papers.arxiv_2606_11932.not_isSPrimary_of_forall_finProd_le_counterexample` constructs
  `q = Ideal.span {X₀ ^ 2, X₀ * X₁}` in `Ideal (MvPolynomial (Fin 2) (ZMod 2))` with `S = {1}`.
  Because `radical q = Ideal.span {X₀}` is prime, every finite product `∏ k, f k ≤ q` satisfies
  `∃ k, f k ≤ radical q`, hence `∃ j k, 1 * f j ≤ q ∨ 1 * f k ≤ radical q`; yet
  `Ideal.span {X₀} * Ideal.span {X₁} ≤ q` with `X₀ ∉ q` and `X₁ ∉ radical q`, so `q` is not
  `S`-primary.
- **Adjusted formulation (`SPrimary.lean`)**:
  `Papers.arxiv_2606_11932.isSPrimary_iff_forall_finProd_le` characterizes `IsSPrimary S q` via
  the asymmetric multi-factor condition: for every `n : ℕ` and `f : Fin (n + 2) → L` with
  `∏ k, f k ≤ q`, either `s * f 0 ≤ q` or `∃ k ≠ 0, s * f k ≤ radical q`. The forward symmetric
  corollary is proved in
  `Papers.arxiv_2606_11932.IsSPrimary.exists_mul_le_or_mul_le_radical_finProd`.

### 2. Compactness of $l$ in Residual Chain Stationarity

- **Source location**: Section 3, Proposition 3.9 (`arXiv:2606.11932v1`).
- **Note**: The source asserts `(1) ⟹ (2) ⟹ (3) ⟹ (4)` quantifying "for all $l \in L$".
  However, the proof of `(2) ⟹ (3)` uses $l \le \sqrt{(q : s)} \implies s l^k \le q$ for some
  $k \ge 1$, which requires $l \in L_*$ to be compact in an arbitrary $c$-lattice. Without
  compactness of $l$, both `(2) ⟹ (3)` and `(1) ⟹ (4)` fail.
- **Counterexample (`SPrimary.lean`)**:
  `Papers.arxiv_2606_11932.not_isStationaryChain_residual_of_noncompact_counterexample` defines
  `TruncatedPowSeqRing` (modeling $\mathbb{F}_2[x_0, x_1, \dots] / (\{x_i x_j \mid i \ne j\} \cup
  \{x_i^{i+2}\})$) and takes `S = {1}`, `q = ⊥`, and `l = radical ⊥` in `Ideal TruncatedPowSeqRing`.
  Then `q` is `S`-primary and `residual q 1` is primary (`(1)` and `(2)` hold), while
  `k ↦ residual q (1 * l ^ (k + 1))` and `k ↦ residual q (l ^ (k + 1))` strictly ascend at every
  step (`x n ∈ residual q (l ^ (n + 2))` and `x n ∉ residual q (l ^ (n + 1))`), giving a counterexample to `(3)` and
  `(4)`.
- **Adjusted formulation (`SPrimary.lean`)**:
  `Papers.arxiv_2606_11932.isStationaryChain_residual_mul_pow_of_isPrimary_residual` and
  `Papers.arxiv_2606_11932.IsSPrimary.exists_isStationaryChain_and_isSStationaryChain_of_isCompactElement`
  establish `(2) ⟹ (3)` and `(1) ⟹ (3) ∧ (4)` for all compact elements `IsCompactElement l`.

### 3. Missing Disjointness Hypothesis in Monotonicity under $S \subseteq S'$

- **Source locations**:
  - Section 4, Lemma 4.20 (`arXiv:2606.11932v1`).
  - Section 5, Proposition 5.13 (`arXiv:2606.11932v1`).
- **Note**: Both statements claim that if $S \subseteq S'$ are multiplicatively closed
  subsets and $p$ (resp. $q$) is weakly $S$-prime (resp. weakly $S$-primary), then $p$ (resp. $q$)
  is weakly $S'$-prime (resp. weakly $S'$-primary). Because the definition of weakly $S'$-prime
  (resp. weakly $S'$-primary) requires $t \nleq p$ (resp. $t \nleq q$) for all $t \in S'$, this
  fails whenever $S' \setminus S$ contains an element below $p$ (resp. $q$).
- **Counterexamples**:
  - Weakly $S$-prime (`WeaklySPrimeOps.lean`):
    `Papers.arxiv_2606_11932.not_mono_isWeaklySPrime_without_disjoint` uses `Ideal (ZMod 12)`
    with `S = {(1)}`, `S' = {(1), (3)}`, and `p = (3)` (`IsMulClosed S`, `IsMulClosed S'`,
    `S ⊆ S'`, `IsWeaklySPrime S p`, yet `¬ IsWeaklySPrime S' p` since `(3) ∈ S'`).
  - Weakly $S$-primary (`WeaklySPrimaryOps.lean`):
    `Papers.arxiv_2606_11932.not_mono_isWeaklySPrimary_without_disjoint` uses `Ideal ℤ` with
    `S = {(1)}`, `S' = RingIdeal.principalSet (Submonoid.powers (4 : ℤ) : Set ℤ)`, and `q = (4)`
    (`IsMulClosed S`, `IsMulClosed S'`, `S ⊆ S'`, `IsWeaklySPrimary S q`, yet
    `¬ IsWeaklySPrimary S' q` since `(4) ∈ S'`).
- **Adjusted formulations**: `Papers.arxiv_2606_11932.IsWeaklySPrime.mono_of_forall_not_le`
  (`WeaklySPrimeOps.lean`) and `Papers.arxiv_2606_11932.IsWeaklySPrimary.mono_of_forall_not_le`
  (`WeaklySPrimaryOps.lean`) hold under the additional hypothesis `∀ t ∈ S', ¬ t ≤ p` (resp.
  `¬ t ≤ q`).

### 4. Product Separation Remark Witness $(9\mathbb{Z}, 4\mathbb{Z})$

- **Source location**: Section 4, Remark 4.28 (`arXiv:2606.11932v1`).
- **Note**: To show that $(p_1, p_2)$ need not be weakly $(S_1 \times S_2)$-prime when $p_1$
  is weakly $S_1$-prime and $p_2$ is weakly $S_2$-prime, Remark 4.28 asserts that $p_1 = 9\mathbb{Z}$
  and $p_2 = 4\mathbb{Z}$ are weakly $\{\mathbb{Z}\}$-prime in $Id(\mathbb{Z})$. However,
  $9\mathbb{Z}$ and $4\mathbb{Z}$ are primary, not weakly prime (in Section 4): $3\mathbb{Z} \cdot
  3\mathbb{Z} = 9\mathbb{Z} \neq (0)$ while $3 \notin 9\mathbb{Z}$.
- **Formalization (`WeaklySPrimeOps.lean`)**:
  - `Papers.arxiv_2606_11932.not_isWeaklyPrime_span_nine_int` refutes $9\mathbb{Z}$ being weakly
    prime, and `Papers.arxiv_2606_11932.not_isWeaklySPrime_prod_nine_four_int` confirms the pair
    failure.
  - The intended separation witness using genuine prime ideals `(3ℤ, 2ℤ)` is established in
    `Papers.arxiv_2606_11932.isWeaklySPrime_span_three_int`,
    `Papers.arxiv_2606_11932.isWeaklySPrime_span_two_int`, and
    `Papers.arxiv_2606_11932.not_isWeaklySPrime_prod_three_two_int`.
  - In Section 5 (Remark 5.20), `(9ℤ, 4ℤ)` is valid for weakly $S$-primary elements
    (`isWeaklySPrimary_span_nine_int`, `isWeaklySPrimary_span_four_int`,
    `not_isWeaklySPrimary_prod_nine_four_int` in `WeaklySPrimaryOps.lean`).

### 5. Omitted Hypotheses $n \ge 2$ and $p \ne 0$ / $q \ne 0$ in Finite-Product Corollaries

- **Source locations**:
  - Section 4, Corollary 4.30 (`arXiv:2606.11932v1`).
  - Section 5, Corollary 5.22 (`arXiv:2606.11932v1`).
- **Note**: Unlike the preceding binary direct-product theorems (Theorem 4.29 and Theorem 5.21),
  both $n$-fold direct-product corollaries omit the hypotheses $n \ge 2$ (`2 ≤ Fintype.card ι`)
  and $p \ne 0$ (resp. $q \ne 0$). Both hypotheses are required for the `(1) ⇒ (2)` implication:
  1. When $p = ⊥$ (resp. $q = ⊥$) for $n = 2$, $⊥$ is always weakly $S$-prime (resp. weakly
     $S$-primary), while no coordinate $i \ne j$ can contain an element of $S_i$ (as $0 \notin S_i$).
  2. When $n = 1$, $q = p_1$ can be nonzero and weakly $S_1$-prime (resp. weakly $S_1$-primary)
     without being $S_1$-prime (resp. $S_1$-primary), whereas item (2) reduces when $n = 1$ to
     being $S_1$-prime (resp. $S_1$-primary).
- **Counterexamples**:
  - Weakly $S$-prime (`WeaklySPrimeOps.lean`):
    `Papers.arxiv_2606_11932.not_isWeaklySPrime_pi_iff_of_bot` (for `ι = Fin 2`, `p = ⊥` in
    `Ideal ℤ`) and `Papers.arxiv_2606_11932.not_isWeaklySPrime_pi_iff_of_card_one_ne_bot` (for
    `ι = Fin 1`, `p _ = sBranchIdeal ≠ ⊥` in `Ideal SBranchRing`).
  - Weakly $S$-primary (`WeaklySPrimaryOps.lean`):
    `Papers.arxiv_2606_11932.isWeaklySPrimary_pi_bot_and_not_exists_le` (for `ι = Fin 2`,
    `q = ⊥` in `Ideal ℤ`) and
    `Papers.arxiv_2606_11932.not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot` (for `ι = Fin 1`,
    `q _ = sBranchIdeal ≠ ⊥` in `Ideal SBranchRing`).
- **Adjusted formulations**:
  `Papers.arxiv_2606_11932.isWeaklySPrime_pi_iff` (`WeaklySPrimeOps.lean`) and
  `Papers.arxiv_2606_11932.isWeaklySPrimary_pi_iff` (`WeaklySPrimaryOps.lean`), stated under
  explicit `2 ≤ Fintype.card ι` and `p ≠ ⊥` / `q ≠ ⊥` hypotheses (and `[IsQuantale (L i)]
  [IsIntegral (L i)] [IsCompactlyGeneratedMul (L i)]` in the weakly $S$-primary equivalence).

### Typographical Discrepancies and Formalization Notes

- **Proposition 2.11(2) and Proposition 3.10(2)**: The source writes "$p_2$ is an
  $S_2$-prime [resp. $S_2$-primary] element of $L_1$", a typographical slip for "$L_2$";
  `isSPrime_top_prod_iff` and `isSPrimary_top_prod_iff` use `p₂ : L₂`.
- **Lemma 4.27**: The quotient transfer results (`IsWeaklySPrime.quotient`,
  `isSPrime_of_quotient_isWeaklySPrime`, and `isWeaklySPrime_of_quotient_isWeaklySPrime`) are
  formalized under `[IsQuantale L] [IsIntegral L]`, matching Definition 2.4 of the quotient
  multiplicative lattice $L/i$ (whose multiplication and proof require join-distributivity, even
  though Lemma 4.27 states the ambient lattice as a $V$-lattice). The proof of Lemma 4.27(1) also
  includes a stray `"Let xy=0."` and concludes `"$j$ is an $\bar{S}$-primary element of $L/i$"`
  where `"weakly $\bar{S}$-prime"` is meant.
- **Theorem 5.6**: The ring-ideal bridge for weakly $S$-primary ideals writes "$S$ be a
  multiplicatively closed subset of $R$ disjoint from $S$" where disjointness from $Q$
  ($Q \cap S = \emptyset$, already built into `RingIdeal.IsWeaklySPrimary`) is intended.
- **Theorem 5.10**: Items (2) and (3) repeat `"for some s ∈ S"`, and the `(3) ⇒ (1)` proof writes
  `"weakly primary"` for `"weakly $S$-primary"`. In that `(3) ⇒ (1)` proof, assuming
  `s * a ≰ radical q` for the fixed witness `s ∈ S` suffices.
- **Proposition 5.19**: The proof of item (1) omits `"weakly"` before `"$\bar{S}$-primary element
  of $L/i$"` and writes $cd \le i$ in place of $cd \vee i = i$ in $L/i$.
- **Unneeded local hypotheses omitted in generalized statements**: `IsSPrime.mul_of_mem`
  (Lemma 2.7) omits redundant properness of `q`, `IsSPrime.exists_mul_radical_le` (Lemma 2.8) notes
  properness of `q` follows from `q ≤ p < ⊤`, `IsWeaklySPrime.quotient` (Lemma 4.27(1)) and
  `isSPrime_iff_quotient` (Proposition 2.6) omit compactness of `i`, and
  `IsWeaklySPrimary.exists_isWeaklyPrimary_residual` (Proposition 5.11(2)) omits `q ≠ 0` since the
  proof covers `q = ⊥`. Conversely, quotient closure `IsMulClosed.quotientImageSet`
  (Proposition 2.6 / Lemma 4.27(1)) requires the tacit disjointness `∀ t ∈ S, ¬ t ≤ i` so
  `⊥ ∉ Sbar` in `Quotient i`.

## Source & Attribution

- **Title**: *On $S$-prime and $S$-primary elements in multiplicative lattices*
- **Author(s)**: Sachin Sarode, Chetan Patil, Vinayak Joshi
- **Copyright**: Copyright © 2026 Sachin Sarode, Chetan Patil, Vinayak Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11932 (`arXiv:2606.11932v1`, `On_S-prime_and_S-primary_elements_10June_2026.tex`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and
statement-discrepancy repairs from the compiled manuscript
`On_S-prime_and_S-primary_elements_10June_2026.tex`
(`arXiv:2606.11932v1`, 1,057 lines) are formalized in Lean 4 strictly inside
`namespace Papers.arxiv_2606_11932` and proved with zero `sorry`s **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or conjecture axioms.

## Canonical Shared Carriers (`PaperLib.Order.MultiplicativeLattice`)

The paper formalization builds directly on canonical shared multiplicative-lattice structures and
theories in:

- `PaperLib.Order.MultiplicativeLattice.Basic`: `IsIntegral`, `IsReduced`,
  `IsCompactlyGeneratedMul`, `residual`, `ann`, `IsProper`, `IsPrime`, `IsZeroDivisor`, `radical`,
  and basic residual/radical lemmas.
- `PaperLib.Order.MultiplicativeLattice.Constructions`: $V$-lattices (`IsVLattice`),
  `OfInf`/`Diamond` separation, quotient multiplicative lattices `Quotient a` ($L/a$), and
  binary (`Prod`) and indexed (`Pi`) direct products with compactness, residual, and radical laws.
- `PaperLib.Order.MultiplicativeLattice.Primary`: compact radical equivalence
  `compact_le_radical_iff`, radical calculus, `IsPrimary`, `IsWeaklyPrime`, `IsWeaklyPrimary`,
  Dilworth principal elements (`IsPrincipalElem`, `IsPrincipalElemGenerated`), Anderson
  $r$-lattices (`IsRLattice`), and the `Ideal R` multiplicative/compact/`r`-lattice bridge.

## Paper Modules (`Papers.arxiv_2606_11932`)

1. **`Papers/arxiv_2606_11932/Defs.lean`** — Core definitions (`IsMulClosed`, `IsSPrime`,
   `sPrimeSpectrum`, `IsSPrimary`, `IsStationaryChain`, `IsSStationaryChain`, `IsSStationary`,
   `IsWeaklySPrime`, `IsSCompact`, `IsSNoetherian`, `IsWeaklySPrimary`), `_iff`/`_def`/projection
   APIs, `{1}` specializations, hierarchy implications, and bottom-element witnesses.
2. **`Papers/arxiv_2606_11932/MulClosed.lean`** — Closure constructions (`{1}`, `Prod`, `Pi`,
   `quotientImageSet`, `saturation`), compact downsets `compactIic` (modeling `((a)]`), and the
   ring-ideal predicates in `RingIdeal` (`principalSet`, `IsWeaklySPrime`, `IsSFinite`,
   `IsSNoetherian`, `IsWeaklySPrimary`).
3. **`Papers/arxiv_2606_11932/SPrime.lean`** — Section 2: residual characterization
   (`isSPrime_iff_exists_isPrime_residual`), zero-divisor criterion in $L/p$, quotient invariance
   (`isSPrime_iff_quotient`), product stability (`IsSPrime.mul_of_mem`), radical absorption for
   finite meets, direct product equivalences (`isSPrime_prod_top_iff`, `isSPrime_top_prod_iff`),
   and separating `Ideal ℤ` witnesses (`(6)` with powers of `3`).
4. **`Papers/arxiv_2606_11932/SPrimary.lean`** — Section 3: primary stability (`s * q`), radical
   $S$-primeness, residual and zero-divisor criteria, quotient invariance (`isSPrimary_iff_quotient`),
   multi-factor characterization (`isSPrimary_iff_forall_finProd_le` plus counterexample
   `not_isSPrimary_of_forall_finProd_le_counterexample`), residual chain stationarity for compact
   elements (`IsSPrimary.exists_isStationaryChain_and_isSStationaryChain_of_isCompactElement` plus
   counterexample `not_isStationaryChain_residual_of_noncompact_counterexample` on
   `TruncatedPowSeqRing`), direct product equivalences, and `Ideal ℤ` witnesses (`(12)` with
   powers of `3`).
5. **`Papers/arxiv_2606_11932/WeaklySPrimeCore.lean`** — Section 4 Part I: weakly prime transfer,
   `ZMod 24` / `ZMod 10` / `ZMod 12` separating examples, Almahdi–Bouba–Tamekkante ideal-product
   characterization and `RingIdeal.principalSet` / $S$-Noetherian bridges, square-zero dichotomy
   (`IsWeaklySPrime.isSPrime_of_sq_ne_bot`, `sq_eq_bot_of_not_isSPrime`,
   `radical_eq_radical_bot_of_not_isSPrime`, `eq_bot_or_isSPrime_of_isReduced`,
   `eq_bot_of_mul_eq_right_of_not_isSPrime`), nilradical absorption
   (`exists_mul_mul_radical_bot_eq_bot_of_not_isSPrime`), residual and `Set.Iic`/`compactIic`
   `List.TFAE` characterizations, weak primeness of `residual p s`, and the Cohen-type theorem for
   $S$-Noetherian $r$-lattices (`isSNoetherian_tfae`).
6. **`Papers/arxiv_2606_11932/WeaklySPrimeOps.lean`** — Section 4 Part II: subset descent and sharp
   monotonicity (`IsWeaklySPrime.of_subset_exists_mul_mem`,
   `IsWeaklySPrime.mono_of_forall_not_le` plus counterexample
   `not_mono_isWeaklySPrime_without_disjoint`), `ZMod 12` saturation and benchmark, bottom upgrade,
   `S`-absorption (`mul_of_exists_le`, `inf_of_exists_le`), quotient transfer, binary product
   `List.TFAE` (`isWeaklySPrime_prod_tfae`) with `(9ℤ, 4ℤ)` / `(3ℤ, 2ℤ)` checks, and finite product
   equivalence (`isWeaklySPrime_pi_iff` plus counterexamples
   `not_isWeaklySPrime_pi_iff_of_bot` and `not_isWeaklySPrime_pi_iff_of_card_one_ne_bot` via
   `SBranchRing`).
7. **`Papers/arxiv_2606_11932/WeaklySPrimaryCore.lean`** — Section 5 Part I: weakly primary
   transfer, `ZMod 24` / `ZMod 10` / `ZMod 12` separating examples, Celikel–Khashan ideal-product
   characterization and `RingIdeal.principalSet` bridge, square-zero dichotomy, residual and
   `Set.Iic`/`compactIic` `List.TFAE` characterizations, and weak primarity of `residual q s`.
8. **`Papers/arxiv_2606_11932/WeaklySPrimaryOps.lean`** — Section 5 Part II: subset descent and
   sharp monotonicity (`IsWeaklySPrimary.of_subset_exists_mul_mem`,
   `IsWeaklySPrimary.mono_of_forall_not_le` plus counterexample
   `not_mono_isWeaklySPrimary_without_disjoint`), `ZMod 12` benchmark, saturation, radical
   $S$-primeness when `⊥` is $S$-primary, `S`-absorption, nonempty finite meets with equal radicals,
   quotient transfer, binary product `List.TFAE` (`isWeaklySPrimary_prod_tfae`) with `(9ℤ, 4ℤ)`,
   and finite product equivalence (`isWeaklySPrimary_pi_iff` plus counterexamples
   `isWeaklySPrimary_pi_bot_and_not_exists_le` and
   `not_isWeaklySPrimary_pi_iff_of_card_one_ne_bot`).
9. **`Papers/arxiv_2606_11932.lean`** — Top-level umbrella re-exporting all eight paper modules.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_11932
lake exe axioms --module Papers.arxiv_2606_11932
```

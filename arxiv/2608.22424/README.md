# Preorder Preservation versus Congruence Preservation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Cégielski and Irène Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`.

## Source & Attribution

- **Title**: *Preorder Preservation versus Congruence Preservation*
- **Author(s)**: Patrick Cégielski, Irène Guessarian
- **Copyright**: Copyright © 2026 Patrick Cégielski, Irène Guessarian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22424 (`arXiv:2608.22424v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`FuturTCSrevArxiv.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2608_22424` and are re-exported by `Papers/arxiv_2608_22424.lean`.
- **Canonical carriers**: Built directly on `FirstOrder.Language` / `FirstOrder.Language.Structure` (`Mathlib.ModelTheory.Basic`), `FirstOrder.Language.Congruence` and `FirstOrder.Language.piStructure` (`PaperLib.ModelTheory.UniversalAlgebra.{Congruence,Product}`), `BoundedSublattice` (`PaperLib.Order.Lattice.PrimeCongruence`), `BooleanSubalgebra` and `CompleteSublattice` (`Mathlib.Order`), `FreeMonoid` (`Mathlib.Algebra.FreeMonoid.Basic`), `Semigroup.BicyclicMonoid` (`PaperLib.GroupTheory.Semigroup.Bicyclic`), `IsPrincipalIdealRing` (`Mathlib.RingTheory.PrincipalIdealDomain`), `PadicInt` (`Mathlib.NumberTheory.Padics.PadicIntegers` and `TauCeti.NumberTheory.Padics.RingHoms`), and `TauCeti.zHat` (`TauCeti.Topology.Algebra.Group.Profinite.ZHat.{Basic,Decomposition}`).
- **Compiled source coverage**: Covers every compiled definition, lemma, proposition, theorem, corollary, figure table, and worked example of `arXiv:2608.22424v1` (`FuturTCSrevArxiv.tex`, Sections 1–6). Several subtle mathematical discrepancies discovered in `arXiv:2608.22424v1` are documented with compiling Lean counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Results |
| --- | --- | --- |
| `Defs.lean` | Section 2.1–2.5 | `RelCompat`, `IsAlgStable`, `IsStablePreorder`, `IsStableOrder`, `IsCongPreserving`, `IsStablePreorderPreserving`, `freeze1`, `algFreezeClosure`, Słomiński's arity reduction (`relCompat_iff_forall_freeze1`), `syntacticPreorder`, `syntacticCong`, `IsRecognizable`, `isRecognizable_tfae`, `preimageLattice`, `preimageBoolAlg`, `preimageCompleteLattice`, `preimageCompleteBoolAlg` |
| `Signatures.lean` | Section 2.2–2.3, Figure 2, Lemma 4.20 (1) | Concrete signatures (`succLanguage`, `appendLanguage`, `addLanguage`, `mulLanguage`, `addMulLanguage`, `addGroupLanguage`), complete $\mathrm{Frz}$ / $\mathrm{Frz}^*$ tables on `ℕ`, `ℕ+`, `List α`, and exact syntactic-preorder analysis of `{9}` on `⟨ℕ; Suc⟩` |
| `WordPolynomials.lean` | Section 3.2 (`[acg22]`) | `evalWordPoly`, `IsWordPolynomial`, unbordered marker words, diamond normal form, Arnold–Cégielski–Guessarian affine-completeness theorem (`isWordPolynomial_of_preserves_appendCong`) |
| `GeneralLattices.lean` | Sections 2.5, 3.1, 3.3, Figure 5 | DNF characterizations (`mem_preimage*_iff_dnf`), saturation and initial-segment preservation (`isRelSaturated_of_mem_preimage*`, `isPreorderInitialSeg_of_mem_preimage*`), recognizability finiteness (`IsRecognizable.preimage*_finite`), general lattice and Boolean-algebra theorems (`isUnaryStablePreorderPreserving_iff_forall_preimageCompleteLattice`, `preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice`, `isUnaryCongPreserving_iff_forall_preimageCompleteBoolAlg`, `preserves_finiteIndex_congruence_iff_forall_preimageBoolAlg`), and all 12 arrows of the implication cube |
| `FreeMonoid.lean` | Sections 1, 2.2, 3.2, 3.4 | Non-recognizable example $L = \{a^n b a^n\}$ with $f(x) = x b x$ (`preimage_mirrorConcatMap_not_mem_preimageLattice`), non-freezification of quadratic word polynomials, `FreeMonoid α ≃[appendLanguage] List α`, free-monoid equivalence of congruence and stable preorder preservation (`isUnaryCongPreserving_appendLanguage_iff_isUnaryStablePreorderPreserving`), usual residual finiteness, failure of c-residual finiteness for $|\Sigma| \ge 2$ via `Semigroup.BicyclicMonoid`, and c-residual finiteness for $|\Sigma| \le 1$ |
| `ResiduallyFiniteMalcev.lean` | Sections 3.4–3.5 | `IsCResiduallyFinite`, `IsSPResiduallyFinite`, `IsUsuallyResiduallyFinite`, finite-index reduction and recognizable hull theorems, examples on `ℕ`, `ℕ^k`, `⟨ℕ; ×⟩` (same prime divisors), and `⟨ℚ; +⟩`, `IsMalcevTerm` / `HasMalcevTerm`, uniform product preservation (and non-uniform counterexample), Malcev collapse of reflexive stable relations to congruences, additive groups (`x - y + z`) vs. pure `⟨ℤ; +⟩`, and the 8-way Malcev equivalence theorem (`tfae_of_isCResiduallyFinite_hasMalcevTerm`) |
| `FryingPan.lean` | Sections 4.1–4.4 | Congruence classification on `ℕ` (`addLanguage_congruence_eq_bot_or_fryingPan`), equivalence across `Suc`/`+`/`+,×`, frying-pan monoids and semirings `FryingPan a k` (`M_{a,k}`), monogenic classification (`exists_addEquiv_fryingPan`), divisibility and overlinearity characterization (`isUnaryCongPreserving_addLanguage_nat_iff`), non-overlinear and non-monotone counterexamples, step submonoids $M_a^\pm$, and `isUnaryStablePreorderPreserving_addLanguage_nat_iff` |
| `NaturalNumbersAdd.lean` | Sections 1, 4.5 | Eventual periodicity (`IsEventuallyPeriodicNat`), Kleene regularity vs. recognizability (`isRegularNat_iff_isRecognizable`), Theorem A and Theorem 1.2 on unbounded sublattices (`thm_origin_tfae`, `thm_ipl1_*`), and Theorem 4.16 on bounded preimage lattices with constant-map counterexample (`thm_ipl_constant_counterexample`) and sharp repairs (`thm_ipl_nonConst_tfae`, `thm_ipl_monotone_tfae`) |
| `NaturalNumbersMul.lean` | Section 4.6 | Exact-division preimage lattices (`exactDivSet`, `mem_preimageLattice_mulLanguage_pnat_singleton_dvd`), concrete divisor-lattice examples `{2^n 5^p}` and `{1, 2, 4, 5, 10, 20}`, valuation congruences and morphisms (`valSetCong`, `primePartHom`), uncountability on `⟨ℕ+; ×⟩` vs. countability on `⟨ℕ; +⟩`, powers-of-two counterexample and sharp repairs (`powTwoIndicatorCong`, `oddPartCongNat`), and monomial characterization `thm_iplX_tfae` on `⟨ℕ+; ×⟩` |
| `Integers.lean` | Section 5 | Congruence preservation on principal commutative rings (`isUnaryCongPreserving_addMulLanguage_of_pir`), symmetry of reflexive `{+, ×}`-stable relations on commutative rings, congruences/recognizability/CP equivalence on `ℤ` (with `ℤ → ℤ` morphism counterexample), c-residual finiteness of `ℤ`, Bezout lattice characterization (`preimageLattice_eq_cosetUnions`), `thm_mainZ1_*`, product congruences on `ℤ^k`, and non-recognizable / non-CP counterexamples |
| `PadicAndProfinite.lean` | Section 6 | Projective-limit compatibility and base-$p$ negation carries on `ℤ_[p]`, valuation/unit characterization with zero guard, ideal classification (`padicInt_ideal_eq_bot_or_span_pow`), c-residual finiteness (`isCResiduallyFinite_addMulLanguage_padicInt`), divisibility CP characterization, recognizable subset characterization (`isRecognizable_addMulLanguage_padicInt_iff`), 8-way equivalence on `ℤ_[p]` (`tfae_addMulLanguage_padicInt`), finite-index ideal classification on `∀ ℓ : Nat.Primes, ℤ_[ℓ]` and `Additive TauCeti.zHat` (`zHat_finiteIndex_ideal_classification`), and the twin 4-way equivalences (`thm_zHat_*_tfae`) |

## Verification

Build and audit the full formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2608_22424
```

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source of Patrick Cégielski and Irène Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1` (`FuturTCSrevArxiv.tex`), together with the compiling Lean 4 counterexamples and sharp repaired statements in `Papers/arxiv_2608_22424/`.

---

### 1. Section 2.3, Example 2.9 (`FuturTCSrevArxiv.tex`, lines 560–564)

- **Source statement**: For $\mathcal{N} = \langle \mathbb{N}; \mathrm{Suc} \rangle$ and $L = \{9\}$, the paper writes that the left section $M_k = \{n \mid n \le_L k\}$ equals $\mathbb{N}$ if $k \ge 10$ and $\{k\}$ if $k \le 9$.
- **Discrepancy**: By Definition 2.8, $x \le_{\{9\}} y$ means $\forall \gamma \in \mathrm{Frz}^*(\mathcal{N}),\; \gamma(x) \in \{9\} \implies \gamma(y) \in \{9\}$, i.e., $\forall c \in \mathbb{N},\; x + c = 9 \implies y + c = 9$. Taking $x = 0$, $y = 10$, and $c = 9$ gives $0 + 9 = 9 \in \{9\}$ while $10 + 9 = 19 \notin \{9\}$, so $0 \not\le_{\{9\}} 10$ and $M_{10} \ne \mathbb{N}$. The piecewise formula given in the text actually describes the *right* section $\{n \mid k \le_L n\}$ rather than the left section $M_k = \{n \mid n \le_L k\}$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/Signatures.lean`)**:
  - Counterexample: `not_syntacticPreorder_succLanguage_nine_zero_ten` (`¬ syntacticPreorder succLanguage {9} 0 10`).
  - Exact characterization: `syntacticPreorder_succLanguage_singleton_nine_iff` ($x \le_{\{9\}} y \iff 10 \le x \lor x = y$), `leftSection_syntacticPreorder_succLanguage_nine` ($M_k = \{n \mid 10 \le n\}$ for $k \ge 10$, and $\{k\} \cup \{n \mid 10 \le n\}$ for $k \le 9$), and `rightSection_syntacticPreorder_succLanguage_nine` ($\{n \mid k \le_{\{9\}} n\} = \mathbb{N}$ for $k \ge 10$, and $\{k\}$ for $k \le 9$).

---

### 2. Section 3.5, Lemma 3.16 (`FuturTCSrevArxiv.tex`, lines 1391–1393)

- **Source statement**: If algebras $\mathcal{A}_i = \langle A_i; \Xi \rangle$ having the same signature each admit a Malcev term $t_i$, then any direct product of such algebras also admits a Malcev term ("which is the product of the $t_i$'s").
- **Discrepancy**: In a first-order signature $\Xi$, a Malcev term on the product $\prod_i \mathcal{A}_i$ must be a single syntactic $\Xi$-term $t(x, y, z)$. When the witnessing terms $t_i$ are allowed to vary with the index $i$, the product need not admit any Malcev term in $\Xi$. For instance, take $\Xi = \{f^{(3)}, g^{(3)}\}$, interpret $f(x, y, z) = x - y + z$ and $g = 0$ on $\mathbb{Z}$, and interpret $f = \mathrm{false}$ and $g(x, y, z) = x \oplus y \oplus z$ on $\mathrm{Bool}$. Each factor has a Malcev term ($f$ on $\mathbb{Z}$ and $g$ on $\mathrm{Bool}$), yet no $\Xi$-term is a Malcev term on $\mathbb{Z} \times \mathrm{Bool}$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/ResiduallyFiniteMalcev.lean`)**:
  - Counterexample: `hasMalcevTerm_twoTernaryLanguage_int`, `hasMalcevTerm_twoTernaryLanguage_bool`, and `not_hasMalcevTerm_twoTernaryLanguage_prod`.
  - Sharp repair: assuming a *common* Malcev term $t$ shared across all factors (as in any Malcev variety, such as groups), $t$ is a Malcev term on both indexed and binary direct products (`isMalcevTerm_pi`, `hasMalcevTerm_pi`, `isMalcevTerm_prod`, `hasMalcevTerm_prod`).

---

### 3. Section 3.5, Example 3.18 Item 2 (`FuturTCSrevArxiv.tex`, line 1414; also line 2450)

- **Source statement**: The text asserts that $\mathcal{Z} = \langle \mathbb{Z}; + \rangle$ has a Malcev term (and line 2450 invokes this to deduce Theorem 5.10 via Theorem 3.20).
- **Discrepancy**: In the pure additive semigroup signature $\{+\}$ (`addLanguage`, without unary negation), $\langle \mathbb{Z}; + \rangle$ has no Malcev term. Indeed, the usual order $\le$ on $\mathbb{Z}$ is an `addLanguage`-stable preorder that is not symmetric, contradicting Proposition 3.17 if a Malcev term existed; correspondingly, $x \mapsto -x$ preserves all `addLanguage`-congruences on $\mathbb{Z}$ while failing to preserve `addLanguage`-stable preorders.
- **Formal witness & repair (`Papers/arxiv_2608_22424/ResiduallyFiniteMalcev.lean`, `Papers/arxiv_2608_22424/Integers.lean`)**:
  - Counterexamples: `isStablePreorder_int_le_addLanguage`, `not_hasMalcevTerm_addLanguage_int`, `neg_isUnaryCongPreserving_addLanguage_int`, and `neg_not_isUnaryStablePreorderPreserving_addLanguage_int`.
  - Sharp repairs: in the additive group signature $\langle \mathbb{Z}; +, -, 0 \rangle$ (`addGroupLanguage`), $t(x, y, z) = x - y + z$ is a Malcev term (`isMalcevTerm_addGroupLanguage`, `hasMalcevTerm_addGroupLanguage_piStructure`), so Theorem 3.20 applies directly (`thm_mainZ1_addGroupLanguage_tfae`). Moreover, Theorem 5.10 itself remains true for $\langle \mathbb{Z}; + \rangle$ and $\langle \mathbb{Z}; +, \times \rangle$ via a direct proof using Lemma 5.8 and Corollary 5.5 (`thm_mainZ1_addLanguage`, `thm_mainZ1_addMulLanguage`).

---

### 4. Section 4.5, Theorem 4.16 (`FuturTCSrevArxiv.tex`, lines 1923–1940) and Bounded-Lattice Reading of Theorem 1.2 (lines 263–276)

- **Source statement**: For any monotone non-decreasing $f : \mathbb{N} \to \mathbb{N}$ and $\mathcal{N} = \langle \mathbb{N}; + \rangle$, Theorem 4.16 asserts the equivalence of: (1) $f$ is $\mathcal{N}$-congruence preserving and $f(x) \ge x$ for all $x$; (2) for every finite $L \subseteq \mathbb{N}$, $\mathfrak{L}_{\mathcal{N}}(L)$ is closed under $f^{-1}$; and (3) for every recognizable $L \subseteq \mathbb{N}$, $\mathfrak{L}_{\mathcal{N}}(L)$ is closed under $f^{-1}$.
- **Discrepancy**: In Section 2.5 (Definition 2.15 and Remark 3.2), $\mathfrak{L}_{\mathcal{A}}(L)$ is defined as a *bounded* sublattice of $\mathcal{P}(A)$, so both $\bot = \emptyset$ and $\top = \mathbb{N}$ belong to $\mathfrak{L}_{\mathcal{N}}(L)$ for every $L$. Consequently, any constant function $f(x) = c$ (for example $f(x) = 5$) is monotone non-decreasing and satisfies $f^{-1}(X) \in \{\emptyset, \mathbb{N}\} \subseteq \mathfrak{L}_{\mathcal{N}}(L)$ for every $X$ and $L$, so both (2) and (3) hold, whereas condition (1) fails because $f(c + 1) = c < c + 1$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/NaturalNumbersAdd.lean`)**:
  - Counterexample: `constFive` and `thm_ipl_constant_counterexample`.
  - Sharp repairs:
    1. Requiring $f$ to be non-constant (as in Theorem 4.17) restores the full 3-way equivalence on bounded preimage lattices (`thm_ipl_nonConst_tfae`, `thm_ipl_nonConst_mem_iff`).
    2. Allowing all monotone functions $f$ on bounded preimage lattices equates (2) and (3) with "$f$ is $\mathcal{N}$-congruence preserving" (equivalently, congruence preserving and either constant or satisfying $\forall x, x \le f(x)$) (`thm_ipl_monotone_tfae`, `thm_ipl_monotone_weakened_iff`).
    3. Using *unbounded* sublattices (`Sublattice (Set ℕ)`, not forced to contain $\emptyset$ or $\mathbb{N}$, matching the original setting of `[cgg14ipl]`), Theorem A and Theorem 1.2 hold verbatim for all monotone functions including constants (`thm_origin_tfae`, `thm_ipl1_addLanguage`, `thm_ipl1_succLanguage`, `thm_ipl1_addMulLanguage`).

---

### 5. Section 4.6, Example on Multiplicative Congruences on $\mathbb{N}$, Item 2 (`FuturTCSrevArxiv.tex`, lines 1998–2000)

- **Source statement**: The paper states that the relation $x \sim y \iff (x = y \lor \text{both } x, y \text{ are powers of } 2)$ is a congruence on $\langle \mathbb{N}; \times \rangle$ (but not on $\langle \mathbb{N}; + \rangle$).
- **Discrepancy**: This equivalence relation is not compatible with multiplication: $2 \sim 4$ and $3 \sim 3$, yet $2 \cdot 3 = 6$ and $4 \cdot 3 = 12$ are neither equal nor powers of $2$, so $6 \not\sim 12$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/NaturalNumbersMul.lean`)**:
  - Counterexample: `powTwoRel`, `equivalence_powTwoRel`, and `not_isAlgStable_mulLanguage_powTwoRel`.
  - Sharp repairs: both the 2-class kernel congruence of the paper's morphism $\varphi : \langle \mathbb{N}; \times \rangle \to \langle \mathbb{Z}/2\mathbb{Z}; \times \rangle$ (`powTwoIndicatorCong`, `not_isAlgStable_addLanguage_powTwoIndicatorCong`) and the congruence generated by `powTwoRel`—identifying numbers with equal odd part (`oddPartCongNat`, `oddPartCongNat_eq_conGen_powTwoRel`, `not_isAlgStable_addLanguage_oddPartCongNat`)—are genuine $\langle \mathbb{N}; \times \rangle$-congruences that fail for $\langle \mathbb{N}; + \rangle$.

---

### 6. Section 4.6, Lemma 4.20 Part 2 and the Following Example (`FuturTCSrevArxiv.tex`, lines 2020–2043)

- **Source statement**: Lemma 4.20 (2) states that for a singleton $L = \{c\} \subseteq \mathbb{N}^*$, all sets in $\mathfrak{L}_\times(L)$ are sets of divisors of $c$; part (1) of the following example states $\mathfrak{L}_\times(\{2^n 5^p \mid n, p \in \mathbb{N}\}) = \{\emptyset, L\}$; and part (2) lists 9 sets for $\mathfrak{L}_\times(\{1, 2, 4, 5, 10, 20\})$.
- **Discrepancy**:
  1. Because $\mathfrak{L}_\times(L)$ is a *bounded* sublattice of $\mathcal{P}(\mathbb{N}^*)$, the top element $\mathbb{N}^* = \mathrm{Set.univ}$ always belongs to $\mathfrak{L}_\times(L)$, so $\mathbb{N}^* \in \mathfrak{L}_\times(\{c\})$ is not a set of divisors of $c$, and $\mathbb{N}^+$ also belongs to $\mathfrak{L}_\times(\{2^n 5^p\})$ and $\mathfrak{L}_\times(\{1, 2, 4, 5, 10, 20\})$.
  2. In part (2) of that example for $L = \{1, 2, 4, 5, 10, 20\}$, even among proper subsets of $L$, the enumerated list omits $\{1, 2, 4, 5, 10\} = \{1, 2, 4\} \cup \{1, 2, 5, 10\} = (L / 5) \cup (L / 2)$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/NaturalNumbersMul.lean`)**:
  - Counterexamples: `univ_mem_preimageLattice_mulLanguage_pnat_and_not_dvd`, `three_notMem_powTwoFiveSet`, `twentyDivMidSet_mem_preimageLattice`, and `twentyDivMidSet_notMem_paperList`.
  - Sharp repairs: `mem_preimageLattice_mulLanguage_pnat_singleton_dvd` (every $X \in \mathfrak{L}_\times(\{c\})$ with $X \ne \mathbb{N}^+$ consists of divisors of $c$, which suffices for Fact 1 of Theorem 4.17 because $f$ is non-constant), `preimageLattice_mulLanguage_powTwoFiveSet` ($\{\emptyset, L, \mathbb{N}^+\}$), and `preimageLattice_mulLanguage_twentyDivSet` (the complete 11-element bounded lattice including `{1, 2, 4, 5, 10}` and `Set.univ`).

---

### 7. Section 5.1, Lemma 5.1 (`FuturTCSrevArxiv.tex`, lines 2232–2238)

- **Source statement**: Lemma 5.1 states that $\langle \mathbb{Z}; +, \times \rangle$ and $\langle \mathbb{Z}; + \rangle$ have the same congruences, congruence-preserving functions $\mathbb{Z} \to \mathbb{Z}$, *morphisms $\mathbb{Z} \to \mathbb{Z}$*, and recognizable subsets of $\mathbb{Z}$.
- **Discrepancy**: While congruences, congruence-preserving functions, and recognizable subsets do coincide, morphisms $\mathbb{Z} \to \mathbb{Z}$ do not: the homothety $\varphi(x) = 2x$ is a $\langle \mathbb{Z}; + \rangle$-morphism $\mathbb{Z} \to \mathbb{Z}$ that does not preserve multiplication ($\varphi(1 \cdot 1) = 2 \ne 4 = \varphi(1)\varphi(1)$), mirroring the analogous remark on $\mathbb{N}$ in Section 4.1.
- **Formal witness & repair (`Papers/arxiv_2608_22424/Integers.lean`)**:
  - Counterexample: `twoMulIntAddHom` and `not_exists_addMulLanguage_hom_twoMul`.
  - Sharp statements for the three valid equivalences: `congruenceIntAddEquivAddMul`, `isUnaryCongPreserving_addMulLanguage_int_iff`, `isCongPreserving_addMulLanguage_int_iff`, and `isRecognizable_addMulLanguage_int_iff`.

---

### 8. Section 5.4, Lemma 5.8 (`FuturTCSrevArxiv.tex`, lines 2377–2378)

- **Source statement**: For $L = \emptyset$ or $L = \mathbb{Z}$, Lemma 5.8 asserts that $\mathfrak{L}_{\langle \mathbb{Z}; + \rangle}(L)$ and $\mathfrak{L}_{\langle \mathbb{Z}; +, \times \rangle}(L)$ coincide with the singleton $\{L\}$.
- **Discrepancy**: Because preimage lattices are bounded sublattices of $\mathcal{P}(\mathbb{Z})$, both $\bot = \emptyset$ and $\top = \mathbb{Z}$ always belong to $\mathfrak{L}_{\langle \mathbb{Z}; + \rangle}(L)$, so for $L \in \{\emptyset, \mathbb{Z}\}$ these lattices equal $\{\emptyset, \mathbb{Z}\}$ rather than $\{L\}$.
- **Formal witness & repair (`Papers/arxiv_2608_22424/Integers.lean`)**:
  - Counterexamples: `preimageLattice_empty_ne_singleton`, `preimageLattice_univ_ne_singleton`.
  - Sharp statements: `preimageLattice_empty_eq`, `preimageLattice_univ_eq`, and for every recognizable $L$ with minimal period $k$, `preimageLattice_eq_cosetUnions`.

---

### 9. Section 5.5, Remark on Direct Products of $\langle \mathbb{Z}; + \rangle$ (`FuturTCSrevArxiv.tex`, lines 2463–2465)

- **Source statement**: The remark in Section 5.5 states that any congruence on a direct product of algebras $\langle \mathbb{Z}; + \rangle$ is a product of congruences on $\langle \mathbb{Z}; + \rangle$.
- **Discrepancy**: On $\mathbb{Z}^2$ with only addition $\langle \mathbb{Z}; + \rangle$ (or the additive group $\langle \mathbb{Z}; +, -, 0 \rangle$), the diagonal congruence $(x_0, x_1) \sim (y_0, y_1) \iff x_0 - x_1 = y_0 - y_1$ is not a product of congruences $c_0 \times c_1$ on the two factors. Product decomposition of congruences does hold for the ring signature $\langle \mathbb{Z}; +, \times \rangle$, where multiplication by the coordinate idempotents separates the factors.
- **Formal witness & repair (`Papers/arxiv_2608_22424/Integers.lean`)**:
  - Counterexamples: `diagDiffAddCong`, `not_exists_prod_diagDiffAddCong`, `diagDiffAddGroupCong`, and `not_exists_prod_diagDiffAddGroupCong`.
  - Sharp positive result for $\langle \mathbb{Z}; +, \times \rangle$: `addMulLanguage_congruence_pi_eq_prod`.

# Formalization of *"The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order"* (`arXiv:2604.01507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Diego Gerardo Roldán's preprint `arXiv:2604.01507v1`, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

**Important scope note (refuted main theorem & amended result):** The literal statement of **Theorem 1.1** (`qwalkRoldan.tex:128–134`) and the **Section 2.1** claim that every prime-order strongly regular graph is circulant (`qwalkRoldan.tex:172–175`) do not hold for non-vertex-transitive graphs: at prime order $p = 29$, the Paley graph `paley29Graph` and a non-vertex-transitive strongly regular graph `nonVT29Graph` with the same parameters $\mathrm{srg}(29, 14, 6, 7)$ have equal Grover quantum walk characteristic polynomials despite being non-isomorphic. Accordingly, this formalization proves all sound definitions, Sections 2–4 and Section 6 results, formal **refutations** of Theorem 1.1 and Section 2.1 under standard Lean axioms (`not_quantumWalkCharPoly_distinguishes_srg_prime`, `counterexample_thm_main`, `not_forall_srg_prime_iso_circulant`, `counterexample_preliminaries_circulant`) alongside counterexamples and repairs for local discrepancies in Section 4 and Section 5, and the sharp **amended Theorem 1.1** under the additional hypothesis of vertex-transitivity (`repaired_thm_main`, `vertexTransitive_iso_iff_quantumWalkCharPoly_eq`), while omitting conditional proofs of claims that depend on the refuted unconditioned Theorem 1.1.

## Formalization Notes

The notes below record the discrepancies observed between compiled claims in Diego Gerardo Roldán, *"The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order"* (`arXiv:2604.01507v1`, `qwalkRoldan.tex`) and the corresponding verified theorems in Lean 4 (all proved strictly under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1.1 (`qwalkRoldan.tex:128–134`) and Section 2.1 Circulant Claim (`qwalkRoldan.tex:172–175`)

- **Compiled claims (`arXiv:2604.01507v1`)**:
  - Section 2.1 (`qwalkRoldan.tex:172–175`): *"Every vertex-transitive graph of prime order is a circulant graph [Turner1967]. In particular, every $\mathrm{srg}(p,k,\lambda,\mu)$ with $p$ prime is isomorphic to $\mathrm{Cay}(\mathbb{Z}_p,S)$ for some connection set $S$ with $|S|=k$."*
  - Section 1, Theorem 1.1 (`qwalkRoldan.tex:128–134`): *"Let $p$ be a prime and let $G$, $G'$ be strongly regular graphs of order $p$ with common degree $k \ge 6$. Then $G \cong G' \iff \chi_q(G,\lambda) = \chi_q(G',\lambda)$."*
- **Observed discrepancy**:
  While Turner's theorem guarantees that every vertex-transitive graph of prime order is circulant, a strongly regular graph of prime order $p$ need not be vertex-transitive. At the smallest prime admitting non-isomorphic strongly regular graphs with the same parameters, $p = 29$, there are $41$ pairwise non-isomorphic strongly regular graphs with parameters $(29, 14, 6, 7)$ (`paley29Graph` is the unique circulant/vertex-transitive member, while `nonVT29Graph` is non-vertex-transitive). Because all strongly regular graphs with common parameters $(n, k, \ell, \mu)$ share the same adjacency spectrum (`SimpleGraph.IsSRGWith.hasThreeEigenvalues`) and edge count, and for connected regular graphs `groverMatrix.charpoly` is determined by the normalized adjacency spectrum together with the edge count and $-1$ eigenspace multiplicity (`SimpleGraph.Connected.roots_charpoly_groverMatrix`), `paley29Graph` and `nonVT29Graph` have identical quantum walk characteristic polynomials despite not being isomorphic.
- **Formal refutations and non-vacuity (`Counterexample.lean`, `MainTheorem.lean`)**:
  - `Papers.arxiv_2604_01507.counterexample_preliminaries_circulant` (`Counterexample.lean:509`) and `Papers.arxiv_2604_01507.not_forall_srg_prime_iso_circulant` (`MainTheorem.lean:205`): prove over every universe `Type*` (via `ULift (Fin 29)`) that `nonVT29Graph` satisfies `IsSRGWith 29 14 6 7` (`6 ≤ 14`, `0 < 7`, `14 + 1 < 29`, `Nat.Prime 29`) yet is neither vertex-transitive nor isomorphic to any circulant graph over `ZMod 29`.
  - `Papers.arxiv_2604_01507.counterexample_thm_main` (`Counterexample.lean:519`) and `Papers.arxiv_2604_01507.not_quantumWalkCharPoly_distinguishes_srg_prime` (`MainTheorem.lean:180`): refute the literal statement of Theorem 1.1 under all standing hypotheses (`Nat.Prime p`, `6 ≤ k`, `0 < μ`, `k + 1 < p`, common vertex type `V`, common SRG parameters `(p, k, ℓ, μ)`).
  - `Papers.arxiv_2604_01507.exists_nondegenerate_srg_prime_pair` (`MainTheorem.lean:224`): proves joint satisfiability of all standing hypotheses on `ULift (Fin 29)`.
- **Downstream status & adjusted formulation**:
  - Literal Theorem 1.1 (without vertex-transitivity) and the abstract/Section 7 polynomial-time graph-isomorphism claim for *all* prime-order SRGs with $k \ge 6$ (`Abstract`, `qwalkRoldan.tex:82–85`; Section 7, `qwalkRoldan.tex:604–606, 619–621`) are omitted rather than proved conditionally (zero conditional `(hFalse : ...) → ...` wrappers are included).
  - Under the missing hypothesis that both graphs are vertex-transitive (or circulant), Theorem 1.1 holds in full (even without strong regularity or `k ≥ 6`): proved in `Papers.arxiv_2604_01507.circulant_iso_iff_quantumWalkCharPoly_eq` (`MainTheorem.lean:804`), `Papers.arxiv_2604_01507.vertexTransitive_iso_iff_quantumWalkCharPoly_eq` (`MainTheorem.lean:820`), and `Papers.arxiv_2604_01507.repaired_thm_main` (`MainTheorem.lean:840`), with non-vacuity witness `Papers.arxiv_2604_01507.exists_nondegenerate_repaired_thm_main` (`MainTheorem.lean:853`).

---

### 2. Proposition 4.1 (`qwalkRoldan.tex:291–321`)

- **Compiled claim (`arXiv:2604.01507v1`)**:
  Proposition 4.1 (`qwalkRoldan.tex:291–298`) and Remark 4.2 (`qwalkRoldan.tex:315–321`) state that for $|\phi_j\rangle \coloneqq \frac{1}{\sqrt{k}}\sum_{s \in S} \omega^{js}|s\rangle$,
  $$\langle \phi_j | \hat{S}^{(j)} | \phi_j \rangle = \frac{\widehat{A}_G(j)}{k}.$$
- **Observed discrepancy**:
  By `qwalkRoldan.tex:257`, $\hat{S}^{(j)}|s\rangle = \omega^{js}|-s\rangle$, so $(\hat{S}^{(j)})_{s, s''}$ is $\omega^{j s''}$ when $s = -s''$ (equivalently $s'' = -s$). In the inner product $\langle \phi_j | \hat{S}^{(j)} | \phi_j \rangle$, conjugating the left factor replaces $\overline{\omega^{j(-s'')}}$ with $\omega^{j s''}$ (not $\omega^{-j s''}$), yielding three factors $\omega^{j s''}$ and hence
  $$\langle \phi_j | \hat{S}^{(j)} | \phi_j \rangle = \frac{\widehat{A}_G(3j)}{k}.$$
  Whenever $\widehat{A}_G(3j) \neq \widehat{A}_G(j)$, the stated equality fails; the identity that actually equals $\widehat{A}_G(j)/k$ is $\langle v_+ | \hat{S}^{(j)} | v_+ \rangle$ for $|v_+\rangle = \frac{1}{\sqrt{k}}\sum_{s \in S}|s\rangle$.
- **Formal counterexample and repair (`BlockKeyIdentities.lean`)**:
  - Exact identity for $|\phi_j\rangle$: `Papers.arxiv_2604_01507.inner_ketPhi_shiftBlock_ketPhi` (`BlockKeyIdentities.lean:724`) proves $\langle \phi_j, \hat{S}^{(j)} \phi_j \rangle = \widehat{A}_G(3j) / |S|$.
  - Counterexample: `Papers.arxiv_2604_01507.counterexample_prop_key_paley17` (`BlockKeyIdentities.lean:757`) proves that on `Cay(ZMod 17, paley17Set)` (`srg(17, 8, 3, 4)`) at $j = 1$, $\langle \phi_1, \hat{S}^{(1)} \phi_1 \rangle \neq \widehat{A}_G(1)/8$.
  - Repair: `Papers.arxiv_2604_01507.inner_ketVPlus_shiftBlock_ketVPlus` (`BlockKeyIdentities.lean:695`) proves $\langle v_+, \hat{S}^{(j)} v_+ \rangle = \widehat{A}_G(j)/|S|$.

---

### 3. Invariant Subspace in the Proof of Lemma 4.4 (`qwalkRoldan.tex:385–405`)

- **Compiled claim (`arXiv:2604.01507v1`)**:
  The statement of Lemma 4.4 (`qwalkRoldan.tex:369–379`) is true, but its proof (`qwalkRoldan.tex:385–405`) asserts that the subspace $W_j = \mathrm{span}\{|\phi_j\rangle, \hat{S}^{(j)}|v_+\rangle\}$ is invariant under $U_G^{(j)} = \hat{S}^{(j)} C_{\mathrm{loc}}$, asserting $|\phi_j^\perp\rangle \perp |\phi_j\rangle$ (false whenever $c_j \neq \pm 1$, since $|\phi_j\rangle = c_j|v_+\rangle + |\phi_j^\perp\rangle$ with $|v_+\rangle \perp |\phi_j^\perp\rangle$ implies $\langle \phi_j, \phi_j^\perp \rangle = \|\phi_j^\perp\|^2 = 1 - |c_j|^2 \neq 0$) and hence concluding $\hat{S}^{(j)}|\phi_j^\perp\rangle \in W_j^\perp$ and $U_G^{(j)}|\phi_j\rangle \in W_j$.
- **Observed discrepancy**:
  In general $U_G^{(j)}(\hat{S}^{(j)}|v_+\rangle) = \frac{2\widehat{A}_G(j)}{k}\hat{S}^{(j)}|v_+\rangle - |v_+\rangle$, so $U_G^{(j)}$-invariance of $\mathrm{span}\{|\phi_j\rangle, \hat{S}^{(j)}|v_+\rangle\}$ is equivalent to $|v_+\rangle \in \mathrm{span}\{|\phi_j\rangle, \hat{S}^{(j)}|v_+\rangle\}$, which fails whenever $p$ and $S$ are not constrained to force collinearity of $\{|v_+\rangle, |\phi_j\rangle, \hat{S}^{(j)}|v_+\rangle\}$. By contrast, $\widetilde{W}_j \coloneqq \mathrm{span}\{|v_+\rangle, \hat{S}^{(j)}|v_+\rangle\}$ is always $U_G^{(j)}$-invariant (of dimension $2$ whenever $\widehat{A}_G(j)/k \neq \pm 1$) and yields the exact formula of Lemma 4.4.
- **Formal counterexample and repair (`BlockFormula.lean`)**:
  - Counterexample: `Papers.arxiv_2604_01507.counterexample_proof_lem_formula_subspace_paley13` (`BlockFormula.lean:935`) proves on `Cay(ZMod 13, paley13Set)` (`srg(13, 6, 2, 3)`) at $j = 1$ that `walkBlock 13 paley13Set 1` maps $\hat{S}^{(1)}|v_+\rangle$ outside $\mathrm{span}\{|\phi_1\rangle, \hat{S}^{(1)}|v_+\rangle\}$.
  - Repair: `Papers.arxiv_2604_01507.charpoly_walkBlock` (`BlockFormula.lean:718`), `charpoly_walkBlock_of_ne_pm_one` (`BlockFormula.lean:922`), and `charpoly_walkBlock_zero` (`BlockFormula.lean:817`) prove the full statement of Lemma 4.4 using the invariant subspace $\mathrm{span}\{|v_+\rangle, \hat{S}^{(j)}|v_+\rangle\}$.

---

### 4. Section 5 Proof Steps 1–3 and Remark 5.1 (`qwalkRoldan.tex:480–513`)

Section 5's proof of Theorem 1.1 (including Remark 5.1 at `qwalkRoldan.tex:507–513`) relies on two additional local discrepancies (alongside the Section 2.1 reduction refuted in Section 1 above):

1. **Irreducibility in $\mathbb{C}[\lambda]$ (`qwalkRoldan.tex:480–482`)**:
   - **Claim**: *"the two quadratic factors $\lambda^2 - 2(r/k)\lambda + 1$ and $\lambda^2 - 2(s/k)\lambda + 1$ are distinct irreducible polynomials in $\mathbb{C}[\lambda]$."*
   - **Discrepancy & repair**: Since $\mathbb{C}$ is algebraically closed, no monic quadratic polynomial is irreducible in $\mathbb{C}[\lambda]$ (`Papers.arxiv_2604_01507.not_irreducible_complex_quad`, `MainTheorem.lean:303`). Irreducibility holds over $\mathbb{R}[\lambda]$ whenever $|c_j| < 1$ (`Papers.arxiv_2604_01507.irreducible_real_quad_of_abs_lt_one`, `MainTheorem.lean:319`, coupled with `abs_real_fourierCoeff_lt_one`, `MainTheorem.lean:334`), and unique factorization in $\mathbb{C}[\lambda]$ (or $\mathbb{R}[\lambda]$) still matches the global restricted-eigenvalue root multiplicities (`Papers.arxiv_2604_01507.srg_circulant_restricted_multiset_eq`, `MainTheorem.lean:543`).
2. **Literal $j$-by-$j$ matching in Steps 1–3 and Remark 5.1 (`qwalkRoldan.tex:487–499, 507–513`)**:
   - **Claim**: Step 1 deduces *"moreover $\chi_q(U_G^{(j)}, \lambda) = \chi_q(U_{G'}^{(j)}, \lambda)$ for every $j$"* (reiterated in Remark 5.1, `qwalkRoldan.tex:507–513`), Step 2 concludes $\widehat{A}_G(j) = \widehat{A}_{G'}(j)$ for all $j$, and Step 3 concludes $S = S'$.
   - **Discrepancy & counterexample**: Equality of the unordered global products $\prod_j \chi_q(U_G^{(j)}, \lambda) = \prod_j \chi_q(U_{G'}^{(j)}, \lambda)$ only equates the multiset of block polynomials up to a permutation of $j \in \mathbb{Z}_p^\times$, not index-by-index. In fact, taking $S = \{1, 3, 4, 9, 10, 12\}$ (`Paley(13)`) and $S' = 2 \cdot S = \{2, 5, 6, 7, 8, 11\}$ in $\mathbb{Z}_{13}$ gives isomorphic `srg(13, 6, 2, 3)` circulants with equal global quantum walk characteristic polynomials, yet distinct $j = 1$ block polynomials, distinct $\widehat{A}(1)$ values, and $S \neq S'$ (`Papers.arxiv_2604_01507.counterexample_step1_paley13`, `MainTheorem.lean:595`).
   - **Galois-equivariant repair**: Comparing the root of the $j = 1$ block of $G$ against the product over $j \in \mathbb{Z}_p^\times$ for $G'$ yields a root match at some $t \in \mathbb{Z}_p^\times$ (`Complex.cyclotomicRingHom`), which Galois-equivariantly aligns all frequencies $\widehat{A}_G(j) = \widehat{A}_{G'}(t j)$ (`Papers.arxiv_2604_01507.exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq`, `MainTheorem.lean:714`), giving $S' = t \cdot S$ (`Papers.arxiv_2604_01507.exists_unit_mul_eq_of_quantumWalkCharPoly_eq`, `MainTheorem.lean:762`), and therefore isomorphism via Turner's theorem (`Papers.arxiv_2604_01507.circulant_iso_iff_quantumWalkCharPoly_eq`, `MainTheorem.lean:804`).

---

### 5. Table 1 Column Header Swap (`qwalkRoldan.tex:532–558`)

- **Compiled claim (`arXiv:2604.01507v1`)**:
  The text below Table 1 (`qwalkRoldan.tex:557–558`) states: *"The exact values are $c_j^{(1)} = (\sqrt{p}-1)/(2k)$ and $c_j^{(2)} = (-\sqrt{p}-1)/(2k)$."* In Table 1 (`qwalkRoldan.tex:542–552`), the column labeled $c_j^{(1)}$ lists the negative values (`-0.3838`, `-0.3202`, `-0.2280`, `-0.1851`) and the column labeled $c_j^{(2)}$ lists the positive values (`0.2171`, `0.1952`, `0.1566`, `0.1351`).
- **Observed discrepancy**:
  The column headers $c_j^{(1)}$ and $c_j^{(2)}$ in Table 1 are swapped relative to the text formulas on lines 557–558.
- **Verification in Lean (`NumericalVerification.lean`)**:
  `Papers.arxiv_2604_01507.srgEigPos_paley`, `srgEigNeg_paley`, and the eight bounds `table1_paley{13,17,29,41}_{eigPos,eigNeg}_approx` (`NumericalVerification.lean:581–625`) certify both exact closed forms $(\sqrt{p}-1)/(2k)$ and $(-\sqrt{p}-1)/(2k)$ against the numerical entries within $10^{-4}$ while noting the swapped headers in Table 1. (As expected for floating-point output, Table 1's reported off-diagonal Frobenius norms `2.6e-13` through `8.2e-12` are rounding approximations of exact zero, proved as `= 0` in `offDiagFrobeniusNormSq_paley{13,17,29,41}`.)

## Source & Attribution

- **Title**: *The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order* (arXiv metadata record omits the trailing `r`: *"The Quantum Walk Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Orde"*)
- **Author(s)**: Diego Gerardo Roldán (arXiv metadata creator: Diego Roldan)
- **Copyright**: Copyright © 2026 Diego Roldan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01507 (`arXiv:2604.01507v1`); `qwalkRoldan.tex`; arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations sit in `namespace Papers.arxiv_2604_01507`, re-exported via `Papers/arxiv_2604_01507.lean`:

| Module | Scope & Key Declarations |
|:--- |:--- |
| `Counterexample.lean` | Explicit `srg(29, 14, 6, 7)` graphs `paley29Graph` and `nonVT29Graph`, graph-invariant `hasZeroCommonNonNbrEdge`, `not_isVertexTransitive_nonVT29Graph`, `isEmpty_iso_paley29Graph_nonVT29Graph`, `groverMatrix_charpoly_paley29Graph_eq`, `counterexample_preliminaries_circulant`, `counterexample_thm_main`. |
| `TurnerTheorem.lean` | `IsSymmLoopless`, `circulantGraph_adj_iff`, `isRegularOfDegree_circulantGraph`, and Turner's (1967) prime-order theorems (`exists_circulantGraph_iso_of_isVertexTransitive`, `circulantGraph_iso_iff_exists_unit_mul`). |
| `Preliminaries.lean` | Unitary DFT (`dftMatrix`), circulant eigenvalues (`circulantAdjEig`), three-eigenvalue SRG spectrum, Fourier inversion (`fourier_inversion_indicator`), coined Grover quantum walk (`coinedQuantumWalk`, `quantumWalkCharPoly`), bridge to `SimpleGraph.groverMatrix` (`quantumWalkCharPoly_eq_groverMatrix_charpoly`), and `circulantQuantumWalk`. |
| `BlockDecomposition.lean` | Extended DFT (`extDFTMatrix`), Fourier shift/walk blocks (`shiftBlock`, `walkBlock`, `walkBlock_unitary`), unitary block diagonalization (`extDFTMatrix_conj_circulantQuantumWalk`), and Lemma 3.1 (`quantumWalkCharPoly_circulantGraph_eq_prod`). |
| `BlockKeyIdentities.lean` | General Paley SRG proof (`circulantGraph_quadResidues_isSRGWith`), Remark 2.5 Grover coin spectrum (`charpoly_groverCoinMatrix`), Proposition 4.1 repair (`inner_ketVPlus_shiftBlock_ketVPlus`) & `Paley(17)` counterexample (`counterexample_prop_key_paley17`), and Lemma 4.3 linear independence (`linearIndependent_ketPhi_shiftBlock_ketVPlus`). |
| `BlockFormula.lean` | Lemma 4.4 (`charpoly_walkBlock`, `charpoly_walkBlock_zero`, `charpoly_walkBlock_of_ne_pm_one`), `Paley(13)` subspace counterexample (`counterexample_proof_lem_formula_subspace_paley13`), and Proposition 4.5 recovery (`divByMonic_charpoly_walkBlock`, `neg_half_coeff_one_divByMonic_charpoly_walkBlock`, `re_of_isRoot_charpoly_walkBlock`). |
| `MainTheorem.lean` | Universe-polymorphic refutations (`not_quantumWalkCharPoly_distinguishes_srg_prime`, `not_forall_srg_prime_iso_circulant`), non-vacuity (`exists_nondegenerate_srg_prime_pair`), Section 5 Step 1–3 counterexamples (`not_irreducible_complex_quad`, `counterexample_step1_paley13`), adjusted formulations (`irreducible_real_quad_of_abs_lt_one`, `srg_circulant_restricted_multiset_eq`, `exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq`, `exists_unit_mul_eq_of_quantumWalkCharPoly_eq`, `repaired_thm_main`), and Remark 2.5 (`c5_iso_of_isSRGWith`, `c5_iso_iff_quantumWalkCharPoly_eq`). |
| `NumericalVerification.lean` | `paley29Set`, `paley41Set`, exact Paley parameters (`srgEigPos_paley`, `srgEigNeg_paley`), Section 6 verification items (i)–(iii) (`offDiagFrobeniusNormSq_extDFT_conj_eq_zero`, `charpoly_walkBlock_paley*`, `fourier_inversion_from_charpoly_walkBlock`), Table 1 `10⁻⁴` bounds, and Table 2 `10⁻⁶` `Paley(13)` `j = 0..12` bounds. |

## Scope

Section 7 consists of prose discussion and open questions (no standalone theorem statements outside the polynomial-time discussion covered under `## Formalization Notes`).

# Irreducible $\mathbb{Z}_+$-Modules over $\mathbb{Z}[\sqrt[m]{d_1}, \sqrt[m]{d_2}, \ldots, \sqrt[m]{d_r}]$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Surender Kumar and Sumandeep Kaur, *"Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots, \sqrt[m]{d_r}]$"* (`arXiv:2609.36904`, `CC BY 4.0`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies observed in the compiled TeX source `Explicit_representation_of_irreducible.tex` (up to `\end{document}`, excluding `\begin{comment}` blocks) of Surender Kumar and Sumandeep Kaur, *"Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots, \sqrt[m]{d_r}]$"* (`arXiv:2609.36904`), together with compiling counterexamples in [`Counterexamples.lean`](Papers/arxiv_2609_36904/Counterexamples.lean) and repaired formalizations across the module suite.

---

### 1. Composite $m$ and "$m$-th power free" vs. not a $p$-th power for prime $p \mid m$

- **Compiled source locations** (`arXiv:2609.36904`):
  - `Theorem 3.1` (`Explicit_representation_of_irreducible.tex:489–509`)
  - `Theorem 3.2` (`Explicit_representation_of_irreducible.tex:569–577`)
  - `Theorem 3.4` (`Explicit_representation_of_irreducible.tex:620–631`)
- **Note**:
  Under the paper's standing hypothesis $d_j \ge 2$, the theorems assume each $d_j$ is "$m$-th power free" (no $a \ge 2$ satisfies $a^m \mid d_j$). When $m$ is composite, $d_j$ can be $m$-th power free while still being a $p$-th power for a prime $p \mid m$ (e.g., $m = 4$ and $d = 4 = 2^2 \ge 2$). In that situation:
  1. For `Theorem 3.1`, an $n \times n$ nonnegative matrix $A$ with $A^m = d I_n$ and $n > m$ need not have $m \mid n$; smaller cyclic blocks of size $m / p$ (for instance $2 \times 2$ blocks $\begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$ satisfying $B^4 = 4 I_2$) allow $n = 6 > 4$ with $4 \nmid 6$.
  2. For `Theorem 3.2` and `Theorem 3.4`, the ring $\mathbb{Z}[\sqrt[4]{4}] = \mathbb{Z}[\sqrt{2}]$ has $\mathbb{Z}$-rank $2$ rather than $4$, and admits an irreducible $\mathbb{Z}_+$-module of rank $2 \neq 4$ (the ring itself).
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `theorem_susu_prime_power_counterexample`: exhibits $A \in M_6(\mathbb{Z}_+)$ with $6 > 4$, $d = 4 \ge 2$ being $4$-th power free, $A^4 = 4 I_6$, and $4 \nmid 6$.
  - `theorem_suman_and_su_prime_power_counterexample`: exhibits $m = 4$, $d = 4 \ge 2$, and an explicit $\mathbb{Z}_+$-basis of $\mathbb{Z}[\sqrt[4]{4}] = \mathbb{Z}[\sqrt{2}]$ forming an irreducible $\mathbb{Z}_+$-module of rank $2 \neq 4$.
- **Amended formalization**:
  Replaced "$m$-th power free" by `IsNotPrimePower m d` ($0 < d$ and $\forall p$ prime with $p \mid m$, $\forall a$, $a^p \neq d$) in `pow_eq_smul_one_decomp` (`MatrixMethod.lean`), `irreducible_single_radical_classification` (`SingleRadical.lean`), and `irreducible_multi_radical_classification` (`Classification.lean`), matching both Besicovitch's linear independence criterion and minimal-period divisibility (and making explicit the standing condition $2 \le d$ for $m \ge 2$, as also stated via `hd2 : 2 ≤ d` in `irreducible_single_radical_squarefree` for `Corollary 3.3`).

---

### 2. Additional hypotheses needed in `Lemma 2.5` when $m \ge 2$

- **Compiled source location** (`arXiv:2609.36904`):
  - `Lemma 2.5` (`Explicit_representation_of_irreducible.tex:416–442`)
- **Statement discrepancies**:
  - **Part (1)**: Assuming only $B_1 \neq B_2$ and "not all $b_{ij}$ are equal" does not force $A = 0$ when $B_2$ is a nontrivial cyclic shift of $B_1$. For $m = 2$, $d_1 = 6$, $d_2 = 5$, $b_1 = (2, 3)$, $b_2 = (3, 2)$, we have $d_1, d_2 \ge 2$ coprime and $m$-th power free, and $B_1 \neq B_2$, yet $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \neq 0$ satisfies $B_1 A = A B_2$ with nonzero entries dividing $d_2 = 5$.
  - **Part (2)**: Assuming only $B_1 = B_2$ and "not all $b_{1j}$ are equal" does not force $A$ to be scalar when $m$ is composite and $(b_{11}, \dots, b_{1m})$ has a nontrivial cyclic period $s < m$. For $m = 4$, $d_1 = 36$ ($4$-th power free), $d_2 = 5$, $b = (2, 3, 2, 3)$, we have $d_1, d_2 \ge 2$ coprime and $4$-th power free, yet the shift-by-$2$ permutation matrix $A$ commutes with $B_1$, has nonzero entries equal to $1 \mid d_2$, and is not a scalar matrix.
- **Compiling counterexamples** (`Counterexamples.lean`):
  - `lemma_su_part1_counterexample` and `lemma_su_part2_counterexample`.
- **Amended formalization**:
  `cyclicMatrix_intertwine_eq_zero` (`MatrixMethod.lean`) replaces $B_1 \neq B_2$ with the hypothesis that $b_1$ and $b_2$ are not cyclic shifts of each other ($\forall s \in \mathrm{Fin}\, m, \exists k, b_1 k \neq b_2 (k + s)$), and `cyclicMatrix_intertwine_isScalar` (`MatrixMethod.lean`) replaces "not all $b_{1j}$ equal" with full cyclic aperiodicity ($\forall s \neq 0, \exists k, b k \neq b(k + s)$), which `aperiodic_of_isNotPrimePower` deduces unconditionally from `IsNotPrimePower m d₁`.

---

### 3. Minor typographical discrepancies and explicitized standing assumptions

- **Compiled source locations** (`arXiv:2609.36904`):
  - `Theorem 3.1` (`Explicit_representation_of_irreducible.tex:496`): prints $\mathrm{diag}(A_1, A_2, \ldots, A_n)$ instead of $\mathrm{diag}(A_1, A_2, \ldots, A_t)$ (the formalization `pow_eq_smul_one_decomp` uses $t$ blocks indexed by `Fin t`).
  - `Theorem 3.2` (`Explicit_representation_of_irreducible.tex:573`) & `Corollary 3.3` (`Explicit_representation_of_irreducible.tex:613`): the first basis vector prints $\sqrt[m]{b_2 b_3^2 \cdots b_{m-1}^m}$ (with $b_m^{m-1}$ appearing correctly in the proof at line 604). The formalization `cyclicProdVector` uses the exact exponents $(k - i) \bmod m$, matching $\sqrt[m]{b_2 b_3^2 \cdots b_m^{m-1}}$.
  - `Theorem 3.4(ii)` (`Explicit_representation_of_irreducible.tex:628–630`): writes $b_{i1} b_{i2} \cdots b_{im} = d_i$ across $1 \le i \le m^{r-1}$, whereas the fixed subring is $\mathbb{Z}[\sqrt[m]{d_j}]$ and the proof (lines 663–668) shows all $m^{r-1}$ summands share a single cyclic tuple $(b_1, \dots, b_m)$ with product $d_j$. `irreducible_multi_radical_restrict_decomp` formalizes this shared-block decomposition over $\mathbb{Z}[\sqrt[m]{d_j}]$.
  - **Explicitized standing assumptions**: `Theorem 3.1`, `Theorem 3.2`, and `Corollary 3.3` rely on the paper's standing hypothesis $d \ge 2$ (`Abstract:295`, `Sec 1:312`, `Remark 2.4:380`, `Sec 3:486`); `Theorem 3.4` omits the explicit assumption $m \ge 1$; and `Corollary 3.5` (`Explicit_representation_of_irreducible.tex:732–735`) leaves $0 < m$ and distinctness (`Function.Injective p`) implicit in the notation $\mathbb{Z}[\sqrt[m]{p_1}, \ldots, \sqrt[m]{p_r}]$. All of these standing/positivity conditions are made explicit in the Lean theorem signatures (`SingleRadical.lean`, `Classification.lean`, `PrimesCorollary.lean`).

## Source & Attribution

- **Title**: *Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots, \sqrt[m]{d_r}]$*
- **Author(s)**: Surender Kumar, Sumandeep Kaur
- **Copyright**: Copyright © 2026 Surender Kumar, Sumandeep Kaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36904 (`arXiv:2609.36904v1`, v1); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results from Section 2 and Section 3 of `arXiv:2609.36904` (compiled TeX up to `\end{document}`, excluding `\begin{comment}` blocks) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Genuine mathematical carriers**:
  - The radical subring $\mathbb{Z}[\sqrt[m]{d_1}, \ldots, \sqrt[m]{d_r}] \subseteq \mathbb{R}$ is formalized directly via `radicalSubring m d : Subring ℝ`, proved to be free of rank $m^r$ over $\mathbb{Z}$ with monomial basis `radicalBasis` (`Fin r → Fin m`), using Besicovitch's theorem on the $\mathbb{Q}$-linear independence of fractional prime powers (`Real.linearIndependent_prod_rpow_prime_lt` in `PaperLib.NumberTheory.Real.BesicovitchNthRoot`).
  - Explicit cyclic $\mathbb{Z}_+$-modules of rank $m$ over $\mathbb{Z}[\sqrt[m]{d}]$ are constructed as real submodules `singleRadicalSubmodule hm hd.1 hprod : Submodule (radicalSubring m (fun _ : Fin 1 ↦ d)) ℝ` spanned over $\mathbb{Z}$ by `cyclicProdVector hm b`.
  - Restriction of scalars along `singleRadicalInclusion d j` uses the explicit `RestrictedModule` wrapper and `Module.compHom`.
- **Statement repairs and counterexamples**:
  Where compiled preprint statements omit needed arithmetic conditions (e.g., $d_1, \dots, d_r$ not being $p$-th powers for primes $p \mid m$, aperiodicity/non-conjugacy of cyclic factorizations, $d \ge 2$, or $0 < m$) or contain index/exponent typos, the main Lean theorems prove the sharp amended statements, and [`Counterexamples.lean`](Papers/arxiv_2609_36904/Counterexamples.lean) gives compiling counterexamples to the un-amended versions on genuine nonnegative integer matrices and genuine radical subrings (summarized in `## Formalization Notes`).

## Module & Section Correspondence

| Source Reference | Description | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definitions 2.1–2.3 | Unital $\mathbb{Z}_+$-rings, $\mathbb{Z}_+$-modules, $\mathbb{Z}_+$-submodules, irreducibility, and $\mathbb{Z}_+$-isomorphisms | [`Defs.lean`](Papers/arxiv_2609_36904/Defs.lean): `IsZPlusRingBasis`, `IsZPlusModuleBasis`, `IsZPlusSubmodule`, `IsIrreducibleZPlusModule`, `AreZPlusIso` |
| Section 2, Remark 2.4 | Matrix conjugation characterization of $\mathbb{Z}_+$-module isomorphism | [`Defs.lean`](Papers/arxiv_2609_36904/Defs.lean): `areZPlusIso_iff_perm`, `areZPlusIso_iff_conj`, `areZPlusIso_iff_permMatrix` |
| Section 2, Lemma 2.5 | Intertwining of weighted cycle matrices (`B₁ A = A B₂` over $\mathbb{Z}_+$) | [`MatrixMethod.lean`](Papers/arxiv_2609_36904/MatrixMethod.lean): `cyclicMatrix_intertwine_shift`, `cyclicMatrix_intertwine_eq_zero`, `cyclicMatrix_intertwine_isScalar` |
| Section 1–3, Radical Ring & Cyclic Modules | Free $\mathbb{Z}$-basis of $\mathbb{Z}[\sqrt[m]{d_1}, \ldots, \sqrt[m]{d_r}]$, $\mathbb{Z}_+$-ring basis, explicit rank-$m$ cyclic modules | [`RadicalRing.lean`](Papers/arxiv_2609_36904/RadicalRing.lean): `radicalSubring`, `radicalBasis`, `isZPlusRingBasis_radicalBasis`, `singleRadicalSubmodule`, `singleRadicalBasis`, `isIrreducibleZPlusModule_singleRadicalBasis` |
| Section 3, Theorem 3.1 | Cyclic block decomposition of $A^m = d I_n$ over $\mathbb{Z}_+$ | [`MatrixMethod.lean`](Papers/arxiv_2609_36904/MatrixMethod.lean): `IsNotPrimePower`, `blockDiagCyclic`, `pow_eq_smul_one_decomp` |
| Section 3, Theorem 3.2 & Corollary 3.3 | Classification of irreducible $\mathbb{Z}_+$-modules over $\mathbb{Z}[\sqrt[m]{d}]$ (and square-free $d \ge 2$) | [`SingleRadical.lean`](Papers/arxiv_2609_36904/SingleRadical.lean): `irreducible_single_radical_card_eq`, `irreducible_single_radical_iso`, `irreducible_single_radical_classification`, `irreducible_single_radical_squarefree` |
| Section 3, Theorem 3.4 | Multi-radical rank ($m^r$) and restriction decomposition over $\mathbb{Z}[\sqrt[m]{d_j}]$ | [`Classification.lean`](Papers/arxiv_2609_36904/Classification.lean): `irreducible_multi_radical_card_eq`, `irreducible_multi_radical_restrict_decomp`, `irreducible_multi_radical_classification` |
| Section 3, Corollary 3.5 | Uniqueness $M \cong R$ when $d_j = p_j$ are distinct primes | [`PrimesCorollary.lean`](Papers/arxiv_2609_36904/PrimesCorollary.lean): `irreducible_multi_radical_primes_iso_ring`, `nondegenerate_radicalRing_isIrreducible_witness` |
| Formalization Notes Counterexamples | Sharpness witnesses for `Lemma 2.5`, `Theorem 3.1`, `Theorem 3.2`, `Theorem 3.4` | [`Counterexamples.lean`](Papers/arxiv_2609_36904/Counterexamples.lean), `## Formalization Notes` |

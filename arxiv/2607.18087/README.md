# On modular balanced partition designs (`arXiv:2607.18087`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of S. Karthik, Peter J. Cameron, and Krishnan Paramasivam,
*On modular balanced partition designs* (`arXiv:2607.18087`), covering all definitions, examples,
lemmas, propositions, theorems, and corollaries of Sections 2–6 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *On modular balanced partition designs*
- **Author(s)**: S. Karthik, Peter J. Cameron, Krishnan Paramasivam
- **Copyright**: Copyright © 2026 S. Karthik, Peter J. Cameron, Krishnan Paramasivam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18087 (`arXiv:2607.18087v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

- **Axioms**: Every theorem in both the paper modules (`namespace Papers.arxiv_2607_18087`) and
  the supporting `PaperLib` modules compiles strictly under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Source basis**: Verified against the compiled LaTeX in `main.tex`
  (`arXiv:2607.18087v1`, dated 2026-07-20). Commented-out draft fragments and post-`\end{document}`
  material in the raw source are excluded.
- **Statement discrepancies and sharp repairs**: Several statements, worked tables, and proof
  arguments in the preprint require additional hypotheses or slight parameter adjustments to hold
  unconditionally as written (including Note 3.5, Corollary 3.11, Theorem 3.15, proof/table typos
  in Theorem 4.3 / Example 4.4 / Example 4.6, Lemma 4.5, Theorem 4.8, Examples 5.2, 5.7, and 5.13
  / Table 1, Theorem 5.9, Proposition 5.14, Theorem 5.16, Proposition 5.19, and Section 6 /
  Illustration 6.1).
  Each such point is documented collegially in [Formalization Notes](#formalization-notes) alongside a compiling
  counterexample and a sharp repaired theorem proved in Lean 4.

## Module Architecture

### Reusable Combinatorial Foundations (`PaperLib`)

- `PaperLib/Combinatorics/BlockDesign/Transversal.lean`: Transversal designs
  $\mathrm{TD}_\lambda(k, n)$ (`BlockDesign.IsTransversalDesign`), equivalence with uniform
  group-divisible designs at $\lambda = 1$, double-counting identities ($|B \cap G| = 1$, point
  replication $\lambda n$, $|\mathcal{B}| = \lambda n^2$), the classical bound $k \le n + 1$ for
  $\lambda = 1, n \ge 2$, finite-field affine realizations, and concrete existence and
  nonexistence witnesses ($\mathrm{TD}_1(3, 3)$ and $\neg\,\mathrm{TD}_1(5, 3)$).
- `PaperLib/Combinatorics/Additive/SubgroupMagicRectangle.lean`: Combe–Nelson total-sum
  theorem for finite abelian groups in terms of additive involutions (`Additive.involutionSet`),
  subgroup magic rectangles (`Additive.IsSubgroupMagicRectangle`), uniqueness of cyclic subgroups
  of given order in $\mathbb{Z}/(mn)\mathbb{Z}$, the parity obstruction $m \equiv n \pmod{2}$, and
  the Karthik–Venkatesan–Paramasivam odd-order construction `Additive.oddZModSMR`.

### Paper Modules (`Papers.arxiv_2607_18087`)

- [Papers/arxiv_2607_18087.lean](Papers/arxiv_2607_18087/): Root umbrella re-exporting all seven
  modules below.
- [Papers/arxiv_2607_18087/Defs.lean](Papers/arxiv_2607_18087/Defs.lean): Section 2 preliminaries correspondence (`combenelson_involution_sum`,
  `burnside_orbit_count`) and Section 3 core definitions (`IsIntMBPD`, `IsZModMBPD`, `ZModMBPD`),
  canonical bridge `IsZModMBPD.toIntMBPD`, grid construction criteria (`of_grid`), block-sum
  invariants, Notes 3.4–3.5, and Examples 3.2, 3.3, and Figure 1 (`(36, 6, 6)`).
- [Papers/arxiv_2607_18087/NecessaryConditions.lean](Papers/arxiv_2607_18087/NecessaryConditions.lean): Section 3 Propositions 3.6–3.7, Theorem 3.8
  ($\kappa \equiv \lambda \pmod{2}$), Corollary 3.9 ($\nu \not\equiv 2 \pmod{4}$), Theorem 3.10,
  Corollary 3.11 (counterexample and sharp mod-2 / mod-4 / mod-8 laws), Corollary 3.12, Theorem
  3.13 (translation invariance), Corollary 3.14 (negation invariance), and Theorem 3.15
  (characterization of the explicit $(\alpha\nu, \kappa, \alpha\lambda)$ lift via
  $\mathrm{Odd}(\alpha) \wedge \gcd(\alpha, \kappa) = 1$, plus odd-order existential lift).
- [Papers/arxiv_2607_18087/SMRConstructionDiv4.lean](Papers/arxiv_2607_18087/SMRConstructionDiv4.lean): Section 4 Theorem 4.3 three-step
  boustrophedon-and-swap construction of $n \times n$ subgroup magic rectangles over
  $\mathbb{Z}/n^2\mathbb{Z}$ for $4 \mid n$, plus the complete $8 \times 8$ array verification of
  Example 4.4.
- [Papers/arxiv_2607_18087/SMRConstruction.lean](Papers/arxiv_2607_18087/SMRConstruction.lean): Section 4 Lemma 4.1 (`IsZModMBPD` $\leftrightarrow$
  `IsSubgroupMagicRectangle`), Theorem 4.2 (odd $\nu$), MBPD corollaries of Theorem 4.3 and
  Example 4.4, Lemma 4.5 and Theorem 4.7 (`uniformLiftGrid` under $\gcd(m, k) = 1$ and general
  row-paired lift `rowPairedLiftGrid` for all $4 \mid m$ and odd $k$), Example 4.6 (`8 × 24` over
  $\mathbb{Z}/192\mathbb{Z}$), and Theorem 4.8 (sharp Chinese remainder iff
  $\mathrm{Odd}(\kappa) \wedge \mathrm{Odd}(\lambda)$).
- [Papers/arxiv_2607_18087/Automorphism.lean](Papers/arxiv_2607_18087/Automorphism.lean): Section 5 isomorphism and automorphism groups
  (`IsIntMBPDIso`, `IsZModMBPDIso`, `intMBPDAut`, `zmodMBPDAut`), Corollary 5.6 ($\nu!$), Examples
  5.2 and 5.7, Notes 5.3–5.4 (`List.formPerm` cycle correspondence), Lemma 5.8 (injective
  block-action homomorphism), and Theorem 5.9 (regular cyclic orbit reconstruction).
- [Papers/arxiv_2607_18087/AffineClassification.lean](Papers/arxiv_2607_18087/AffineClassification.lean): Subsections 5.1–5.2 affine group
  `TauCeti.AffineGroup (ZMod ν)` (order $\nu \varphi(\nu)$, Note 5.11), affine closure (Theorem
  5.12), Table 1 verification and stabilizer count `27 * 2 = 54` (Example 5.13), odd-order
  row-fixing shift `+ ℓ * κ` (Proposition 5.14), Burnside and orbit-stabilizer counts distinguishing
  affine orbits from isomorphism classes (Lemma 5.15, Theorem 5.16, Lemma 5.17), cyclic
  development under `TauCeti.affineTranslationSubgroup` (Proposition 5.18), and multiplicative
  invariance (Proposition 5.19).
- [Papers/arxiv_2607_18087/TransversalConstruction.lean](Papers/arxiv_2607_18087/TransversalConstruction.lean): Section 6 and Illustration 6.1
  disproofs for the unrestricted uniform shift, proof that Section 6 Step 2 yields
  $\mathrm{TD}_1(3, \lambda)$ for every odd $\lambda$ (including repaired `(27, 3, 9)` Illustration
  6.1), and the general higher-$\kappa$ paired-slope construction `repairedTDBlocks` yielding
  $\mathrm{TD}_1(\kappa, \lambda)$ whenever $\kappa, \lambda$ are odd and
  $\gcd(d, \lambda) = 1$ for all $1 \le d < \kappa$.

## Verification

All modules build cleanly with zero `sorry`s and zero linter warnings under Lean `v4.36.0` via:

```bash
lake build
lake exe axioms --module Papers.arxiv_2607_18087
```

## Formalization Notes

This document records mathematical statement discrepancies, additional hypotheses needed for
unconditional validity, and typographical slips identified during the Lean 4 formalization of
S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular balanced partition designs*
(`arXiv:2607.18087v1`, source file `main.tex`). All counterexamples
and repaired theorems cited below compile strictly under standard Lean axioms in
`Papers/arxiv_2607_18087/`.

### Summary of Discrepancies

### 1. Notes 3.4 & 3.5 (`main.tex` lines 293–298): Block counts and union when $\kappa = \lambda$
- **Preprint statement**: Note 3.4 states that a $(\nu, \kappa, \lambda)$-MBPD has $\kappa + \lambda$
  blocks in total and each element occurs in $2$ blocks; Note 3.5 states that if
  $\kappa = \lambda$, then $\mathcal{A} \cup \mathcal{B}$ is contained in a collection of blocks of
  a Steiner system $S(1, \kappa, \nu)$.
- **Counterexamples (`Defs.lean`)**:
  1. For $(\nu, \kappa, \lambda) = (1, 1, 1)$ (`erratum_note34_one_one_counterexample`),
     $X = \{0\}$ and $\mathcal{A} = \mathcal{B} = \{\{0\}\}$ form a valid $(1, 1, 1)$-MBPD with
     identical row and column partitions, so the set union has $\#(\mathcal{A} \cup \mathcal{B}) = 1 \neq 2$
     and $0$ lies in only $1$ block of $\mathcal{A} \cup \mathcal{B}$.
  2. In Example 3.3 (`(16, 4, 4)`), `{1, 2, 3, 10} ∈ example33RowBlocks` and
     `{10, 11, 15, 12} ∈ example33ColBlocks` are distinct blocks sharing `10`, so no Steiner
     $1$-system $S(1, 4, 16)$ can contain $\mathcal{A} \cup \mathcal{B}$
     (`erratum_note35_steiner_counterexample`).
- **Formalization & sharp repair (`Defs.lean`)**:
  - Unconditionally for all parameters, `#𝒜 + #ℬ = κ + λ` (`IsIntMBPD.card_blocks_add`) and the
    summed incidence count is `#(𝒜.filter (x ∈ ·)) + #(ℬ.filter (x ∈ ·)) = 2`
    (`IsIntMBPD.count_mem_blocks_add`); when `(κ, λ) ≠ (1, 1)`, the set union satisfies
    `Disjoint 𝒜 ℬ`, `#(𝒜 ∪ ℬ) = κ + λ`, and `#((𝒜 ∪ ℬ).filter (x ∈ ·)) = 2`.
  - When $\kappa = \lambda$, each individual partition $\mathcal{A}$ and $\mathcal{B}$ is a Steiner
    system $S(1, \kappa, \nu)$ (`IsZModMBPD.isSteinerSystem_rowBlocks`,
    `IsZModMBPD.isSteinerSystem_colBlocks`), while for $\kappa \ge 2$ their disjoint union
    $\mathcal{A} \cup \mathcal{B}$ is a $1$-$(\nu, \kappa, 2)$ design
    (`IsZModMBPD.isTDesign_union_of_eq`).

### 2. Corollary 3.11 (`main.tex` lines 380–385): Divisibility of $\sum_{x \in X} x$ when $4 \mid \nu$
- **Preprint statement**: Claims that if a $(\nu, \kappa, \lambda)$-MBPD exists with
  $\nu \equiv 0 \pmod{4}$, then $\sum_{x \in X} x \equiv 0 \pmod{4}$ (arguing that
  $\nu / 2 \equiv 0 \pmod{2}$ implies $\nu / 2 \equiv 0 \pmod{4}$).
- **Counterexample (`NecessaryConditions.lean`)**: When $\nu \equiv 4 \pmod{8}$, Theorem 3.10
  gives $\sum_{x \in X} x \equiv \nu / 2 \equiv 2 \pmod{4}$. In `erratum_cor311_counterexample`,
  $X = \{0, 2, 4, 8\}$ with $\mathcal{A} = \{\{2, 4\}, \{8, 0\}\}$ and
  $\mathcal{B} = \{\{2, 8\}, \{4, 0\}\}$ is a valid $(4, 2, 2)$-MBPD whose ground sum is
  $14 \equiv 2 \pmod{4}$.
- **Sharp repair**:
  - `IsIntMBPD.sum_ground_emod_four_of_four_dvd`: $(\sum_{x \in X} x) \bmod 4 = (\nu / 2) \bmod 4$.
  - `IsIntMBPD.two_dvd_sum_ground_of_four_dvd`: $4 \mid \nu \implies 2 \mid \sum_{x \in X} x$.
  - `IsIntMBPD.sum_ground_mod_four_of_mod_eight_eq_four`: $\nu \bmod 8 = 4 \implies (\sum_{x \in X} x) \bmod 4 = 2$.
  - `IsIntMBPD.four_dvd_sum_ground_of_eight_dvd`: $8 \mid \nu \implies 4 \mid \sum_{x \in X} x$.

### 3. Theorem 3.15 (`main.tex` lines 429–516): Lifting to $(\alpha\nu, \kappa, \alpha\lambda)$
- **Preprint statement**: Claims that if a $(\nu, \kappa, \lambda)$-MBPD exists over
  $\mathbb{Z}_\nu$, then for every $\alpha \in \mathbb{Z}^+$ there exists an
  $(\alpha\nu, \kappa, \alpha\lambda)$-MBPD over $\mathbb{Z}_{\alpha\nu}$, constructed via
  $A_i' = \{t\nu + y : y \in A_i,\, 0 \le t < \alpha\}$ and
  $B'_{j, t} = \{t\nu + y : y \in B_j\}$.
- **Counterexamples (`NecessaryConditions.lean`)**:
  1. *Even $\alpha$ with odd $\kappa, \lambda$*: $\kappa$ is odd while $\alpha\lambda$ is even,
     violating Theorem 3.8 ($\kappa \equiv \alpha\lambda \pmod{2}$), so no
     $(\alpha\nu, \kappa, \alpha\lambda)$-MBPD exists at all (`erratum_thm315_even_alpha_impossible`
     for $(\nu, \kappa, \lambda) = (9, 3, 3)$ and $\alpha = 2$).
  2. *Failure of the explicit lift when $\gcd(\alpha, \kappa) > 1$*: Even when
     $\kappa \equiv \alpha\lambda \pmod{2}$, $\sum_{b \in B'_{j, t}} b \equiv \kappa t \nu + \sum_{b \in B_j} b \pmod{\alpha\nu}$,
     so distinct blocks $B'_{j, 0}$ and $B'_{j, \alpha / \gcd(\alpha, \kappa)}$ have equal sums
     whenever $\gcd(\alpha, \kappa) > 1$ (`IsZModMBPD.not_lift_of_not_coprime`). Concrete
     witnesses are formalized in `erratum_thm315_literal_noncoprime_fails` on $(9, 3, 3)$ with
     $\alpha = 3$ (only $3$ distinct column sums $\{9, 12, 15\}$ in $\mathbb{Z}_{27}$ instead of
     $9$) and `erratum_thm315_example33_even_alpha_fails` on Example 3.3 $(16, 4, 4)$ with
     $\alpha = 2$.
- **Sharp repair**:
  - `IsZModMBPD.lift_iff_odd_and_coprime`: for $\alpha > 0$, the explicit lift produces an
    $(\alpha\nu, \kappa, \alpha\lambda)$-MBPD over $\mathbb{Z}_{\alpha\nu}$ if and only if
    $\mathrm{Odd}(\alpha) \wedge \gcd(\alpha, \kappa) = 1$.
  - `exists_isZModMBPD_mul_of_odd`: whenever $\nu$ and $\alpha$ are odd, an
    $(\alpha\nu, \kappa, \alpha\lambda)$-MBPD exists over $\mathbb{Z}_{\alpha\nu}$ without any
    coprimality hypothesis on $\gcd(\alpha, \kappa)$ (via `Additive.oddZModSMR`).

### 4. Theorem 4.3 & Example 4.4 (`main.tex` lines 606–986): Prose index typos
- **Preprint statement**: The constructed $n \times n$ array $\mathbb{M}''$ (`karthikFourGrid`) and
  the displayed $8 \times 8$ matrices and subgroup sums in Example 4.4 (`main.tex` lines 895–908,
  951–976) are valid (`isSubgroupMagicRectangle_karthikFourGrid`, `example44_isSMR`).
- **Typographical notes (`SMRConstructionDiv4.lean`)**:
  - In Step 2 (`main.tex` lines 629–631), two piecewise cases misprint the target indices of the
    stated involution $(i, j) \rightleftharpoons (n - j + 1, n - j + 1)$ along $i = n/2 + j$.
  - In Step 2 (`main.tex` lines 641–650, 686–690) and Step 3 (`main.tex` lines 736–745,
    783–792), the outer column-quarter expansions transpose the $+n$ and $+2n$ parity constants in
    prose.
  - In Example 4.4 Step 2 (`main.tex` lines 880–883), prose prints the four swaps
    $\zeta_{1,1} \rightleftharpoons \zeta_{3,1}$, $\zeta_{2,2} \rightleftharpoons \zeta_{4,8}$,
    $\zeta_{5,1} \rightleftharpoons \zeta_{7,7}$, and $\zeta_{6,2} \rightleftharpoons \zeta_{8,8}$,
    whereas comparing $\mathbb{M}$ (`main.tex` lines 845–852) and $\mathbb{M}'$ (`main.tex` lines
    895–902) shows that $\mathbb{M}'$ actually executes the four Theorem 4.3 swaps
    $(1,1) \rightleftharpoons (4,8)$ ($1 \rightleftharpoons 61$),
    $(2,2) \rightleftharpoons (3,7)$ ($15 \rightleftharpoons 51$),
    $(5,1) \rightleftharpoons (8,8)$ ($5 \rightleftharpoons 57$), and
    $(6,2) \rightleftharpoons (7,7)$ ($11 \rightleftharpoons 55$). In Step 3 (`main.tex` line
    938), prose prints $\zeta_{3,1} \rightleftharpoons \zeta_{3,7}$, whereas $\mathbb{M}''$
    (`main.tex` lines 951–958) executes $(3,3) \rightleftharpoons (3,7)$ ($19 \rightleftharpoons 15$).

### 5. Lemma 4.5, Example 4.6, and Theorem 4.7 (`main.tex` lines 988–1137): Block lift and matrix cell
- **Preprint statements**:
  1. Lemma 4.5 (`main.tex` line 1004) writes $\mathbb{A}_i = m^2 \mathbb{I} + \mathbb{A}_{i-1}$
     and Figure 5's brace labels (`main.tex` lines 1126–1127) likewise print
     $\mathbb{A}_2 = 64\mathbb{I} + \mathbb{A}_1$ and $\mathbb{A}_3 = 64\mathbb{I} + \mathbb{A}_2$,
     using the identity matrix $\mathbb{I}$ instead of the all-ones matrix $\mathbb{J}$ added
     entrywise in Example 4.6 (`main.tex` lines 1091–1098).
  2. Even with $m^2 \mathbb{J}$, Step 3 (`main.tex` lines 1019–1079) assumes that the uniform shift
     $(i - 1) m^3 \pmod{km^2}$ generates $\langle m^3 \rangle = \langle m \rangle$ inside
     $\langle m \rangle / \langle m^2 \rangle$, which holds iff $\gcd(m, k) = 1$.
  3. In Example 4.6 (`main.tex` line 1097), cell $(7, 24)$ prints `176`, duplicating cell
     $(1, 22) = 176$.
- **Counterexamples (`SMRConstruction.lean`)**:
  1. `proseIdentityLiftGrid_not_injective` and `not_isSubgroupMagicRectangle_proseIdentityLiftGrid`
     show that $64 \mathbb{I} + \mathbb{A}_{i-1}$ duplicates entry `16` at positions $(0, 1)$ and
     $(0, 9)$ (0-indexed).
  2. `not_exists_smr_uniformLiftGrid_twelve_three` proves that for $(m, k) = (12, 3)$
     ($\gcd(12, 3) = 3$), $12^3 = 1728 \equiv 0 \pmod{432}$ causes columns $0$ and $12$ of the
     uniform $m^2 \mathbb{J}$ lift `uniformLiftGrid` to have identical column sums.
  3. `erratum_ex46_printed_cell_fails` confirms that leaving the printed `176` at `(6, 23)`
     (0-indexed) collides with `(0, 21) = 176` and breaks `IsSubgroupMagicRectangle`. In
     `example46Grid`, cell `(6, 23)` must be $58 + 128 = 186$ to match $64 \mathbb{J} + \mathbb{A}_2$
     and Figure 5's displayed row-7 sum `72` and column-24 sum `80` (`example46Grid_eq_lift`,
     `example46_isSMR`).
- **Sharp repair**:
  - `isSubgroupMagicRectangle_uniformLiftGrid`: the uniform $m^2 \mathbb{J}$ lift succeeds whenever
    $\gcd(m, k) = 1$ (e.g. `(m, k) = (8, 3)` in Example 4.6).
  - `isSubgroupMagicRectangle_karthikLiftGrid` and `exists_isZModMBPD_mul_sq_of_four_dvd_of_odd`:
    alternating row-paired lifts (`rowPairedLiftGrid`, pairing shifts with row negation on alternate
    copies) prove Lemma 4.5 and Theorem 4.7 unconditionally for all $4 \mid m$ ($m > 0$) and odd
    $k$.

### 6. Theorem 4.8 (`main.tex` lines 1138–1171): Chinese Remainder construction
- **Preprint statement**: Claims that whenever $\gcd(\kappa, \lambda) = 1$,
  $\varphi(s, t) \equiv s\lambda + t\kappa \pmod{\kappa\lambda}$ yields a
  $(\nu, \kappa, \lambda)$-MBPD over $\mathbb{Z}_\nu$.
- **Counterexamples (`SMRConstruction.lean`)**: If either $\kappa$ or $\lambda$ is even, the
  sum $\kappa \sum_{t=0}^{\lambda-1} t = \kappa \lambda(\lambda-1)/2$ or
  $\lambda \sum_{s=0}^{\kappa-1} s = \lambda \kappa(\kappa-1)/2$ equals $\nu / 2 \not\equiv 0
  \pmod{\nu}$, shifting the block-sum set off the subgroup $\langle \lambda \rangle$ or
  $\langle \kappa \rangle$.
  - `(κ, λ) = (2, 3)`: `crt_two_three_colSums` proves column sums are `{1, 3, 5}` instead of
    `{0, 2, 4}`, `not_isZModMBPD_crt_two_three` refutes `crtRowBlocks 6 2 3`, and
    `not_exists_isZModMBPD_six_two_three` proves no `(6, 2, 3)`-MBPD exists at all.
  - `(κ, λ) = (3, 4)`: `crt_three_four_rowSums` proves row sums are `{2, 6, 10}` instead of
    `{0, 4, 8}`, and `not_isZModMBPD_crt_three_four` refutes `crtRowBlocks 12 3 4`.
  Additionally, the displayed congruence $\lambda^2 i \equiv i\lambda \pmod{\kappa\lambda}$
  (`main.tex` line 1161) holds as an equality of *sets* (because $\gcd(\kappa, \lambda) = 1$)
  rather than pointwise whenever $\lambda \not\equiv 1 \pmod{\kappa}$.
- **Sharp repair**: `isZModMBPD_crtZMod_iff` and `crtMBPD` prove that for positive coprime
  $\kappa, \lambda$, the Chinese remainder map yields a $(\kappa\lambda, \kappa, \lambda)$-MBPD
  if and only if both $\kappa$ and $\lambda$ are odd.

### 7. Section 5 (`main.tex` lines 1536–1845): Examples 5.2, 5.7, Theorem 5.9, and Example 5.13
- **Example 5.2 (`main.tex` line 1545)**: States that $\psi(x) = x + 1 \pmod{9}$ is both an
  isomorphism and an automorphism. In fact, `example52_iso_shiftOne` verifies that
  $\psi$ is an isomorphism from `example52` to `example52ShiftOne`, while
  `example52_shiftOne_not_aut` proves `example52ShiftOne ≠ example52` and
  `shiftOnePerm9 ∉ zmodMBPDAut example52` (since $\{0,1,2\} \in \mathcal{B}' \setminus \mathcal{B}$).
  Nontrivial automorphisms do exist, such as $x \mapsto 8x + 4 \pmod{9}$ (`example52_tau84_mem_aut`).
- **Example 5.7 (`main.tex` lines 1608–1609)**: Writes one-line value tuples inside cycle
  parentheses $\phi = (2\;3\;8\;4\;5\;6\;0\;1\;7)$ and $\varphi = (3\;4\;0\;5\;6\;7\;1\;2\;8)$.
  Interpreted literally as cyclic permutations (`List.formPerm`), neither maps `example52` to
  `example57` (`example57_printed_cycle_counterexample`), whereas the one-line value map
  $x \mapsto [3,4,0,5,6,7,1,2,8][x]$ (disjoint cycle form $(0\;3\;5\;7\;2)(1\;4\;6)$) is a
  genuine isomorphism (`example52_iso_example57`).
- **Theorem 5.9 (`main.tex` line 1665)**: The orbit-reconstruction theorem
  (`zmodMBPD_cyclic_development`) is completely true; however, the proof's remark that every block
  orbit under a regular point-cyclic subgroup $\langle \tau \rangle$ has cardinality $\nu$ holds
  only when blocks have trivial stabilizers (for instance, on $\mathbb{Z}_{15}$ invariant under
  $x \mapsto x + 1$ with $\kappa = 3$, row blocks are cosets of $\langle 3 \rangle$ with orbit size
  $3 < 15$).
- **Example 5.13 & Table 1 (`main.tex` lines 1755–1845)**: While all 54 rows of
  Table 1 accurately list the images $\tau_{c, d}(\mathcal{A}, \mathcal{B})$ of `example52`
  (`example513_table1_check`), the accompanying text and caption (`main.tex` lines 1760, 1842)
  state that each row gives a distinct $(9, 3, 3)$-MBPD. In fact, `example52_affineStab_card`
  (`AffineClassification.lean`) proves
  $|\mathrm{Stab}_{\mathrm{AG}(9)}(\mathrm{example52})| = 2$ (stabilizer
  $\{\tau_{1,0}, \tau_{8,4}\}$) and $|\mathrm{AG}(9) \cdot \mathrm{example52}| = 27$, so Table 1
  produces $27$ distinct $(9, 3, 3)$-MBPDs twice each (for example, row $x + 0$ at `main.tex` line
  1779 and row $8x + 4$ at `main.tex` line 1837 are identical).

### 8. Proposition 5.14 (`main.tex` lines 1913–1957): Shift multiplier in `oddZModSMR`
- **Preprint statement**: Fixes $A_i \in \mathcal{A}$ in the odd-order SMR-derived MBPD and defines
  $\psi_\ell(B) = (B \cap A_i) \cup \{(x + \ell\lambda) \bmod \nu : x \in B \setminus A_i\}$.
- **Counterexample (`AffineClassification.lean`)**: When $\kappa \ne \lambda$, adding $\ell\lambda$
  moves points across row blocks $A_s$ ($s \ne i$), breaking the column partition. In
  `erratum_prop514_literal_shift_fails`, for $(\nu, \kappa, \lambda) = (15, 3, 5)$,
  $A_0 = \{0, 3, 6, 9, 12\}$, and $\ell = 1$, adding $5$ collapses the union of the shifted blocks
  to cardinality $10 < 15$.
- **Sharp repair**: `oddZModMBPD_shift` proves that adding $\ell\kappa \pmod{\kappa\lambda}$ (moving
  within each row coset of $\langle \kappa \rangle$) preserves every row block $A_s$ and yields a
  valid $(\kappa\lambda, \kappa, \lambda)$-MBPD for all odd $\kappa, \lambda$ and all $\ell$.

### 9. Theorem 5.16 & Proposition 5.19 (`main.tex` lines 2028–2079, 2128–2143): Affine orbits and linear stabilizers
- **Theorem 5.16 (`main.tex` lines 2030, 2051)**: Claims that the number of non-isomorphic MBPDs
  over $\mathbb{Z}_\nu$ equals the number of orbits of $\mathrm{AG}(\nu)$ (`main.tex` line 2051
  states two MBPDs are isomorphic iff they lie in the same $\mathrm{AG}(\nu)$-orbit).
  - *Counterexample (`AffineClassification.lean`)*: `erratum_thm516_iso_not_affine_orbit` shows that
    `example52` and `example57` are isomorphic $(9, 3, 3)$-MBPDs (`example52_iso_example57`) yet
    `example57` does not lie in the `TauCeti.AffineGroup (ZMod 9)`-orbit of `example52`. Hence
    `card_isoClasses_lt_card_affineOrbits_nine_three_three` proves strictly fewer isomorphism classes
    than $\mathrm{AG}(9)$-orbits for $(9, 3, 3)$.
  - *Sharp repair*: `card_affineOrbitSpace_zmodMBPD` and `card_affineOrbitSpace_of_trivial_stab`
    state the Burnside formula for $\mathrm{AG}(\nu)$-orbits; `card_isoClass_mul_card_aut` and
    `card_isoClasses_le_card_affineOrbits` establish the exact isomorphism-class identity and the
    universal refinement bound `|IsoClasses| ≤ |AG(ν)-orbits|`.
- **Proposition 5.19 (`main.tex` lines 2132–2143)**: Claims that if
  $H_0 = \{\tau_{a,0} : a \in H\} \le \mathrm{AG}(\nu)$ stabilizes
  $\mathcal{D} = (\mathbb{Z}_\nu, \mathcal{A}, \mathcal{B})$ setwise, then every block of
  $\mathcal{A}$ and $\mathcal{B}$ is a union of $H$-orbits in $\mathbb{Z}_\nu$.
  - *Counterexample (`AffineClassification.lean`)*: In `erratum_prop519_setwise_stab_counterexample`,
    the Chinese remainder $(15, 3, 5)$-MBPD `crt15MBPD` is setwise stabilized by the entire linear
    subgroup `TauCeti.affineLinearSubgroup (ZMod 15)`, yet its row block
    $A_1 = \{2, 5, 8, 11, 14\}$ fails to be a union of $(\mathbb{Z}_{15})^\times$-orbits since
    $2 \cdot 5 = 10 \notin A_1$.
  - *Sharp repair*: `ZModMBPD.block_union_orbits_of_block_stab` proves the $H$-orbit decomposition
    for any block fixed individually by $H$, and `ZModMBPD.zero_block_invariant_of_linear_stab`
    proves that when $H_0 \le \operatorname{Stab}_{\mathrm{AG}(\nu)}(\mathcal{D})$, the unique row
    block $A_0 \in \mathcal{A}$ and column block $B_0 \in \mathcal{B}$ containing $0$ are fixed by
    $H$ and decompose into $H$-orbits.

### 10. Section 6 & Illustration 6.1 (`main.tex` lines 2154–2221): Transversal design construction
- **Preprint statement**: Claims that applying Proposition 5.14 with fixed block $A_1$ across
  $\ell \in [1, \lambda]$ gives a transversal design $\mathrm{TD}_1(\kappa, \lambda)$ for all odd
  $\kappa, \lambda$, illustrated on $(27, 3, 9)$ in Illustration 6.1.
- **Counterexamples (`TransversalConstruction.lean`)**:
  1. *Index-one parameter bound ($\kappa > \lambda + 1$)*: Whenever $\lambda \ge 2$ and
     $\kappa > \lambda + 1$ (e.g. $(\kappa, \lambda) = (5, 3)$ on $\mathbb{Z}_{15}$), no
     $\mathrm{TD}_1(\kappa, \lambda)$ can exist by `BlockDesign.IsTransversalDesign.le_succ_of_index_one`
     (`erratum_sec6_gt_succ_impossible`, `erratum_sec6_five_three_impossible`).
  2. *Failure of uniform row-1 fixing for all odd $\kappa \ge 5, \lambda \ge 3$*: Even when
     $\mathrm{TD}_1(\kappa, \lambda)$ exists (such as $(25, 5, 5)$ via the affine plane over
     $\mathbb{F}_5$), fixing a single row $A_{i_0}$ leaves two unfixed rows shifting identically by
     $+\ell\kappa$, forcing a transverse pair of points to occur in $\lambda \ge 3$ blocks of
     $\mathscr{B}$ (`erratum_sec6_fails_of_five_le_odd`, `erratum_sec6_twentyfive_five_five_fails`).
  3. *Illustration 6.1 printed $(27, 3, 9)$ tables (`main.tex` lines 2210–2219)*: The printed
     $A_3$ entries in $\mathcal{B}_1, \dots, \mathcal{B}_9$ cycle with period $3$ (`26, 17, 26, 8,
     17, 26, 8, 17, 26`) instead of period $9$, placing $\{0, 26\}$ in $4$ blocks and $\{0, 2\}$ in
     $0$ blocks (`erratum_sec6_illus61_fails`).
- **Sharp repairs (`TransversalConstruction.lean`)**:
  - `section6_card_blocks_three_odd` and `section6_isTransversalDesign_three_odd`: For $\kappa = 3$
    and *every* odd $\lambda$, the repaired Section 6 Step 2 construction (`section6Blocks`) produces
    $\lambda^2$ blocks forming a genuine $\mathrm{TD}_1(3, \lambda)$ over $\mathbb{Z}_{3\lambda}$.
  - `illus61_repaired_isTransversalDesign`: Specializing $\kappa = 3, \lambda = 9$ preserves
    `illus61Groups` and repairs Illustration 6.1 to a $\mathrm{TD}_1(3, 9)$ with $81$ blocks.
  - `repairedTDBlocks_isTransversalDesign`, `repairedTDBlocks_isTransversalDesign_of_prime`, and
    `repairedTDBlocks_isTransversalDesign_of_coprime_factorial`: Shifting row $i$ cyclically by
    $i \cdot \ell \pmod{\lambda}$ (`repairedColGrid`) constructs a valid $(\kappa\lambda, \kappa,
    \lambda)$-MBPD for each $\ell$ (`repairedStep2_isZModMBPD`) whose union `repairedTDBlocks`
    forms a $\mathrm{TD}_1(\kappa, \lambda)$ with $\lambda^2$ blocks whenever $\kappa, \lambda$
    are odd and $\gcd(d, \lambda) = 1$ for all $0 < d < \kappa$ (in particular, for every odd
    prime $\lambda \ge \kappa$).

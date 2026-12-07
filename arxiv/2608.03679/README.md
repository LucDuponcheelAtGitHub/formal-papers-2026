# The Pairwise Stone Space of an S4 De Morgan Algebra (`arXiv:2608.03679v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joseph McDonald and Filip Jankovec**, *The pairwise Stone space of an S4
De Morgan algebra* (`arXiv:2608.03679v1`), inside `namespace Papers.arxiv_2608_03679`.

## Formalization Notes

The notes below record mathematical statement discrepancies and proof-step notes encountered while
formalizing Joseph McDonald and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan
algebra*, `arXiv:2608.03679v1` (`main.tex`). Each item cites the
compiled source location, identifies a compiling counterexample on genuine mathematical carriers,
and records the corresponding Lean 4 formulation.

---

### 1. Symmetric Salbany–Bezhanishvili Pairwise Hausdorffness vs. Asymmetric Separation

- **Source location**: Section 3.1, Definition 3.1(3) (`main.tex:175`) and Lemma 3.5
  (`main.tex:192-195`); used in Section 3.2 (`main.tex:223`), Lemma 3.14 (`main.tex:318-322`), and
  Theorem 4.13 (`main.tex:637-639`).
- **Note**: Definition 3.1(3) (citing Salbany 1974 and Bezhanishvili, Bezhanishvili,
  Gabelaia, and Kurz 2010) writes pairwise Hausdorff separation in a fixed orientation: for all
  $x, y \in X$ with $x \neq y$, there exist $U \in \tau_1$ and $V \in \tau_2$ such that
  $U \cap V = \emptyset$, $x \in U$, and $y \in V$ (`BitopologicalSpace.IsStrongPairwiseHausdorff`),
  and Lemma 3.5 repeats the same fixed orientation for $U \in \beta_1$ and $V \in \beta_2$.
  Applying this condition to both $(x, y)$ and $(y, x)$ forces both topologies $\tau_1$ and
  $\tau_2$ to be $T_1$ (discrete specialization order). Consequently, whenever an $\mathbf{S4}$
  De Morgan algebra $A$ possesses two comparable prime filters $x \subsetneq y$, every
  $\tau_+$-open set containing $x$ also contains $y$, so $\mathcal{S}_0(A)$ cannot satisfy the
  asymmetric separation condition; this would yield counterexamples to Lemma 3.14,
  Theorem 4.13, and the $T_0$ equivalence cited at `main.tex:223` (Bezhanishvili et al. 2010,
  Lemma 2.5).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2608_03679.unitInterval_spectrum_not_isStrongPairwiseHausdorff`
    (`Papers/arxiv_2608_03679/Representation.lean`): on the closed real unit interval $[0, 1]$
    equipped with $\eta(a) = 1 - a$ and the two-valued Kuratowski closure operator $c$ of
    Example 2.5 (`main.tex:139-146`), the prime filters $P_1 = \{a \in [0, 1] \mid 1/2 < a\}$
    (`gtHalfFilter`) and $P_2 = \{a \in [0, 1] \mid 1/2 \le a\}$ (`geHalfFilter`) satisfy
    $P_1 \neq P_2$ and $P_1 \le P_2$, giving a counterexample to `IsStrongPairwiseHausdorff` on
    $\mathcal{S}_0([0, 1])$.
  - `Papers.arxiv_2608_03679.sierpinskiBitop_not_isStrongPairwiseHausdorff`
    (`Papers/arxiv_2608_03679/Bitopological.lean`): the two-point Sierpiński bitopological space
    is pairwise compact, pairwise zero-dimensional, and $T_0$ in both topologies, yet does not
    satisfy `IsStrongPairwiseHausdorff`.
- **Resolution in Lean**: Following Definition 2.4 of Bezhanishvili, Bezhanishvili, Gabelaia, and
  Kurz (2010) (*Bitopological duality for distributive lattices and Heyting algebras*, MSCS **20**,
  359–393) and Salbany (1974), `BitopologicalSpace.IsPairwiseHausdorff`
  (`Papers/arxiv_2608_03679/PairwiseStone.lean`) requires disjoint $U \in \tau_1$ and $V \in \tau_2$
  with either $(x \in U \wedge y \in V)$ or $(y \in U \wedge x \in V)$ (matching the proof step
  "Without loss of generality, we may assume $x \not\subseteq y$" at `main.tex:322`), and
  `exists_disjoint_biclopen_of_ne` / `exists_biclopen₁₂_sep_of_ne`
  (`Papers/arxiv_2608_03679/Bitopological.lean`) prove the corresponding symmetric biclopen
  separation for Lemma 3.5. Under this definition, `isPairwiseHausdorff_iff_t0` (`main.tex:223`),
  `spectrum_isPS4DSpace` (Lemma 3.14), `spectrum_isPairwiseDeMorganStoneSpace` (Theorem 4.13), and
  all subsequent representation and duality theorems hold unconditionally.

---

### 2. Empty Bitopological Carriers and the Trivial One-Element Algebra

- **Source location**: Section 3.1 (`main.tex:169`) vs. Definitions 2.1 and 2.4
  (`main.tex:86-92`, `main.tex:131-137`), Lemma 3.14 (`main.tex:318-320`), Theorem 4.11
  (`main.tex:606-608`), Theorem 4.13 (`main.tex:637-639`), and Theorem 4.16 (`main.tex:650-652`).
- **Note**: Section 3.1 (`main.tex:169`) informally defines a bitopological space
  $\langle X; \tau_1, \tau_2 \rangle$ on a *non-empty* set $X$. However, Definitions 2.1 and 2.4
  allow the trivial one-element De Morgan / $\mathbf{S4}$ De Morgan algebra $\{0\}$ (with
  $\bot = \top$), whose prime filters must be proper ($0 \notin x$) and therefore form an empty
  spectrum $\mathfrak{P}(\{0\}) = \emptyset$. Requiring `Nonempty X` in `BitopologicalSpace` would
  exclude $\mathcal{S}_0(\{0\})$ from bitopological spaces and break Lemma 3.14, Theorem 4.13, and
  the categorical dual equivalences Theorems 4.11 and 4.16 (since $\{0\}$ is terminal in
  $\mathbf{DM}$ and $\mathbf{S4D}$).
- **Witness in Lean**:
  - `Papers.arxiv_2608_03679.isEmpty_spectrum_punit`,
    `Papers.arxiv_2608_03679.not_nonempty_spectrum_punit`, and
    `Papers.arxiv_2608_03679.punit_spectrum_isPS4DSpace`
    (`Papers/arxiv_2608_03679/Representation.lean`): `PUnit` carries an $\mathbf{S4}$ De Morgan
    algebra structure yet has empty prime filter spectrum `IsEmpty (Spectrum PUnit)`.
- **Resolution in Lean**: `BitopologicalSpace` (`Papers/arxiv_2608_03679/PairwiseStone.lean`)
  omits `Nonempty X`, so `spectrum_isPS4DSpace`, `spectrum_isPairwiseDeMorganStoneSpace`,
  `s4dDualEquivalence`, and `dmDualEquivalence` hold uniformly for all algebras including $\{0\}$,
  while all Section 3–5 theorems remain valid on empty as well as non-empty carriers.

---

### 3. Auxiliary Proof-Step Notes (Theorems and Lemmas Unaffected)

The following three observations concern intermediate steps in compiled proofs whose stated lemmas
and theorems hold as written in `arXiv:2608.03679v1` once proved via standard arguments:

1. **Proof of Lemma 3.14 (`main.tex:351`)**:
   In verifying $\phi_+(\nabla a) \subseteq R_A[\phi_+(a)]$ for $x \in \phi_+(\nabla a)$, line 351
   writes "$x R_A x$ with $x \in \phi_+(a)$". However, $\nabla a \in x$ need not imply $a \in x$:
   on $[0, 1]$ (Example 2.5) at $a = 1/2$, $\nabla(1/2) = 1 \in \mathrm{gtHalfFilter}$ whereas
   $1/2 \notin \mathrm{gtHalfFilter}$
   (`Papers.arxiv_2608_03679.gtHalfFilter_mem_phiPlus_nabla_half_and_notMem_phiPlus_half` in
   `Papers/arxiv_2608_03679/Representation.lean`). The identity
   $\phi_+(\nabla a) = R_A[\phi_+(a)]$ (`phiPlus_nabla_eq_relImage`) and Lemma 3.14
   (`spectrum_isPS4DSpace`) hold in full generality by applying the Prime Filter Theorem
   (`prime_filter_theorem`) to the principal filter ${\uparrow}a$ and the ideal
   $\{b \in A \mid \nabla b \notin x\}$.

2. **Proof of Theorem 4.2 (`main.tex:483`)**:
   Line 483 remarks that any bicontinuous bijection from a pairwise compact and pairwise Hausdorff
   space $Y$ to a pairwise Hausdorff space $Z$ is a bihomeomorphism. While true when $Z$ satisfies
   `IsStrongPairwiseHausdorff` (`bihomeomorphOfStrongPairwiseHausdorff`), under
   Salbany–Bezhanishvili `IsPairwiseHausdorff` the identity map from
   `(discreteBitop Bool, Bool.not, Eq)` to
   `(sierpinskiBitop, Bool.not, specLe sierpinskiBitop.top₁)` is a bicontinuous bijection between
   two $\mathbf{PS4D}$-spaces whose inverse is not bicontinuous
   (`Papers.arxiv_2608_03679.discreteBool_to_sierpinskiBitop_not_bihomeomorph` in
   `Papers/arxiv_2608_03679/Bitopological.lean`). Theorem 4.2 itself holds unconditionally
   (`ps4dRealizationHomeomorph` in `Papers/arxiv_2608_03679/Realization.lean`) because $X$ is
   pairwise zero-dimensional and $\psi$ maps $(\tau_1, \delta_2)$-biclopen sets onto
   $\varphi_+(U) \in \tau_+$ and $(\delta_1, \tau_2)$-biclopen sets onto
   $\varphi_-(U) \in \tau_-$ (`bihomeomorphOfBiclopenImage`).

3. **Proof of Lemma 4.8 (`main.tex:566, 570`)**:
   Lines 566 and 570 state $\nabla_R \varphi_-(a) = \varphi_-(\nabla a)$. On $[0, 1]$ (Example 2.5)
   at $a = 1/2$, `gtHalfFilter` lies in $R_{[0, 1]}[\varphi_-(1/2)]$ (since
   $1/2 \notin \mathrm{gtHalfFilter}$ and $R_{[0, 1]}$ is reflexive), whereas
   $\varphi_-(\nabla(1/2)) = \varphi_-(1) = \emptyset$
   (`Papers.arxiv_2608_03679.relImage_phiMinus_half_ne_phiMinus_nabla_half` in
   `Papers/arxiv_2608_03679/Duality.lean`). Lemma 4.8 (`s4SpectrumMap`) holds unconditionally
   because Definition 4.5(3) quantifies only over $U \in \tau'_1 \cap \delta'_2$, and
   `isBiclopen₁₂_spectrumBitop_iff` shows every $(\tau_+, \delta_-)$-biclopen subset of
   $\mathcal{S}_0(A)$ has the form $\varphi_+(a)$, for which $\nabla_R \varphi_+(a) =
   \varphi_+(\nabla a)$ holds.

## Source & Attribution

- **Title**: *The pairwise Stone space of an S4 De Morgan algebra*
- **Author(s)**: Joseph McDonald, Filip Jankovec
- **Copyright**: Copyright © 2026 Joseph McDonald, Filip Jankovec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03679 (`arXiv:2608.03679v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in Sections 2–5
of `arXiv:2608.03679v1` are formalized and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses:

- **Section 2 — Modal expansions of De Morgan algebras**: De Morgan algebras (built on
  `InvolutionLattice.DeMorganAlgebra`), equivalence between order-inverting involutions and the
  equational De Morgan laws, Kalman's subdirect embedding into powers of $\mathrm{DM}_4$
  (`DeMorganDiamond`), non-isomorphism of $\mathrm{B}_2 \times \mathrm{B}_2$ and $\mathrm{DM}_4$
  via involution fixed points (Figure 1), modal and $\mathbf{S4}$ De Morgan algebras, dual
  closure/interior operators $\nabla$ and $\Delta$, and the real unit interval $[0, 1]$
  (`unitInterval`) model (Example 2.5).
- **Section 3 — Bitopological representation**: bitopological spaces, pairwise compactness
  ($\delta_1 \subseteq \sigma_2$ and $\delta_2 \subseteq \sigma_1$, Proposition 3.3), pairwise
  zero-dimensionality, Salbany–Bezhanishvili pairwise Hausdorff separation and biclopen point
  separation (Lemma 3.5; see `## Formalization Notes` for the symmetric vs. asymmetric separation
  analysis), specialization orders $\le_{\tau_1}$ and $\le_{\tau_2}$ (Lemmas 3.7–3.8),
  $\mathbf{PS4D}$-spaces (Definition 3.9), the Prime Filter Theorem (Theorem 3.11), the
  bitopological prime filter spectrum $\mathcal{S}_0(A)$ (Lemma 3.14), the dual
  $(\tau_1, \delta_2)$-biclopen algebra $\mathcal{A}_0(X)$ (Lemma 3.15), and the representation
  isomorphism $A \cong \mathcal{A}_0(\mathcal{S}_0(A))$ (Theorem 3.16).
- **Section 4 — Categorical duality and comparisons**: algebraic realization bihomeomorphism
  $X \cong \mathcal{S}_0(\mathcal{A}_0(X))$ (Theorem 4.2) and relational/involution isomorphisms
  (Theorem 4.3), contravariant functors $\mathcal{S}_F$ and $\mathcal{A}_F$ and full faithfulness
  (Lemmas 4.7–4.10), categorical dual equivalences $\mathbf{S4D}^{\mathrm{op}} \simeq
  \mathbf{PStone}_{\mathbf{S4D}}$ (Theorem 4.11) and $\mathbf{DM}^{\mathrm{op}} \simeq
  \mathbf{PStone}_{\mathbf{DM}}$ (Theorem 4.16), De Morgan Priestley and De Morgan spectral
  representations on `PriestleySpace` and `SpectralSpace`, and the three-way comparison of $U^*$
  under continuous antitone, bicontinuous, and spectral maps (Proposition 4.17).
- **Section 5 — Applications**: Priestley and bitopological order-isomorphism characterizations of
  lattice filters and ideals (Propositions 5.1–5.2 and Corollary 5.3), the Gentzen sequent calculus
  $G_{\mathrm{S4\text{-}FDE}}$ (Tables 1–2), algebraic soundness and completeness via the
  Lindenbaum–Tarski $\mathbf{S4}$ De Morgan algebra (Theorem 5.5), and bitopological soundness and
  completeness with respect to all $\mathbf{PS4D}$-spaces (Theorem 5.8).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_03679/Defs.lean` | De Morgan, modal De Morgan, and $\mathbf{S4}$ De Morgan algebras, homomorphisms, and isomorphisms |
| `Papers/arxiv_2608_03679/Algebras.lean` | Section 2 identities, $\mathrm{B}_2 \times \mathrm{B}_2$ vs. $\mathrm{DM}_4$ (Figure 1), $\nabla$/$\Delta$ closure and interior operators, and the $[0, 1]$ model (Example 2.5) |
| `Papers/arxiv_2608_03679/PairwiseStone.lean` | Bitopological spaces, pairwise Stone axioms, $\mathbf{PS4D}$-spaces, `Biclopen₁₂`, and pairwise frame morphisms |
| `Papers/arxiv_2608_03679/Bitopological.lean` | Proposition 3.3, Lemma 3.5, specialization orders (Lemmas 3.7–3.8), Remark 3.10, Lemma 4.1, bihomeomorphism criteria, and Theorem 3.11 |
| `Papers/arxiv_2608_03679/Representation.lean` | Bitopological spectrum $\mathcal{S}_0(A)$, Lemma 3.13, Lemma 3.14, Lemma 3.15, Theorem 3.16, Theorem 4.13, Kalman's embedding, `[0, 1]` spectrum separation witness, and `PUnit` empty-spectrum witness |
| `Papers/arxiv_2608_03679/Realization.lean` | Point-evaluation map $\psi$, Algebraic Realization (Theorem 4.2), and Relational Isomorphism (Theorem 4.3) |
| `Papers/arxiv_2608_03679/Duality.lean` | Functoriality and full faithfulness (Lemmas 4.7–4.10) and dual equivalences $\mathbf{S4D}^{\mathrm{op}} \simeq \mathbf{PStone}_{\mathbf{S4D}}$ (Theorem 4.11) and $\mathbf{DM}^{\mathrm{op}} \simeq \mathbf{PStone}_{\mathbf{DM}}$ (Theorem 4.16) |
| `Papers/arxiv_2608_03679/PriestleySpectral.lean` | De Morgan Priestley spaces, De Morgan spectral spaces, Proposition 4.17(1), and Priestley/spectral representations (Section 4.3) |
| `Papers/arxiv_2608_03679/FilterIdealDuality.lean` | Proposition 4.17(2)–(3) separating witnesses and Priestley/bitopological characterizations of filters and ideals (Propositions 5.1–5.2, Corollary 5.3) |
| `Papers/arxiv_2608_03679/AlgebraicCompleteness.lean` | Modal FDE syntax, algebraic semantics, sequent calculus $G_{\mathrm{S4\text{-}FDE}}$, Lindenbaum–Tarski algebra, and Theorem 5.5 |
| `Papers/arxiv_2608_03679/BitopCompleteness.lean` | $\mathbf{PS4D}$-space valuations and entailment, Theorem 5.8 bitopological completeness, and paraconsistent/modal countermodels |

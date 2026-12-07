# Commutativity Criteria for Prime Rings with Involution via Pairs of Endomorphisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **`arXiv:2601.06576v2`** (*Commutativity criteria for prime rings with
involution via pairs of endomorphisms*, Gurninder Singh Sandhu, Geetika Gudwani, and Mohammadi El
Hamdoui, submitted 2026-01-16).

All declarations live in `namespace Papers.arxiv_2601_06576` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional
axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor proof/typographical notes
encountered while formalizing **`arXiv:2601.06576v2`** (*Commutativity criteria for prime rings
with involution via pairs of endomorphisms*, G. S. Sandhu, G. Gudwani, M. El Hamdoui, 2026-01-16,
`Sandhu,_Gudwani_and_Hamdoui.tex`) in Lean 4 under standard Lean
axioms.

---

### 1. Statement Discrepancy: Condition $(A_2)$ in Lemma 2.7 and Theorem 2.8

- **Source location (`arXiv:2601.06576v2`)**:
  - `Sandhu,_Gudwani_and_Hamdoui.tex`, lines 438–523 (Lemma 2.7, case $(A_2)$) and lines
    526–532 (Theorem 2.8).
- **Original statements**:
  - Lemma 2.7 (case $(A_2)$): if $R$ is a $2$-torsion-free prime ring with involution $\ast$
    of the second kind admitting non-identity endomorphisms $g_1, g_2$ satisfying
    $(A_2)$ ($g_1(x) g_2(x^\ast) + x x^\ast \in Z(R)$ for all $x \in R$) and $g_1(h) = h$ for all
    $h \in H(R) \cap Z(R)$, then $R$ is commutative.
  - Theorem 2.8: same conclusion without assuming $g_1(h) = h$ on $H(R) \cap Z(R)$.
- **Origin in the proof**:
  1. At line 443, the proof of Lemma 2.7 states that $g_2(h) = -h$ for all
     $h \in H(R) \cap Z(R)$. However, for any central self-adjoint $h$, $(x h)(x h)^\ast =
     x x^\ast h^2$ carries the same sign relative to $x x^\ast$ as $g_1(x h) g_2((x h)^\ast) =
     g_1(x) g_2(x^\ast) g_1(h) g_2(h)$, so comparing $(A_2)$ at $x h$ and at $x$ yields
     $g_1(h) g_2(h) = +h^2$ (`lemma0_condA2_structural`), and therefore $g_1(h) = h$ implies
     $g_2(h) = +h$ (indeed, an endomorphism negating $H(R) \cap Z(R)$ would map $k^2 \in H(R) \cap
     Z(R)$ to $(g_2(k))^2$, which cannot equal $-k^2$ on a $2$-torsion-free prime ring when
     $g_2(k) = \pm k$).
  2. In Case (ii) ($g_1(k_c) = -k_c$ and $g_2(k_c) = -k_c$ for all $k_c \in S(R) \cap Z(R)$, lines
     498–509), substituting $x = h \neq 0$ into $g_1(x) g_2(y^\ast) + y x^\ast \in Z(R)$ gives
     $g_2(y^\ast) + y \in Z(R)$, i.e. $g_2(y) + y^\ast \in Z(R)$ for all $y \in R$. Line 509 cites
     Eq. (19) of El Mir–Mamouni–Oukhtite (*Algebra Colloq.* **27**(3), 2020, pp. 405–414). Unlike
     the difference $g_2(y) - y^\ast \in Z(R)$ (which forces $2 [x^\ast, y^\ast] \in Z(R)$ and
     commutativity), the sum $s(y) := g_2(y) + y^\ast \in Z(R)$ satisfies the $(x, y)$-symmetric
     expansion $s(x y) = x^\ast \circ y^\ast - x^\ast s(y) - s(x) y^\ast + s(x) s(y)$ and does not
     force commutativity.
- **Explicit counterexample (`Errata.lean`)**:
  Let $R = M_2(\mathbb{C})$ (`Matrix (Fin 2) (Fin 2) ℂ`) equipped with conjugate transposition
  $A^\ast = A^{\mathsf{H}}$, and define $g_1 = g_2 = g$ (`Matrix.symplecticConjEndo`) by
  $$g\!\begin{pmatrix} a & b \\ c & d \end{pmatrix} = J \overline{A} J^{-1} = \begin{pmatrix} \bar{d} & -\bar{c} \\ -\bar{b} & \bar{a} \end{pmatrix}, \qquad J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
  Then:
  - $M_2(\mathbb{C})$ is a noncommutative, $2$-torsion-free prime $\ast$-ring of the second kind
    (`Matrix.isPrimeRing_fin_two_complex`, `Matrix.isNTorsionFree_two_fin_two_complex`,
    `Matrix.instIsSecondKindFinTwoComplex`, `Matrix.not_mul_comm_fin_two_complex`);
  - $g$ is a unital ring automorphism with $g \neq \mathrm{id}_R$ (`Matrix.symplecticConjEndo_ne_id`);
  - $g(h) = h$ for every $h \in H(R) \cap Z(R) = \mathbb{R} I_2$
    (`symplecticConjEndo_selfAdjoint_center`), and $g(k) = -k$ for every
    $k \in S(R) \cap Z(R) = i \mathbb{R} I_2$ (`symplecticConjEndo_skewAdjoint_center`);
  - $g(A) + A^{\mathsf{H}} = \overline{\mathrm{tr}(A)}\, I_2 \in Z(M_2(\mathbb{C}))$ and
    $g(A) g(A^{\mathsf{H}}) + A A^{\mathsf{H}} = (\lvert a\rvert^2 + \lvert b\rvert^2 + \lvert c\rvert^2 + \lvert d\rvert^2) I_2 \in Z(M_2(\mathbb{C}))$
    for all $A \in M_2(\mathbb{C})$ (`symplecticConjEndo_condA2`).
  This refutes the $(A_2)$ claims of Lemma 2.7 and Theorem 2.8 as stated
  (`counterexample_lem2_condA2`, `not_lem2_condA2_statement`, `not_thm4_condA2_statement`).
- **Dichotomy, repair, and validity of $(A_4)$ (`Theorem4.lean`)**:
  - `lem2_condA2_dichotomy` and `thm4_condA2_dichotomy` prove that under $(A_2)$ on any
    $2$-torsion-free prime $\ast$-ring of the second kind, either $R$ is commutative or
    $g_1(x) + x^\ast \in Z(R)$ and $g_2(x) + x^\ast \in Z(R)$ for all $x \in R$, with
    $g_1 = g_2 = \mathrm{id}$ on $H(R) \cap Z(R)$ and $g_1 = g_2 = -\mathrm{id}$ on
    $S(R) \cap Z(R)$.
  - `lem2_condA2_repaired` and `thm4_condA2_repaired` recover commutativity whenever there exists
    $k \in S(R) \cap Z(R)$ with $g_1(k) \neq -k$ or $g_2(k) \neq -k$ (jointly inhabited on
    $\mathbb{C}[X]$ by `poly_complex_shift_joint_witness`).
  - By contrast, condition $(A_4)$ in Lemma 2.7 holds unconditionally without additional
    hypotheses (`lem2_condA4`, `thm4_condA4`): in Case (ii) under $(A_4)$, $g_i(x) + x^\ast \in Z(R)$
    combines with $g_1(x) g_2(y^\ast) + x^\ast y \in Z(R)$ applied to commutators $([a,b], [c,d])$
    to yield $2 ([a,b])^\ast [c,d] \in Z(R)$, hence $[a,b][c,d] \in Z(R)$ and commutativity via
    `IsPrimeRing.mul_comm_of_forall_lie_mul_lie_mem_center`.

---

### 2. Minor Proof & Typographical Notes (Statements Unaffected)

1. **Sign in Eq. (2.5) (`Sandhu,_Gudwani_and_Hamdoui.tex`, line 248) and Case (b) of Theorem 2.6 (lines 400–426)**:
   Substituting $x - x^\ast$ into Eq. (2.4) ($g_1(x) + g_2(x^\ast) - (x + x^\ast) \in Z(R)$)
   uses $(x - x^\ast)^\ast = -(x - x^\ast)$, giving
   $g_1(x - x^\ast) - g_2(x - x^\ast) \in Z(R)$ rather than $g_1(x - x^\ast) + g_2(x - x^\ast) \in Z(R)$.
   The commutator step Eq. (2.8) in Lemma 2.4 (`Lemma0.lean`) is unaffected. In Case (b) of
   Theorem 2.6 ($g_2(k_c) = -g_1(k_c)$), substituting $x k_c$ into the corrected Eq. (2.5)
   yields $(g_1(x + x^\ast) + g_2(x + x^\ast)) g_1(k_c) \in Z(R)$; when $g_1(k_c) \neq 0$,
   subtracting Eq. (2.4) at $x + x^\ast$ gives $2(x + x^\ast) \in Z(R)$, whence
   $x + x^\ast \in Z(R)$ and $[x, x^\ast] = 0 \in Z(R)$, completing Case (b) cleanly (`thm3_core`
   in `Theorem3.lean`).
2. **Equation cross-references and signs in Lemma 2.5 (lines 341 and 350)**:
   Line 341 cites Eqs. (2.26) and (2.34) instead of Eqs. (2.12) and (2.17). In
   Case (iii) at line 350 (Eq. (2.18)), substituting $y \mapsto y k_c$ with $g_1(k_c) = -k_c$
   and $g_2(k_c) = k_c$ into Eq. (2.12) gives
   $(-g_1(x) g_2(y^\ast) - g_1(y) g_2(x^\ast) + x y^\ast - y x^\ast) k_c \in Z(R)$ (with minus signs
   on both endomorphism terms, which is precisely what makes adding Eq. (2.12) multiplied by $k_c$
   cancel both endomorphism terms and leave $-2 y x^\ast k_c \in Z(R)$, as claimed on line 352).
   Both are handled directly in `lem1_condA1` (`Theorem3.lean`).
3. **Scalar-set notation in Example 2.9 (line 576)**:
   Line 576 writes $Z(R) = \left\{\begin{psmallmatrix} a & 0 \\ 0 & a \end{psmallmatrix} \mid a \in R\right\}$
   for $R = M_2(\mathbb{Q})$, where $a \in \mathbb{Q}$ is intended; formalized as `a : ℚ` in
   `symplecticMat2_rat_center` and `example5_1` (`Examples.lean`).

## Source & Attribution

- **Title**: *Commutativity criteria for prime rings with involution via pairs of endomorphisms*
- **Author(s)**: Gurninder Singh Sandhu, Geetika Gudwani, Mohammadi El Hamdoui
- **Copyright**: Copyright © 2026 Gurninder Singh Sandhu, Geetika Gudwani, Mohammadi El Hamdoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06576 (`arXiv:2601.06576v2`, `arXiv:2601.06576`); arXiv math.RA (2026-01-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary of Results

Throughout the paper, $R$ is an associative (not necessarily unital) ring with center $Z(R)$,
commutator $[x, y] = x y - y x$, anti-commutator $x \circ y = x y + y x$, and involution $\ast$
with symmetric locus $H(R) = \{x \in R : x^\ast = x\}$ and skew-symmetric locus
$S(R) = \{x \in R : x^\ast = -x\}$. Given endomorphisms $g_1, g_2 : R \to R$ (`R →ₙ+* R`), the
paper studies four central $\ast$-identities:

- $(A_1)$ (`CondA1 g₁ g₂`): $g_1(x) g_2(x^\ast) - x x^\ast \in Z(R)$ for all $x \in R$;
- $(A_2)$ (`CondA2 g₁ g₂`): $g_1(x) g_2(x^\ast) + x x^\ast \in Z(R)$ for all $x \in R$;
- $(A_3)$ (`CondA3 g₁ g₂`): $g_1(x) g_2(x^\ast) - x^\ast x \in Z(R)$ for all $x \in R$;
- $(A_4)$ (`CondA4 g₁ g₂`): $g_1(x) g_2(x^\ast) + x^\ast x \in Z(R)$ for all $x \in R$.

Every compiled result in `Sandhu,_Gudwani_and_Hamdoui.tex` is formalized under standard Lean
axioms:

1. **Preliminary Facts (`PaperLib.RingTheory.PrimeInvolution.*`)**:
   - **Fact 2.1 (Aharssi–El Mir–Mamouni 2023)**:
     `StarRing.IsSecondKind.tfae_squares_commutativity` (`StarCentrality.lean`).
   - **Fact 2.2 (Idrissi–Mamouni–Oukhtite 2022)**:
     `StarRing.IsSecondKind.mem_center_of_forall_lie_anticommutator_star_mem_center`
     (`Anticommutator.lean`).
   - **Fact 2.3 (Nejjar–Kacha–Mamouni–Oukhtite 2017)**:
     `StarRing.IsSecondKind.tfae_star_commutativity` (`StarCentrality.lean`).
   - **Single-endomorphism criteria (El Mir–Mamouni–Oukhtite 2020)**:
     `IsPrimeRing.mul_comm_of_forall_map_sub_mem_center`,
     `IsPrimeRing.mul_comm_of_forall_map_add_mem_center`, and
     `IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center` (`Endomorphism.lean`).
2. **Lemma 2.4 (`Lemma0.lean`)**:
   `lemma0` (and structural refinements `lemma0_condA1_structural`–`lemma0_condA4_structural`)
   proves that under any of $(A_1)$–$(A_4)$, either $R$ is commutative or both $g_1$ and $g_2$
   preserve $Z(R)$ (generalized without requiring $g_1 \neq \mathrm{id}$ or
   $g_2 \neq \mathrm{id}$).
3. **Lemma 2.5 and Theorem 2.6 (`Theorem3.lean`)**:
   `lem1_condA1`, `lem1_condA3`, `lem1`, `thm3_condA1`, `thm3_condA3`, and `thm3` prove that a
   $2$-torsion-free prime $\ast$-ring of the second kind is commutative under $(A_1)$ whenever
   $g_1 \neq \mathrm{id}_R \lor g_2 \neq \mathrm{id}_R$, and unconditionally under $(A_3)$.
4. **Lemma 2.7, the Section 2 $(A_4)$ Question, and Theorem 2.8 (`Theorem4.lean` & `Errata.lean`)**:
   - **Condition $(A_4)$ (Lemma 2.7 $(A_4)$ branch & Section 2 $(A_4)$ question)**:
     `lem2_condA4` proves the $(A_4)$ branch of Lemma 2.7, and `thm4_condA4`
     removes the central self-adjoint fixed-point hypothesis to answer the compiled Section 2
     $(A_4)$ question unconditionally (even without $g_i \neq \mathrm{id}_R$).
   - **Condition $(A_2)$ (Lemma 2.7 $(A_2)$ branch & Theorem 2.8 — statement discrepancy, dichotomy, and repair)**:
     in compiled `Sandhu,_Gudwani_and_Hamdoui.tex`, Theorem 2.8 states condition
     $(A_2)$. As documented in `## Formalization Notes` and proved in `Errata.lean` (`counterexample_lem2_condA2`,
     `not_lem2_condA2_statement`, `not_thm4_condA2_statement`), the $(A_2)$ assertions of Lemma 2.7
     and Theorem 2.8 do not hold without an additional hypothesis: on $R = M_2(\mathbb{C})$ with
     conjugate transposition $A^\ast = A^{\mathsf{H}}$ and $g_1 = g_2 = g$ given by
     $g(A) = J \overline{A} J^{-1}$ ($J = \begin{psmallmatrix} 0 & 1 \\ -1 & 0 \end{psmallmatrix}$),
     all hypotheses hold while $M_2(\mathbb{C})$ is noncommutative. `Theorem4.lean` proves both
     exact structural dichotomies (`lem2_condA2_dichotomy`, `thm4_condA2_dichotomy`)—showing that
     any noncommutative example must satisfy $g_1(x) + x^\ast \in Z(R)$,
     $g_2(x) + x^\ast \in Z(R)$, $g_1|_{H(R)\cap Z(R)} = g_2|_{H(R)\cap Z(R)} = \mathrm{id}$, and
     $g_1|_{S(R)\cap Z(R)} = g_2|_{S(R)\cap Z(R)} = -\mathrm{id}$—and the repaired commutativity
     theorems (`lem2_condA2_repaired`, `thm4_condA2_repaired`) when some central skew-adjoint $k$
     satisfies $g_1(k) \neq -k \lor g_2(k) \neq -k$.
5. **Examples & Joint Non-Vacuity (`Examples.lean`)**:
   - **Example 2.9 (`example5_1`)**: $M_2(\mathbb{Q})$ (`SymplecticMat2 ℚ`)
     with symplectic involution $\begin{psmallmatrix} a & b \\ c & d \end{psmallmatrix}^\ast =
     \begin{psmallmatrix} d & -b \\ -c & a \end{psmallmatrix}$ of the first kind and
     $g_1 = g_2 = \mathrm{diag}(1,-1)(\cdot)\mathrm{diag}(1,-1)$ satisfies $(A_1)$–$(A_4)$ while
     remaining noncommutative.
   - **Example 2.10 (`example5_2`)**: the semiprime non-prime product
     $M_2(\mathbb{Q}) \times \mathbb{C}$ (`SymplecticMat2 ℚ × ℂ`) with second-kind involution
     $(X, u)^\dagger = (X^\ast, \bar{u})$ and zero endomorphisms $g_1 = g_2 = 0$ satisfies
     $(A_1)$–$(A_4)$ while remaining noncommutative.
   - **Joint intended-domain witnesses**: `complex_conj_joint_witness` (on $\mathbb{C}$) and
     `poly_complex_shift_joint_witness` (on $\mathbb{C}[X]$ with shift endomorphism
     $p(X) \mapsto p(X + 1)$, inhabiting all hypotheses of `thm4_condA2_repaired` simultaneously).

## File Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_06576.lean` | Umbrella module re-exporting all formalization leaves |
| `Papers/arxiv_2601_06576/Defs.lean` | Central $\ast$-identities `CondA1`–`CondA4`, polarizations, and scaling API |
| `Papers/arxiv_2601_06576/Lemma0.lean` | Center preservation and structural dichotomies (Lemma 2.4) |
| `Papers/arxiv_2601_06576/Theorem3.lean` | Commutativity under $(A_1)$ and $(A_3)$ (Lemma 2.5, Theorem 2.6) |
| `Papers/arxiv_2601_06576/Theorem4.lean` | Commutativity under $(A_4)$ (Lemma 2.7 & Section 2 $(A_4)$ corollary) and sharp dichotomies / repairs for $(A_2)$ (Lemma 2.7, Theorem 2.8) |
| `Papers/arxiv_2601_06576/Examples.lean` | Examples 2.9–2.10 (symplectic $M_2(\mathbb{Q})$, semiprime product) and joint witnesses |
| `Papers/arxiv_2601_06576/Errata.lean` | Counterexample on $M_2(\mathbb{C})$ refuting $(A_2)$ in Lemma 2.7 and Theorem 2.8 as stated |

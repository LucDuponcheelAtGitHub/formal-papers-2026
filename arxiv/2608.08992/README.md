# Free Nearrings (`arXiv:2608.08992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan Veldsman, *Free nearrings* (`arXiv:2608.08992v1`), constructing free
right nearrings, free unital right nearrings, binary free products (coproducts) of right nearrings,
and universal unital extensions in the variety of all (not necessarily zero-symmetric, not
necessarily additively abelian) right nearrings.

## Formalization Notes

The notes below record statement and construction discrepancies encountered while formalizing
Stefan Veldsman, *Free nearrings* (`arXiv:2608.08992v1`, compiled source
`Free_nearrings.tex`). Each item arises when adapting Meldrum's
inductive construction for zero-symmetric left nearrings to general (not necessarily
zero-symmetric) right nearrings; in every case the underlying main theorem of the paper holds once
the corresponding congruence or domain restriction is made explicit, and both a compiling
counterexample to the unamended intermediate step and a complete proof of the repaired construction
are included in the Lean modules.

---

### 1. Constant Elements $R_0$ in $D_n$ and Left Multiplication on $F(X)$ (`arXiv:2608.08992v1`, §2.2 lines 151 & 168, §2.4 Step 1(c) line 270, §2.7 Step 1(a)(ii) line 382, and §2 Example lines 559–560)

- **Compiled source statement**:
  In §2.2 (`Free_nearrings.tex`, lines 151 and 168), the inductive generator sets are defined as
  $D_0 = R \cdot C_0$ and $D_n = R \cdot C_n$ for all $r \in R$ and $c \in C_n$, with
  $B_{n+1} = B_n * Fg(D_n)$. In §2.4 Step 1 (`Free_nearrings.tex`, lines 264–276), $0 b := 0$ is
  set in (a), and for any $a \in R \setminus \{0\}$ and $c \in C_n$, Step 1(c) defines $a c:=
  a \cdot c \in D_n$, which §2.7 Step 1(a)(ii) (`Free_nearrings.tex`, line 382) uses to assert
  $a(b c) = (a b) c$ for all $a, b \in R$ and $c \in C_t$. Similarly, the Section 2 Example
  (`Free_nearrings.tex`, lines 559–560) sets $D_n = (R \setminus \{1\}) \cdot C_n$.
- **Note**:
  As observed in §1 (`Free_nearrings.tex`, line 84), in every right nearring $N$ both $0_N$ and
  every element $w 0_N$ are left zeros: $(w \cdot 0_N) \cdot y = w \cdot (0_N \cdot y) = w \cdot 0_N$.
  1. Allowing $r = 0_R$ in $D_0 = R \cdot C_0$ introduces a nonzero free generator
     $0_R \cdot c \in D_0 \subseteq B_1 \setminus B_0$, whereas $0 \cdot c = 0$ in any nearring.
  2. Even excluding $0_R$, for any nonempty set $X$, $x \in X$, and $c = x + x \in C_0$, taking
     $a = x \in R_w$ and $b = 0_R \in R$ gives $a(b c) = x(0_R c) = x 0_R \in R_0 \subseteq B_0$
     by Step 1(a)–(b), whereas $a b = x 0_R \in R_0 \setminus \{0_R\}$ gives $(a b) c =
     (x 0_R) \cdot c \in D_0 \subseteq B_1 \setminus B_0$ by Step 1(c). Because $B_0$ and $D_0$
     are disjoint in $B_1 = B_0 * Fg(D_0)$, $(a b) c \neq a(b c)$. The same phenomenon occurs in
     the unital example because $0_R$ and $w 0_R$ belong to $R \setminus \{1\}$.
- **Compiling counterexamples**:
  - `FreeNearring.unamended_zero_generator_ne_zero` and
    `FreeNearring.unamended_const_assoc_counterexample` (`Papers/arxiv_2608_08992/FreeNearring.lean`,
    valid for every `[Nonempty X]`).
  - `FreeUnitalNearring.unamendedUnitalD0_zero_factor_discrepancy` and
    `FreeUnitalNearring.unamendedUnitalD0_wordZero_assoc_discrepancy`
    (`Papers/arxiv_2608_08992/FreeUnitalNearring.lean`).
- **Formalization**:
  Restrict the left factor of $D_n$ to active words $R_w = R \setminus R_0$ (and
  $R_w = R \setminus (R_0 \cup \{1_R\})$ in the unital example), so $D_n = R_w \times C_n$, and
  define $u \cdot b = u$ for every left-zero element $u \in R_0$ and all $b \in F(X)$. With this
  refinement, Meldrum's tower construction and every step of §§2.2–2.8 and the Section 2 Example
  hold in full (`FreeNearring.instNearring`, `FreeNearring.liftEquiv`,
  `FreeUnitalNearring.instUnitalNearring`, `FreeUnitalNearring.liftEquiv`).

---

### 2. Constant Absorption and Rightward Zero Cascade in the Semigroup Coproduct (`arXiv:2608.08992v1`, §3 lines 581–594 and §3 Example lines 788–843)

- **Compiled source statement**:
  In §3 (`Free_nearrings.tex`, lines 581–594), the coproduct $(R, \cdot, 0_R)$ of $(A, \cdot, 0_A)$
  and $(B, \cdot, 0_B)$ in the category of semigroups with left zero is described as the set of
  words $x_1 \dots x_n$ over $A \cup B$ reduced under (i) multiplying adjacent letters from the
  same nearring and (ii) if $x_i \in \{0_A, 0_B\}$, replacing $x_1 \dots x_n$ with
  $x_1 \dots x_{i-1} 0_A$ (and in the unital example, lines 819–825, (iii) deleting $1_{\mathbb{Z}}$
  adjacent to another letter).
- **Note**:
  Two additional reductions occur in the categorical coproduct of semigroups with left zero:
  1. *Nonzero constant absorption*: if $A$ has a nonzero constant element $a \in A_c \setminus
     \{0_A\}$ (for example $A = L(\mathbb{Z}/2\mathbb{Z})$) and $b \in B \setminus \{0_B\}$ (for
     example $B = \mathbb{Z}/2\mathbb{Z}$), then $[a, b]$ and $[a]$ are distinct words with no
     redex under (i)–(ii), yet any morphisms $f_A, f_B$ into a semigroup with left zero $S$ satisfy
     $f_A(a) f_B(b) = (f_A(a) 0_S) f_B(b) = f_A(a)(0_S f_B(b)) = f_A(a) 0_S = f_A(a)$.
  2. *Zero cascade across alternating factors*: even for zero-symmetric rings $A = \mathbb{Z}$ and
     $B = \mathbb{Z}$, the three-letter word $[2_A, 3_B, 0_A]$ is irreducible under (i)–(ii) (and
     (i)–(iii) in the unital example) because $3_B \in B$ and $0_A \in A$ lie in different
     summands, whereas $0_A = 0_R = 0_B$ forces $(2_A \cdot 3_B) \cdot 0_R = 2_A \cdot (3_B \cdot
     0_B) = 2_A \cdot 0_A = 0_R$.
- **Compiling counterexamples**:
  - `unamendedCoprod_constant_absorption_discrepancy`,
    `unamendedCoprod_zero_cascade_discrepancy`, and
    `unamendedUnital_zero_cascade_discrepancy`
    (`Papers/arxiv_2608_08992/SemigroupLeftZeroCoprod.lean`).
- **Formalization**:
  In the explicit normal form for $(R, \cdot, 0_R)$, reduced elements consist of $0_R$ (and $1_R$
  in the unital example) together with nonempty alternating words over $(A \setminus \{0_A\}) \sqcup
  (B \setminus \{0_B\})$ (respectively $(A \setminus \{0_A\}) \sqcup (\mathbb{Z} \setminus
  \{0, 1\})$) in which every non-final letter $x_i$ satisfies $x_i \cdot 0 \neq x_i$, with right
  multiplication by $0_R$ cascading across zero-symmetric letters from the right
  (`SemigroupLeftZeroCoprod`, `SemigroupLeftZeroCoprod.liftEquiv`, `UnitalSemigroupLeftZeroIntExt`,
  `UnitalSemigroupLeftZeroIntExt.liftEquiv`).

---

### 3. Overlap of $R$ and $R^-$ and Right-Distributivity Relations in $F(R)$ (`arXiv:2608.08992v1`, §3 lines 615–652)

- **Compiled source statement**:
  In §3 (`Free_nearrings.tex`, lines 615–652), $-w$ is defined as the additive inverse in $A$ (or
  $B$) for $w \in A \setminus \{0_R\}$ (or $B \setminus \{0_R\}$) and as a formal symbol for
  $w \in R \setminus (A \cup B)$, setting $R^- := \{-w \mid w \in R \setminus \{0_R\}\}$, and
  applying the Section 2 tower steps verbatim with $B_0 = Fg(R, +)$ and
  $B_{n+1} = B_n * Fg(D_n)$ to form $F(R)$.
- **Note**:
  1. When $A$ has an element $a \neq 0_A$ with $-a \neq a$ (for instance $a = 1$ in
     $A = \mathbb{Z}/3\mathbb{Z}$, where $-1 = 2 \in A \setminus \{0\}$), $-a$ belongs
     simultaneously to $R \setminus \{0_R\}$ and to $R^-$. Applying §2.4 Step 1(c) to $-a \in R$
     and $c \in C_0$ yields the positive free generator $(-a) \cdot c \in D_0$, whereas §2.4 Step 2
     yields the inverse $-(a \cdot c) \in D_0^-$ in the free group $Fg(D_0)$.
  2. Unlike Section 2 (where $X$ has no pre-existing addition), $A$ and $B$ carry nontrivial group
     addition on the left of products. In the unquotiented group $B_0 = Fg(R, +)$ for $A = B =
     \mathbb{Z}$, the mixed words $[1_A, 3_B]$ and $[2_A, 3_B]$ lie in $R \setminus (A \cup B)$ as
     independent free generators, so $(1_A + 1_A) \cdot 3_B = [2_A, 3_B] \neq [1_A, 3_B] +
     [1_A, 3_B]$ in $B_0$; similarly, for $c \in C_0$, $(1_A + 1_A) \cdot c = 2_A \cdot c \neq
     1_A \cdot c + 1_A \cdot c$ in $B_1 = B_0 * Fg(D_0)$.
- **Compiling counterexamples**:
  - `NearringCoprod.unamended_neg_overlap_zmod3`,
    `NearringCoprod.unamended_right_distrib_B0_int`, and
    `NearringCoprod.unamended_right_distrib_B1_int`
    (`Papers/arxiv_2608_08992/FreeProduct.lean`).
- **Formalization**:
  Quotient the Meldrum free nearring `FreeNearring (SemigroupLeftZeroCoprod A B)` by the nearring
  congruence generated by multiplication in $R = \mathrm{SemigroupLeftZeroCoprod}\;A\;B$ and the
  additions of $A$ and $B$ (`NearringCoprod`). All main claims of §3 — the right nearring
  structure, the injectivity and $\{0\}$-disjointness of $\iota_A$ and $\iota_B$, and the universal
  property of the coproduct — hold unconditionally (`NearringCoprod.instNearring`,
  `NearringCoprod.inl_injective`, `NearringCoprod.inr_injective`, `NearringCoprod.liftEquiv`).

---

### 4. Right-Distributivity Relations in the Unital Extension $A *_{\{1\}} \mathbb{Z}$ (`arXiv:2608.08992v1`, §3 Example lines 845–854)

- **Compiled source statement**:
  In the concluding example of §3 (`Free_nearrings.tex`, lines 845–854), $F(R)$ is formed from the
  amalgamated semigroup with left zero and identity $R$ over $A \cup \mathbb{Z}$ by replacing
  $D_n = R \cdot C_n$ with $D_n := (R \setminus \{1\}) \cdot C_n$, taking $B_{n+1} = B_n *
  Fg(D_n)$, and using $1 = 1_{\mathbb{Z}}$ as multiplicative identity.
- **Note**:
  For any nontrivial right nearring $A$ and $a \in A \setminus \{0\}$, the element
  $c = a + 1_{\mathbb{Z}}$ lies in $C_0 = B_0 \setminus R$. Because $2_{\mathbb{Z}} = 1_{\mathbb{Z}}
  + 1_{\mathbb{Z}} \in R \setminus \{1\}$, the unquotiented free-group step $B_1 = B_0 * Fg(D_0)$
  makes $(1_{\mathbb{Z}} + 1_{\mathbb{Z}}) \cdot c = 2_{\mathbb{Z}} \cdot c$ a free generator in
  $D_0 \subseteq B_1 \setminus B_0$, whereas $1_{\mathbb{Z}} \cdot c + 1_{\mathbb{Z}} \cdot c =
  c + c \in B_0$, violating right distributivity.
- **Compiling counterexample**:
  - `UnitalNearringIntExt.unamendedExtB1_rightDistrib_discrepancy`
    (`Papers/arxiv_2608_08992/UnitalExtension.lean`).
- **Formalization**:
  Quotient `FreeUnitalNearring (UnitalSemigroupLeftZeroIntExt A)` by the nearring congruence
  generated by the monoid-with-left-zero structure of `UnitalSemigroupLeftZeroIntExt A` and the
  additions of $A$ and $\mathbb{Z}$ (`UnitalNearringIntExt`). Every theorem claimed in the
  concluding example — unital nearring structure, universal property, unconditional injective
  subnearring embedding $A \hookrightarrow U(A)$ (proved via Cayley's embedding into
  $M(A \times \mathbb{Z})$), and the fact that $A$ need not be an ideal in $U(A)$ — holds in full
  generality (`UnitalNearringIntExt.instUnitalNearring`, `UnitalNearringIntExt.liftEquiv`,
  `UnitalNearringIntExt.inl_injective`, `UnitalNearringIntExt.equivEmbeddedSubnearring`,
  `UnitalNearringIntExt.not_isIdeal_range_inl_int`).

## Source & Attribution

- **Title**: Free nearrings
- **Author**: Stefan Veldsman (Nelson Mandela University, South Africa; La Trobe University,
  Australia)
- **Source**: [https://arxiv.org/abs/2608.08992v1](https://arxiv.org/abs/2608.08992v1)
  (`arXiv:2608.08992v1`, submitted 2026-08-10; `math.RA`, MSC 16Y30)
- **Public-Domain Dedication / Copyright Status**: Dedicated to the public domain by the author(s)
  under the CC0 1.0 Universal Public Domain Dedication (no separate copyright notice supplied in
  the compiled LaTeX source).
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication —
  [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/)
  (full legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or representations
  of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_08992.lean` and
  `Papers/arxiv_2608_08992/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the preprint `arXiv:2608.08992v1`. No endorsement by or
  affiliation with the original author is implied.

## Scope

- **Coverage**: Every section, construction, universal property, structural claim, and example in
  the compiled preprint `Free_nearrings.tex` (Sections 1–3, lines
  63–855) is formalized on genuine algebraic carriers (`Nearring`, `UnitalNearring`,
  `FreeSemigroup`, `FreeAddGroup`, `AddMonoid.Coprod`, `DirectLimit`, `RingCon`). All paper-specific
  Lean declarations are placed inside `namespace Papers.arxiv_2608_08992` (written relative to
  `Papers.arxiv_2608_08992` in the tables and notes above). Where intermediate word-reduction or
  free-group steps in `arXiv:2608.08992v1` require constant-element or right-distributivity
  refinements when passing from zero-symmetric left nearrings to general right nearrings, both
  compiling counterexamples to the unamended intermediate steps and full proofs of the repaired
  constructions are provided (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section (`Free_nearrings.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction: right nearrings, $M(G)$, $N = N_0 + N_c$, left-zero elements $a 0_N$ (lines 63–96) | `PaperLib/Algebra/Nearring/{Basic,Hom,Decomposition}.lean` | `Nearring`, `NearringHom`, `Subnearring`, `UnitalNearring`, `Nearring.IsZeroSymmetric`, `Nearring.zeroSymmetricSubnearring`, `Nearring.constantSubnearring`, `Nearring.zeroSymmetric_add_constant_eq_univ`, `Nearring.existsUnique_mem_zeroSymmetric_and_constant`, `Nearring.Transf`, `Nearring.cayleyEmbedding`, `Nearring.cayleyEmbedding_injective` |
| §2.1 Free semigroup with left zero $R = R_w \cup R_0$ (lines 107–135) & §2 Example $R = R_w \cup R_0 \cup \{1_R\}$ (lines 519–555) | `Papers/arxiv_2608_08992/SemigroupLeftZero.lean` | `SemigroupWithLeftZero`, `SemigroupWithLeftZeroHom`, `FreeSemigroupLeftZero`, `FreeSemigroupLeftZero.liftEquiv`, `MonoidWithLeftZero`, `MonoidWithLeftZeroHom`, `FreeMonoidLeftZero`, `FreeMonoidLeftZero.liftEquiv` |
| §§2.2–2.8 Meldrum inductive tower $A_n, B_n, C_n, D_n$, $F(X) = \bigcup_{n=0}^\infty B_n$, Laxton–Lockheart associativity, universal property & non-unitality (lines 138–515) | `Papers/arxiv_2608_08992/FreeNearring.lean`, `PaperLib/Algebra/Nearring/Hom.lean` | `Nearring.ofMulAssocOnAddGenerators`, `FreeNearring.levelB`, `FreeNearring.levelC`, `FreeNearring.levelD`, `FreeNearring`, `FreeNearring.instNearring`, `FreeNearring.of_injective`, `FreeNearring.lift`, `FreeNearring.liftEquiv`, `FreeNearring.not_exists_mul_identity` |
| §2 Example: Meldrum inductive tower for the free unital right nearring $F_1(X)$ (lines 557–561) | `Papers/arxiv_2608_08992/FreeUnitalNearring.lean` | `FreeUnitalNearring.levelB`, `FreeUnitalNearring`, `FreeUnitalNearring.instUnitalNearring`, `FreeUnitalNearring.of_injective`, `FreeUnitalNearring.lift`, `FreeUnitalNearring.liftEquiv` |
| §3 Semigroup coproducts with left zero & amalgamated identity $1_{\mathbb{Z}}$ (lines 578–594, 765–843) | `Papers/arxiv_2608_08992/SemigroupLeftZeroCoprod.lean` | `SemigroupLeftZeroCoprod`, `SemigroupLeftZeroCoprod.inl_injective`, `SemigroupLeftZeroCoprod.inr_injective`, `SemigroupLeftZeroCoprod.liftEquiv`, `UnitalSemigroupLeftZeroIntExt`, `UnitalSemigroupLeftZeroIntExt.inl_injective`, `UnitalSemigroupLeftZeroIntExt.inr_injective`, `UnitalSemigroupLeftZeroIntExt.liftEquiv` |
| §3 Free product (coproduct) of two right nearrings $A$ and $B$ (lines 565–706) | `Papers/arxiv_2608_08992/FreeProduct.lean` | `NearringCoprod`, `NearringCoprod.instNearring`, `NearringCoprod.inl_injective`, `NearringCoprod.inr_injective`, `NearringCoprod.range_inl_inter_range_inr`, `NearringCoprod.lift`, `NearringCoprod.liftEquiv`, `NearringCoprod.intended_domain_benchmark_perm3` |
| §3 Example: universal unital extension $A *_{\{1\}} \mathbb{Z}$, subnearring embedding & non-ideal witness (lines 709–855) | `Papers/arxiv_2608_08992/UnitalExtension.lean` | `UnitalNearringIntExt`, `UnitalNearringIntExt.instUnitalNearring`, `UnitalNearringIntExt.liftEquiv`, `UnitalNearringIntExt.inl_injective`, `UnitalNearringIntExt.equivEmbeddedSubnearring`, `UnitalNearringIntExt.inr_injective`, `UnitalNearringIntExt.not_isRightNSubgroup_range_inl_int`, `UnitalNearringIntExt.not_isIdeal_range_inl_int` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Algebra.Nearring Papers.arxiv_2608_08992
lake exe runLinter --no-build PaperLib.Algebra.Nearring Papers.arxiv_2608_08992
lake exe axioms --module Papers.arxiv_2608_08992
```

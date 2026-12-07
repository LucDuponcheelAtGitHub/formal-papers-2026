# Group Maps on Initial Intervals (`arXiv:2610.12087v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization of John M. Campbell's
resolution of the 1990 Forcade–Pollington conjecture on group maps over initial integer intervals,
verified under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound` only, with
no external megatheorems or unproved hypotheses).

## Source & Attribution

- **Title**: *Group maps on initial intervals*
- **Author**: John M. Campbell (Department of Mathematics and Statistics, Dalhousie University)
- **Source**: https://arxiv.org/abs/2610.12087v1 (`arXiv:2610.12087v1`, 2026-10-08)
- **Copyright**: Copyright © 2026 John M. Campbell, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work is provided
  as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_12087.lean` and
  `Papers/arxiv_2610_12087/*.lean`) together with `README.md` constitute an
  AI-generated formalization in Lean 4 adapted from the source preprint `arXiv:2610.12087v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original author.

## Mathematical Scope

Let $k$ be a positive integer and let $G$ be a multiplicative group of size $k$. Following Forcade
and Pollington (1990) and Guy (1989), an injective function
$\varphi \colon \{1, 2, \dots, k\} \to G$ is a *group map* if $\varphi(ab) = \varphi(a)\varphi(b)$
whenever $a, b, ab \in \{1, 2, \dots, k\}$. Forcade and Pollington conjectured in 1990 that any
such codomain group $G$ is necessarily abelian.

Every definition, lemma, and theorem of `arXiv:2610.12087v1` is formalized unconditionally:

1. **Local identities, generated abelian subgroup, and small orders ($1 \le k < 20$)**:
   - $\varphi(1) = 1$, bijectivity of $\varphi$ when $|G| = k$, and local commutativity
     $\varphi(a)\varphi(b) = \varphi(b)\varphi(a) = \varphi(ab)$ whenever $ab \le k$ (Lemma 1).
   - Existence and uniqueness of the positive integer $t$ satisfying $t(t - 1) \le k < t(t + 1)$,
     together with the closed form $t = \lfloor (1 + \sqrt{1 + 4k}) / 2 \rfloor$.
   - Commutativity of the generated subgroup
     $H = \langle \varphi(1), \varphi(2), \dots, \varphi(t) \rangle \le G$ (Lemma 2).
   - Where the source text deduces $1 \le k < 20$ in Theorem 2 by citing Hickerson's bound
     $|G| > 9696$, `GroupMap.lean` proves $1 \le k < 20$ directly under standard Lean axioms:
     for every $k \ge 2$, the centralizer of $\varphi(2)$ contains the $\lfloor k / 2 \rfloor + 1$
     distinct elements $\{\varphi(1), \dots, \varphi(\lfloor k / 2 \rfloor),
     \varphi(2\lfloor k / 2 \rfloor)\}$ and therefore equals $G$, placing all powers
     $\varphi(2^j)$ ($2^j \le k$) in $Z(G)$ and forcing $[G : Z(G)] \le 3$ for every $k \le 19$.
2. **Triangular lower bound on coprime pairs in $\{1, \dots, t\} \times \{1, \dots, t - 1\}$**:
   - Construction and injectivity of $F_t \colon \Delta_t \to \mathbb{Z}^2$ via Euclidean division
     recovery of $\delta = \gcd(x, y)$ and $r = x / \delta$, characterization of the fiber where
     the first coordinate equals $t$, construction and injectivity of the piecewise map
     $\Psi_t \colon \Delta_t \to \mathcal{R}_t$, and the inequality
     $|\mathcal{R}_t| \ge t(t + 1) / 2$ for all integers $t \ge 5$ (Lemma 4), alongside sharpness
     at $t = 4$ ($|\mathcal{R}_4| = 9 < 10$) and equality at $t = 5$ ($|\mathcal{R}_5| = 15$).
3. **Full resolution of the Forcade–Pollington conjecture**:
   - Injectivity of $\Theta_t \colon \mathcal{R}_t \to H$, $(a, b) \mapsto \varphi(a)\varphi(b)^{-1}$
     (Lemma 3).
   - For $k \ge 20$ ($t \ge 5$), $|H| \ge |\mathcal{R}_t| \ge t(t + 1) / 2 > |G| / 2$, forcing
     $H = G$ by Lagrange's theorem and proving $G$ is abelian (Theorem 1).
   - Combining $k \ge 20$ with $1 \le k < 20$ yields Theorem 2 in full generality for all finite
     groups $G$ of every positive order $k$.
   - Non-vacuity and conclusion-sharpness witnesses: unit groups $(\mathbb{Z}/p\mathbb{Z})^\times$
     for primes $p$ (including $p = 23$, $k = 22 \ge 20$) realize all hypotheses of Theorem 1 and
     Theorem 2, while $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($k = 8$) admits an
     explicit initial-interval group map into a non-cyclic abelian group.

## Section-to-Module Mapping

| Source Section / Item (`GroupMapV83.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (logarithmic sets, group maps, & Remark 1) | `Papers/arxiv_2610_12087/GroupMap.lean` | `Papers.arxiv_2610_12087.IsPartialMul`, `Papers.arxiv_2610_12087.IsGroupMap`, `Papers.arxiv_2610_12087.IsLogarithmic`, `Papers.arxiv_2610_12087.ForcadeLamoreauxPollingtonStatement` |
| Section 2, Lemma 1 & step parameter $t$ | `Papers/arxiv_2610_12087/GroupMap.lean` | `Papers.arxiv_2610_12087.initialInterval`, `Papers.arxiv_2610_12087.IsGroupMap.map_one_and_mul_comm_of_le`, `Papers.arxiv_2610_12087.IsGroupMap.bijective_of_natCard_eq`, `Papers.arxiv_2610_12087.stepParam`, `Papers.arxiv_2610_12087.existsUnique_stepParam`, `Papers.arxiv_2610_12087.stepParam_eq_floor_sqrt` |
| Section 2, Lemma 2 & small orders $1 \le k < 20$ | `Papers/arxiv_2610_12087/GroupMap.lean` | `Papers.arxiv_2610_12087.initialSubgroup`, `Papers.arxiv_2610_12087.IsGroupMap.isMulCommutative_initialSubgroup`, `Papers.arxiv_2610_12087.IsGroupMap.two_mem_center`, `Papers.arxiv_2610_12087.isMulCommutative_of_isGroupMap_of_lt_twenty` |
| Section 2, Lemma 4 (upper triangle $\Delta_t$, shift $F_t$, & injection $\Psi_t$) | `Papers/arxiv_2610_12087/TriangularBound.lean` | `Papers.arxiv_2610_12087.coprimeRect`, `Papers.arxiv_2610_12087.upperTriangle`, `Papers.arxiv_2610_12087.gcdShiftMap`, `Papers.arxiv_2610_12087.gcdShiftMap_injective`, `Papers.arxiv_2610_12087.psiMap`, `Papers.arxiv_2610_12087.psiMap_injective`, `Papers.arxiv_2610_12087.card_coprimeRect_ge` |
| Section 2, Lemma 3 ($\Theta_t$), Theorem 1 ($k \ge 20$), Theorem 2 (full generality) & witnesses | `Papers/arxiv_2610_12087/MainTheorem.lean` | `Papers.arxiv_2610_12087.thetaMap`, `Papers.arxiv_2610_12087.IsGroupMap.thetaMap_injective`, `Papers.arxiv_2610_12087.isMulCommutative_of_isGroupMap_of_twenty_le`, `Papers.arxiv_2610_12087.isMulCommutative_of_isGroupMap_initialInterval`, `Papers.arxiv_2610_12087.isMulCommutative_of_isGroupMap`, `Papers.arxiv_2610_12087.forcadePollingtonConjecture`, `Papers.arxiv_2610_12087.exists_isGroupMap_twenty_two`, `Papers.arxiv_2610_12087.exists_nonCyclic_isGroupMap` |
| Paper umbrella | `Papers/arxiv_2610_12087.lean` | Re-exports `GroupMap`, `TriangularBound`, and `MainTheorem` |

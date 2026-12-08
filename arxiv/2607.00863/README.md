# A Generalized Liouville Theorem via Division (`arXiv:2607.00863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Lee, *"A generalized Liouville theorem via division"*,
`arXiv:2607.00863v1` (2026-07-01).

## Formalization Notes

The notes below record one quantifier-order discrepancy identified while formalizing David Lee,
*"A generalized Liouville theorem via division"*, `arXiv:2607.00863v1` (2026-07-01), under standard
Lean axioms.

---

### 1. Global versus Pointwise-Uniform Flatness Order on $S^{d-1}$ in Theorem 1

#### Source Location
* `main.tex` (`arXiv:2607.00863v1`):
  * Theorem 1 (`\label{thm:main-intro}`, condition (ii),
    lines 223–238) and Remark 2 (lines 240–242).
  * Section 2, Step 4 (lines 414–421).

#### Mathematical Comparison
Theorem 1 considers an admissible symbol $P : \mathbb{R}^d \to \mathbb{C}$ whose zero set is the
unit sphere $\{\xi \in \mathbb{R}^d : P(\xi) = 0\} = S^{d-1}$ and states condition (ii) as:

> *(ii) $P$ vanishes to finite order on $S^{d-1}$: there is a largest integer $N \in \mathbb{N}_0$
> such that*
> $$\lim_{r \to 1} \frac{P(r\omega)}{(r - 1)^N} = 0, \qquad \text{for all } \omega \in S^{d-1}.$$

Interpreted literally (`Papers.arxiv_2607_00863.HasLiteralMaxFlatnessOrder P N`), maximality of $N$
among integers satisfying the universal condition $\forall \omega \in S^{d-1}$ means only that the
$(N + 1)$-st limit fails at *some* direction $\omega_0 \in S^{d-1}$
($\exists \omega_0 \in S^{d-1},\, \partial_r^{N+1} P(\omega_0) \ne 0$). In Section 2, Step 4
(`main.tex:421`), however, the division argument divides by the smooth radial Taylor quotient
$$Q(r, \omega) = \frac{P(r\omega)}{(r - 1)^{N+1}}
  = \frac{1}{N!} \int_0^1 (1 - t)^N \, (\partial_r^{N+1} P)\bigl((1 + t(r - 1))\omega\bigr)\,dt$$
on a full annular neighborhood $\{1 - \varepsilon < |\xi| < 1 + \varepsilon\}$ of $S^{d-1}$, which
requires $Q(1, \omega) = \partial_r^{N+1} P(\omega) / (N + 1)! \ne 0$ at *every* direction
$\omega \in S^{d-1}$ (`Papers.arxiv_2607_00863.HasUniformFlatnessOrder P N`).

When $P$ is non-radial and vanishes to order $1$ (`N = 0`) at one point of $S^{d-1}$ while
vanishing to higher order along another direction $e \in S^{d-1}$, the literal global condition
assigns $N = 0$, yet radial derivatives of $\delta_{-e}$ up to the local vanishing order at $e$
annihilate $P(-\xi)\psi(\xi)$ for all $\psi \in \Psi(\mathbb{R}^d)$ without belonging to
$\mathcal{ML}_0(S^{d-1}) = \mathcal{SL}(S^{d-1})$.

#### Certified Counterexample on Genuine Carriers (`Papers/arxiv_2607_00863/Errata.lean`)
For every dimension $d \ge 1$ (`[NeZero d]`) and unit vector $e = e_1 \in S^{d-1} \subset \mathbb{R}^d$
(and more generally on any nontrivial finite-dimensional real inner product space $E$), consider the
smooth polynomial symbol
$$P_e(\xi) = (\|\xi\|^2 - 1)\bigl((\|\xi\|^2 - 1)^2 + \|\xi - e\|^2\bigr)$$
(`Papers.arxiv_2607_00863.anisotropicSphereSymbol e`) and the tempered distribution
$$v_e = \mathcal{F}_{\mathrm{phys}}^{-1}(\partial_r \delta_{-e}) \in \mathcal{S}'(\mathbb{R}^d)$$
(`Papers.arxiv_2607_00863.dipoleCounterexampleSol e`). The module `Papers/arxiv_2607_00863/Errata.lean`
certifies under standard Lean axioms that every standing and local assumption of
`arXiv:2607.00863v1` holds:

1. **Admissibility (`Definition 2`)**: $P_e$ has temperate growth and belongs to Kurokawa's class
   of admissible symbols (`Papers.arxiv_2607_00863.isAdmissibleSymbol_anisotropicSphereSymbol`).
2. **Exact unit-sphere zero set (`Theorem 1(i)`)**: $\{\xi : P_e(\xi) = 0\} = S^{d-1}$
   (`Papers.arxiv_2607_00863.hasSphereZeroSet_anisotropicSphereSymbol`).
3. **Literal flatness order $N = 0$ (`Theorem 1(ii)`)**: $\lim_{r \to 1} P_e(r\omega) = 0$ for all
   $\omega \in S^{d-1}$, while along $-e \in S^{d-1}$ one has
   $\lim_{r \to 1} P_e(-r e) / (r - 1) = 8 \ne 0$, so $N = 0$ is the largest integer in
   $\mathbb{N}_0$ satisfying `\eqref{eqn:flatness_condition}`
   (`Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_anisotropicSphereSymbol`). Along $+e$, by
   contrast, $P_e(r e) = (r - 1)^3 (r + 1)((r + 1)^2 + 1)$, so $Q(1, e) = 0$
   (`Papers.arxiv_2607_00863.radialSymbolQuotient_zero_anisotropicSphereSymbol_self`).
4. **Canonical Lizorkin solution (`Definition 3`)**: $0 \notin \mathrm{supp}(\widehat{v_e}) = \{-e\}$
   and $P_e(i\nabla)[v_e] = 0$ in $\mathcal{Z}'(\mathbb{R}^d)$
   (`Papers.arxiv_2607_00863.isCanonicalSolution_dipoleCounterexampleSol`).
5. **Failure of $\widehat{v_e} \in \mathcal{ML}_0(S^{d-1})$ and $(1 + \Delta) v_e = 0$**:
   $\widehat{v_e} = \partial_r \delta_{-e} \notin \mathcal{ML}_0(S^{d-1})$ and
   $(1 + \Delta) v_e \ne 0$ in $\mathcal{S}'(\mathbb{R}^d)$
   (`Papers.arxiv_2607_00863.not_isMultiLayer_zero_fourierPhysCLM_dipoleCounterexampleSol`,
   `Papers.arxiv_2607_00863.one_add_laplacian_dipoleCounterexampleSol_ne_zero`, packaged on
   $\mathbb{R}^d$ in `Papers.arxiv_2607_00863.exists_counterexample_literal_flatness_euclidean`).

#### Amended Statement and Radial Equivalence (`Defs.lean` & `DivisionProof.lean`)
* **Pointwise-uniform flatness order (`Papers.arxiv_2607_00863.HasUniformFlatnessOrder P N`)**:
  requiring $N$ to be the greatest integer in $\mathbb{N}_0$ such that
  $\lim_{r \to 1} P(r\omega) / (r - 1)^N = 0$ at *each* direction $\omega \in S^{d-1}$ (equivalently
  $\partial_r^j P|_{S^{d-1}} = 0$ for all $j \le N$ and $\partial_r^{N+1} P(\omega) \ne 0$ for all
  $\omega \in S^{d-1}$, `Papers.arxiv_2607_00863.hasUniformFlatnessOrder_iff_iterate_radialDeriv`)
  restores Step 4's annular non-vanishing of $Q$ and yields the full classification of Theorem 1
  and Remark 2 in all dimensions $d \ge 1$ (`Papers.arxiv_2607_00863.isCanonicalSolution_iff_isMultiLayer`,
  `Papers.arxiv_2607_00863.isLizorkinSolution_iff_existsUnique_isMultiLayer`,
  `Papers.arxiv_2607_00863.isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero`).
* **Forward implication and radial symbols**: the sufficiency direction
  $\widehat{u} \in \mathcal{ML}_N(S^{d-1}) \implies P(i\nabla) u = 0$ holds assuming only
  $\lim_{r \to 1} P(r\omega) / (r - 1)^N = 0$ for all $\omega \in S^{d-1}$
  (`Papers.arxiv_2607_00863.isCanonicalSolution_of_isMultiLayer`), and for every radial symbol
  $P(r\omega) = \Phi(r)$ ($r > 0$, $\omega \in S^{d-1}$) — including all concrete examples in the
  paper — `HasLiteralMaxFlatnessOrder P N` and `HasUniformFlatnessOrder P N` coincide
  (`Papers.arxiv_2607_00863.hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial`,
  `Papers.arxiv_2607_00863.isCanonicalSolution_iff_isMultiLayer_of_radial`).

## Source & Attribution

* **Title**: *A generalized Liouville theorem via division*
* **Author**: David Lee (School of Mathematical and Physical Sciences, University of Technology
  Sydney)
* **Copyright**: Copyright © 2026 David Lee, retained under the Creative Commons Attribution 4.0
  International License.
* **Source**: https://arxiv.org/abs/2607.00863 (formalized version: `arXiv:2607.00863v1`,
  2026-07-01)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 of the `CC BY 4.0` license
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_00863/` (exported
  via `Papers/arxiv_2607_00863.lean`), together with `README.md`, are an
  AI-generated formalization adapted from `arXiv:2607.00863v1` that translates and formalizes the
  preprint's mathematical definitions, theorems, examples, and proofs in Lean 4 (with one
  quantifier-order refinement documented in `## Formalization Notes`). No endorsement by or affiliation with the
  original author is implied.

## Mathematical Scope & Verification Status

Every definition, proof step, main theorem, remark, and concrete nonlocal operator family in
Sections 1–2 of `arXiv:2607.00863v1` is formalized **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero
imported megatheorems, and zero unproven conjecture assumptions:

* **Spaces and operators (`Section 1.1–1.2`)**: physics-normalized Fourier transforms
  $\mathcal{F}_{\mathrm{phys}}, \mathcal{F}_{\mathrm{phys}}^{-1}$ on $\mathcal{S}(E)$ and
  $\mathcal{S}'(E)$, the Lizorkin test space $\mathcal{Z}(E)$ and dual $\mathcal{Z}'(E)$, the
  origin-flat Fourier space $\Psi(E)$ and dual $\Psi'(E)$, quotient surjectivity and polynomial
  annihilation $\mathcal{Z}'(E) \cong \mathcal{S}'(E)/\mathcal{P}(E)$, Kurokawa's class of
  admissible symbols $\mathcal{A}(E)$ (`[Kur02, Lemma 2.4]`) and pseudodifferential operators
  $P(-i\nabla)$ on $\mathcal{Z}(E)$ and $P(i\nabla)$ on $\mathcal{Z}'(E)$, single-layer
  distributions $\mathcal{SL}(S^{d-1})$, distributional radial derivatives $\partial_r$ and polar
  transposes $\partial_r^*$, and the multi-layer filtration $\mathcal{ML}_N(S^{d-1})$.
* **Main classification theorem and 5-step division proof (`Section 1.2–1.3`, `Section 2`)**:
  for every admissible symbol $P$ with zero set $S^{d-1}$ and pointwise-uniform radial flatness
  order $N \in \mathbb{N}_0$ on $S^{d-1}$ (`Papers.arxiv_2607_00863.HasUniformFlatnessOrder P N`):
  1. A tempered distribution $v \in \mathcal{S}'(E)$ with $0 \notin \mathrm{supp}(\hat{v})$ solves
     $P(i\nabla)[v] = 0$ in $\mathcal{Z}'(E)$ if and only if $\hat{v} \in \mathcal{ML}_N(S^{d-1})$
     (`Papers.arxiv_2607_00863.isCanonicalSolution_iff_isMultiLayer`), and equivalently if and only if
     $(1 + \Delta)^{N+1} v = 0$ in $\mathcal{S}'(E)$ (`Remark 2`,
     `Papers.arxiv_2607_00863.isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero`).
  2. Intrinsically on $\mathcal{Z}'(E)$ (without imposing an external support hypothesis on
     $u \in \mathcal{Z}'(E)$), $P(i\nabla) u = 0$ holds if and only if $u$ is the Lizorkin
     restriction of $\mathcal{F}_{\mathrm{phys}}^{-1} T$ for a unique
     $T \in \mathcal{ML}_N(S^{d-1})$
     (`Papers.arxiv_2607_00863.isLizorkinSolution_iff_existsUnique_isMultiLayer`).
  3. All intermediate steps of the paper are proved explicitly: frequency support localization to
     $S^{d-1}$ (`Step 1`), vanishing of radial derivatives $\partial_r^j P|_{S^{d-1}} = 0$ for
     $0 \le j \le N$ (`Step 2`), vanishing of $(\partial_r^*)^k(P\psi)|_{S^{d-1}}$ and sufficiency
     of $\mathcal{ML}_N(S^{d-1})$ (`Step 3`), spherical-coordinate projection
     $\hat{u}_{\mathrm{Sph}}^\tau \in \mathcal{D}'((0, \infty))$ supported at $\{1\}$ with point
     expansion coefficients $c_k \in \mathcal{D}'(S^{d-1})$ (`\eqref{eqn:spherical_coordinates}`–`\eqref{eqn:point_structure}`),
     smooth radial Taylor factorization $P(\xi) = (\|\xi\| - 1)^{N+1} Q(\xi)$ and radial jet
     determination (`Step 4`), and vanishing of $c_k$ for $k > N$ (`Step 5`).
* **Quantifier-order refinement (`## Formalization Notes`)**: for radial symbols $P(r\omega) = \Phi(r)$, the
  literal global-quantifier condition `\eqref{eqn:flatness_condition}`
  (`Papers.arxiv_2607_00863.HasLiteralMaxFlatnessOrder P N`) and
  `Papers.arxiv_2607_00863.HasUniformFlatnessOrder P N` coincide
  (`Papers.arxiv_2607_00863.isCanonicalSolution_iff_isMultiLayer_of_radial`). For general non-radial
  symbols, `Papers/arxiv_2607_00863/Errata.lean` constructs a smooth polynomial admissible symbol on
  $\mathbb{R}^d$ ($d \ge 1$) with zero set $S^{d-1}$ and literal flatness order $N = 0$ admitting a
  canonical radial-dipole solution outside $\mathcal{ML}_0(S^{d-1})$.
* **Concrete nonlocal operator families (`Section 1`, `Remark 4`)**: fractional power poly-Helmholtz
  operators $(1 - (-\Delta)^\sigma)^m$ ($\sigma > 0$, including the motivating second-order
  equivalence $(1 - (-\Delta)^\sigma)^2 u = 0 \iff (1 + \Delta)^2 u = 0$), higher-order logarithmic
  Laplacians $(\log(-\Delta))^m$, and Bernstein poly-Helmholtz operators $(f(-\Delta) - f(1))^m$ and
  $(f(-\Delta) - 1)^m$ ($f(1) = 1$) for arbitrary non-constant Bernstein functions $f$, together
  with explicit multi-layer solution witnesses separating orders $N$ and $N + 1$.

## Module Structure

* **Reusable distribution and symbol infrastructure (`PaperLib/Analysis/Distribution/`)**:
  * `PaperLib/Analysis/Distribution/Lizorkin.lean`: physics-normalized Fourier transforms,
    Lizorkin space $\mathcal{Z}(E)$ and Fourier-flat space $\Psi(E)$, duals $\mathcal{Z}'(E)$ and
    $\Psi'(E)$, polynomial vanishing, and the logarithmic Laplacian $\log(-\Delta)$.
  * `Papers/arxiv_2607_00863/Prerequisites/Analysis/Distribution/AdmissibleSymbol.lean`: quotient surjectivity and zero-avoiding
    canonical representatives, Kurokawa's admissible symbol class `SchwartzMap.IsAdmissibleSymbol`,
    algebra closure, continuity on $\Psi(E)$, and transpose calculus $P(i\nabla)$ on $\mathcal{Z}'(E)$.
  * `PaperLib/Analysis/Distribution/SphereSingleLayer.lean`,
    `PaperLib/Analysis/Distribution/SphereRadialDeriv.lean`, and
    `PaperLib/Analysis/Distribution/SphereMultiLayer.lean`: spherical test functions
    $\mathcal{D}(S^{d-1})$ and distributions $\mathcal{D}'(S^{d-1})$, single-layer distributions
    $\mathcal{SL}(S^{d-1})$, radial derivatives $\partial_r$ and polar transposes $\partial_r^*$,
    radial Taylor jet extensions, multi-layer distributions $\mathcal{ML}_N(S^{d-1})$, and
    poly-Helmholtz characterization $(1 + \Delta)^{N+1} u = 0$.
* **Paper formalization (`Papers/arxiv_2607_00863/`, umbrella `Papers/arxiv_2607_00863.lean`)**:
  * `Papers/arxiv_2607_00863/Defs.lean`: Lizorkin and canonical solution predicates
    (`IsLizorkinSolution`, `IsCanonicalRepresentative`, `IsCanonicalSolution`), `HasSphereZeroSet`,
    `VanishesToOrderOnSphere`, `HasLiteralMaxFlatnessOrder`, `HasUniformFlatnessOrder`, smooth
    radial Taylor quotient `radialSymbolQuotient`, Step 2 radial-derivative equivalence, and
    poly-Helmholtz non-vacuity witnesses.
  * `Papers/arxiv_2607_00863/DivisionProof.lean`: Steps 1, 3, 4, and 5 of Section 2, spherical
    coordinate projections `sphericalRadialDist` and `sphericalJetCoeff`, main classification
    theorems (`isCanonicalSolution_iff_isMultiLayer`, `isLizorkinSolution_iff_existsUnique_isMultiLayer`,
    `isCanonicalSolution_iff_isMultiLayer_of_radial`), poly-Helmholtz equivalence (`Remark 2`), and
    polynomial invariance (`Remark 3`).
  * `Papers/arxiv_2607_00863/SymbolExamples.lean`: admissibility, unit-sphere zero set, and flatness
    order for $(1 - \|\xi\|^{2\sigma})^m$, $(\log(\|\xi\|^2))^m$ (with operator power identity
    `admissibleOpLizorkin = logLaplacianLizorkin ^ m`), and $(f(\|\xi\|^2) - f(1))^m$ /
    $(f(\|\xi\|^2) - 1)^m$ for non-constant Bernstein functions $f$.
  * `Papers/arxiv_2607_00863/Examples.lean`: end-to-end Liouville classifications for fractional
    Helmholtz powers (including $(1 - (-\Delta)^\sigma)^2 u = 0 \iff (1 + \Delta)^2 u = 0$),
    $m$-th logarithmic Laplacians, and Bernstein Laplacians, plus explicit multi-layer wave
    solutions separating consecutive orders on $\mathbb{R}^d$.
  * `Papers/arxiv_2607_00863/Errata.lean`: smooth polynomial non-radial symbol and canonical
    radial-dipole witness on $\mathbb{R}^d$ ($d \ge 1$) certifying the quantifier-order distinction
    documented in `## Formalization Notes`.

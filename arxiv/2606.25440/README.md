# Dragon curves in Littlewood roots (`arXiv:2606.25440`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcus Michelen and Oren Yakir, *"Dragon curves in Littlewood roots"*
(`arXiv:2606.25440`). Every compiled definition, lemma, claim, fact, remark, and theorem of the
paper is formalized inside `namespace Papers.arxiv_2606_25440` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record minor boundary-interior and topological-closure nuances encountered while
formalizing Marcus Michelen and Oren Yakir, *"Dragon curves in Littlewood roots"*
(`arXiv:2606.25440`, `main.tex`). Neither item affects the
mathematical validity or proofs of the paper's main results once stated with interior/boundary
hypotheses on $K$ or with closures in $\mathbb{C}$.

### 1. Roots on $\partial K$ (e.g. Empty-Interior Compact Sets) in Theorem 1 and Claim 10

- **Source locations (`arXiv:2606.25440`, `main.tex`)**:
  - Theorem 1 (`main.tex:228–230`): *"Let $K \subset \mathbb{D}$
    be a compact set and let $\kappa > 0$... Suppose $\alpha \in K$ so that $P(\alpha) = 0$. Then
    there exists $\alpha_n \in K$ such that $P_n(\alpha_n) = 0$ and $\alpha_n \to \alpha$."*
  - Claim 10 (`main.tex:630–640`): *"Let $F_n$
    and $F$ be given by Eq. (9). Then almost surely for each compact set $K \subset \mathbb{D}$ there
    exists a labeling of the roots $K \cap \mathcal{Z}(F) = \{\alpha_1, \ldots, \alpha_m\}$ and
    $K \cap \mathcal{Z}(F_n) = \{\alpha_{1,n}, \ldots, \alpha_{m,n}\}$ with $m < \infty$, so that
    for each $1 \le j \le m$ we have $\lim_{n \to \infty} \alpha_{j,n} = \alpha_j$."*
- **Note**:
  - In Theorem 1, when $K \subset \mathbb{D}$ has empty interior (or $\alpha \in \partial K$),
    prefix roots $\alpha_n \to \alpha$ guaranteed by Hurwitz's theorem lie in small open disks
    $\mathbb{D}(\alpha, \varepsilon) \subset \mathbb{D}$, not necessarily inside $K$ itself.
    Specifically, for the singleton compact set $K = \{1/2\} \subset \mathbb{D}$ and the Littlewood
    series $P(z) = 1 - \sum_{k=1}^\infty z^k$, we have $P(1/2) = 0$ and $P'(1/2) = -4$ (so $P$ is
    $1$-good on $K$), yet its $n$-th prefix satisfies $P_n(1/2) = (1/2)^n \neq 0$ for every
    $n \in \mathbb{N}$, so $K \cap \mathcal{Z}(P_n) = \emptyset$.
  - In Claim 10, because the quantifier over compact sets $K \subset \mathbb{D}$ stands inside the
    almost-sure event without excluding $\partial K \cap \mathcal{Z}(F) \neq \emptyset$, one can
    choose $K$ depending on the realization $F$. On the cylinder event
    $\{\varepsilon_0 = +1, \varepsilon_1 = \varepsilon_2 = \varepsilon_3 = \varepsilon_4 = -1\}$ of
    probability $1/32 > 0$ under `ProbabilityTheory.rademacherMeasure`, every realization satisfies
    $F(0) = 1$ and $F(3/4) \le -26/256 < 0$, hence admits a real root
    $\alpha_c \in (0, 3/4) \subset \mathbb{D}$; taking the singleton compact set $K = \{\alpha_c\}$
    gives $K \cap \mathcal{Z}(F) = \{\alpha_c\}$ ($m \ge 1$), whereas $F_n(\alpha_c)$ and
    $F_{n+1}(\alpha_c) = F_n(\alpha_c) + \varepsilon_{n+1} \alpha_c^{n+1}$ cannot both vanish.
- **Lean witnesses (`Papers/arxiv_2606_25440/Errata.lean`)**:
  - `Papers.arxiv_2606_25440.errata_counterexample_singleton_compact` (for Theorem 1 on
    $K = \{1/2\}$).
  - `Papers.arxiv_2606_25440.not_ae_exists_strict_compact_root_labeling` (positive-probability
    cylinder event refuting unrestricted $K \cap \mathcal{Z}(F_n)$ in Claim 10).
- **Formalization resolution**:
  - In `tendsto_hausdorffDist_magnifyMap_local_roots` (`Papers/arxiv_2606_25440/LocalDragon.lean`),
    $\alpha_n \in \mathbb{D}$ satisfies $P_n(\alpha_n) = 0$, $\alpha_n \to \alpha$, and
    additionally $\alpha_n \in K$ eventually whenever $\alpha \in \mathrm{interior}(K)$ (matching
    the paper's proof at `main.tex:402` and `main.tex:451`).
  - In `ae_exists_root_labeling_on_compact` (`Papers/arxiv_2606_25440/KuratowskiDragon.lean`), root
    labelings are given on a relatively compact open neighborhood $U \supseteq K$ in $\mathbb{D}$
    satisfying $K \cap \mathcal{Z}(F) = U \cap \mathcal{Z}(F)$ (which is all the compactly
    supported test-function proof in `main.tex:649–684` requires, since
    $\pi_1(\mathrm{supp}(g)) \subseteq K \subset U$), together with exact eventual equality
    $K \cap \mathcal{Z}(F_n) = \mathrm{range}(\alpha_n)$ whenever
    $\partial K \cap \mathcal{Z}(F) = \emptyset$.

### 2. Relative Closedness of $R_n \subset \mathbb{D}$ vs. Closedness in $\mathbb{C}$ in Eq. (10) and Theorem 3

- **Source locations (`arXiv:2606.25440`, `main.tex`)**:
  - Eq. (10) (the definition of $R_n$ at `main.tex:331–334`, distinct from Claim 10 in Section 3)
    and Theorem 3 (`main.tex:336–342`; see also `main.tex:307`):
    the paper defines $\mathbf{CL}(\mathbb{C})$ as the collection of non-empty closed subsets of
    $\mathbb{C}$, defines
    $R_n = R(F_n) = \{z \in \mathbb{D} : G_{n, f}(z) = 0 \text{ for some } f \in \mathcal{L}_\infty\}$,
    refers to $R_n$ as a *"random closed set"*, and views $T_{n, \alpha}(R_n)$ as an element of
    $\mathbf{CL}(\mathbb{C})$ in Theorem 3.
- **Note**:
  Because $R_n$ is intersected with the open unit disk $\mathbb{D}$, $R_n$ is relatively closed in
  the subspace topology of $\mathbb{D}$ (`isClosed_preimage_extensionRootSet`), rather than closed
  in $\mathbb{C}$: for every degree $n \in \mathbb{N}$ (including $n \ge 1$), extension roots in
  $R_n$ accumulate on the unit circle $\partial\mathbb{D}$.
- **Lean witnesses (`Papers/arxiv_2606_25440/KuratowskiDragon.lean`)**:
  - `Papers.arxiv_2606_25440.not_isClosed_extensionRootSet_all_const_true` (counterexample to closedness in
    $\mathbb{C}$ for every $n \in \mathbb{N}$, including all $n \ge 1$).
  - `Papers.arxiv_2606_25440.not_isClosed_extensionRootSet_const_true` ($n = 0$ specialization).
- **Formalization resolution**:
  `closedExtensionRootSet` and `closedMagnifyExtensionRootSet`
  (`Papers/arxiv_2606_25440/KuratowskiDragon.lean`) take the closure in $\mathbb{C}$ to obtain
  canonical elements of `TopologicalSpace.NonemptyChabautyCloseds ℂ`. Taking closure in $\mathbb{C}$
  adds no points inside $\mathbb{D}$ (`closure_extensionRootSet_inter_ball`), commutes with the
  affine homeomorphism $T_{n, \xi}$ for $\xi \neq 0$ (`coe_closedMagnifyExtensionRootSet_eq_image`),
  and leaves both Kuratowski limits $\mathrm{Li}$ and $\mathrm{Ls}$ unchanged
  (`TopologicalSpace.seqSetLiminf_closure`, `TopologicalSpace.seqSetLimsup_closure`).

## Source & Attribution

- **Title**: *Dragon curves in Littlewood roots*
- **Author(s)**: Marcus Michelen, Oren Yakir
- **Copyright**: Copyright © 2026 Marcus Michelen, Oren Yakir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25440 (`arXiv:2606.25440v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

The formalization establishes all three main theorems of `arXiv:2606.25440` together with every
supporting lemma, claim, structural identity, and the uniform finite-degree remark:

1. **Dragon curves and Littlewood root sets** (`Papers/arxiv_2606_25440/Defs.lean`):
   - Littlewood polynomials $P_n(z) = \sum_{k=0}^n \varepsilon_k z^k$ (`littlewoodPolyEval`),
     Littlewood power series $P(z) = \sum_{k=0}^\infty \varepsilon_k z^k$ (`littlewoodSeriesEval`),
     and degree-$n$ extensions $G_{P_n, f}(z) = P_n(z) + z^{n+1} f(z)$ (`littlewoodExtensionEval`)
     with coefficients $\varepsilon_k \in \{-1, +1\}$ via `ProbabilityTheory.rademacherBoolSign`.
   - Root sets $\mathcal{Z}_n$ (`littlewoodPolyRoots`), $\mathcal{Z}_\infty$
     (`littlewoodSeriesRoots`), and $R(P_n)$ (`extensionRootSet`), proving the annulus containment
     $\mathcal{Z}_\infty \subseteq \{1/2 \le \|z\| < 1\}$ (`littlewoodSeriesRoots_subset_annulus`),
     reciprocal-polynomial root symmetry (`inv_mem_littlewoodPolyRoots`), strict inclusion
     $\bigcup_{n \ge 1} \mathcal{Z}_n \subsetneq \mathcal{Z}_\infty$ witnessed at $z = 1/2$
     (`littlewoodPolyRoots_subset_littlewoodSeriesRoots`,
     `half_mem_littlewoodSeriesRoots_and_not_polyRoots`,
     `iUnion_littlewoodPolyRoots_ssubset_littlewoodSeriesRoots`), monotonicity of $R(P_n)$
     (`extensionRootSet_anti`), and $\bigcap_{n \ge 1} R(P_n) = \{z \in \mathbb{D} : P(z) = 0\}$
     (`iInter_extensionRootSet_eq_zeroSet`).
   - Dragon curves $D_\alpha \in \mathcal{K}(\mathbb{C})$ (`dragonCurve`) as the unique nonempty
     compact attractor (`Dynamics.IsHyperbolicIFSWith.attractor`) of the contraction pair
     $\phi_\pm(w) = \pm 1 + \alpha w$ (`dragonBranch`), their power-series characterization
     $D_\alpha = \{f(\alpha) : f \in \mathcal{L}_\infty\}$
     (`coe_dragonCurve_eq_range_littlewoodSeriesEval`), and rescaled dragon curves
     $\mathcal{D}_\alpha = P'(\alpha)^{-1} D_\alpha$ (`scaledDragonCurve`).

2. **Local Hausdorff convergence to dragon curves** (`Papers/arxiv_2606_25440/LocalDragon.lean`):
   - Hurwitz root-counting and local multiplicity preservation (`hurwitz_prefix_order_eq`,
     `hurwitz_prefix_root_multiplicity`) via `TauCeti.Analysis.Complex.Conformal.Hurwitz`.
   - Rouché existence, uniqueness, and uniform exponential proximity
     $\|\alpha - \beta_{n, f}\| \le (\|\alpha\| e^{1 - \|\alpha\|})^{n+1}$ for extension roots near
     a $\kappa$-good root $\alpha \in K$ (`exists_unique_extension_root_near`), plus quantitative
     prefix root convergence $\|\alpha_n - \alpha\| \le C(K) \kappa^{-1} \|\alpha\|^{n+1}$
     (`exists_prefix_root_dist_le`).
   - Main deterministic theorem (`tendsto_hausdorffDist_magnifyMap_local_roots`): under the
     magnifying affine chart $T_{n, \alpha_n}(z) = (z - \alpha_n)/\alpha_n^{n+1}$ (`magnifyMap`),
     the local extension roots $T_{n, \alpha_n}(R(P_n) \cap \mathbb{D}(\alpha, r_0))$ converge in
     `Metric.hausdorffDist` to $\mathcal{D}_\alpha$, together with the uniform finite-degree version
     around $\alpha_n \in K$ assuming only $\|P_n'(\alpha_n)\| \ge \kappa$
     (`hausdorffDist_magnifyMap_local_roots_uniform_finite_degree`).

3. **Almost sure simplicity of roots for random Littlewood series**
   (`Papers/arxiv_2606_25440/NoDoubleZeros.lean`):
   - Uniform Jensen zero-multiplicity bounds on $\overline{\mathbb{D}}(0, r)$ for all derivatives
     $P^{(j)}$ and $P_m^{(j)}$ (`jensen_card_roots_deriv_le`).
   - Deterministic bad critical-point perturbation
     (`exists_bad_critical_point_of_mem_badMultiplicityEvent`) and complex Littlewood–Offord
     anti-concentration for differentiated Rademacher tails
     (`rademacherMeasure_tailDerivSeries_ball_le`, built on Erdős's Sperner theorem proof in
     `PaperLib.Probability.AntiConcentration.ComplexLittlewoodOfford`).
   - Almost sure absence of multiple roots in $\mathbb{D}$ (`ae_no_double_roots`) and almost sure
     $\kappa$-goodness on every compact $K \subset \mathbb{D}$
     (`ae_forall_compact_exists_isKappaGood`) under `ProbabilityTheory.rademacherMeasure`.

4. **Hurwitz root density and global Kuratowski–Chabauty convergence**
   (`Papers/arxiv_2606_25440/KuratowskiDragon.lean`):
   - Hurwitz density $\overline{\bigcup_{n \ge 1} \mathcal{Z}_n} \cap \mathbb{D} =
     \mathcal{Z}_\infty$ of polynomial roots in the power-series root set
     (`closure_iUnion_littlewoodPolyRoots_inter_ball`).
   - Relative closedness of $R_n$ in $\mathbb{D}$ (`isClosed_preimage_extensionRootSet`),
     accumulation on $\partial\mathbb{D}$ for every $n \in \mathbb{N}$
     (`not_isClosed_extensionRootSet_all_const_true`), and representation in the Chabauty–Fell
     hyperspace $\mathbf{CL}(\mathbb{C}) =
     \mathrm{TopologicalSpace.NonemptyChabautyCloseds}\ \mathbb{C}$ (`closedExtensionRootSet`,
     `closedMagnifyExtensionRootSet`).
   - Almost sure root labeling on compacts (`ae_exists_root_labeling_on_compact`), the hit-and-miss
     Kuratowski upper-limit inclusion $\mathrm{Ls}(T_{n, \alpha_n}(R_n)) \subseteq
     \mathcal{D}_\alpha$ (`limsup_magnifyMap_extensionRootSet_subset_scaledDragon`), and
     Kuratowski–Chabauty convergence $T_{n, \alpha_n}(R_n) \to \mathcal{D}_\alpha$
     (`tendsto_magnifyMap_extensionRootSet_chabauty`).

5. **Multiplicity-weighted tagged point process convergence**
   (`Papers/arxiv_2606_25440/PointProcess.lean`):
   - Multiplicity-weighted Radon point-process measures `taggedRootProcessPoly` and
     `taggedRootProcessSeries` on $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$, bundled in
     `MeasureTheory.LocallyFiniteMeasure` as `taggedRootProcessPolyLocallyFinite` and
     `taggedRootProcessSeriesLocallyFinite`.
   - Almost sure convergence against all $g \in C_c(\mathbb{D} \times \mathbf{CL}(\mathbb{C}),
     \mathbb{R})$ (`ae_tendsto_integral_compactlySupported_taggedRootProcess`), almost sure vague
     convergence (`ae_tendstoVaguely_taggedRootProcess` via `MeasureTheory.TendstoVaguely` and
     `ae_tendsto_taggedRootProcessLocallyFinite`), and both process-level and test-function
     convergence in distribution (`tendstoInDistribution_taggedRootProcess` and
     `tendstoInDistribution_integral_taggedRootProcess` via `MeasureTheory.TendstoInDistribution`).

See `## Formalization Notes` and `Papers/arxiv_2606_25440/Errata.lean` for formalization notes and
counterexamples on boundary-interior and relative-closure edge cases in intermediate and main
statements.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2606_25440.lean` | Top-level re-export module |
| `Papers/arxiv_2606_25440/Defs.lean` | Core Littlewood, dragon curve, and derivative definitions and identities |
| `Papers/arxiv_2606_25440/LocalDragon.lean` | Section 1: Hurwitz, Rouché, and deterministic local dragon convergence |
| `Papers/arxiv_2606_25440/NoDoubleZeros.lean` | Section 2: Jensen bounds, tail anti-concentration, and almost sure simple zeros |
| `Papers/arxiv_2606_25440/KuratowskiDragon.lean` | Section 3 (part 1): Hurwitz root density, Chabauty–Fell carriers, and Kuratowski convergence |
| `Papers/arxiv_2606_25440/PointProcess.lean` | Section 3 (part 2): Multiplicity-weighted tagged point processes and vague/distributional convergence |
| `Papers/arxiv_2606_25440/Errata.lean` | Deterministic and positive-measure witnesses for boundary-interior statement discrepancies |

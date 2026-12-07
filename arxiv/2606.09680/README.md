# On de Branges--Rovnyak Kernels Admitting a Complete Pick Factor (`arXiv:2606.09680v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Haripada Sau, *"On de Branges--Rovnyak Kernels Admitting a Complete Pick Factor"*, `arXiv:2606.09680v1` (`deBR.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or megatheorem axioms.

## Formalization Notes

The notes below record three minor mathematical discrepancies in the compiled LaTeX source
`deBR.tex` (`arXiv:2606.09680v1`, Haripada Sau, *"On
de Branges--Rovnyak Kernels Admitting a Complete Pick Factor"*, lines `1–1201`), together with
their repairs in `namespace Papers.arxiv_2606_09680` and self-contained counterexamples on
`Metric.ball (0 : ℂ) 1` formalized in `Papers/arxiv_2606_09680/ErrataCounterexamples.lean` under
standard Lean axioms.

---

### Item 1 — Omitted Contractivity Hypothesis on $\Psi$ in Theorem 2.3(2)

- **Source location**: `deBR.tex` (`arXiv:2606.09680v1`),
  Theorem 2.3, item (2), lines `270–290`.
- **Printed statement**: Item (2) asks for *"a holomorphic function
  $\Psi : \mathbb{D} \to \mathcal{B}\!\left(\begin{bmatrix}\mathbb{C} \\ \mathcal{V}\otimes\mathcal{G}\end{bmatrix}, \begin{bmatrix}\mathbb{C} \\ \mathcal{V}\otimes\begin{bmatrix}\mathbb{C} \\ \mathcal{F}\end{bmatrix}\end{bmatrix}\right)$"*
  satisfying the interpolation identity (2.4) without stating that $\Psi$ is
  contractive ($\|\Psi(z)\| \le 1$ for all $z \in \mathbb{D}$).
- **Context in the source proof**: Both directions of the author's own proof treat $\Psi$ as
  contractive: the proof of $(1) \Rightarrow (2)$ (lines `395–397`) notes that *"by the classical
  Realization Formula, $\Psi$ is a contractive analytic function on $\mathbb{D}$"*, the proof of
  $(2) \Rightarrow (1)$ (line `411`) uses *"because, by item (2), $\Psi$ is a contractive analytic
  function on $\mathbb{D}$"*, Remark 2.5 (line `474`) checks that $\widetilde{\Psi}$ is contractive,
  and the proof of Theorem 3.1 (line `591`) restates Theorem 2.3(2) with *"a contractive
  holomorphic function $\Psi$"*.
- **Why $(2) \Rightarrow (1)$ fails without contractivity**: On $X = \mathbb{D}$ (`Metric.ball 0 1`)
  with $x_0 = 0$, $g(z) = z / 2$, $f(z) = 0$, $k(z, w) = (1 - z\overline{w}/4)^{-1}$, and
  $\varphi(z) = 3z / 4$, all base hypotheses of Theorem 2.3 hold, and taking
  $(\mathcal{V}, v) = (\mathbb{C}, 1)$ with the constant holomorphic operator $\Psi(w)$ of norm
  $3 / 2 > 1$ sending $(1, 1 \otimes (z/2)) \mapsto (3z/4, 1 \otimes (1, 0))$ satisfies the
  printed item (2). However, $k^\varphi(4/5, 4/5) = 16/21 < 1 = |k^\varphi(0, 4/5)|^2 / k^\varphi(0, 0)$,
  so $k^\varphi$ is not positive semi-definite and cannot factor as $\ell / (1 - \langle u, u\rangle)$
  with $\ell \succeq 0$ and $\|u\| < 1$.
- **Formalized repair and counterexample**:
  - Amended definition and theorem: `AdmitsOperatorInterpolation` and
    `deBrangesRovnyak_completePickFactor_tfae` in `Papers/arxiv_2606_09680/MainTheorem.lean`
    include `∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Ψ z‖ ≤ 1`.
  - Formalized counterexample: `errata_item1_mainTheorem_uncontracted_psi` in
    `Papers/arxiv_2606_09680/ErrataCounterexamples.lean`.

---

### Item 2 — Unconjugated Complex Parameter $c \in \mathbb{D} \setminus \{0\}$ in Example 3.2 Scalar Kernel Formulas

- **Source location**: `deBR.tex` (`arXiv:2606.09680v1`),
  Example 3.2, lines `776–788`.
- **Printed statement**: For $\varphi(z) = c^2 z^2$ with arbitrary non-zero $c \in \mathbb{D}$,
  lines `776–788` write
  $$\mathfrak{s}^\varphi(z, w) = \frac{1 - c^4 z^2 \overline{w}^2}{1 - z\overline{w}}
    = (1 + c^2 z\overline{w}) \frac{1 - c^2 z\overline{w}}{1 - z\overline{w}}$$
  and identify $1 + c^2 z\overline{w}$ with
  $\left\langle \begin{bmatrix} 1 \\ cz \end{bmatrix}, \begin{bmatrix} 1 \\ cw \end{bmatrix} \right\rangle_{\mathbb{C}^2}$.
- **Note**: By definition,
  $1 - \varphi(z)\overline{\varphi(w)} = 1 - c^2 \overline{c}^2 z^2 \overline{w}^2 = 1 - |c|^4 z^2 \overline{w}^2$,
  and $\left\langle \begin{bmatrix} 1 \\ cz \end{bmatrix}, \begin{bmatrix} 1 \\ cw \end{bmatrix} \right\rangle_{\mathbb{C}^2} = 1 + |c|^2 z\overline{w}$.
  These coincide with the printed scalar expressions when $c \in (0, 1)$, but differ whenever
  $c^2 \notin \mathbb{R}_{\ge 0}$. For instance, at $c = (1 + i)/2 \in \mathbb{D} \setminus \{0\}$
  ($\|c\|^2 = 1/2 < 1$, $c^2 = i/2$, $c^4 = -1/4$), $\mathfrak{s}^\varphi(1/2, 1/2) = 21/16$
  whereas the printed expression evaluates to $65/48$, and the kernel
  $(z, w) \mapsto 1 + c^2 z\overline{w}$ has non-real diagonal value $1 + i/8$ at $z = 1/2$ and is
  therefore not positive semi-definite. (By contrast, lines `789–806` and equation (3.17) hold
  verbatim as printed for every complex $c \in \mathbb{D}$ using $v(z) = (1, cz)$ and are
  formalized directly as `example32ConstOp` and `example32_constContraction`.)
- **Formalized repair and counterexample**:
  - Amended theorem: `example32_factorization` in
    `Papers/arxiv_2606_09680/SzegoApplications.lean` replaces $c^4$ and $c^2$ in the scalar factors
    by $\|c\|^4$ and $\|c\|^2$.
  - Formalized counterexample: `errata_item2_example32_unconjugated_c` in
    `Papers/arxiv_2606_09680/ErrataCounterexamples.lean`.

---

### Item 3 — Extra $\varphi$ Factor, Boundary Scalar $|\alpha| = 1$, and Composition in Theorem 3.3 and Section 1.3(1)

- **Source location**: `deBR.tex` (`arXiv:2606.09680v1`),
  Section 1.3(1) (lines `200–217`) and Theorem 3.3 (lines `817–836`).
- **Printed statements**:
  1. Theorem 3.3(2) (equation (3.18), line `832`) writes
     $\varphi(x) = \frac{\alpha g(x)}{1 - \varphi(x)\psi(x)}$ with
     $\psi(x) = g(x)\langle (I - \varphi(x)D)^{-1}(\mathfrak{c}), \mathfrak{b}\rangle$, and
     Section 1.3(1) (line `216`) similarly writes
     $\varphi(z) = \frac{\alpha z}{1 - z\varphi(z)\langle (I - \varphi(z)D)^{-1}(\mathfrak{c}), \mathfrak{b}\rangle_{\mathcal{X}}}$.
  2. Both Section 1.3(1) (line `200`) and Theorem 3.3(2) (line `817`) state $\alpha \in \mathbb{D}$
     ($|\alpha| < 1$) rather than $\alpha \in \overline{\mathbb{D}}$ ($|\alpha| \le 1$).
  3. Section 1.3(1) (line `200`) summarizes Chu's theorem on $\mathfrak{s}^\varphi$ as
     $\varphi(z) = z\psi(z)$ for contractive $\psi \in H^\infty$, whereas line `842` in the proof
     of Theorem 3.3 gives the composed relation $\varphi(x) = g(x)\widetilde{\psi}(\varphi(x))$.
- **Note**:
  1. Line `887` at the end of the proof of Theorem 3.3 derives the linear relation
     $\varphi(x) = \alpha g(x) + \varphi(x)\psi(x)$, which rearranges to
     $\varphi(x)(1 - \psi(x)) = \alpha g(x)$, i.e.,
     $\varphi(x) = \frac{\alpha g(x)}{1 - \psi(x)}$ without an extra factor of $\varphi(x)$ in the
     denominator. On $X = \mathbb{D}$ with $g(z) = z$ and $\varphi(z) = \frac{z/4}{1 - z/2}$,
     $\mathfrak{s}^\varphi$ is a complete Pick kernel (via $\widetilde{\psi}(w) = 1/4 + w/2$), yet
     no $\alpha \in \mathbb{C}$ and $\psi : \mathbb{D} \to \mathbb{D}$ can satisfy
     $\varphi(z) = \frac{\alpha z}{1 - \varphi(z)\psi(z)}$ (evaluating at $z = \pm 1/4$ forces
     $|\alpha - 2/7| < 1/49$ and $|\alpha - 2/9| < 1/81$, contradicting $|2/7 - 2/9| = 4/63$).
  2. When $g(z) = z$ and $\varphi(z) = z$ on $\mathbb{D}$, $k_g^\varphi = 1$ is a complete Pick
     kernel, but any contractive block representation $\varphi(z) = \frac{\alpha z}{1 - \psi(z)}$
     with $\psi(z) = z\langle (I - zD)^{-1}\mathfrak{c}, \mathfrak{b}\rangle$ forces $\alpha = 1$
     ($|\alpha| = 1$).
  3. Taking $\psi_0(z) = z / 2 \in H^\infty$ ($\|\psi_0\|_\infty = 1/2 \le 1$) gives
     $\varphi(z) = z\psi_0(z) = z^2 / 2$, for which $\mathfrak{s}^\varphi$ is not a complete Pick
     kernel because $\varphi$ is non-constant and non-injective on $\mathbb{D}$.
- **Formalized repair and counterexample**:
  - Amended theorems: `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff`,
    `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff`, and
    `szego_deBrangesRovnyak_completePick_tfae` in
    `Papers/arxiv_2606_09680/SzegoApplications.lean` use `‖α‖ ≤ 1`,
    `φ x = α * g x / (1 - ψ x)`, and `φ z = z * ψ_tilde (φ z)`.
  - Formalized counterexample: `errata_item3_theorem33_denominator_and_alpha` in
    `Papers/arxiv_2606_09680/ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *On de Branges--Rovnyak Kernels Admitting a Complete Pick Factor*
- **Author(s)**: Haripada Sau
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.09680 (`arXiv:2606.09680v1`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, remarks, and examples in `deBR.tex` (`arXiv:2606.09680v1`, lines `1–1201`) are formalized in `namespace Papers.arxiv_2606_09680` and exported via `Papers/arxiv_2606_09680.lean`. Every declaration depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor discrepancies in the compiled source statements are repaired and accompanied by self-contained counterexamples on `Metric.ball (0 : ℂ) 1` in `Papers/arxiv_2606_09680/ErrataCounterexamples.lean`; see `## Formalization Notes` for details.

*(Notation notes)*: Following Mathlib's sesquilinear inner product `⟪v, u⟫_ℂ` (conjugate-linear in the first slot, linear in the second), the paper's inner product $\langle u(x), u(y)\rangle$ is written `⟪u y, u x⟫_ℂ`, and a rank-one functional $\mathfrak{b}^* : \mathcal{X} \to \mathbb{C}$ ($x \mapsto \langle x, \mathfrak{b}\rangle$) is `innerSL ℂ b : X →L[ℂ] ℂ`. Minor typographic slips in `deBR.tex` that do not affect mathematical meaning — such as writing $g : X \to \mathcal{B}(\mathcal{G}), f : X \to \mathcal{B}(\mathcal{F})$ on line `264` for Hilbert-space-valued maps $g : X \to \mathcal{G}, f : X \to \mathcal{F}$ (cf. lines `171, 235`), or writing $\mathfrak{a}, \mathfrak{b} \in \mathcal{X}$ on line `817` for $\mathfrak{b}, \mathfrak{c} \in \mathcal{X}$ (cf. lines `820–821, 866`) — are typed cleanly on their intended Hilbert spaces. In the proof of Theorem 3.4 (Case I, lines `966–978`), where dividing equation (3.23) by $z$ omits the $z$-dependence inside $(I - \varphi(z)D)^{-1}$, our Lean proof establishes the exact unchanged Theorem 3.4 statement via the divided lurking-isometry Gram identity, radial boundary limit $r \to 1^-$, and maximum modulus principle on `dslope φ 0`.

## Shared Canonical Carriers

| Mathematical Concept | Canonical Carrier / Module |
|:--- |:--- |
| Complex Hilbert spaces & $\ell^2$ direct sums | `InnerProductSpace ℂ H`, `WithLp 2 (E × F)`, `lp` (`Mathlib`) |
| Completed Hilbert tensor product $\mathcal{V} \mathbin{\widehat{\otimes}} \mathcal{G}$ | `HilbertTensor ℂ V G` (`PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic`) |
| Kolmogorov decomposition of positive semi-definite kernels | `Matrix.PosSemidef.KolmogorovSpace` (`TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`) |
| Normalized complete Nevanlinna--Pick kernel | `RKHS.IsNormalizedCompleteNPKernel` (`PaperLib.Analysis.ReproducingKernel.NevanlinnaPick`) |
| Open unit disk $\mathbb{D}$ & bidisk $\mathbb{D}^2$, holomorphicity | `Metric.ball (0 : ℂ) 1`, `Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`, `DifferentiableOn ℂ` (`Mathlib`) |
| Biholomorphic automorphisms of $\mathbb{D}$ & Möbius maps | `Complex.IsBiholomorphicOn` (`PaperLib.Analysis.SeveralComplexVariables.Biholomorphism`), `TauCeti.unitDiscMoebius` (`TauCeti.Analysis.Complex.Conformal.Moebius`) |

## Module Structure & Theorem Correspondence

| Module | Main Contents & Source Correspondence (`deBR.tex`, `arXiv:2606.09680v1`) |
|:--- |:--- |
| `Papers/arxiv_2606_09680/Kernels.lean` | Section 1.1 & Definition 2.2: `IsPosSemidefKernel`, `IsNormalizedAt`, `IsNonvanishingKernel`, `IsNonvanishingVec`, `IsNormalizedVecAt`, Schur product/power/geometric-series closure, `exists_kolmogorov_decomposition`, `IsPosSemidefKernel.norm_sq_le`. |
| `Papers/arxiv_2606_09680/CompletePick.lean` | Sections 1.1 & 1.3 (Definition 1.1, equations (1.1), (1.2), (1.4)) & Remark 2.4: `IsNormalizedCompletePickKernel`, `IsCompletePickKernel`, `isNormalizedCompletePickKernel_iff_rkhs`, `hilbertBallMobius`, `IsNormalizedAt.isCompletePickKernel_iff`, `isNormalizedCompletePickKernel_iff_posSemidef`, `deBrangesRovnyakKernel`, `szegoTypeKernel`, `szegoKernel`, `bergmanKernel`, `diskMoebius`, `deBrangesRovnyakKernel_comp_diskMoebius`, `isCompletePickKernel_deBrangesRovnyak_comp_diskMoebius_iff`, `bergmanKernel_decomposition`. |
| `Papers/arxiv_2606_09680/LurkingIsometry.lean` | Contractive and unitary lurking-isometry dilations (`exists_isometryEquiv_closure_span`, `exists_contractive_lurking_isometry`, `exists_unitary_lurking_isometry`), `2 × 2` block operators (`blockOp`, `scalarBlockOp`, `diagOp`), and operator resolvent identities (`eq_inverse_one_sub_iff`). |
| `Papers/arxiv_2606_09680/Realization.lean` | `1`-variable and bidisk transfer-function realizations (`realization1D`, `hybridBidiskRealization`, `bidiskRealization`: holomorphicity, contractivity, state elimination) and operator-valued Schur--Pick positivity on $\mathbb{D}$ (`isPosSemidefKernel_schurPick`). |
| `Papers/arxiv_2606_09680/MainTheorem.lean` | Theorem 2.1 (`isCompletePickKernel_deBrangesRovnyak_iff`), Theorem 2.3 (`deBrangesRovnyak_completePickFactor_tfae`, `completePickFactor_vec_iff_operatorInterpolation`, `operatorInterpolation_iff_auxiliaryCompletePick_vec`), Remark 2.5 (`adpBlockLift`, `adp_from_mainTheorem`), and Section 1.2 coordinate-projection examples (`admitsCompletePickFactor_polydiskSzego3_fst`, `admitsCompletePickFactor_bidiskBergman2_fst`). |
| `Papers/arxiv_2606_09680/SzegoApplications.lean` | Theorem 3.1 (`szegoType_completePickFactor_tfae`, `exists_normalized_szegoType_factor`), Section 1.3(1) Chu specialization & injectivity necessity (`szego_deBrangesRovnyak_completePick_tfae`, `eq_const_or_injOn_of_isCompletePickKernel_szego`), Example 3.2 (`example32Symbol`, `not_isCompletePickKernel_example32`, `example32_factorization`, `example32ConstOp`, `example32_constContraction`), and Theorem 3.3 (`isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_iff`, `isCompletePickKernel_deBrangesRovnyak_szegoTypeKernel_holomorphic_iff`). |
| `Papers/arxiv_2606_09680/BergmanApplications.lean` | Theorem 3.4 (Luo--Zhu theorem: `isCompletePickKernel_deBrangesRovnyak_bergmanKernel_iff`) and Example 3.5 (`deBrangesRovnyak_bergmanKernel_eq_mul_szegoKernel`, `isPosSemidefKernel_deBrangesRovnyak_szegoKernel`, `exists_subBergman_szego_factorization`, `exists_example35_leech_realization`, `example35_auxKernel_properties`). |
| `Papers/arxiv_2606_09680/ErrataCounterexamples.lean` | Counterexamples on `Metric.ball (0 : ℂ) 1` for all three `## Formalization Notes` items (`errata_item1_mainTheorem_uncontracted_psi`, `errata_item2_example32_unconjugated_c`, `errata_item3_theorem33_denominator_and_alpha`). |

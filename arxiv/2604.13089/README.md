# Formalization of *"On the Structure of Asymptotic Space of the Lobachevsky Plane"* (`arXiv:2604.13089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alexander Shnirelman's paper *"On the Structure of
Asymptotic Space of the Lobachevsky Plane"* (`arXiv:2604.13089v1`).

## Formalization Notes

This document records minor formula and notation discrepancies identified in the compiled LaTeX
source `main.tex` (`arXiv:2604.13089v1`, Alexander Shnirelman,
*"On the Structure of Asymptotic Space of the Lobachevsky Plane"*) during formalization, together
with the formal statements verifying each discrepancy and how the formalization handles it.

### 1. Curvature-$-4$ vs. Curvature-$-1$ Normalization in the Poincaré Disk Distance

- **Source location (`arXiv:2604.13089v1`)**: Section 2, equations (2.1), (2.3)–(2.4), and (2.10)
  (`main.tex:300–318, 355–357`), and Section 4, equations (4.10), (4.12), and (4.15)
  (`main.tex:535–564`).
- **Note**: Equations (2.1) and (2.3) define the hyperbolic metric on the unit disk
  $\lvert z \rvert < 1$ by
  $$d(z_1, z_2) = \frac{1}{2} \log \frac{1 + A}{1 - A}, \qquad A = \left\lvert \frac{z_1 - z_2}{z_1 \bar{z}_2 - 1} \right\rvert,$$
  which is the curvature-$-4$ Poincaré disk metric (`TauCeti.PoincareDisc`). Under this metric, a
  point with Euclidean radius $r = \tanh(\rho / 2)$ (matching $s^2 = e^{\rho_1 + \rho_2}$ and
  $t^2 = e^{\rho_1 - \rho_2}$ in (2.5)) lies at distance $d(0, z) = \frac{1}{2}\rho$ from the
  origin rather than $\rho$, and the asymptotic formulas (2.10), (2.12), (4.12), and (4.15) hold
  for the curvature-$-1$ distance $2 d(x_1, x_2) = \log \frac{1 + A}{1 - A}$.
- **Formal verification & resolution**:
  - `LobachevskyGeometry.poincare_dist_factor_two_counterexample` (`Papers/arxiv-2604.13089/LobachevskyGeometry.lean`)
    proves at $(\rho, \varphi) = (1, 0)$ that
    `dist (poincarePolarPoint 1 0) (Complex.UnitDisc.toPoincare 0) ≠ 1` while
    `2 * dist (poincarePolarPoint 1 0) (Complex.UnitDisc.toPoincare 0) = 1`.
  - Throughout `LobachevskyGeometry.lean`, `HyperbolicTreeIsometry.lean`, `ExtendedModel.lean`,
    `SaturatedModel.lean`, and `HyperbolicHomogeneity.lean`, the Poincaré disk carrier is
    `TauCeti.PoincareDisc` and the rescaled distance is written explicitly with the exact
    curvature-$-1$ factor $2 \cdot \operatorname{dist}_{\mathcal{H}}$.

### 2. Exponent Sign Slip in Equation (2.7)

- **Source location (`arXiv:2604.13089v1`)**: Section 2, equation (2.7) (`main.tex:334`).
- **Note**: Substituting $t^2 = e^{N(R_1 - R_2)}$ into $(t + 1/t)^2 = t^2 + 2 + t^{-2}$ yields
  $e^{N(R_1 - R_2)} + 2 + e^{-N(R_1 - R_2)}$, whereas equation (2.7) prints
  $e^{N(R_1 - R_2)} + 2 + e^{N(R_1 - R_2)}$ with a positive sign in the third exponent (equation
  (2.8) immediately below uses the intended $-N(R_1 - R_2)$ sign).
- **Formal verification & resolution**:
  - `LobachevskyGeometry.eq_2_7_exponent_sign_counterexample` (`Papers/arxiv-2604.13089/LobachevskyGeometry.lean`)
    proves at $N = 1, R_1 = 2, R_2 = 1$ that
    `(exp (1 * (2 - 1) / 2) + (exp (1 * (2 - 1) / 2))⁻¹) ^ 2 ≠ exp (1 * (2 - 1)) + 2 + exp (1 * (2 - 1))`.
  - `polarCrossRatioSq_eq_tanh_sq_dist` and `rescaled_two_mul_dist_poincarePolarPoint_asymptotic`
    use the exact identity $(t + t^{-1})^2 = t^2 + 2 + t^{-2}$.

### 3. Right Endpoint $c = 1$ in Section 1, Example 3

- **Source location (`arXiv:2604.13089v1`)**: Section 1, Example 3 (`main.tex:218`).
- **Note**: For $X = \{2^n : n \in \mathbf{Z}_+\}$ and a positive infinitesimal $\varepsilon$,
  choosing $n \in {}^*\mathbf{Z}_+$ with $1/2 \le \varepsilon \cdot 2^n < 1$ and setting
  $c = \mathrm{st}(\varepsilon \cdot 2^n)$ gives $1/2 \le c \le 1$ rather than $1/2 \le c < 1$,
  because $\varepsilon \cdot 2^n = 1 - \eta$ for a positive infinitesimal $\eta$ satisfies
  $1/2 \le \varepsilon \cdot 2^n < 1$ while having standard part $c = 1$. Shifting $n \mapsto n + 1$
  whenever $c = 1$ normalizes the representative into $[1/2, 1)$.
- **Formal verification & resolution**:
  - `AsymptoticExamples.example3_stdPart_one_counterexample` (`Papers/arxiv-2604.13089/AsymptoticExamples.lean`)
    constructs $\varepsilon = \frac{1}{2}(1 - \eta)$ for any positive infinitesimal $\eta$ and proves
    $1/2 \le \varepsilon \cdot 2 < 1$ and $\mathrm{st}(\varepsilon \cdot 2) = 1$.
  - `AsymptoticExamples.example3_twoPow_isometryEquiv` normalizes $c \in [1/2, 1)$ by shifting the
    integer exponent $m_0$ when $\mathrm{st}(\varepsilon \cdot 2^n) = 1$, establishing the exact
    isometry with $\{0\} \cup \{c \cdot 2^k : k \in \mathbb{Z}\}$ for $c \in [1/2, 1)$.

### 4. Typographical Slip $\mathcal{X}_+$ in Section 1, Example 4

- **Source location (`arXiv:2604.13089v1`)**: Section 1, Example 4 (`main.tex:220`).
- **Note**: Line 220 writes $X = \{2^{2^n}, n \in \mathcal{X}_+\}$ before immediately writing
  $^*X = \{2^{2^n}\}, n \in {}^*\mathbf{Z}_+$ on the same line. Formalized with $n \in \mathbb{N}$
  ($\mathbf{Z}_+$) in `AsymptoticExamples.example4_twoPowTwoPow_dichotomy`.

### 5. Absolute-Value Bars in the Partial-Sum Recurrence (3.1)

- **Source location (`arXiv:2604.13089v1`)**: Section 3, equation `(3.1)` (`main.tex:384, 387`).
- **Note**: Equation `(3.1)` prints $s_1 = s_0 + \lvert c_0 \cdot a_{\lambda_0}\rvert$ and
  $s_{i+1} = s_i + \lvert c_i \cdot a_{\lambda_i}\rvert$ with absolute-value bars around the term
  $c_i \cdot a_{\lambda_i}$. Because the remainder recurrence is signed ($x_{i+1} = x_i - c_i
  a_{\lambda_i}$) and limit stages require $x_\omega = x - s_\omega$ in `(3.2)–(3.3)`, the
  intended partial-sum update is signed: $s_{i+1} = s_i + c_i \cdot a_{\lambda_i}$.
- **Formal verification & resolution**:
  - `eq_3_1_abs_counterexample` (`Papers/arxiv-2604.13089/NonstandardDecomposition.lean`) proves
    for $x = -1$ that `coeffSeq K 0 (-1) = -1` and the signed partial sum gives
    `partialSumSeq K 1 (-1) = -1`, whereas `partialSumSeq K 0 (-1) + |toReal (coeffSeq K 0 (-1)) *
    archRep K (classSeq K 0 (-1))| ≠ -1` (it equals `1`).
  - `partialSumSeq` uses the exact signed update `sβ x + NonstandardRealExt.toReal c * archRep K l`.

### 6. Missing Absolute-Value Bars on $a_\lambda$ in Equation (4.4)

- **Source location (`arXiv:2604.13089v1`)**: Section 4, equation `(4.4)` (`main.tex:494`).
- **Note**: Equation `(4.4)` writes $g(\lambda) = \operatorname{st}(-\varepsilon \log
  a_\lambda)$. However, each Archimedean class $\lambda \in \Lambda$ is closed under negation and
  its representative $a_\lambda \in \lambda$ is chosen minimal under Hirshfeld's arbitrary
  well-ordering $\prec$ on ${}^*\mathbb{R}$ (`main.tex:378`), which need not make $a_\lambda > 0$
  (compare `(4.9)` at `main.tex:529`, which takes $\log \lvert\varphi_1 - \varphi_2\rvert$).
- **Formal verification & resolution**:
  - `heightOfClass` (`Papers/arxiv-2604.13089/AsymptoticTreeSpace.lean`) uses
    `NonstandardRealExt.starLog |archRep K l|`, agreeing with `(4.4)` for positive $a_\lambda$ and
    making $g(\lambda)$ well-defined independent of the sign of `archRep K l`.

### 7. Right-Endpoint Pseudometric vs. Definite Metric on $\mathcal{D}$ (`(1.2)–(1.3)`)

- **Source location (`arXiv:2604.13089v1`)**: Section 1.4, equations `(1.2)–(1.3)` for
  $\mathcal{D}$ (`main.tex:246`).
- **Note**: For $\mathcal{C}$, continuity on $[0, a]$ and $f(0) = 0$ ensure that agreement on
  $[0, a)$ forces $f(a) = g(a)$, making `(1.2)–(1.3)` a definite metric (`main.tex:244`,
  formalized by `instMetricSpaceContinuousBranchPoint`). For the finite-support space $\mathcal{D}$
  (`main.tex:246`), applying `(1.2)–(1.3)` directly without quotienting or forbidding isolated
  boundary jumps yields only a pseudometric: if $\alpha, \beta$ have length $a = b = 1$ and
  agree on $[0, 1)$ while $\alpha.\mathrm{fn}(1) \ne \beta.\mathrm{fn}(1)$ (or have length $0$ with
  $\alpha.\mathrm{fn}(0) \ne \beta.\mathrm{fn}(0)$), then $c(\alpha, \beta) = \sup [0, 1) = 1$ and
  $d_{\mathcal{D}}(\alpha, \beta) = (1 - 1) + (1 - 1) = 0$.
- **Formal verification & resolution**:
  - `finiteSupportBranchPoint_branchDist_eq_zero_ne` (`Papers/arxiv-2604.13089/BranchSpaces.lean`)
    exhibits $\alpha \ne \beta$ of length $1$ with $\alpha.\mathrm{fn} = \mathbf{1}_{\{1\}}$,
    $\beta.\mathrm{fn} = 0$, and `α.branchDist β = 0`.
  - `BranchSpaces.lean` equips `FiniteSupportBranchPoint` with a canonical `PseudoMetricSpace`
    instance and defines the separation quotient `FiniteSupportBranchSpace:= SeparationQuotient
    FiniteSupportBranchPoint` carrying the canonical `MetricSpace`.

### 8. Minor Typographical Slips in Equations (5.3), (5.7), and (6.2)

- **Source location (`arXiv:2604.13089v1`)**: Section 5, `(5.3)` and `(5.7)` (`main.tex:651,
  674`), and Section 6, `(6.2)` (`main.tex:750`).
- **Note**:
  1. Equation `(5.3)` prints $j = \beta, 1$ as the lower index of the finite sum $s_{\omega+i} =
     s_\omega + \sum_{j=\beta,1}^i c_{\omega+j} a_{\lambda_{\omega+j}}$ instead of $j = 0$.
  2. Equation `(5.7)` (`main.tex:676–679`) writes the final realization formula
     $s_\alpha = a_{(c_i, \lambda_i), i < \alpha}$ as for a limit ordinal $\alpha$, whereas when
     $\alpha = \gamma + 1$ is a successor ordinal the construction already realizes the series at the
     successor step `s_\gamma + c_\gamma a_{\lambda_\gamma}`. `theorem_5_1_realize_series` handles
     both limit and successor ordinals uniformly via `Ordinal.limitRecOn`.
  3. Equation `(6.2)` (`main.tex:750`) prints $0 \le t \le g - h$ for the first branch cutoff
     $0 \le t \le g_1 - h$ (matching `(6.1)` immediately above); `explicitTreeGeodesic` in
     `RealTreeStructure.lean` uses $g_1 - h$.

## Source & Attribution

- **Title**: On the Structure of Asymptotic Space of the Lobachevsky Plane
- **Authors**: Alexander Shnirelman (Concordia University, Montreal, Canada)
- **Public Domain Dedication / Copyright**: Dedicated to the public domain under CC0 1.0 Universal
  (no copyright asserted by the author).
- **Source**: <https://arxiv.org/abs/2604.13089> (`arXiv:2604.13089v1`, submitted 2026-04-05,
  updated 2026-04-16; local snapshot in `main.tex`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: In accordance with Section 4(b) of CC0 1.0 Universal, the original
  work and this formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation
  (`Papers/arxiv-2604.13089.lean`, `Papers/arxiv-2604.13089/*.lean`, and `README.md`)
  are an AI-generated adaptation translating the mathematical definitions, constructions, and proofs
  of `arXiv:2604.13089v1` into Lean 4. No endorsement by or affiliation with the original author is
  implied.

## Mathematical Scope

- **Coverage**: All formalizable definitions, examples, lemmas, propositions, and theorems across
  Sections 1–6 of `arXiv:2604.13089v1` are formalized faithfully on canonical carriers
  (`TauCeti.PoincareDisc`, `Filter.Germ`, `ArchimedeanClass`, `FirstOrder.Language`,
  `TauCeti.IsGeodesicSpace`, `Metric.IsRealTree`, `EuclideanDisk2`, `TauCeti.SmoothTwoForm`), and
  the open conjecture on groups of area-preserving diffeomorphisms and symplectomorphisms
  (`main.tex:283–284`) is stated as a `Prop` predicate (`ShnirelmanLargeSpaceConjecture`).
- **Scope & Clarifications**:
  - **Hyperbolic distance normalization**: As documented in `## Formalization Notes` §1, equation (2.1) defines
    the curvature-$-4$ Poincaré disk distance $d(z_1, z_2) = \frac{1}{2}\log\frac{1+A}{1-A}$,
    whereas the polar radial parameter $\rho$ and asymptotic formulas (2.10)–(2.12), (4.10)–(4.15)
    use the curvature-$-1$ metric $2d$. All hyperbolic asymptotic spaces and embeddings use
    `TauCeti.PoincareDisc` with the exact factor $2 \cdot \operatorname{dist}_{\mathcal{H}}$.
  - **Saturated models & elementary equivalence**: Theorem 5.1 and Theorem 6.2 take an explicit
    saturation hypothesis `nonstandardRealLanguage.IsSaturated K` (matching `main.tex:620`, which
    notes that existence of saturated models of power $\aleph_i$ relies on the Generalized Continuum
    Hypothesis), Theorem 6.1 holds more generally under
    `nonstandardRealLanguage.ElementarilyEquivalent ℝ K`, and `ElementaryTransfer` / `ExtendedModel`
    construct iterated ultrapower elementary extensions $M \prec M'$ unconditionally under standard
    Lean axioms.

## Module Structure

| Module | Source Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2604.13089.lean` | All | Root barrel importing all 18 modules |
| `LobachevskyGeometry.lean` | §2 (`295–369`) | Polar coordinates on `TauCeti.PoincareDisc`, formulas (2.1)–(2.12), and counterexamples |
| `NonstandardModel.lean` | §1 (`51–217`) | `NonstandardRealExt`, ultraproduct germs, `AsymptoticSpace` (Def. 1.1), Examples 1–2 |
| `AsymptoticExamples.lean` | §1 (`218–230`) | Examples 3–4 ($\{2^n\}$ and $\{2^{2^n}\}$), concrete branch witnesses, and $c=1$ counterexample |
| `BranchSpaces.lean` | §1.4 (`232–246`) | Branch spaces $\mathcal{C}$ (`MetricSpace`), $\mathcal{D}$ (`PseudoMetricSpace` & quotient), non-definiteness witness |
| `NonstandardDecomposition.lean` | §3 (`370–464`) | Archimedean group $\Lambda$, Hirshfeld well-order, Lemma 3.1, `(3.1)` counterexample, Theorem 3.1, ${}^*S^1$ |
| `AsymptoticTreeSpace.lean` | §4.1–4.3 (`465–508`) | Height $g(\lambda)$ (4.4), branch functions, metric space $\mathcal{F}_M$ (4.5)–(4.6) |
| `HyperbolicTreeIsometry.lean` | §4.4 (`509–571`) | Isometric embedding $\mathcal{H}_{0,M} \hookrightarrow \mathcal{F}_M$ (Theorem 4.1) |
| `ModelExtension.lean` | §4.5 (`577–590`) | First-order language $\mathcal{L}$ and elementary field transfer |
| `ElementaryTransfer.lean` | §4.5 (`577–590`) | Elementary embedding transfer of `NonstandardRealExt` structures |
| `SpectralRealization.lean` | §4.5, §5 (`579–588, 625`) | Synthesis of transfinite spectral series in saturated / extended models |
| `ExtendedModel.lean` | §4.5 (`577–600`) | Iterated ultrapower tower $M \prec M'$ and embedding $\mathcal{F}_M \hookrightarrow \mathcal{H}_{0,M'}$ (Theorem 4.2) |
| `SaturatedModel.lean` | §5 (`602–701`) | Spectral realization in saturated models (Theorem 5.1) and $\mathcal{H}_{0,M} \simeq_i \mathcal{F}_M$ |
| `MoebiusPolarTranslation.lean` | §6.1 (`715–725`) | First-order encoding and transfer of Poincaré disk Möbius translations |
| `HyperbolicHomogeneity.lean` | §6.1 (`709–725`) | Transitivity of isometries on $\mathcal{H}_{0,M}$ (Theorem 6.1) |
| `RealTreeStructure.lean` | §6.2 (`728–765`) | Explicit geodesics (6.1)–(6.2), unique geodesics, `Metric.IsRealTree` (Theorem 6.2) |
| `AreaPreservingDiskDiff.lean` | §1.7 (`283`) | Smooth area-preserving diffeomorphisms of $D^2$ with intrinsic $L^2$ `MetricSpace` and rotation witness |
| `HamiltonianHoferMetric.lean` | §1.7 (`283–284`) | Smooth Hamiltonian diffeomorphisms `HamiltonianDiff` with Hofer `PseudoMetricSpace` and $S^2$ witness |
| `LargeSpaceConjecture.lean` | §1.7 (`281–285`) | `IsAsymptoticallyLargerThan`, Poincaré disk witness under saturation, and `ShnirelmanLargeSpaceConjecture` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_13089'
lake exe axioms --module 'Papers.arxiv_2604_13089'
```

## Theorem & Result Correspondence

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1.1 (`main.tex:171–187`) | `NonstandardRealExt`, `FiniteGalaxy`, `AsymptoticSpace` (`NonstandardModel.lean:67–358`) | Pointed metric space `(X, d, O)`, nonstandard extension `K` with `[NonstandardRealExt K]`, infinitesimal `ε > 0`; instantiated on ultraproduct germs `Filter.Germ (U : Filter ι) ℝ` via `instNonstandardRealExtGerm`. | Constructs the finite galaxy `Y = {y \mid st(ε · *d(O, y)) < ∞}` and quotient metric space `AsymptoticSpace` with metric `δ(x, y) = st(ε · *d(x, y))`. | `Filter.Germ`, `ArchimedeanClass`, `stdPart`, `Quotient` (`MetricSpace` instance). | Universe-polymorphic `X : Type*`, `ι : Type*`; genuine `MetricSpace` quotient; no bare-type or oracle surrogates. | FAITHFUL |
| Example 1 (`main.tex:200`) | `example1_euclideanSpace_isometryEquiv` (`NonstandardModel.lean:442`) | Ultrafilter `U : Ultrafilter ι`, positive infinitesimal `ε : Filter.Germ (U : Filter ι) ℝ`, dimension `n : ℕ`. | Constructs an explicit surjective isometry `AsymptoticSpace U (0 : EuclideanSpace ℝ (Fin n)) hε.le ≃ᵢ EuclideanSpace ℝ (Fin n)`. | `EuclideanSpace ℝ (Fin n)`, `IsometryEquiv`, `AsymptoticSpace`. | Holds for arbitrary `n : ℕ` (including `n ≥ 2`, not only `n = 0/1`); uses canonical `EuclideanSpace`. | FAITHFUL |
| Example 2 (`main.tex:202–216`) | `example2_int_isometryEquiv` (`NonstandardModel.lean:580`) | Ultrafilter `U : Ultrafilter ι`, positive infinitesimal `ε : Filter.Germ (U : Filter ι) ℝ`. | Constructs an explicit surjective isometry `AsymptoticSpace U (0 : ℤ) hε.le ≃ᵢ ℝ` via the integer-part rounding map `⌊x / ε⌋`. | `ℤ`, `ℝ`, `IsometryEquiv`, `AsymptoticSpace`. | Follows exact rounding proof `main.tex:204–216` (`(1.1)`); no external hypotheses. | FAITHFUL |
| Example 3 (`main.tex:218`) | `example3_twoPow_isometryEquiv`, `example3_stdPart_one_counterexample` (`AsymptoticExamples.lean:64, 1190`) | Ultrafilter `U : Ultrafilter ι`, positive infinitesimal `ε : Filter.Germ (U : Filter ι) ℝ` on `X = {2^n : n ∈ ℕ}` with basepoint `O = 1`. | Proves `∃ c ∈ Set.Ico (1/2 : ℝ) 1, Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0} ∪ Set.range (fun k : ℤ ↦ c * (2 : ℝ) ^ k)))`; documents and disproves strict `< 1` before exponent shift (`## Formalization Notes` §3). | `Set.Ico`, `IsometryEquiv`, `AsymptoticSpace`, `stdPart`. | Non-vacuous on all ultraproduct infinitesimals; handles boundary `st(ε · 2^n) = 1` via exponent shift. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Example 4 (`main.tex:220–225`) | `example4_twoPowTwoPow_dichotomy`, `example4_twoPowTwoPow_nonempty_pair_witness`, `example4_twoPowTwoPow_singleton_witness` (`AsymptoticExamples.lean:463, 818, 947`) | Ultrafilter `U : Ultrafilter ι`, positive infinitesimal `ε : Filter.Germ (U : Filter ι) ℝ` on `X = {2^(2^n) : n ∈ ℕ}` with basepoint `O = 2` (repairing typo `𝒳_+` to `ℕ`). | Proves the exact two-case dichotomy: either `AsymptoticSpace U O hε.le ≃ᵢ ({0} : Set ℝ)` or `∃ c > 0, Nonempty (AsymptoticSpace U O hε.le ≃ᵢ ({0, c} : Set ℝ))`, and constructs concrete ultraproduct witnesses for both branches. | `IsometryEquiv`, `AsymptoticSpace`, `stdPart`. | Both branches inhabited (for `ε = (2^(2^n))⁻¹` vs `ε = (2^(2^n + n))⁻¹`); repairs `𝒳_+` slip. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Equations (1.2)–(1.3) (`main.tex:232–246`) | `ContinuousBranchPoint`, `FiniteSupportBranchPoint`, `FiniteSupportBranchSpace`, `sepMoment`, `branchDist`, `finiteSupportBranchPoint_branchDist_eq_zero_ne` (`BranchSpaces.lean:43–376`) | Pairs `(f, a)` with `a ≥ 0` and either `ContinuousOn f [0, a]`, `f(0) = 0` (`𝒞`) or `{x \mid f(x) ≠ 0}.Finite` (`𝒟`). | Defines moment of separation `c = sSup {s ∈ [0, min a b] \mid ∀ x ∈ [0, s], f x = g x}` and branch distance `d = (a - c) + (b - c)`, proving `MetricSpace ContinuousBranchPoint`, `PseudoMetricSpace FiniteSupportBranchPoint`, quotient `MetricSpace FiniteSupportBranchSpace`, and the zero-distance counterexample (`## Formalization Notes` §7). | `ContinuousOn`, `Set.Finite`, `sSup`, `Set.Icc`, `SeparationQuotient`. | Guarded `sSup` on bounded `[0, min a b]` avoiding `sSup ∅` junk values; distinguishes definite metric `𝒞` from pseudometric `𝒟` before quotienting. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Conjecture (`main.tex:281–285`) | `EuclideanDisk2`, `AreaPreservingDiskDiff`, `areaPreservingDiskDiff_nontrivial` (`AreaPreservingDiskDiff.lean:65–998`), `HamiltonianDiff`, `hoferDist`, `hamiltonianDiff_sphere_nontrivial` (`HamiltonianHoferMetric.lean:54–595`), `IsAsymptoticallyLargerThan`, `isAsymptoticallyLargerThan_poincareDisc_of_isSaturated`, `ShnirelmanLargeSpaceConjecture` (`LargeSpaceConjecture.lean:50–547`) | Pointed pseudometric space `(X, O)`, ultrafilter `U`, positive infinitesimal `ε`, `AreaPreservingDiskDiff` (`Diff_{area,0}(D²)` with $L^2$ metric), and `HamiltonianDiff σ` (on closed positive-dimensional symplectic manifolds `(M, σ)` with Hofer pseudometric). | States `IsAsymptoticallyLargerThan` (`∃ ι_emb : ℱ_M → AsymptoticSpace U O hε.le, Isometry ι_emb`), proves `TauCeti.PoincareDisc` is asymptotically large under saturation (`isAsymptoticallyLargerThan_poincareDisc_of_isSaturated`), proves non-vacuity of both diffeomorphism groups, and states `ShnirelmanLargeSpaceConjecture` strictly as a `Prop` predicate. | `TauCeti.PoincareDisc`, `EuclideanDisk2`, `TauCeti.SmoothTwoForm`, `TauCeti.Floer.hoferOscillation`, `AsymptoticTreeSpace`, `Isometry`. | Canonical manifolds/symplectic flows (no toy surrogates); universe-polymorphic `E H M`; non-vacuity witnesses on `D²`, `S²`, and `PoincareDisc`; zero custom axioms. | FAITHFUL |
| Equations (2.1)–(2.12) (`main.tex:297–368`) | `poincarePolarPoint`, `cosh_two_mul_dist_poincarePolarPoint`, `polarCrossRatioSq_eq_tanh_sq_dist`, `rescaled_two_mul_dist_poincarePolarPoint_asymptotic`, `poincare_dist_factor_two_counterexample`, `eq_2_7_exponent_sign_counterexample` (`LobachevskyGeometry.lean:78–615`) | Polar coordinates `(ρ, φ)` on `TauCeti.PoincareDisc` (`ρᵢ = N Rᵢ`, `φ₁ - φ₂ = e^(-N Φ)` with `R₁, R₂ ≥ 0`, `Φ > 0`, `N → ∞`). | Proves exact polar law of cosines, cross-ratio identity `A² = tanh² d`, uniform `O(1/N)` error bound, and limit `N⁻¹ (2 d(x₁, x₂)) → max(\lvert R₁ - R₂ \rvert, R₁ + R₂ - 2Φ)`; verifies curvature-`-4` vs `-1` factor `2` and `(2.7)` sign slip. | `TauCeti.PoincareDisc`, `Complex.UnitDisc.toPoincare`, `Real.cosh`, `Real.tanh`, `Filter.Tendsto`. | Uses canonical `TauCeti.PoincareDisc`; explicit factor `2d` repairs curvature normalization; counterexamples compile. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Equations (3.1)–(3.3) & Lemma 3.1 (`main.tex:374–426`) | `ArchClassGroup`, `hirshfeldOrd`, `partialSumSeq`, `remSeq`, `classSeq`, `coeffSeq`, `spectrumSet`, `spectralCoeff`, `decomposition_unique`, `eq_3_1_abs_counterexample` (`NonstandardDecomposition.lean:70–660, 961`) | Nonstandard extension `K` with `[LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]`, `x y : K`. | Constructs Hirshfeld well-ordering, transfinite spectral decomposition `(cᵢ, λᵢ)` via `Ordinal.wf`, proves `decomposition_unique`, and disproves the printed `(3.1)` absolute-value bars at `x = -1` (`## Formalization Notes` §5). | `ArchimedeanClass`, `WellOrderingRel`, `Ordinal`, `stdPart`. | Universe-polymorphic `K : Type u`; coherent transfinite choices via `hirshfeldMin`; signed partial-sum update repairs `(3.1)`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 3.1 (`main.tex:434–443`) | `card_spectrumSet_lt` (`NonstandardDecomposition.lean:804`) | Nonstandard extension `K : Type u` with `[NonstandardRealExt K]`, element `x : K`. | Proves `Cardinal.mk (spectrumSet K x) < Cardinal.mk K` via strict monotonicity of limit-stage Hirshfeld ordinals `φ(s_β) < φ(s_γ) < φ(x) < #K`. | `Cardinal.mk`, `Ordinal`, `spectrumSet`. | Universe-polymorphic `Type u`; follows Hirshfeld's ordinal-bounding proof `main.tex:437–443` verbatim. | FAITHFUL |
| Nonstandard Circle ${}^*S^1$ (`main.tex:457–464`) | `NonstandardCircle`, `circleStdPart`, `circleInfinitesimalPart`, `circleSpectralCoeff` (`NonstandardDecomposition.lean:1006–1059`) | Nonstandard extension `K : Type u` with `[NonstandardRealExt K]`, `θ : NonstandardCircle K` (`[0, *2π)`). | Decomposes `θ` into standard part `circleStdPart K θ ∈ [0, 2π)` and infinitesimal remainder `circleInfinitesimalPart K θ`, assigning spectral coefficients on `Λ_{< 1}`. | `Set.Ico`, `stdPart`, `spectralCoeff`. | Identifies `0` and `*2π` cleanly via `[0, *2π)` with `circleStdPart = 0` when `st(θ) ∈ {0, 2π}`. | FAITHFUL |
| Equations (4.4)–(4.6) (`main.tex:491–507`) | `heightOfClass`, `AsymptoticFunctionData`, `treeBranchHeight`, `treePseudoDist`, `AsymptoticTreeSpace` (`AsymptoticTreeSpace.lean:422–855`) | Nonstandard extension `K : Type u`, positive infinitesimal `ε : K` (`0 < ArchimedeanClass.mk ε`). | Defines height `g(λ) = st(-ε · *log |a_λ|)` (repairing missing `|·|` in `(4.4)`, `## Formalization Notes` §6), well-ordered branch functions `AsymptoticFunctionData K ε`, branch height `treeBranchHeight`, and quotient `AsymptoticTreeSpace` ($\mathcal{F}_M$). | `ArchimedeanClass`, `WellFoundedGT`, `sSup`, `Quotient` (`MetricSpace` instance). | Genuine `MetricSpace` quotient; `sSup` guarded by `[0, min g₁ g₂]`; universe-polymorphic `K : Type u`. | SOURCE_ERRATA_REPAIRED |
| Theorem 4.1 (`main.tex:509–571`) | `HyperbolicAsympSpace`, `hyperbolicToTreeSpace`, `theorem_4_1_dist_eq`, `theorem_4_1_isometry` (`HyperbolicTreeIsometry.lean:60–1124`) | Nonstandard extension `K : Type u`, positive infinitesimal `ε : K` (`0 < ArchimedeanClass.mk ε`). | Constructs the canonical map `hyperbolicToTreeSpace : HyperbolicAsympSpace K hε_pos hε_inf → AsymptoticTreeSpace K hε_pos hε_inf` sending `[(ρ, φ)] ↦ (f_φ, λ(e^(-ρ)))` and proves `Isometry (hyperbolicToTreeSpace K hε_pos hε_inf)` (`2 · st(ε · *d(x₁, x₂)) = δ(f₁, f₂)`). | `HyperbolicAsympSpace`, `AsymptoticTreeSpace`, `Isometry`, `NonstandardCircle`. | Includes exact curvature-`-1` factor `2` (`## Formalization Notes` §1); handles all three cases `0 ≤ Φ ≤ ρ₁`, `ρ₁ < Φ ≤ ρ₂`, `ρ₂ < Φ`. | FAITHFUL |
| Theorem 4.2 (`main.tex:577–600`) | `ExtendedModel`, `extendedModelEmb`, `extendedArchClassEmb`, `treeToExtendedHyperbolicSpace`, `theorem_4_2_isometry` (`ExtendedModel.lean:56–1053`) | Nonstandard extension `K : Type u` (`[NonstandardRealExt K]`), positive infinitesimal `ε : K` (`0 < ArchimedeanClass.mk ε`). | Constructs an elementary extension `ExtendedModel K` (`K ≺ K'`) via transfinite ultraproducts of length `> #Λ_K` and an isometric embedding `treeToExtendedHyperbolicSpace : AsymptoticTreeSpace K hε_pos hε_inf → HyperbolicAsympSpace (ExtendedModel K) ...` (`Isometry`). | `FirstOrder.Language.ElementaryEmbedding`, `Filter.Ultrafilter`, `ExtendedModel`, `HyperbolicAsympSpace`. | Unconditional in ZFC under standard Lean axioms; preserves `ε` via elementary embedding `extendedModelEmb`. | FAITHFUL |
| Theorem 5.1 & Corollary (`main.tex:625–701`) | `theorem_5_1_realize_series`, `functionDataToGalaxyOfSaturated`, `saturated_hyperbolicAsympEquivTreeSpace` (`SaturatedModel.lean:59–386`) | Nonstandard extension `K : Type u` satisfying `nonstandardRealLanguage.IsSaturated K`, decreasing sequence `(λᵢ)_{i < α}` in `Λ_K` with `#α < #K`, coefficients `cᵢ : ℝ`, and positive infinitesimal `ε : K`. | Proves `∃ x : K, spectrumSet K x = Set.range λ_seq ∧ ∀ i, spectralCoeff K x (λ_seq i) = c_seq i` (Theorem 5.1) and constructs a surjective isometry `HyperbolicAsympSpace K hε_pos hε_inf ≃ᵢ AsymptoticTreeSpace K hε_pos hε_inf` (repairing `(5.3)/(5.7)` slips, `## Formalization Notes` §8). | `FirstOrder.Language.IsSaturated`, `IsometryEquiv`, `HyperbolicAsympSpace`, `AsymptoticTreeSpace`. | Explicit `IsSaturated K` hypothesis matches `main.tex:618–622`; uses type realization of `\|x - s_γ\| < \|a_{λ_γ}\|`. | SOURCE_ERRATA_REPAIRED |
| Theorem 6.1 (`main.tex:712–725`) | `hyperbolicTranslation`, `hyperbolicAsympTranslation`, `theorem_6_1_isometry_transitive` (`HyperbolicHomogeneity.lean:54–550`) | Nonstandard extension `K : Type u` satisfying `nonstandardRealLanguage.ElementarilyEquivalent ℝ K` (generalizing the saturated-model hypothesis), positive infinitesimal `ε : K`, and `y₁ y₂ : HyperbolicAsympSpace K hε_pos hε_inf`. | Transfers Poincaré disk Möbius translations `z ↦ (z - a)/(1 - ā z)` in polar coordinates to `K`, shows translations by finitely remote points preserve the finite galaxy and act by isometries on `HyperbolicAsympSpace`, and proves `∃ φ : HyperbolicAsympSpace K hε_pos hε_inf ≃ᵢ HyperbolicAsympSpace K hε_pos hε_inf, φ y₁ = y₂`. | `TauCeti.unitDiscMoebius`, `MoebiusPolarTranslationRel`, `IsometryEquiv`, `FirstOrder.Language.ElementarilyEquivalent`. | Concrete `IsometryEquiv` witness (not an abstract group action); full group-invariance proved via first-order transfer; holds for every `K ≡ ℝ`. | GENERALIZES |
| Equations (6.1)–(6.2) & Theorem 6.2 (`main.tex:728–765`) | `explicitTreeGeodesic`, `isGeodesicSegment_explicitTreeGeodesic`, `instIsGeodesicSpaceAsymptoticTreeSpace`, `theorem_6_2_isRealTree_treeSpace`, `theorem_6_2_geodesic_unique`, `theorem_6_2_isRealTree_hyperbolicAsympSpace` (`RealTreeStructure.lean:295–581`) | Nonstandard extension `K : Type u`, positive infinitesimal `ε : K` (and `nonstandardRealLanguage.IsSaturated K` for `HyperbolicAsympSpace`). | Constructs the explicit piecewise geodesic `γ_{x,y}` of length `(g₁ - h) + (g₂ - h)` (using `g₁ - h` in `(6.2)`, `## Formalization Notes` §8), proves `TauCeti.IsGeodesicSpace`, proves `Metric.IsRealTree (AsymptoticTreeSpace K hε_pos hε_inf)` and geodesic uniqueness, and transports `Metric.IsRealTree` to `HyperbolicAsympSpace K hε_pos hε_inf`. | `TauCeti.IsGeodesicSegment`, `TauCeti.IsGeodesicSpace`, `Metric.IsRealTree`, `Metric.isGromovHyperbolicWith_iff_four_point`. | Uses canonical `TauCeti.IsGeodesicSpace` and `PaperLib` `Metric.IsRealTree`; universe-polymorphic `K : Type u`. | SOURCE_ERRATA_REPAIRED |

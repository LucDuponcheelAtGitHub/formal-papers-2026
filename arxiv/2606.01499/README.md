# Realizing Arbitrary Depth (`arXiv:2606.01499v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ethan Akin, *Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Stretched suspension wandering and chain-reach equalities (`theo2.01`(iii) / `eq2.05`, `Arbitrary_Depth-2026-rev2.tex`, lines 505–511)**
   - **Compiled statement**: For $x \in D_k$ and $i \in [-k, k]$ (using the paper's $1$-based piece indexing $k \ge 1$, corresponding to $0$-based `P.piece k` with interval $[-(k + 1), k + 1]$ in Lean), `eq2.05` writes
     $$\pi^{-1}(\mathcal{N}f(x)) = \mathcal{N}(sf)(x, i), \qquad \pi^{-1}(\mathcal{C}f(x)) = \mathcal{C}(sf)(x, i).$$
   - **Note**: Whenever $i < k$ (in $1$-based indexing; or $i < k + 1$ in Lean's $0$-based indexing), forward iterates of $(x, i)$ under $sf$ step through the fiber segment $\{(x, j) \mid i < j \le k\}$ before $x$ maps to $f(x)$. Therefore $\mathcal{O}(sf)(x, i)$, and hence $\mathcal{N}(sf)(x, i)$ and $\mathcal{C}(sf)(x, i)$, always contain $(x, j)$ for every $j$ with $i < j \le k$, even when $x \notin \mathcal{C}f(x)$ (and hence $x \notin \mathcal{N}f(x)$). In such cases $(x, j) \notin \pi^{-1}(\mathcal{C}f(x))$ and $(x, j) \notin \pi^{-1}(\mathcal{N}f(x))$, so the reverse inclusions $\mathcal{N}(sf)(x, i) \subseteq \pi^{-1}(\mathcal{N}f(x))$ and $\mathcal{C}(sf)(x, i) \subseteq \pi^{-1}(\mathcal{C}f(x))$ do not hold in general. (The $\omega$- and $\alpha$-limit set equalities in `eq2.05` and the pointwise recurrence, nonwandering, and chain-recurrence equivalences immediately following `eq2.05` in `theo2.01`(iii) hold as written, since $(x, i)$ itself is not strictly above $i$ in its own fiber.)
   - **Formal counterexample (`Errata.lean`)**: Let `TwoPointZ` be the two-point compactification $\mathbb{Z} \cup \{-\infty, +\infty\}$ with translation homeomorphism `twoPointZShift` ($m \mapsto m + 1$, $\pm\infty \mapsto \pm\infty$), non-isolated fixed basepoint `twoPointZBase := +∞`, and nonempty clopen partition `twoPointZPartition` with $D_1 = \{-\infty\} \cup \{m \in \mathbb{Z} \mid m \le 0\}$ (written `({false} ×ˢ Set.univ) ∪ {(true, 0)}` in `piece 0`) and $D_{m+1} = \{m\}$ for $m \ge 1$. For $x_0 = 0 \in D_1$ and $i = 0 < 1$, the shifted point $sf(x_0, 0) = (x_0, 1)$ lies in $\mathcal{O}(sf)(x_0, 0) \subseteq \mathcal{N}(sf)(x_0, 0) \subseteq \mathcal{C}(sf)(x_0, 0)$, whereas the clopen forward-invariant neighborhood $\{n \in \mathbb{Z} \mid n \ge 1\} \cup \{+\infty\}$ separates $0$ from $\mathcal{C}f(0)$, giving $0 \notin \mathcal{C}f(0)$ and $0 \notin \mathcal{N}f(0)$. Theorems `eq205_wandersTo_counterexample` and `eq205_chainReaches_counterexample` verify that every hypothesis of `theo2.01` holds on this system while both literal set equalities fail.
   - **Amended statements (`StretchedSuspensionLimits.lean`, `StretchedSuspension.lean`)**: Theorems `wandersTo_stretchedHomeo` and `chainReaches_stretchedHomeo` state and prove the exact identities including the forward fiber segment:
     $$\mathcal{N}(sf)(x, i) = \pi^{-1}(\mathcal{N}f(x)) \cup \{(x, j) \mid i < j \le k\},$$
     $$\mathcal{C}(sf)(x, i) = \pi^{-1}(\mathcal{C}f(x)) \cup \{(x, j) \mid i < j \le k\}$$
     (written with upper bound `k + 1` in Lean's $0$-indexed `P.piece k`). All downstream deductions (`isNonwanderingPt_stretchedHomeo_iff`, `isChainRecurrentPt_stretchedHomeo_iff`, `theo2.01`(vi), `theo3.04`(b), and `theo0.02`) follow from these amended identities.

## Source & Attribution

- **Title**: *Realizing Arbitrary Depth*
- **Author(s)**: Ethan Akin
- **Copyright**: Copyright © 2026 Ethan Akin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01499v2 (`arXiv:2606.01499v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All formalizable definitions, propositions, lemmas, theorems, corollaries, and separating examples from Sections 1–4 of `Arbitrary_Depth-2026-rev2.tex` are formalized without `sorry` and without custom axioms:

- **Main realization theorem (`theo0.02`)**: `realize_arbitrary_depth` and `realize_arbitrary_depth_of_card_le` in `Depth.lean` construct, for every countable ordinal $\theta < \omega_1$, a compact metrizable dynamical system $(X^\theta, f^\theta)$ with fixed basepoint $e^\theta$ that is totally simple, has nontrivial simple stages $(X^\theta_\alpha, f^\theta|_{X^\theta_\alpha})$ for all $\alpha < \theta$, reaches $\{e^\theta\}$ at stage $\theta$, and satisfies $\theta_{\mathrm{BL}}(X^\theta) = \theta_{\mathrm{BL}\pm}(X^\theta) = \theta_{\mathrm{BN}}(X^\theta) = \theta$ and $\theta_{\mathrm{CB}}(X^\theta) = \theta + 1$.
- **Attachment-union comparison (`eq3.06`)**: `ySpace`, `yHomeo`, `depthBL_yHomeo_of_lt_omega0`, and `depthBL_yHomeo_of_omega0_le` verify that Takens attachment yields $\theta_{\mathrm{BL}}(Y^\alpha) = \alpha$ for $\alpha < \omega$ and $\theta_{\mathrm{BL}}(Y^\alpha) = \omega$ for $\omega \le \alpha < \omega_1$.
- **Separating examples (`ex3.01`, `ex3.02`)**: `Examples.lean` constructs the Shapovalov-type subshift proving $z_{\mathrm{BL}\pm} \subsetneq z_{\mathrm{BN}}$ (`blPMStep_ssubset_nonwanderingSet_ex301Homeo`), the alternative attachment proving $z_{\mathrm{BL}} \subsetneq z_{\mathrm{BL}\pm}$ (`blStep_ssubset_blPMStep_ex302Alt`), and the subshift `[c]` proving $z_{\mathrm{BL}} \subsetneq z_{\mathrm{BL}\pm}$ (`blStep_ssubset_blPMStep_ex302Homeo`).
- **Statement discrepancy (`theo2.01`(iii) / `eq2.05`)**: The literal wandering and chain-reach equalities $\mathcal{N}(sf)(x, i) = \pi^{-1}(\mathcal{N}f(x))$ and $\mathcal{C}(sf)(x, i) = \pi^{-1}(\mathcal{C}f(x))$ omit the forward fiber segment $\{(x, j) \mid i < j \le k\}$ when $x \in D_k$ and $i < k$. `Errata.lean` provides explicit counterexamples under all hypotheses of `theo2.01` (`eq205_wandersTo_counterexample`, `eq205_chainReaches_counterexample`), while `wandersTo_stretchedHomeo` and `chainReaches_stretchedHomeo` prove the exact amended identities. All pointwise recurrence, nonwandering, and chain-recurrence equivalences in `theo2.01`(iii) hold as written. See `## Formalization Notes`.

*(Note on unformalized remark: the closing heuristic remark around `eq3.09` mentioning uncountable spin constructions from Akin–Glasner is outside the paper's numbered theorems and constructions and is not formalized.)*

## Module Map

| Module | Mathematical Content | Source Anchors |
|:--- |:--- |:--- |
| `Papers/arxiv-2606.01499.lean` | Umbrella module re-exporting all submodules | Sections 1–4 |
| `RecurrenceBase.lean` | $\mathbb{Z}^*$ ultrametric, closure/$\limsup$, orbits, $\omega$/$\alpha$-limit sets, $\mathcal{N}f$, $\mathcal{C}f$ | `eq1.00`, `eq1.03`, `eq1.05`, `eq1.07`, `eq1.09` |
| `Recurrence.lean` | Minimal, topologically transitive, central, chain transitive systems; $G_\delta$ formulas; unique-recurrent and $\omega$-limit chain transitivity; one-step operators | `def1.01`, `eq1.10`, `lem1.01a`, `theo1.02`, `eq3.01`–`eq3.02` |
| `Attachment.lean` | Asymptotic & full asymptotic chains, Takens attachment $(aX, af)$, Bowen–Sharkovsky theorem | `def1.03`, `lem1.04`, `eq1.11`–`eq1.13`, `theo1.05`, `cor1.06` |
| `StretchedSuspensionBase.lean` | Discrete $N$-fold suspension, clopen partitions, stretched suspension space $sX$, flip $T$, map $sf$ | `eq2.01`–`eq2.04` |
| `StretchedSuspensionLimits.lean` | Trivial suspension $s\{e\}$, symmetry, countability, $\omega$/$\alpha$-limit sets, repaired $\mathcal{N}(sf)$ | `theo2.01`(i)–(iv), `eq2.05` (repaired) |
| `StretchedSuspension.lean` | Repaired $\mathcal{C}(sf)$, pointwise recurrence equivalences, isolated points, transitivity, restrictions | `theo2.01`(iii), (v)–(vii), `eq2.05` (repaired) |
| `PointedUnion.lean` | Pointed union quotient of $\left(\bigsqcup_i X_i\right)^*$, metrizability, dynamical transfer, subspace isomorphism | `theo2.02`(i)–(vi) |
| `DepthBase.lean` | Transfinite operator iteration, countable stabilization, Birkhoff center comparison, countable Cantor–Bendixson depth | `eq0.01`, Section 1, `eq3.01`–`eq3.02` |
| `SimpleSystems.lean` | Simple and totally simple systems, subspace bridges, coincidence of Birkhoff depths | `def0.01`, `eq0.02`, `eq3.03`, `df3.03`, `eq3.04`–`eq3.05` |
| `SimplePreservation.lean` | Preservation of simplicity, total simplicity, and depth formulas under attachment, stretched suspension, and pointed union | `theo3.04`(a)–(c) |
| `Depth.lean` | Hierarchies $(Y^\alpha, g^\alpha)$ and $(X^\alpha, f^\alpha)$, depth formulas, and main realization theorem | `eq3.06`–`eq3.08`, `theo0.02` |
| `Examples.lean` | Shapovalov-type subshift, alternative attachment, and dyadic-power subshift `[c]` | `ex3.01`, `ex3.02` |
| `Errata.lean` | Two-point $\mathbb{Z}$ counterexamples to literal wandering and chain-reach equalities | `theo2.01`(iii) / `eq2.05` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_01499'
```

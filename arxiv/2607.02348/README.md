# Eliminating Positive-Measure Level Sets by Small Lipschitz Perturbations (`arXiv:2607.02348v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Sorina Barza and Martin Lind, *Eliminating positive-measure level sets by small Lipschitz
> perturbations*, `arXiv:2607.02348v1` (`https://arxiv.org/abs/2607.02348`).

## Formalization Notes

All formal statements in Sorina Barza and Martin Lind, *Eliminating positive-measure level sets by
small Lipschitz perturbations* (`arXiv:2607.02348v1`, `Approximation.tex`) —
namely Theorem 1.1, Lemma 2.1, and Lemma 2.2 — hold in full generality as stated. Below we record
two minor boundary-case notes regarding internal proof steps in Section 2, together with their Lean
witnesses and repaired proof arguments.

### 1. Empty Positive-Measure Level-Value Set $B(u) = \emptyset$ in the Proof of Lemma 2.2

1. **Compiled source location (`arXiv:2607.02348v1`)**:
   `Approximation.tex`, Section 2, Proof of Lemma 2.2, lines 120 and 147–150:
   > *"Enumerate $B(u)=\{y_n\}$ and write $E_n=u^{-1}(y_n)$. Take $N\in\mathbb{N}$ such that
   > $\sum_{n>N}\mu(E_n)<\frac{\delta}{2}$ ... Set $h(x)=\sum_{n\le N}h_n(x)$, then
   > $\lvert h\rvert_{\mathrm{Lip}(I)}=\lambda$"*

2. **Explanation**:
   Lemma 2.2 assumes an arbitrary $u \in C(I)$ ($I = [a, b]$ with $a < b$), $\lambda > 0$, and
   $\delta > 0$, and asserts the existence of $h \in \mathrm{Lip}(I)$ with exact Lipschitz seminorm
   $\lvert h\rvert_{\mathrm{Lip}(I)} = \lambda$. When $u \in C(I)$ already has no level sets of
   positive Lebesgue measure — for instance $u(x) = x$ on $I = [0, 1]$ — the set
   $B(u) = \{y \in \mathbb{R} : \mu(u^{-1}(y)) > 0\}$ is empty, so any finite subcollection of
   $B(u)$ is empty and the sum $h = \sum_{n \le N} h_n$ vanishes identically, yielding
   $\lvert 0\rvert_{\mathrm{Lip}(I)} = 0 \neq \lambda$. Placing a single slope-$\lambda$ tent on a
   nonempty open subinterval $(a, a + \min((b - a)/2, \delta/3)) \subseteq (a, b)$ when the finite
   subcollection is empty achieves $\lvert h\rvert_{\mathrm{Lip}(I)} = \lambda$ while preserving
   $\mu(G) < \delta$ and $\mu((u + h)^{-1}(y) \setminus G) = 0$.

3. **Compiling Lean witness**:
   `Papers.arxiv_2607_02348.lipschitzSeminorm_sum_positiveLevelValues_idIccUnit_ne`
   (`Papers/arxiv_2607_02348/ConstructivePerturbation.lean`) verifies on $I = [0, 1]$ for
   $u = \mathrm{id}_{[0, 1]} \in C([0, 1])$ and every $\lambda > 0$ that every finite subset
   $F \subseteq B(u)$ satisfies $F = \emptyset$ and
   `Metric.lipschitzSeminorm (∑ y ∈ F, hFam y) ≠ lam`.

4. **Proved statement**:
   `Papers.arxiv_2607_02348.exists_lipschitz_eq_and_measurableSet_volume_lt` and
   `Papers.arxiv_2607_02348.exists_continuousMap_lipschitz_eq_and_norm_le`
   (`Papers/arxiv_2607_02348/ConstructivePerturbation.lean`) establish Lemma 2.2 in full
   generality for all $a < b$, $u \in C([a, b])$, $\lambda > 0$, and $\delta > 0$.

### 2. Boundary Points $\lvert g_0\rvert_{\mathrm{Lip}(I)} = \epsilon$ of $X_\epsilon$ and Strict Seminorm Bound in the Proof of Theorem 1.1

1. **Compiled source location (`arXiv:2607.02348v1`)**:
   `Approximation.tex`, Section 2, Proof of Theorem 1.1, lines 179, 239–243, and 263–266:
   > *"Fix $\epsilon>0$ and define $X_\epsilon=\{g\in\mathrm{Lip}(I): \lvert g\rvert_{\mathrm{Lip}(I)}\le\epsilon\}$."*
   > *"Take arbitrary $g_0\in X_\epsilon$ and arbitrary $r_0>0$ ... Applying Lemma 2.2 with
   > $u=f+g_0$ and $\lambda=\min\left(\frac{r_0}{b-a}, \epsilon-\lvert g_0\rvert_{\mathrm{Lip}(I)}\right),\quad \delta=\frac{1}{m}$"*
   > *"there exists $g_\epsilon\in X_\epsilon$ such that $g_\epsilon\in \bigcap_m F_m^C$."*

2. **Explanation**:
   When $g_0 \in X_\epsilon$ lies on the boundary $\lvert g_0\rvert_{\mathrm{Lip}(I)} = \epsilon$
   (for example $g_0(x) = \epsilon x$ on $I = [0, 1]$), the formula
   $\lambda = \min(r_0 / (b - a), \epsilon - \lvert g_0\rvert_{\mathrm{Lip}(I)})$ evaluates to $0$,
   so Lemma 2.2 (which requires $\lambda > 0$) cannot be applied directly to $u = f + g_0$. First
   contracting $g_0$ to $g_1 = (1 - \theta) g_0$ with a small $\theta \in (0, 1)$ so that
   $\lVert g_1 - g_0\rVert_\infty < r_0 / 2$ and
   $\lvert g_1\rvert_{\mathrm{Lip}(I)} \le (1 - \theta)\epsilon < \epsilon$ ensures
   $\epsilon - \lvert g_1\rvert_{\mathrm{Lip}(I)} > 0$, after which Lemma 2.2 applies cleanly.
   Likewise, running the Baire category argument on $X_{\epsilon / 2}$ ensures the strict inequality
   $\lvert g_\epsilon\rvert_{\mathrm{Lip}(I)} \le \epsilon / 2 < \epsilon$ asserted in Theorem 1.1
   rather than only $\lvert g_\epsilon\rvert_{\mathrm{Lip}(I)} \le \epsilon$.

3. **Compiling Lean witness**:
   `Papers.arxiv_2607_02348.min_div_lipschitzSeminorm_smul_idIccUnit_eq_zero`
   (`Papers/arxiv_2607_02348/LipschitzApproximation.lean`) verifies on $I = [0, 1]$ for all
   $\epsilon > 0$ and $r_0 > 0$ that $g_0(x) = \epsilon x$ belongs to `lipschitzBall 0 1 ε` while
   `min (r₀ / (1 - 0)) (ε - Metric.lipschitzSeminorm ⇑(ε • idIccUnit)) = 0`.

4. **Proved statements**:
   `Papers.arxiv_2607_02348.interior_preimage_largeLevelSetStratum_eq_empty`,
   `Papers.arxiv_2607_02348.dense_zeroLevelMeasure_in_lipschitzBall`,
   `Papers.arxiv_2607_02348.exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero`,
   `Papers.arxiv_2607_02348.exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero`, and
   `Papers.arxiv_2607_02348.exists_isLipschitz_real_volume_Icc_levelSet_eq_zero`
   (`Papers/arxiv_2607_02348/LipschitzApproximation.lean`) establish empty interior of each $F_m$
   in $X_\epsilon$, residual density in $X_\epsilon$, and Theorem 1.1 with strict bound
   $\lvert g_\epsilon\rvert_{\mathrm{Lip}(I)} < \epsilon$ in full generality.

## Source & Attribution

- **Title**: *Eliminating positive-measure level sets by small Lipschitz perturbations*
- **Authors / Creators**: Sorina Barza and Martin Lind (Department of Mathematics and Computer
  Science, Karlstad University, Karlstad, Sweden)
- **Source e-print**: `arXiv:2607.02348v1` — https://arxiv.org/abs/2607.02348 (submitted
  2026-07-02; `Approximation.tex`)
- **Copyright**: Copyright © 2026 Sorina Barza, Martin Lind (retained under the source license).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties of any kind
  as described in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2607_02348/`,
  `Papers/arxiv_2607_02348.lean`, and `README.md` constitute an AI-generated formal
  adaptation of `arXiv:2607.02348v1` into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by the original
  authors or Karlstad University.

## Scope & Foundations

- **Axiomatic foundation**: Proved completely under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
  open-conjecture hypotheses.
- **Namespace**: Every declaration in this formalization resides inside
  `namespace Papers.arxiv_2607_02348`.
- **Coverage**: Covers every definition, theorem, lemma, proof step, and motivating rearrangement
  consequence in `Approximation.tex` (Sections 1 and 2):
  - **Theorem 1.1**: For every $f \in C([a, b])$ and $\epsilon > 0$, there exists a Lipschitz
    function $g_\epsilon$ on $[a, b]$ with optimal Lipschitz seminorm
    $\lvert g_\epsilon\rvert_{\mathrm{Lip}([a, b])} < \epsilon$ such that every level set
    $\{x \in [a, b] : f(x) + g_\epsilon(x) = y\}$ ($y \in \mathbb{R}$) has Lebesgue measure zero.
  - **Rearrangement characterization & consequence (Section 1)**: Strict decrease of the
    non-increasing rearrangement $f^*$ on $(0, b - a]$ (both in the real-valued $\inf$ formulation
    of Section 1 and in `MeasureTheory.Measure.decreasingRearrangement`) is equivalent to all level
    sets of $f$ having Lebesgue measure zero; consequently every $f \in C([a, b])$ ($a < b$) admits
    an arbitrarily small Lipschitz perturbation with strictly decreasing rearrangement.
  - **Lemma 2.1**: Countability of the set $B(u)$ of positive-measure level values via the finite
    $(1/m)$-measure strata bound $\lvert B_m(u)\rvert \le m(b - a)$.
  - **Lemma 2.2**: Constructive open-set tent perturbation producing $h \in \mathrm{Lip}([a, b])$
    with $\lvert h\rvert_{\mathrm{Lip}([a, b])} = \lambda$,
    $\max_{[a, b]} \lvert h\rvert \le \lambda (b - a)$, and a measurable exceptional set $G$ of
    measure $< \delta$ outside which every level set of $u + h$ is null.

## Module Architecture

| Module | Scope (`Approximation.tex`) |
|:--- |:--- |
| `Papers/arxiv_2607_02348.lean` | Top-level module re-exporting all declarations of the formalization. |
| `Papers/arxiv_2607_02348/LevelSets.lean` | Difference-quotient characterization of `Metric.lipschitzSeminorm` on `Set.Icc a b` (Section 1, line 47); interval level sets `intervalLevelSet`, positive-measure level values `positiveLevelValues`, $(1/m)$-strata `levelValueStratum` with cardinality bound $\le m(b - a)$, Lemma 2.1 (lines 83–104), tail-measure truncation (line 123), and `[0, 1]` benchmark maps `idIccUnit` and `twoPlateauUnit`. |
| `Papers/arxiv_2607_02348/Rearrangement.lean` | Non-increasing rearrangement `intervalRearrangement` on $[a, b]$ (Section 1, line 65), bridge to `MeasureTheory.Measure.decreasingRearrangement`, exact zero-measure level-set equivalences for strict decrease on $(0, b - a]$ and $[0, b - a]$ (lines 67–68), and `[0, 1]` identity and constant benchmarks. |
| `Papers/arxiv_2607_02348/ConstructivePerturbation.lean` | Open-interval tent `openIntervalTent` ($\tau_{n,k}$, line 138) and open-set distance tent `openSetTent` with interval bridge `openSetTent_Ioo_eq`, exact Lipschitz seminorm evaluation, uniform bound, countable fibers on open sets, and Lemma 2.2 (lines 106–174). |
| `Papers/arxiv_2607_02348/LipschitzApproximation.lean` | Closed Lipschitz ball `lipschitzBall` ($X_\epsilon$) and closed nowhere-dense strata `largeLevelSetStratum` ($F_m$) in `C(Set.Icc a b, ℝ)` (lines 177–258), Baire category density `dense_zeroLevelMeasure_in_lipschitzBall` (lines 259–277), Theorem 1.1 (lines 50–58) in subtype, `C(Set.Icc a b, ℝ)`, and ambient `ℝ → ℝ` forms, strictly decreasing rearrangement corollaries (lines 68–69), and instantiation on `twoPlateauUnit`. |

## Source-to-Lean Correspondence

All Lean declarations below are in `namespace Papers.arxiv_2607_02348`.

| Source item (`Approximation.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, line 47: Lipschitz seminorm $\lvert f\rvert_{\mathrm{Lip}(I)} = \sup_{x \neq y \in I} \frac{\lvert f(x) - f(y)\rvert}{\lvert x - y\rvert}$ | `LevelSets.lean` | `lipschitzSeminorm_icc_eq_sSup_slope`, `isLipschitz_icc_iff_bddAbove_slope`, `lipschitzSeminorm_icc_eq_zero_of_ge` |
| Theorem 1.1 (lines 50–58): existence of $g_\epsilon \in \mathrm{Lip}(I)$ with $\lvert g_\epsilon\rvert_{\mathrm{Lip}(I)} < \epsilon$ and $\mu(\{x \in I : f(x) + g_\epsilon(x) = y\}) = 0$ for all $y \in \mathbb{R}$ | `LipschitzApproximation.lean` | `exists_isLipschitz_lipschitzSeminorm_lt_volume_levelSet_eq_zero`, `exists_continuousMap_lipschitzSeminorm_lt_volume_levelSet_eq_zero`, `exists_isLipschitz_real_volume_Icc_levelSet_eq_zero` |
| Section 1, lines 63–68: non-increasing rearrangement $f^*$ and equivalence between strict decrease of $f^*$ and zero-measure level sets | `Rearrangement.lean` | `intervalRearrangement`, `strictAntiOn_intervalRearrangement_Ioc_iff`, `strictAntiOn_intervalRearrangement_Ioo_iff`, `strictAntiOn_decreasingRearrangement_Icc_iff`, `strictAntiOn_comap_decreasingRearrangement_Icc_iff` |
| Section 1, lines 68–69: perturbation by arbitrarily small Lipschitz seminorm yielding strictly decreasing rearrangement | `LipschitzApproximation.lean` | `exists_isLipschitz_strictAntiOn_comap_decreasingRearrangement`, `exists_isLipschitz_strictAntiOn_intervalRearrangement`, `exists_perturbation_twoPlateauUnit` |
| Lemma 2.1 (lines 83–104): countability of $B(u)$ and finite bound $\lvert B_m(u)\rvert \le m(b - a)$ | `LevelSets.lean` | `countable_positiveLevelValues`, `countable_setOf_volume_intervalLevelSet_pos_of_nullMeasurable`, `countable_setOf_volume_intervalLevelSet_pos_continuousMap`, `countable_setOf_volume_Icc_levelSet_pos`, `finite_levelValueStratum`, `ncard_levelValueStratum_le` |
| Lemma 2.2 (lines 106–174): tent construction and existence of $(h, G)$ with $\lvert h\rvert_{\mathrm{Lip}(I)} = \lambda$, $\max_I \lvert h\rvert \le \lambda \lvert I\rvert$, $\mu(G) < \delta$, and $\mu((u + h)^{-1}(y) \setminus G) = 0$ | `ConstructivePerturbation.lean` | `openIntervalTent`, `openSetTent`, `openSetTent_Ioo_eq`, `exists_lipschitz_eq_and_measurableSet_volume_lt`, `exists_continuousMap_lipschitz_eq_and_norm_le` |
| Section 2, lines 177–277: closedness of $X_\epsilon$, closedness and empty interior of $F_m$, and Baire category residuality | `LipschitzApproximation.lean` | `lipschitzBall`, `isClosed_lipschitzBall`, `largeLevelSetStratum`, `isClosed_largeLevelSetStratum`, `interior_preimage_largeLevelSetStratum_eq_empty`, `dense_zeroLevelMeasure_in_lipschitzBall` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_02348
lake exe axioms --module Papers.arxiv_2607_02348
```

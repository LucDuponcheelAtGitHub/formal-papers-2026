# A Note on Attaining Diameter Two Properties in Lipschitz-Free Spaces (`arXiv:2604.05569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaan Kristjan Kaasik, *"A note on attaining diameter two properties in Lipschitz-free spaces"* (`arXiv:2604.05569v1`, 2026-04-07).

## Formalization Notes

Formalized source: Jaan Kristjan Kaasik, *"A note on attaining diameter two properties in Lipschitz-free spaces"*, `arXiv:2604.05569v1` (2026-04-07; `main.tex`).

---

### 1. Explicit `[Nontrivial M]` Hypothesis in Theorem 1.1 and Section 1 Separable Obstruction

* **Source location**: `main.tex`, Section 1, Theorem 1.1 (lines 107–119) and separable perfect-Daugavet obstruction (lines 124–129), in `arXiv:2604.05569v1`.
* **Mathematical observation**: Theorem 1.1 states its 8-way equivalence for any complete metric space $M$, implicitly assuming $M$ has at least two points ($\mathcal{F}(M) \neq \{0\}$) as is standard when studying diameter-two properties. On a one-point metric space (`Subsingleton M`), $M$ is vacuously a complete length space and $\mathcal{F}(M) = \{0\}$ has an empty dual unit sphere, so `HasDaugavetProperty`, `HasSD2P`, `HasLD2P`, `HasASD2P`, `HasALD2P`, `HasADLD2P`, and `HasPerfectDaugavetProperty` all hold vacuously, whereas `HasD2P` and `HasAD2P` fail because the closed unit ball $\{0\}$ is a nonempty weakly open subset of diameter $0 \neq 2$. Likewise, the Section 1 separable obstruction (`main.tex:126`) explicitly chooses a dense sequence $\{p_n : n \in \mathbb{N}\} \subset M \setminus \{0\}$, which requires $M \setminus \{0\} \neq \emptyset$.
* **Contrast declaration**: `Papers.arxiv_2604_05569.lipschitzFree_subsingleton_contrast` in `Papers/arxiv_2604_05569/Main.lean` (see also `NormedSpace.hasPerfectDaugavetProperty_lipschitzFree_punit` in `PaperLib/Analysis/LipschitzFree/Duality.lean`).
* **Formalized statements**: `Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae`, `hasD2P_lipschitzFree_iff_isLengthSpace`, `hasAD2P_lipschitzFree_iff_isLengthSpace`, and `Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction` make `[Nontrivial M]` explicit, while `Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae` (the 6-way equivalence of `(1), (2), (3), (5), (6), (8)`) and all slice-based pairwise equivalences (plus `hasAD2P_lipschitzFree_iff_hasD2P`) hold unconditionally without `[Nontrivial M]`.

---

### 2. Parameter Ordering vs. Distance Ordering Along Paths in Lemma 2.1

* **Source location**: `main.tex`, Section 2, Lemma 2.1 (lines 153–209), in `arXiv:2604.05569v1`.
* **Mathematical observation**: Lemma 2.1 states that for a length space $M$, $f \in S_{\mathrm{Lip}_0(M)}$, $\varepsilon > 0$, $r > 0$, $x \neq y$ in $M$ with $\langle f, m_{x,y} \rangle > 1 - \varepsilon$ and $r < d(x, y)$, and any path $\gamma \colon [0, 1] \to M$ with $\gamma(0) = x$ and $\gamma(1) = y$, every pair $u, v \in \mathrm{Im}\,\gamma$ satisfying $d(u, v) \ge r$ and $d(x, u) < d(x, v)$ satisfies
  \[
    \langle f, m_{u, v} \rangle > 1 - \frac{L(\gamma) - (1 - \varepsilon)\, d(x, y)}{r}.
  \]
  In the proof (lines 198–200), the inequality $d(x, u) + d(v, y) \le L(\gamma) - d(u, v)$ requires $u = \gamma(s)$ to precede $v = \gamma(t)$ in parameter order ($s \le t$) along $\gamma$. The metric condition $d(x, u) < d(x, v)$ alone does not prevent $\gamma$ from visiting $v$ before $u$: on $\ell_\infty^2 = (\mathbb{R}^2, \|\cdot\|_\infty)$ (a complete length space) with $x = (0, 0)$, $y = (10, 5)$, $v = (1, 6)$, $u = (5, 5)$, $\varepsilon = \tfrac{1}{10}$, $r = 4$, $f(p_1, p_2) = -p_1 \in S_{\mathrm{Lip}_0(\ell_\infty^2)}$, and the piecewise-affine path $\gamma$ traversing $x \to v \to u \to y$, one has $d(x, y) = 10$, $\langle f, m_{x, y} \rangle = 1 > 1 - \varepsilon$, $d(u, v) = 4 \ge r$, $d(x, u) = 5 < 6 = d(x, v)$, and $L(\gamma) = 6 + 4 + 5 = 15$, while
  \[
    \langle f, m_{u, v} \rangle = -1 \le -\frac{1}{2} = 1 - \frac{15 - \frac{9}{10} \cdot 10}{4}.
  \]
* **Counterexample declaration**: `Papers.arxiv_2604_05569.erratum_lemma_molecule_in_slice_counterexample` in `Papers/arxiv_2604_05569/ErrataWitnesses.lean`.
* **Formalized statement**: `Papers.arxiv_2604_05569.molecule_slice_along_path` in `Papers/arxiv_2604_05569/PathDecomposition.lean` replaces $u, v \in \mathrm{Im}\,\gamma$ and $d(x, u) < d(x, v)$ by $u = \gamma(s)$ and $v = \gamma(t)$ with $s \le t$ in $[0, 1]$, adds `BoundedVariationOn γ Set.univ` (guarding `(eVariationOn γ Set.univ).toReal`, since `ENNReal.toReal` totalizes `⊤` to `0`), and drops the unused length-space assumption on `M`. This yields $d(x, \gamma(s)) + d(\gamma(s), \gamma(t)) + d(\gamma(t), y) \le L(\gamma)$ by additivity of variation and suffices for all applications in Theorem 2.2 and Remark 2.3 once $z_i = \gamma_i(t_{z_i})$ is chosen on $[t_{x_i}, 1]$ and $w_i = \gamma_i(t_{w_i})$ is chosen on $[0, t_{y_i}]$ via the intermediate value theorem.

---

### 3. Ball-Cover Estimate in the Proof of Theorem 2.2 (and Parameter Scaling in Remark 2.3)

* **Source location**: `main.tex`, Section 2, proof of Theorem 2.2 (lines 265–274 and 282–287; cf. also lines 249, 293–302, and Remark 2.3 at lines 350–357), in `arXiv:2604.05569v1`.
* **Mathematical observation**: To show that $\mathrm{Im}\,\gamma_i \setminus \bigcup_{p \in F_i} B(p, 2 r_i) \neq \emptyset$, lines 265–274 argue that $\mathrm{Im}\,\gamma_i \subseteq \bigcup_{p \in F_i} B(p, 2 r_i)$ would imply
  \[
    L(\gamma_i) \le \sum_{p \in F_i} \mathrm{diam}\bigl(B(p, 2 r_i)\bigr).
  \]
  However, a rectifiable curve contained inside a single open ball can have arbitrarily large arc length by oscillating back and forth: on $\mathbb{R}$, the piecewise-affine path $\gamma \colon [0, 1] \to \mathbb{R}$ traversing $0 \to 1 \to 0 \to 1$ satisfies $\mathrm{Im}\,\gamma = [0, 1] \subseteq B(\tfrac{1}{2}, \tfrac{3}{5})$ and $L(\gamma) = 3 > \tfrac{6}{5} = \mathrm{diam}(B(\tfrac{1}{2}, \tfrac{3}{5}))$. (Additionally, in Remark 2.3 at lines 351–356, strengthening the separation bound from $2 r_i$ to $3 r_i$ requires adjusting the denominator $r_i = d(u_i, v_i) / (9 n)$ from the $2 r_i$ case to e.g. $r_i = d(u_i, v_i) / (13 n)$ and $\varepsilon = \alpha / (26 n)$ so that $|G_i| \cdot 6 r_i \le 12 n r_i < d(u_i, v_i)$.)
* **Counterexample declaration**: `Papers.arxiv_2604_05569.erratum_path_length_ball_cover_counterexample` in `Papers/arxiv_2604_05569/ErrataWitnesses.lean`.
* **Amended proof and statements**: In `Papers/arxiv_2604_05569/PathDecomposition.lean`, the private connectedness lemma `dist_le_card_mul_two_mul_of_range_subset` proves that whenever a continuous path $\gamma$ from $u$ to $v$ has image covered by $\bigcup_{p \in S} B(p, R)$, preconnectedness of $\mathrm{Im}\,\gamma$ bounds the endpoint distance $d(u, v) \le |S| \cdot 2 R$ directly (rather than bounding $L(\gamma)$). Using unified parameters $r_i = d(u_i, v_i) / ((4 k + 1) n)$ and $\varepsilon = \alpha / (2 (4 k + 1) n)$ with $k = 2$ (giving $9 n$ and $18 n$) and $k = 3$ (giving $13 n$ and $26 n$), together with intermediate-value choices on $[t_{x_i}, 1]$ and $[0, t_{y_i}]$, `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree` and `Papers.arxiv_2604_05569.exists_isSquarePoint_convexCombSlices_lipschitzFree` prove Theorem 2.2 and Remark 2.3 in full generality.

## Source & Attribution

* **Title**: *A note on attaining diameter two properties in Lipschitz-free spaces*
* **Author**: Jaan Kristjan Kaasik (Institute of Mathematics and Statistics, University of Tartu)
* **Copyright**: Copyright © 2026 Jaan Kristjan Kaasik, retained under the Creative Commons Attribution 4.0 International license
* **Source**: https://arxiv.org/abs/2604.05569 (`arXiv:2604.05569v1`, 2026-04-07; `arXiv` `math.FA`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2604_05569/` and the accompanying documentation `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2604.05569v1`. Mathematical definitions, statements, and proofs have been translated into Lean 4, including the statement and proof adjustments documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every theorem, lemma, remark, and proof-carrying observation in `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero unproved external assumptions:

* **Pointed Lipschitz spaces and Lipschitz-free Banach spaces** (`PaperLib/Analysis/LipschitzFree/`):
  For any pseudometric or metric space $(M, p_0)$, `LipZeroMap M p₀ ℝ` models $\mathrm{Lip}_0(M)$ with optimal Lipschitz norm `Metric.lipschitzSeminorm`, McShane–Whitney norm-preserving extension `IsLipschitz.exists_extension_lipschitzSeminorm_eq`, Dirac evaluation embeddings `LipschitzFree.dirac`, Lipschitz-free Banach predual `LipschitzFree M p₀` as the closed linear span of Dirac functionals inside `StrongDual ℝ (LipZeroMap M p₀ ℝ)`, elementary molecules `LipschitzFree.molecule p₀ p q`, canonical isometric duality `LipschitzFree.dualEquiv M p₀ : StrongDual ℝ (LipschitzFree M p₀) ≃ₗᵢ[ℝ] LipZeroMap M p₀ ℝ`, basepoint-change linear isometric equivalences `LipschitzFree.basepointEquiv`, and the finite molecular convex-hull decomposition `LipschitzFree.mem_convexHull_molecules_of_mem_span_norm_le_one`.
* **Diameter-two properties, attaining variants, Bourgain's lemma, and Daugavet geometry** (`PaperLib/Analysis/Normed/DiameterTwo/`):
  Unit-ball slices `NormedSpace.slice`, finite convex combinations of slices `NormedSpace.convexCombSlices`, the Daugavet and perfect Daugavet properties (`HasDaugavetProperty`, `HasPerfectDaugavetProperty`), diameter-two properties (`HasLD2P`, `HasD2P`, `HasSD2P`), attaining variants (`HasALD2P`, `HasAD2P`, `HasASD2P`), attaining diametral local diameter-two (`HasADLD2P`), square points (`IsSquarePoint`), Bourgain's lemma (`NormedSpace.exists_convexCombSlices_subset_of_isWeakOpen`) yielding `SD2P → D2P` and `ASD2P → AD2P` on nontrivial normed spaces, and Daugavet slice-dropping yielding `HasDaugavetProperty → HasSD2P`.
* **Cited literature equivalences for `(1)–(5)` in Theorem 1.1** (`PaperLib/Analysis/LipschitzFree/{PropertyZ,Length}.lean`):
  All external results cited in Section 1 for the equivalence of `(1)–(5)` on complete metric spaces are proved directly under standard Lean axioms:
  1. Length spaces satisfy `HasDaugavetProperty` (`TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree`, García-Lirola–Procházka–Rueda Zoca / Ivakhno–Kadets–Werner);
  2. `HasLD2P (LipschitzFree M p₀)` implies Ivakhno–Kadets–Werner Property $(Z)$ (`NormedSpace.hasPropertyZ_of_hasLD2P_lipschitzFree`);
  3. Complete metric spaces satisfying Property $(Z)$ are length spaces (`TauCeti.isLengthSpace_of_hasPropertyZ`, Avilés–Martínez-Cervantes, proved via Ekeland's variational principle and the Menger–Aronszajn midpoint criterion).
* **Main paper results** (`Papers/arxiv_2604_05569/`):
  * **Theorem 1.1**: `Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae` proves the full 8-way equivalence of `(1)` `TauCeti.IsLengthSpace M`, `(2)` `HasDaugavetProperty`, `(3)` `HasSD2P`, `(4)` `HasD2P`, `(5)` `HasLD2P`, `(6)` `HasASD2P`, `(7)` `HasAD2P`, and `(8)` `HasALD2P` for `LipschitzFree M p₀` over any nontrivial complete metric space $(M, p_0)$, alongside the unconditional 6-way slice equivalence `Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae`, pairwise `↔` theorems (including `HasASD2P ↔ HasSD2P`, `HasAD2P ↔ HasD2P`, `HasALD2P ↔ HasLD2P`, and `HasASD2P ↔ HasDaugavetProperty`), and the subsingleton contrast `Papers.arxiv_2604_05569.lipschitzFree_subsingleton_contrast`. Following standard Banach-space convention ($X \neq \{0\}$ when quantifying over nonempty weakly open subsets of $B_X$), `[Nontrivial M]` is made explicit where `HasD2P` and `HasAD2P` appear in the 8-way equivalence.
  * **Section 1 separable non-existence of the perfect Daugavet property (lines 124–129)**: `Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction` (and `NormedSpace.not_hasADLD2P_lipschitzFree_of_separableSpace`, `NormedSpace.not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace`) constructs the norm-one dense-molecule series $\mu = \sum_{n} 2^{-n} m_{p_n, p_0}$ with unique norming functional $d(\cdot, p_0)$, proving that no Lipschitz-free space over a nontrivial separable metric space has `HasADLD2P` or `HasPerfectDaugavetProperty`.
  * **Lemma 2.1**: `Papers.arxiv_2604_05569.molecule_slice_along_path` proves the path-decomposition slice lower bound for ordered sub-molecules $m_{\gamma(s), \gamma(t)}$ ($s \le t$) along a rectifiable path $\gamma$.
  * **Theorem 2.2**: `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree` proves that `LipschitzFree M p₀` satisfies `HasASD2P` over every metric length space $M$.
  * **Remark 2.3 (lines 350–357)**: `Papers.arxiv_2604_05569.exists_isSquarePoint_convexCombSlices_lipschitzFree` proves that over any metric length space $M$, every nonempty positive-weight finite convex combination of slices of $B_{\mathcal{F}(M)}$ contains a square point.

## Section-to-Module Mapping

| Paper section / item (`main.tex`) | Lean module | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 — Definitions of $\mathrm{Lip}_0(M)$, $\mathcal{F}(M)$, $\delta$, $m_{p,q}$, slices, Daugavet & diameter-two properties (lines 65–93, 134–150) | `PaperLib/Analysis/LipschitzFree/Basic.lean`, `PaperLib/Analysis/LipschitzFree/Duality.lean`, `PaperLib/Analysis/Normed/DiameterTwo/Basic.lean` | `LipZeroMap`, `LipschitzFree`, `LipschitzFree.dirac`, `LipschitzFree.molecule`, `LipschitzFree.dualEquiv`, `NormedSpace.slice`, `NormedSpace.convexCombSlices`, `NormedSpace.HasDaugavetProperty`, `NormedSpace.HasLD2P`, `NormedSpace.HasD2P`, `NormedSpace.HasSD2P`, `NormedSpace.HasALD2P`, `NormedSpace.HasAD2P`, `NormedSpace.HasASD2P`, `NormedSpace.HasADLD2P`, `NormedSpace.HasPerfectDaugavetProperty`, `NormedSpace.IsSquarePoint` |
| Section 1 — Known equivalences `(1)–(5)` on complete metric spaces (lines 94–104, 120) | `PaperLib/Analysis/Normed/DiameterTwo/Bourgain.lean`, `PaperLib/Analysis/Normed/DiameterTwo/Daugavet.lean`, `PaperLib/Analysis/LipschitzFree/PropertyZ.lean`, `PaperLib/Analysis/LipschitzFree/Length.lean` | `TauCeti.IsLengthSpace.hasDaugavetProperty_lipschitzFree`, `NormedSpace.HasDaugavetProperty.hasSD2P`, `NormedSpace.HasSD2P.hasD2P`, `NormedSpace.hasPropertyZ_of_hasLD2P_lipschitzFree`, `TauCeti.isLengthSpace_of_hasPropertyZ`, `TauCeti.isLengthSpace_of_hasLD2P_lipschitzFree` |
| Section 1 — Theorem 1.1 (lines 107–123) | `Papers/arxiv_2604_05569/Main.lean` | `Papers.arxiv_2604_05569.lipschitzFree_diameterTwo_tfae`, `Papers.arxiv_2604_05569.lipschitzFree_sliceDiameterTwo_tfae`, `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasSD2P`, `Papers.arxiv_2604_05569.hasAD2P_lipschitzFree_iff_hasD2P`, `Papers.arxiv_2604_05569.hasALD2P_lipschitzFree_iff_hasLD2P`, `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree_iff_hasDaugavetProperty`, `Papers.arxiv_2604_05569.lipschitzFree_subsingleton_contrast` |
| Section 1 — Separable obstruction to `ADLD2P` and the perfect Daugavet property (lines 124–129) | `PaperLib/Analysis/LipschitzFree/Duality.lean`, `Papers/arxiv_2604_05569/Main.lean` | `LipschitzFree.exists_unique_norming_of_separableSpace`, `NormedSpace.not_hasADLD2P_lipschitzFree_of_separableSpace`, `NormedSpace.not_hasPerfectDaugavetProperty_lipschitzFree_of_separableSpace`, `Papers.arxiv_2604_05569.separable_lipschitzFree_obstruction` |
| Section 2 — Lemma 2.1 (lines 153–209) | `Papers/arxiv_2604_05569/PathDecomposition.lean`, `Papers/arxiv_2604_05569/ErrataWitnesses.lean` | `Papers.arxiv_2604_05569.molecule_slice_along_path`, `Papers.arxiv_2604_05569.erratum_lemma_molecule_in_slice_counterexample` |
| Section 2 — Theorem 2.2 (lines 214–349) | `Papers/arxiv_2604_05569/PathDecomposition.lean`, `Papers/arxiv_2604_05569/ErrataWitnesses.lean` | `Papers.arxiv_2604_05569.hasASD2P_lipschitzFree`, `Papers.arxiv_2604_05569.erratum_path_length_ball_cover_counterexample` |
| Section 2 — Remark 2.3 on square points in convex combinations of slices (lines 350–357) | `Papers/arxiv_2604_05569/PathDecomposition.lean` | `Papers.arxiv_2604_05569.exists_isSquarePoint_convexCombSlices_lipschitzFree` |
| Intended-domain witnesses on $\mathbb{R}^2$, $\ell_2(\mathbb{N})$, and $\mathbb{Z}$ | `Papers/arxiv_2604_05569/Main.lean` | `Papers.arxiv_2604_05569.intendedDomain_euclideanPlane_witness`, `Papers.arxiv_2604_05569.intendedDomain_hilbertSeq_witness`, `Papers.arxiv_2604_05569.intendedDomain_integers_counterwitness` |

## Verification

Build and verify from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_05569.ErrataWitnesses --module Papers.arxiv_2604_05569.PathDecomposition --module Papers.arxiv_2604_05569.Main
```

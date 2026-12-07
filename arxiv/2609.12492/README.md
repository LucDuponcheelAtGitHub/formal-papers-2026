# Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric Spaces* (`arXiv:2609.12492v1`).

## Formalization Notes

### 1. Intermediate Inclusion in the Proof of Theorem 2.9

- **Source Location**: `CoCyclicSubCyclicAndTheireCFPinCMS.tex` (`arXiv:2609.12492v1`, submitted 2026-09-11, updated 2026-09-14), Section 2, Proof of Theorem 2.9, line 379.
- **Note**: Letting $U = V \cap W$, the proof states:
  > *"Moreover, by the co-cyclic property, $f(U) \subseteq g(U)$."*

  Although Proposition 2.8 establishes $f(V \cap W) \subseteq V \cap W$ and $g(V \cap W) \subseteq V \cap W$, the co-cyclic inclusions
  $$f(V) \subseteq g(V) \subseteq W \qquad\text{and}\qquad f(W) \subseteq g(W) \subseteq V$$
  only guarantee that for $x \in V \cap W$ there exist $y_V \in V$ with $g(y_V) = f(x)$ and $y_W \in W$ with $g(y_W) = f(x)$. They do not guarantee the existence of a single element $y \in V \cap W$ satisfying $g(y) = f(x)$.
- **Counterexample (`Papers.arxiv_2609_12492.coCyclic_errata_counterexample` in `Papers/arxiv_2609_12492/ExamplesAndErrata.lean`)**:
  Equip $M = \mathbb{R}$ with the Euclidean metric $d(x, y) = |x - y|$, and take the nonempty closed convex subsets $V = [-1, 1]$ and $W = [0, 2]$, so that $V \cap W = [0, 1] \neq \emptyset$. Define continuous maps $g_0, f_0 : \mathbb{R} \to \mathbb{R}$ by
  $$g_0(x) = \min\Bigl(\max\bigl(\min\bigl(\tfrac{x+1}{2}, \tfrac{1}{2}\bigr), \tfrac{x}{2} + \tfrac{1}{4}\bigr), \tfrac{3}{4}(2 - x)\Bigr), \qquad f_0(x) = \tfrac{3}{4} - \tfrac{1}{2} g_0(x),$$
  and restrict them to $f, g : V \cup W \to V \cup W$ (`errataF` and `errataG`). Then:
  1. $g([-1, 0]) = [0, 1/2]$, $g([0, 1/2]) = \{1/2\}$, $g([1/2, 1]) = [1/2, 3/4]$, and $g([1, 2]) = [0, 3/4]$, so $g(V) = g(W) = [0, 3/4] \subseteq V \cap W$.
  2. $f(V) = f(W) = [3/8, 3/4] \subseteq [0, 3/4]$, hence $f(V) \subseteq g(V) \subseteq W$ and $f(W) \subseteq g(W) \subseteq V$, so $(f, g)$ is co-cyclic.
  3. For all $x, y \in V \cup W$, $|f(x) - f(y)| = \frac{1}{2} |g(x) - g(y)|$, so the contractive inequality holds with $q = 1/2 \in (0, 1)$.
  4. If $\lim_{n \to \infty} f(x_n) = \lim_{n \to \infty} g(x_n) = z$ in $V \cup W$, then $z = \frac{3}{4} - \frac{1}{2} z$, so $z = \frac{1}{2}$, where $f(1/2) = g(1/2) = 1/2$; by continuity, $\lim_{n \to \infty} |f(g(x_n)) - g(f(x_n))| = 0$, so $f$ and $g$ are compatible.
  5. For $x_1 = 1 \in V \cap W$, we have $f(1) = \frac{3}{8}$, whereas $g(y) \ge \frac{1}{2}$ for every $y \in V \cap W = [0, 1]$. Thus $f(1) \notin g(V \cap W)$ and $f(V \cap W) \not\subseteq g(V \cap W)$.
- **Repair (`Papers.arxiv_2609_12492.coCyclic_pairedSeq` and `Papers.arxiv_2609_12492.coCyclic_commonFixedPt` in `Papers/arxiv_2609_12492/MainTheorems.lean`)**:
  The statement of Theorem 2.9 itself remains true (in the counterexample above, $1/2 \in V \cap W$ is the unique common fixed point). Starting from any $x_0 \in V \cap W$ and setting $u_0 = v_0 = x_0$, co-cyclicity yields sequences $(u_n)_{n \ge 0}$ in $V$ and $(v_n)_{n \ge 0}$ in $W$ such that $g(u_{n+1}) = f(u_n)$ and $g(v_{n+1}) = f(v_n)$ for all $n \ge 0$. Since $(u_{n+1}, v_{n+1}) \in V \times W$, induction with the contractive inequality gives
  $$d(f(u_{n+1}), f(v_{n+1})) \le q \, d(g(u_{n+1}), g(v_{n+1})) = q \, d(f(u_n), f(v_n)),$$
  so $f(u_n) = f(v_n)$ and $g(u_n) = g(v_n)$ for every $n \ge 0$. Consequently $(g(u_n))_{n \ge 0}$ is Cauchy in the closed subspace $V \cup W$, its limit $z$ lies in both $g(V) \subseteq W$ and $g(W) \subseteq V$ (by closedness of $V$ and $W$), and Jungck compatibility together with the contractive inequality yields $f(z) = g(z) = z$ as the unique common fixed point in $V \cap W$.

### 2. Continuity Hypothesis in Remark 2.13

- **Source Location**: `CoCyclicSubCyclicAndTheireCFPinCMS.tex` (`arXiv:2609.12492v1`, submitted 2026-09-11, updated 2026-09-14), Section 2, Remark 2.13, lines 762–778.
- **Note**: Remark 2.13 states that setting $g = \mathrm{id}$ in Theorem 2.10 reduces Theorem 2.10 to Theorem 1.2 (Kirk, Srinivasan, and Veeramani 2003). However, Theorem 2.10 explicitly assumes that $f$ and $g$ are continuous on $V \cup W$, whereas Theorem 1.2 does not assume continuity of $f$. Setting $g = \mathrm{id}$ in Theorem 2.10 therefore yields only the continuous case of Theorem 1.2.
- **Counterexample (`Papers.arxiv_2609_12492.remark213_discontinuous_cyclic_counterexample` in `Papers/arxiv_2609_12492/ExamplesAndErrata.lean`)**:
  On $M = \mathbb{R}$ with $V = [-1, 0]$ and $W = [0, 1]$, define $f : V \cup W \to V \cup W$ (`remark213DiscontinuousF`) by
  $$f(-1) = \tfrac{1}{3}, \qquad f(x) = -\tfrac{x}{4} \quad (x \in (-1, 1]).$$
  Then $f(V) \subseteq [0, 1/3] \subseteq W$ and $f(W) = [-1/4, 0] \subseteq V$, so $f$ is cyclic on $V \cup W$. For $x \in V$ and $y \in W$: if $x \neq -1$ then $|f(x) - f(y)| = \frac{1}{4}|x - y| \le \frac{1}{2}|x - y|$, and if $x = -1$ then $|f(-1) - f(y)| = \frac{1}{3} + \frac{y}{4} \le \frac{1 + y}{2} = \frac{1}{2}|-1 - y|$. Hence $f$ satisfies every hypothesis of Theorem 1.2 with $q = 1/2$ (having unique fixed point $0 \in V \cap W$), yet $f$ is discontinuous at $-1$ (as $f(-1 + \frac{1}{n+2}) = \frac{1}{4} - \frac{1}{4(n+2)} \to \frac{1}{4} \neq \frac{1}{3} = f(-1)$), so Theorem 2.10 does not apply directly with $g = \mathrm{id}$.
- **Sharp Formalization (`Papers.arxiv_2609_12492.kirk_cyclic_of_subCyclic_commonFixedPt` in `Papers/arxiv_2609_12492/ExamplesAndErrata.lean` and `Papers.arxiv_2609_12492.kirk_cyclic_fixedPt` in `Papers/arxiv_2609_12492/MainTheorems.lean`)**:
  `kirk_cyclic_of_subCyclic_commonFixedPt` formalizes the exact specialization of Theorem 2.10 at $g = \mathrm{id}$ under the explicit hypothesis `Continuous f`, while `kirk_cyclic_fixedPt` establishes the full unrestricted Theorem 1.2 without continuity.

## Source & Attribution

- **Title**: *Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric Spaces*
- **Author(s)**: Dev Raj Joshi, Sanjay Mishra, Piyush Kumar Tripathi
- **Copyright**: Copyright © 2026 Dev Raj Joshi, Sanjay Mishra, Piyush Kumar Tripathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12492 (`arXiv:2609.12492v1`, submitted 2026-09-11, updated 2026-09-14); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

- **Axiom footprint**: Every theorem and lemma in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external postulates.
- **Coverage**: All definitions, theorems, lemmas, propositions, examples, and remarks in Sections 1 and 2 of `CoCyclicSubCyclicAndTheireCFPinCMS.tex` (`arXiv:2609.12492v1`, submitted 2026-09-11, updated 2026-09-14) are formalized:
  - **Section 1 (Introduction and Preliminaries)**: cyclic mappings, the Kirk–Srinivasan–Veeramani cyclic fixed-point theorem, $(f, g)$-cyclic representations and generalized cyclic contractions (with an intended-domain witness on $\mathbb{R}$), semi-cyclic mappings, Jungck $g$-contractions (including Jungck's common fixed-point theorem), and Jungck compatible mappings.
  - **Section 2 (Main Results)**: equivalent and non-Cauchy equivalent sequences, convergence of equivalent Cauchy sequences in complete metric spaces, co-cyclic and sub-cyclic mappings, intersection invariance for co-cyclic pairs, common fixed-point theorems for compatible co-cyclic and sub-cyclic pairs, the concrete examples on $[-1, 0] \cup [0, 1] \subseteq \mathbb{R}$, and the specialization of the sub-cyclic theorem at $g = \mathrm{id}$ to continuous cyclic contractions.
  - **Sections 3 and 4**: Section 3 is expository prose, and Section 4 poses five open research questions rather than formal claims.
- **Generalization & Proof Repair**:
  - In Theorem 2.9 (`coCyclic_commonFixedPt`), convexity of $V$ and $W$ is not used in the metric argument and is omitted from the theorem signature, yielding a strictly more general statement valid on any complete metric space (while convexity is still explicitly verified in `exampleCoCyclic_spec` and `coCyclic_errata_counterexample`).
  - In the proof of Theorem 2.9 (line 379 of `CoCyclicSubCyclicAndTheireCFPinCMS.tex`), the intermediate inclusion $f(V \cap W) \subseteq g(V \cap W)$ does not follow from the co-cyclic hypotheses. See `## Formalization Notes` for a counterexample on $\mathbb{R}$ (`coCyclic_errata_counterexample`) and the paired-sequence repair (`coCyclic_pairedSeq`).

## Module Structure & Source Correspondence

- [Papers/arxiv_2609_12492.lean](Papers/arxiv_2609_12492/): top-level umbrella re-exporting `Defs`, `MainTheorems`, and `ExamplesAndErrata`.
- [PaperLib/Topology/FixedPoint/JungckContraction.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/JungckContraction.lean): reusable theory of equivalent sequences (`Metric.EquivSeq`), non-Cauchy equivalent sequences (`Metric.NonCauchyEquivSeq`), Jungck sequential compatibility (`Function.MetricCompatible`), and Jungck $g$-contractions (`IsJungckContraction`, `IsJungckContraction.existsUnique_commonFixedPt`).
- [Papers/arxiv_2609_12492/Defs.lean](Papers/arxiv_2609_12492/Defs.lean): definitions and subspace restriction/unfolding APIs for `IsCyclicOnUnion`, `IsPairCyclicRepresentation`, `abbasMaxDist`, `IsAlteringDistance`, `IsLowerSemicontZeroControl`, `IsGeneralizedCyclicContraction`, `IsSemiCyclic`, `IsCoCyclic`, and `IsSubCyclic`.
- [Papers/arxiv_2609_12492/MainTheorems.lean](Papers/arxiv_2609_12492/MainTheorems.lean): main theorems and lemmas (`kirk_cyclic_fixedPt`, `equivalent_cauchySeq_tendsto`, `coCyclic_mapsTo_inter`, `coCyclic_pairedSeq`, `coCyclic_commonFixedPt`, `subCyclic_commonFixedPt`).
- [Papers/arxiv_2609_12492/ExamplesAndErrata.lean](Papers/arxiv_2609_12492/ExamplesAndErrata.lean): worked examples, specialization remarks, non-vacuity witness, and proof-step counterexample.

| Section | Paper Item | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 | Definition 1.1 (Cyclic mapping) | `Papers.arxiv_2609_12492.IsCyclicOnUnion` |
| Section 1 | Theorem 1.2 (Kirk–Srinivasan–Veeramani) | `Papers.arxiv_2609_12492.kirk_cyclic_fixedPt` |
| Section 1 | Definition 1.3 (Generalized cyclic contraction) | `Papers.arxiv_2609_12492.IsGeneralizedCyclicContraction`, `Papers.arxiv_2609_12492.isGeneralizedCyclicContraction_example` |
| Section 1 | Definition 1.4 (Semi-cyclic mapping) | `Papers.arxiv_2609_12492.IsSemiCyclic` |
| Section 1 | Definition 1.5 (Jungck $g$-contraction) | `IsJungckContraction` |
| Section 1 | Definition 1.6 (Compatible mappings) | `Function.MetricCompatible` |
| Section 2 | Definition 2.1 (Equivalent sequences) | `Metric.EquivSeq` |
| Section 2 | Lemma 2.2 (Equivalent Cauchy sequences) | `Papers.arxiv_2609_12492.equivalent_cauchySeq_tendsto` |
| Section 2 | Definition 2.3 (Non-Cauchy equivalent sequences) | `Metric.NonCauchyEquivSeq` |
| Section 2 | Example 2.4 (Equivalent Cauchy example) | `Papers.arxiv_2609_12492.exampleEquivalentCauchy` |
| Section 2 | Example 2.5 (Non-Cauchy equivalent example) | `Papers.arxiv_2609_12492.exampleNonCauchyEquivalent` |
| Section 2 | Definition 2.6 (Co-cyclic mapping) | `Papers.arxiv_2609_12492.IsCoCyclic` |
| Section 2 | Definition 2.7 (Sub-cyclic mapping) | `Papers.arxiv_2609_12492.IsSubCyclic` |
| Section 2 | Proposition 2.8 (Intersection invariance) | `Papers.arxiv_2609_12492.coCyclic_mapsTo_inter` |
| Section 2 | Theorem 2.9 (Co-cyclic common fixed point) | `Papers.arxiv_2609_12492.coCyclic_pairedSeq`, `Papers.arxiv_2609_12492.coCyclic_commonFixedPt`, `Papers.arxiv_2609_12492.coCyclic_errata_counterexample` |
| Section 2 | Theorem 2.10 (Sub-cyclic common fixed point) | `Papers.arxiv_2609_12492.subCyclic_commonFixedPt` |
| Section 2 | Example 2.11 (Co-cyclic contraction example) | `Papers.arxiv_2609_12492.exampleCoCyclicF`, `Papers.arxiv_2609_12492.exampleCoCyclicG`, `Papers.arxiv_2609_12492.exampleCoCyclic_spec` |
| Section 2 | Example 2.12 (Sub-cyclic contraction example) | `Papers.arxiv_2609_12492.exampleSubCyclicG`, `Papers.arxiv_2609_12492.exampleSubCyclic_spec` |
| Section 2 | Remark 2.13 (Specialization at $g = \mathrm{id}$) | `Papers.arxiv_2609_12492.isSubCyclic_id_iff`, `Papers.arxiv_2609_12492.kirk_cyclic_of_subCyclic_commonFixedPt`, `Papers.arxiv_2609_12492.remark213_discontinuous_cyclic_counterexample` |

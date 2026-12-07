# On Equivalent Reformulations of Condition Derivation Closedness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerhard Schindl, *On equivalent reformulations of condition derivation closedness* (`arXiv:2610.06868`).

## Formalization Notes

The following minor mathematical discrepancies were identified in Gerhard Schindl, *On equivalent reformulations of condition derivation closedness* (`arXiv:2610.06868`, `Characterizationdifferencegrowth.tex`):

1. **Normalization of $\omega_2$ on $(0, 1)$ (Section 3.3, lines 442 & 451)**:
   The text defines $\omega_2(t) := \max\{0, (\log t)^2\}$ and states that $\omega_2$ is normalized, i.e., $\omega_2(t) = 0$ for all $t \in [0, 1]$. However, for $0 < t < 1$ one has $\log t < 0$ and hence $(\log t)^2 > 0$; in particular $\omega_2(1/2) = (\log 2)^2 > 0$ (`Papers.arxiv_2610_06868.omegaTwo_half_pos` in [`MixedSetting.lean`](Papers/arxiv_2610_06868/MixedSetting.lean)). The intended normalized weight function is
   $$\omega_{2,\mathrm{norm}}(t) := (\max\{0, \log t\})^2$$
   (`Papers.arxiv_2610_06868.omegaTwoNorm` in [`Defs.lean`](Papers/arxiv_2610_06868/Defs.lean), coinciding with `Ultradifferentiable.bmtLogPowerWeight 2`), which vanishes on $[0, 1]$ and equals $(\log t)^2$ for $t \ge 1$.

2. **Parameter range in $\mathcal{M}_{\omega_2} = \mathcal{G}^q$ (Section 3.3, line 457)**:
   After defining $q$-Gevrey sequences $\mathbf{M}^{(\ell)} := (\ell^{j^2})_{j \in \mathbb{N}}$ for $\ell > 1$ (equation `(qGevrey)`, line 429) and deriving $\mathbf{W}^{(\ell)} = \mathbf{M}^{(\exp(\ell/4))}$ for all $\ell > 0$ (equation `(qGevreytransform)`, line 457), the text writes $\mathcal{M}_{\omega_2} = \mathcal{G}^q := \{\mathbf{M}^{(\ell)} : \ell > 0\}$. Since $\exp(\ell/4) > 1$ for every $\ell > 0$, the associated weight matrix $\mathcal{M}_{\omega_2}$ equals $\{\mathbf{M}^{(\ell)} : \ell > 1\}$ and does not contain $\mathbf{M}^{(\ell)}$ for $0 < \ell \le 1$; for example, $\mathbf{M}^{(1/2)} \notin \mathcal{M}_{\omega_2}$ (`Papers.arxiv_2610_06868.qGevreySeq_half_not_mem_range_bmtMatrixSeq` in [`MixedSetting.lean`](Papers/arxiv_2610_06868/MixedSetting.lean)).

3. **Block-index growth condition in the forward-shift separation (Section 5.2 `(F)`, lines 730–736)**:
   To show that $(\mathbf{M}, \mathbf{M}^{+1})_{\mathrm{dc}}$ does not imply the mixed quotient-difference bound `(mudiffmix)` for $\nu = \mu^{+1}$, the text lets $(a_j)_{j \ge 1}$ be an arbitrary integer sequence with $a_1 = 1$ and $a_j + 1 < a_{j+1}$, and $(b_j)_{j \ge 1}$ satisfy $b_1 = 1$, $b_j < b_{j+1}$, and $b_{j+1} - b_j \ge j^j$, concluding from $\mu_{a_{j+1}} - \mu_{a_{j+1}-2} = b_{j+1} - b_j \ge j^j$ that `(mudiffmix)` fails. In `(mudiffmix)`, however, the upper bound $A^k$ is evaluated at the sequence index $k = a_{j+1} - 2$ rather than the block index $j$. If $a_j$ grows rapidly—for instance $a_1 = 1$, $a_j = 2^j$ for $j \ge 2$, and $b_{j+1} - b_j = j^j$—then $j^j \le 2^{j^2} \le 2^{2^{j+1}-2} = 2^{a_{j+1}-2}$, so `(mudiffmix)` holds with $A = 2$ (`Papers.arxiv_2610_06868.mixedShift_quotDiffBound_erratum_witness` in [`MixedSetting.lean`](Papers/arxiv_2610_06868/MixedSetting.lean)). Choosing linearly growing block endpoints such as $a_j = 2j - 1$ (so $k = a_{j+1} - 2 = 2j - 1$) restores the failure of `(mudiffmix)` (`Papers.arxiv_2610_06868.mixedShift_quotDiffBound_repair_witness` in [`MixedSetting.lean`](Papers/arxiv_2610_06868/MixedSetting.lean)).

## Source & Attribution

- **Title**: *On equivalent reformulations of condition derivation closedness*
- **Author(s)**: Gerhard Schindl
- **Copyright**: Copyright © 2026 Gerhard Schindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06868 (`arXiv:2610.06868v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2610.06868` is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three minor source discrepancies in Section 3.3 and Section 5.2 `(F)` are documented in `## Formalization Notes` together with compiling Lean counterexamples and amended formulations.

## Module Overview

- [`Papers/arxiv_2610_06868.lean`](Papers/arxiv_2610_06868/) — Top-level entry point re-exporting all modules of the formalization.
- [`Papers/arxiv_2610_06868/Defs.lean`](Papers/arxiv_2610_06868/Defs.lean) — Root-limit indices $M_\iota$ and $M_\sigma$, the class $\mathcal{LC}$ of normalized proper log-convex sequences, growth conditions for $(\mathrm{dc})$, $q$-Gevrey sequences $\mathbf{M}^{(\ell)}$, asymptotic weight-function relations, non-quasianalyticity, and Lemma 2.1 (`dctrivial`).
- [`Papers/arxiv_2610_06868/FirstChar.lean`](Papers/arxiv_2610_06868/FirstChar.lean) — Section 3.1: Theorem 3.1 (`firstcharprop`) relating $(\mathrm{dc})$, quotient bounds, quotient-difference bounds, weighted quotient-difference series, root-sequence bounds, and Mandelbrojt quadratic-exponential growth; accompanying remarks on two-constant variants and series divergence; and Remark 3.2 (`mgcharrem`) with the $q$-Gevrey separation witness $\mathbf{M}^{(2)}$.
- [`Papers/arxiv_2610_06868/WeightChar.lean`](Papers/arxiv_2610_06868/WeightChar.lean) — Sections 3.2–3.6: Theorem 3.2 (`secondcharprop`) characterizing $(\mathrm{dc})$ via weighted $L^p$ associated-function integrability and logarithm absorption; Proposition 3.3 (`thirdcharprop`) relating quadratic-logarithmic growth of $\omega_{\mathbf{M}}$ and logarithmic growth of $\Sigma_{\mathbf{M}}$; $q$-Gevrey and $\omega_2$ weight-matrix formulas; Theorem 3.4 (`fourthcharprop`); Theorem 3.5 (`spacedc`) on derivation closedness of Roumieu and Beurling classes; and Theorem 3.6 (`maindcthm`) combining all eleven equivalent conditions and their invariance under equivalence of log-convex sequences.
- [`Papers/arxiv_2610_06868/Counterexamples.lean`](Papers/arxiv_2610_06868/Counterexamples.lean) — Section 4: Definition 4.1 (`nqadef`), Proposition 4.2 (`Mcounterexample`) constructing both non-quasianalytic and quasianalytic block-power sequences whose entire equivalence classes satisfy Mandelbrojt's quadratic-exponential bound while failing log-convexity and derivation closedness, and Corollary 4.3 (`Mcounterexamplecor`) producing uncountably many pairwise non-equivalent such sequences via positive powers.
- [`Papers/arxiv_2610_06868/SequenceStability.lean`](Papers/arxiv_2610_06868/SequenceStability.lean) — Section 5.1 (`stabilitysection`): stability and counterexample results `(a)–(d)` for $(\mathrm{dc})$, $M_\iota > 0$, properness, and log-convexity under pointwise sums, pointwise products, pointwise quotients, and infimal convolution $\mathbf{M} \star \mathbf{N}$.
- [`Papers/arxiv_2610_06868/MixedSetting.lean`](Papers/arxiv_2610_06868/MixedSetting.lean) — Section 5.2 (`mixedsection`, `(A)–(H)`) analyzing which characterizations transfer to the mixed condition $(\mathbf{M}, \mathbf{N})_{\mathrm{dc}}$ and weight matrices, plus Lean witnesses for the formalization notes in Section 3.3 and Section 5.2 `(F)`.

Reusable Komatsu weight calculus, Mandelbrojt–Komatsu integral representations, Braun–Meise–Taylor weight matrices, and Roumieu/Beurling derivation-closedness theorems are formalized in `PaperLib.Analysis.Ultradifferentiable.KomatsuAssoc` and `PaperLib.Analysis.Ultradifferentiable.RoumieuBeurling`.

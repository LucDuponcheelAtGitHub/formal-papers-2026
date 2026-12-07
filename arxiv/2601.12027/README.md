# Generalizing the Fano Inequality Further (`arXiv:2601.12027v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Raghav Bongole, Tobias J. Oechtering, and Mikael Skoglund, *"Generalizing the Fano inequality further"* (`arXiv:2601.12027v1`, Sections 3–6).

## Formalization Notes

This note records mathematical statement discrepancies and proof-step subtleties encountered while formalizing `bare_jrnl.tex` (`arXiv:2601.12027v1`, *"Generalizing the Fano inequality further"* by Raghav Bongole, Tobias J. Oechtering, and Mikael Skoglund). All counterexamples below are formalized and machine-checked under standard Lean axioms in [`Papers/arxiv_2601_12027/Errata.lean`](Papers/arxiv_2601_12027/Errata.lean) inside `namespace Papers.arxiv_2601_12027` on concrete `Bool × Bool` models satisfying every standing assumption of the paper, alongside the amended statements in [`Papers/arxiv_2601_12027/CVaRLowerBounds.lean`](Papers/arxiv_2601_12027/CVaRLowerBounds.lean).

---

### 1. Threshold Domain `t ≥ 0` in Corollary 2 (`bare_jrnl.tex` lines 1363–1383, `arXiv:2601.12027v1`)

### Note
Corollary 2 assumes $0 \le L(M, X) \le L_{\max}$ (with $L_{\max} > 0$) and fixes an arbitrary $t \in \mathbb{R}$, defining
\[
  \phi_t(l):= \frac{(l - t)_+}{L_{\max}} \in [0, 1], \qquad
  b_t:= \frac{1}{L_{\max}} \mathbb{E}_{\mu, Q}\bigl[(L - t)_+\bigr],
\]
and claiming $\mathbb{E}_{\mu, P^{M,\mathrm{ALG}}}[(L - t)_+] \ge L_{\max} \, a_f^-(B; b_t)$.

When $t < 0$, two issues occur:
1. **Range violation**: For $l \in [0, L_{\max}]$ and $t < 0$, $(l - t)_+ = l - t$ can reach $L_{\max} - t > L_{\max}$, so $\phi_t(l)$ can exceed $1$ and Theorem 2 does not apply to $\phi_t$.
2. **Failure of the inequality even when $b_t \in [0, 1]$**: Even when the benchmark expectation $b_t = \mathbb{E}_{\mu, Q}[(L - t)_+] / L_{\max}$ lies in $[0, 1]$, the lower bound $\mathbb{E}_{\mu, P^{M,\mathrm{ALG}}}[(L - t)_+] \ge L_{\max} \, a_f^-(B; b_t)$ can fail strictly.

### Counterexamples
* **`erratum_cor_hinge_lower_out_of_range`**: Take $L_{\max} = 2$, $L(m, x) = 2 \cdot \mathbf{1}\{x = \mathrm{true}\} \in [0, 2]$, and $t = -1$. Then $\phi_{-1}(L(\mathrm{true}, \mathrm{true})) = 3/2 \notin [0, 1]$.
* **`erratum_cor_hinge_lower_ineq_false`**: On $\mathcal{M} = \mathcal{X} = \mathrm{Bool}$ with Pearson $\chi^2$ generator $f(u) = (u - 1)^2$, prior $\mu = \mathrm{Bern}(1/2)$, reference $Q = \mathrm{Bern}(1/2)$, Markov kernel $\kappa(\mathrm{false}) = \mathrm{Bern}(0)$, $\kappa(\mathrm{true}) = \mathrm{Bern}(1/2)$, $L_{\max} = 2$, $L(m, x) = \mathbf{1}\{x = \mathrm{true}\} \in [0, 2]$, and $t = -3/2$:
  - $B = \mathbb{E}_{M \sim \mu} D_f(\kappa(M) \Vert Q) = \frac{1}{2}(1 + 0) = \frac{1}{2}$,
  - $b_{-3/2} = \frac{1}{2}\mathbb{E}_{\mu \otimes Q}[(L + 3/2)_+] = \frac{1}{2}\bigl(\frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\cdot \frac{5}{2}\bigr) = 1 \in [0, 1]$,
  - $a_f^-(1/2; 1) = 1$ (since $D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(1)) = +\infty$ for all $a < 1$), so $L_{\max} \, a_f^-(B; b_{-3/2}) = 2$,
  - whereas $\mathbb{E}_{\mu \otimes \kappa}[(L + 3/2)_+] = \frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\bigl(\frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\cdot \frac{5}{2}\bigr) = \frac{7}{4} < 2$.

### Amended Statement
Restricting to $0 < L_{\max}$ and $t \ge 0$ guarantees $\phi_t(l) \in [0, 1]$ for all $l \in [0, L_{\max}]$ (`hingeTransform_mem_Icc`) and yields the valid lower bound (`hingeExcessExpectation_lower` and `hingeExcessExpectation_lower_kernel`).

---

### 2. Threshold Domain `t ≥ 0` and Minimum Attainment in Corollary 3 (`bare_jrnl.tex` lines 1386–1398, `arXiv:2601.12027v1`)

### Note
Corollary 3 applies Corollary 2 for each $t \in \mathbb{R}$ and writes
\[
  \mathrm{CVaR}_\alpha(L) \ge \min_{t \in \mathbb{R}} \Bigl\{\, t + \frac{L_{\max}}{1 - \alpha} \, a_f^-(B; b_t) \,\Bigr\}.
\]
1. **Negative thresholds $t < 0$**: For $t < \mathbb{E}_{\mu, Q}[L] - L_{\max} \le 0$, we have $b_t = (\mathbb{E}_{\mu, Q}[L] - t) / L_{\max} > 1$, so $\mathrm{Bern}(b_t)$ and $a_f^-(B; b_t)$ are not defined on all of $\mathbb{R}$; moreover, even at negative $t$ where $b_t \in [0, 1]$, the proof step applying Corollary 2 for each $t$ fails because the pointwise comparison $t + \frac{L_{\max}}{1 - \alpha} a_f^-(B; b_t) \le t + \frac{1}{1 - \alpha}\mathbb{E}_{\mu \otimes \kappa}[(L - t)_+]$ can reverse strictly (`erratum_cor_cvar_lower_bt_neg_t`).
2. **Minimum attainment under the Polyanskiy–Wu convention**: `bare_jrnl.tex` line 623 defines $D_f(P \Vert Q) := \int q \, f(p/q)\,d\lambda$ while citing Polyanskiy–Wu `[polyanskiy2025information]` at line 848. Under the standard Polyanskiy–Wu recession convention $0 \cdot f(p/0) := p \, f'(\infty)$ (formalized by `InformationTheory.csiszarFDiv`, whereas `PaperLib`'s `InformationTheory.fDiv` sets $D_f(P \Vert Q) = +\infty$ whenever $P \not\ll Q$), $(a, q) \mapsto D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(q))$ is jointly lower semicontinuous on $[0, 1]^2$ (`lowerSemicontinuous_csiszarBinaryFDiv_prod`), so $q \mapsto a_f^-(B; q)$ is lower semicontinuous on all of $[0, 1]$ (`lowerSemicontinuous_csiszarBinaryFDivSublevelInf`), including the boundary $q = 1$, and the minimum over $[0, L_{\max}]$ and $[0, \infty)$ is attained unconditionally at some $t_{\min} \in [0, L_{\max}]$.

### Counterexamples
* **`erratum_cor_cvar_lower_bt_neg_t`**: In the `Bool × Bool` model from `erratum_cor_hinge_lower_ineq_false` (with Pearson $\chi^2$ $f(u) = (u - 1)^2$ and $\alpha = 1/2$), we have $b_{-2} = 5/4 \notin [0, 1]$, while at $t = -3/2$ (where $b_{-3/2} = 1 \in [0, 1]$) the variational objective equals $-3/2 + \frac{2}{1 - 1/2} \cdot 1 = \frac{5}{2}$, strictly exceeding both the Rockafellar–Uryasev objective $-3/2 + 2 \cdot \frac{7}{4} = 2$ and $\mathrm{CVaR}_{1/2}(L) \le \frac{1}{2}$.
* **`erratum_cor_cvar_lower_bt_unattained_min`** *(strict-AC `InformationTheory.fDiv` convention)*: On $\mathcal{M} = \mathcal{X} = \mathrm{Bool}$ with $f(u) = (\max(1 - u, 0))^2$ (finite recession $f'(\infty) = 0$), $\mu = Q = \mathrm{Bern}(1/2)$, $\kappa(\mathrm{false}) = \mathrm{Bern}(0)$, $\kappa(\mathrm{true}) = \mathrm{Bern}(1/2)$, $L_{\max} = 1$, $L \equiv 1$, and $\alpha = 1/4$, we have $B = 1/4 < \infty$ and $b_0 = 1$; under the strict-AC convention `InformationTheory.fDiv` (`binaryFDivSublevelInf`), $a_f^-(1/4; 1) = 1$ gives objective value $4/3$ at $t = 0$ while $g_{\mathrm{AC}}(t) = 2/3 + (1 - \sqrt{1 - t})^2 / 3 \downarrow 2/3$ as $t \downarrow 0$, so the infimum is not attained on $[0, 1]$ or $[0, \infty)$ (confirming why the formalization adopts the Polyanskiy–Wu recession convention `InformationTheory.csiszarFDiv` cited at line 848, where attainment holds at $t = 0$).

### Amended Statements
* **Infimum and unconditionally attained minimum bounds**: `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_kernel`, `cvar_lower_bt_sInf_Ici`, and `cvar_lower_bt_sInf_Ici_kernel` establish the lower bound using the infimum over $[0, L_{\max}]$ or $[0, \infty)$, and `cvar_lower_bt_isMinOn` and `cvar_lower_bt_isMinOn_kernel` establish unconditional existence of an attained minimum $t_{\min} \in [0, L_{\max}]$ (which is simultaneously a global minimum over $[0, \infty)$) for arbitrary convex generators under `InformationTheory.csiszarFDiv`.

---

### 3. Proof-Step Domain `b_t > 1` and Finite Mutual Information in Corollary 4 (`bare_jrnl.tex` lines 1400–1417, `arXiv:2601.12027v1`)

### Proof-Step Note
Corollary 4 deduces
\[
  \mathrm{CVaR}_\alpha(L) \ge \min_{t \in \mathbb{R}} \Bigl\{\, t + \frac{L_{\max}}{1 - \alpha} \, \bigl[\, b_t - \sqrt{I_{\mu, \mathrm{ALG}}(M; X) / 2} \,\bigr]_+ \,\Bigr\}
\]
by plugging $a_{\mathrm{KL}}^-(B; b) \ge [b - \sqrt{B/2}]_+$ into Corollary 3 over $t \in \mathbb{R}$.

1. **Pointwise bound holds for all $t \in \mathbb{R}$, while the intermediate `a_KL^-(B; b_t)` step fails for $t < \mathbb{E}_{\mu, Q^\star}[L] - L_{\max}$**: Because $0 \le L \le L_{\max}$, for every $t \le 0$ we have $(L - t)_+ = L - t$, so both $a_t = \mathbb{E}_{\mu, P^{M,\mathrm{ALG}}}[(L - t)_+] / L_{\max} = a_0 - t / L_{\max}$ and $b_t = b_0 - t / L_{\max}$ shift by $-t / L_{\max}$ from their $t = 0$ values. Shifting the $t = 0$ Pinsker bound $a_0 \ge b_0 - \sqrt{I/2}$ yields $a_t \ge b_t - \sqrt{I/2}$, and nonnegativity $a_t \ge 0$ gives $a_t \ge [b_t - \sqrt{I/2}]_+$. Consequently, the pointwise comparison
   \[
     t + \frac{L_{\max}}{1 - \alpha}\,\bigl[\,b_t - \sqrt{I_{\mu, \mathrm{ALG}}(M; X) / 2}\,\bigr]_+
     \;\le\; t + \frac{1}{1 - \alpha}\,\mathbb{E}_{\mu, P^{M, \mathrm{ALG}}}\bigl[(L - t)_+\bigr]
   \]
   **holds unconditionally for all $t \in \mathbb{R}$** whenever $I_{\mu, \mathrm{ALG}}(M; X) < \infty$ (`cvarKlMixtureObj_le_rockafellarUryasevObj`). What fails in the text's derivation is only the intermediate step of routing through Corollary 3's $a_{\mathrm{KL}}^-(B; b_t)$ on all of $\mathbb{R}$: for $t < \mathbb{E}_{\mu, Q^\star}[L] - L_{\max}$, we have $b_t > 1$, so $b_t$ leaves $[0, 1]$ and $a_{\mathrm{KL}}^-(B; b_t)$ is not defined on $[0, 1]$ (`erratum_cor_cvar_lower_kl_mixture_proof_step`, witnessed on a non-degenerate `Bool × Bool` model with $\kappa(\mathrm{false}) \ne \kappa(\mathrm{true})$ where $b_{-2} = 9/8 \notin [0, 1]$ while the pointwise KL-mixture bound holds for every $t \in \mathbb{R}$).
2. **Finiteness $I_{\mu, \mathrm{ALG}}(M; X) < \infty$ for attainment and to guard `ENNReal.toReal ⊤ = 0`**: When $I_{\mu, \mathrm{ALG}}(M; X) = +\infty$, interpreting $[b_t - \sqrt{\infty / 2}]_+ = 0$ reduces the variational objective to $t \mapsto t$, which has no minimum on $\mathbb{R}$; moreover, in Lean's `ℝ≥0∞`-to-`ℝ` totalization `ENNReal.toReal ⊤ = 0`, omitting $I_{\mu, \mathrm{ALG}}(M; X) \ne \top$ would substitute $I = 0$ into `cvarKlMixtureObj`, yielding a false lower bound on infinite-mutual-information models (`erratum_cor_cvar_lower_kl_mixture_infinite_mi`).

Whenever $I_{\mu, \mathrm{ALG}}(M; X) < \infty$, the stated global minimum inequality over $t \in \mathbb{R}$ **holds** (`cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`): since $0 \le L \le L_{\max}$ implies $b_t = b_0 - t / L_{\max}$ for all $t \le 0$, the objective $g(t) = t + \frac{L_{\max}}{1 - \alpha}[b_t - \sqrt{I/2}]_+$ has negative slope $-\frac{\alpha}{1 - \alpha} < 0$ on $(-\infty, \min(0, L_{\max}(b_0 - \sqrt{I/2}))]$ and equals $t$ on $[L_{\max}, \infty)$, so its global minimum over $\mathbb{R}$ is attained on $[\min(0, L_{\max}(b_0 - \sqrt{I/2})), L_{\max}]$ and is bounded above by the infimum over $[0, L_{\max}]$ (`cvar_lower_kl_mixture_Icc`). Note that evaluating `cvarKlMixtureObj` at a fixed negative threshold such as $t = -1$ can still strictly exceed $\mathrm{CVaR}_\alpha(L)$ (e.g., for $L \equiv 0$, $I = 0$, $L_{\max} = 1$, $\alpha = 1/2$, we have $\mathrm{CVaR}_{1/2}(L) = 0 < 1 = \mathrm{cvarKlMixtureObj}(-1)$, `erratum_cor_cvar_lower_kl_mixture_neg_t`), because $\mathrm{CVaR}_\alpha(L)$ equals the *minimum* of the Rockafellar–Uryasev objective rather than its value at a suboptimal $t < 0$.

---

### 4. Boundary Continuity Step in Proof of Theorem 2 (`bare_jrnl.tex` line 1159, `arXiv:2601.12027v1`)

### Proof-Step Note
In the *(Two–sided bound)* step of the proof of Theorem 2 (`bare_jrnl.tex` line 1159), the text states: *"For fixed $b \in [0, 1]$, the map $a \mapsto D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(b))$ is continuous and convex on $[0, 1]$."*

At the boundary values $b = 0$ and $b = 1$, this map is lower semicontinuous rather than continuous on $[0, 1]$: for example, with $f(u) = (u - 1)^2$ and $b = 0$, we have $D_f(\mathrm{Bern}(0) \Vert \mathrm{Bern}(0)) = 0$ while $D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(0)) = +\infty$ for every $a \in (0, 1]$ (`erratum_thm_bern_ball_endpoint_discontinuous`). Because lower semicontinuity and monotonicity away from $b$ on $[0, 1]$ (`lowerSemicontinuous_csiszarBinaryFDiv`) still imply that every sublevel set $\{a \in [0, 1] : D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(b)) \le B\}$ is a closed subinterval $[a_f^-(B; b), a_f^+(B; b)]$ (`mem_Icc_csiszarBinaryFDivSublevel_iff`), Theorem 2 holds in full generality without additional hypotheses (`generalized_interactive_fano` and `generalized_interactive_fano_kernel`).

## Source & Attribution

* **Title**: *Generalizing the Fano inequality further*
* **Authors**: Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund
* **Copyright**: Copyright © 2026 Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund (retained by the authors under the CC BY 4.0 license)
* **Source**: <https://arxiv.org/abs/2601.12027> (`arXiv:2601.12027v1`, submitted 2026-01-17, revised 2026-01-21)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the source preprint and this adapted formalization are provided "as-is" without warranties of any kind, express or implied.
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2601_12027/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2601.12027v1`, translating the mathematical definitions, theorem statements, and proofs into Lean 4 and adding formal counterexamples and domain refinements. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Compiled TeX Coverage**: Covers every compiled mathematical definition, lemma, theorem, corollary, and mathematical remark in `bare_jrnl.tex` (`arXiv:2601.12027v1`, Sections 3–6), omitting uncompiled `\iffalse ... \fi` draft blocks and narrative introductory/concluding discussion (Sections 1, 2, 7, 8). Both the joint prior-predictive divergence bounds and the fiberwise kernel-integral bounds (`*_kernel`) hold on **arbitrary measurable spaces** (`csiszarFDiv_compProd_prod_le`, `channelMutualInfo_le_lintegral_klDiv_general`), without requiring `MeasurableSpace.CountableOrCountablyGenerated`.
* **Divergence Convention & Domain Refinements**: Uses the Polyanskiy–Wu Csiszár $f$-divergence `InformationTheory.csiszarFDiv` (matching the citation `[polyanskiy2025information]` at `bare_jrnl.tex:848`), under which the general $f$-divergence `CVaR` minimum over `[0, L_max]` and `[0, ∞)` is attained unconditionally (`cvar_lower_bt_isMinOn`, `cvar_lower_bt_isMinOn_kernel`). As detailed in `## Formalization Notes` and witnessed by explicit `Bool × Bool` counterexamples in `Papers/arxiv_2601_12027/Errata.lean`, the hinge and general $f$-divergence `CVaR` bounds require `0 < L_max` and `0 ≤ t`, while the KL-mixture `CVaR` bound attains its global minimum over `ℝ` whenever mutual information is finite (`cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`).

## Module Structure

* [`Papers/arxiv_2601_12027/CsiszarBernoulli.lean`](Papers/arxiv_2601_12027/CsiszarBernoulli.lean): Binary Csiszár $f$-divergence `csiszarBinaryFDiv` on `unitInterval`, monotonicity/antitonicity, joint lower semicontinuity (`lowerSemicontinuous_csiszarBinaryFDiv_prod`), closed sublevel endpoints `csiszarBinaryFDivSublevelInf` / `csiszarBinaryFDivSublevelSup` with full lower semicontinuity on `[0, 1]` (`lowerSemicontinuous_csiszarBinaryFDivSublevelInf`), threshold inversion `csiszarThresholdFDiv`, explicit KL bound `sub_sqrt_le_csiszarBinaryFDivSublevelInf_mul_log`, and general-measurable-space kernel mixture inequalities `csiszarFDiv_compProd_prod_le` and `channelMutualInfo_le_lintegral_klDiv_general`.
* [`Papers/arxiv_2601_12027/Defs.lean`](Papers/arxiv_2601_12027/Defs.lean): Interactive statistical decision-making (ISDM) quantities (`quantileSuccessProb`, `transformExpectation`, `benchmarkTransformExpectation`, `transformProb`, `benchmarkTransformProb`), bounded normalized hinge transforms (`hingeTransform`, `hingeExcessExpectation`, `hingeBenchmarkProb`, `hingeBenchmarkProbFun`), variational `CVaR` objectives (`cvarSublevelObj`, `cvarKlMixtureObj`), and a non-vacuity witness (`exists_interactiveFano_witness_bool`).
* [`Papers/arxiv_2601_12027/InteractiveFano.lean`](Papers/arxiv_2601_12027/InteractiveFano.lean): Randomized $f$-divergence data processing (`randomized_kernel_fDiv_le`, `randomized_map_fDiv_le`), Bernoulli $f$-divergence monotonicity/antitonicity (`bernoulli_fDiv_monotoneOn`, `bernoulli_fDiv_antitoneOn`), interactive quantile Fano tail lower bounds (`interactive_quantile_fano_pointwise`, `interactive_quantile_fano_kernel_pointwise`, `interactive_quantile_fano`, `interactive_quantile_fano_kernel`), and Markov expected-risk lower bounds (`expected_risk_lower_of_interactive_quantile_fano`, `expected_risk_lower_of_interactive_quantile_fano_kernel`).
* [`Papers/arxiv_2601_12027/BoundedTransformFano.lean`](Papers/arxiv_2601_12027/BoundedTransformFano.lean): Generalized interactive Fano inequalities for `[0, 1]`-valued and `[a, b]`-valued transforms (`generalized_interactive_fano_binaryFDiv`, `generalized_interactive_fano_binaryFDiv_kernel`, `generalized_interactive_fano`, `generalized_interactive_fano_kernel`, `generalized_interactive_fano_Icc`), randomized indicator recovery (`randomized_indicator_ae_eq`), one-sided calibrated threshold infimum corollaries (`boundedTransform_fano_calibrated_pointwise`, `boundedTransform_fano_calibrated`, `boundedTransform_fano_calibrated_nonneg`, `boundedTransform_fano_calibrated_of_nonempty` and kernel counterparts), and recovery of the quantile Fano bound (`interactive_quantile_fano_of_boundedTransform`, `interactive_quantile_fano_sSup_of_boundedTransform`).
* [`Papers/arxiv_2601_12027/CVaRLowerBounds.lean`](Papers/arxiv_2601_12027/CVaRLowerBounds.lean): Hinge excess-loss lower bounds (`hingeExcessExpectation_eq_mul_transformExpectation`, `hingeExcessExpectation_lower`, `hingeExcessExpectation_lower_kernel`), general $f$-divergence `CVaR` lower bounds (`cvarSublevelObj_le_rockafellarUryasevObj`, `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_Ici`, `cvar_lower_bt_isMinOn` and kernel counterparts), and explicit KL + mixture mutual-information `CVaR` lower bounds (`cvar_lower_kl_mixture_Icc`, `cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`).
* [`Papers/arxiv_2601_12027/Errata.lean`](Papers/arxiv_2601_12027/Errata.lean): Explicit `Bool × Bool` counterexamples for negative thresholds in the hinge and `CVaR` corollaries, unattained minimum at `b_0 = 1` under strict-AC `fDiv`, pointwise `t ∈ ℝ` proof + `t = -1` evaluation note + `b_t > 1` intermediate proof-step witness + `I = ∞` non-attainment / `toReal ⊤ = 0` guard for the KL-mixture corollary, and endpoint discontinuity at `b = 0` in the Bernoulli $f$-divergence proof step.
* Companion paper-independent foundations in `PaperLib/InformationTheory/FDivergence/Csiszar.lean`, `PaperLib/InformationTheory/FDivergence/Bernoulli.lean`, and `PaperLib/InformationTheory/FDivergence/KernelExt.lean`.

## Source Correspondence (`arXiv:2601.12027v1`)

All paper declarations in `Papers/arxiv_2601_12027/*.lean` live inside `namespace Papers.arxiv_2601_12027` (built on canonical carriers from `ProbabilityTheory` and `InformationTheory`).

| Source (`bare_jrnl.tex` lines) | Source Statement / Concept | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 3 (581–628) | Randomized kernel $T$, $D_f$, $\mathrm{Bern}(p)$, $I_{\mu,\mathrm{ALG}}(M; X)$ | `ProbabilityTheory.Kernel.randomized`, `InformationTheory.csiszarFDiv`, `csiszarBinaryFDiv`, `InformationTheory.channelMutualInfo` |
| Section 4 (646–670) | ISDM prior-predictive law $\mu \otimes P^{M,\mathrm{ALG}}$ and benchmark $\mu \otimes Q$ | `quantileSuccessProb`, `transformExpectation`, `benchmarkTransformExpectation`, `transformProb`, `benchmarkTransformProb`, `exists_interactiveFano_witness_bool` |
| Lemma 1 (848–882) | Data processing inequality for randomized kernels and maps | `randomized_kernel_fDiv_le`, `randomized_map_fDiv_le` (`InformationTheory.csiszarFDiv_comp_right_le`, `InformationTheory.csiszarFDiv_map_le`, `InformationTheory.csiszarFDiv_prod_right`) |
| Lemma 2 (887–891) | Monotonicity and antitonicity of $x \mapsto D_f(\mathrm{Bern}(x) \Vert \mathrm{Bern}(y))$ | `bernoulli_fDiv_monotoneOn`, `bernoulli_fDiv_antitoneOn` (`monotoneOn_csiszarBinaryFDiv_Ici`, `antitoneOn_csiszarBinaryFDiv_Iic`) |
| Theorem 1 (906–1021) | Interactive quantile Fano tail lower bound | `interactive_quantile_fano_pointwise`, `interactive_quantile_fano_kernel_pointwise`, `interactive_quantile_fano`, `interactive_quantile_fano_kernel` |
| Remark 2 "From tail to expectation" (1032–1044) | Markov expected-risk lower bound from quantile Fano | `expected_risk_lower_of_interactive_quantile_fano`, `expected_risk_lower_of_interactive_quantile_fano_kernel` |
| Theorem 2 (1052–1166) | Generalized interactive Fano inequality (Bernoulli divergence, $[a_f^-, a_f^+]$ interval & affine rescaling) | `generalized_interactive_fano_binaryFDiv`, `generalized_interactive_fano_binaryFDiv_kernel`, `generalized_interactive_fano`, `generalized_interactive_fano_kernel`, `generalized_interactive_fano_Icc` |
| Remark 3 (1174–1200) | Randomized bit $\mathbf{1}\{U \le \mathbf{1}\{L < \Delta\}\} = \mathbf{1}\{L < \Delta\}$ a.s. | `randomized_indicator_ae_eq` |
| Corollary 1 (1227–1283) | One-sided calibrated bounded-transform Fano infimum bound | `boundedTransform_fano_calibrated_pointwise`, `boundedTransform_fano_calibrated_kernel_pointwise`, `boundedTransform_fano_calibrated`, `boundedTransform_fano_calibrated_kernel`, `boundedTransform_fano_calibrated_nonneg`, `boundedTransform_fano_calibrated_nonneg_kernel`, `boundedTransform_fano_calibrated_of_nonempty`, `boundedTransform_fano_calibrated_kernel_of_nonempty` |
| Remark 5 "Recovery of Chen--et al. Thm. 2" (1310–1314) | Recovery of quantile Fano from bounded-transform corollary | `interactive_quantile_fano_of_boundedTransform`, `interactive_quantile_fano_sSup_of_boundedTransform` |
| Corollary 2 (1363–1383) | Hinge excess-loss lower bound $\mathbb{E}[(L - t)_+] \ge L_{\max} a_f^-(B; b_t)$ (for $t \ge 0$, $L_{\max} > 0$) | `hingeTransform`, `hingeExcessExpectation`, `hingeBenchmarkProb`, `hingeExcessExpectation_eq_mul_transformExpectation`, `hingeExcessExpectation_lower`, `hingeExcessExpectation_lower_kernel` |
| Corollary 3 (1386–1398) | General $f$-divergence variational $\mathrm{CVaR}_\alpha(L)$ lower bound | `cvarSublevelObj`, `cvarSublevelObj_le_rockafellarUryasevObj`, `cvarSublevelObj_le_rockafellarUryasevObj_kernel`, `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_kernel`, `cvar_lower_bt_sInf_Ici`, `cvar_lower_bt_sInf_Ici_kernel`, `cvar_lower_bt_isMinOn`, `cvar_lower_bt_isMinOn_kernel` |
| Corollary 4 (1400–1417) | Explicit KL + mixture mutual-information $\mathrm{CVaR}_\alpha(L)$ lower bound | `cvarKlMixtureObj`, `cvar_lower_kl_mixture_Icc`, `cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel` |
| Section 6 discrepancies | Explicit discrepancy witnesses for domain, attainment, proof steps, and continuity notes | `erratum_cor_hinge_lower_out_of_range`, `erratum_cor_hinge_lower_ineq_false`, `erratum_cor_cvar_lower_bt_neg_t`, `erratum_cor_cvar_lower_bt_unattained_min`, `cvarKlMixtureObj_le_rockafellarUryasevObj`, `erratum_cor_cvar_lower_kl_mixture_neg_t`, `erratum_cor_cvar_lower_kl_mixture_proof_step`, `erratum_cor_cvar_lower_kl_mixture_infinite_mi`, `erratum_thm_bern_ball_endpoint_discontinuous` |

# Formalization of `arXiv:2609.34213v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All compiled statements and proofs of `arXiv:2609.34213v2` (*Monotonicity of the Rényi channel capacity under non-signaling assisted channel simulation*, Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel) are formalized faithfully without substantive mathematical divergences.

### Minor Formalization Notes (`arXiv:2609.34213v2`)

- **Degenerate empty-alphabet edge cases**: In Section 2.3 (`sec2prelim.tex`), the alphabets $\mathcal{X}, \mathcal{Y}, \mathcal{X}', \mathcal{Y}'$ are implicitly taken to be nonempty finite sets. In Lean 4, `DiscreteChannel X Y := X → PMF Y` automatically forces `Nonempty Y` whenever `Nonempty X` (and `renyiCapacity α W = 0` when `IsEmpty X`). Stating `renyiCapacity_le_of_nonSignalingSimulable` with `[Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]` covers both `IsEmpty X'` (trivially $0 \le R_\alpha(W)$) and `Nonempty X'` (which forces `Nonempty X` via the marginal $E(\cdot \mid x') \in \mathrm{PMF}(X)$).
- **Extended-real value of $E_{\mathrm{sp}}(R, W)$ below $R_0(W)$**: In Section 4.1 (`sec8Application.tex`), $E_{\mathrm{sp}}(R, W) = \sup_{\alpha \in (0, 1)} \frac{1 - \alpha}{\alpha}(R_\alpha(W) - R)$ diverges to $+\infty$ for rates $R < R_0(W)$. Formalizing `spherePackingExponent` with codomain `WithTop ℝ` preserves exact equality at $+\infty$ as well as for all finite values $R \ge R_0(W)$.
- **Zero-error convention in $\log(1 - \bar\varepsilon(W'))$**: In Corollary 2 (Section 4.2, `sec8Application.tex`), taking $\log(1 - \bar\varepsilon(W'))$ requires $1 - \bar\varepsilon(W') > 0$; when $1 - \bar\varepsilon(W') = 0$, the target bounds of Corollaries 2 and 3 hold immediately since $0 \le \exp(\cdot)$ and $0 \le M^{-1}(\sum_y \max_x W(y \mid x))^n$.

## Source & Attribution

- **Title**: *Monotonicity of the Rényi channel capacity under non-signaling assisted channel simulation*
- **Author(s)**: Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel
- **Copyright**: Copyright © 2026 Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34213 (`arXiv:2609.34213v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axiom footprint**: Every declaration in `Papers.arxiv_2609_34213` and its supporting `PaperLib.InformationTheory.RenyiCapacity.*` modules is proved completely (`sorry`-free) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Canonical Carriers & Shared Library Foundations

Rather than duplicating standard channel or Rényi-divergence definitions, all theorems in `Papers.arxiv_2609_34213` are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

- `InformationTheory.DiscreteChannel` (`PaperLib.InformationTheory.ChannelCapacity.Defs`): discrete memoryless channels $W : X \to \mathrm{PMF}(Y)$, $n$-fold product channels `dmcExtend`, and Shannon capacity `infoCapacity`.
- `InformationTheory.renyiDiv`, `InformationTheory.sibsonMutualInfo` (`PaperLib.InformationTheory.Renyi.{Divergence,MutualInformation}`): extended-real Rényi divergence $D_\alpha$ and Sibson mutual information $I_\alpha$.
- `InformationTheory.channelMutualInfoNat` (`PaperLib.InformationTheory.RateDistortion.Defs`): natural-logarithm Shannon mutual information $I_{\mathrm{nat}}(p, W)$.
- `InformationTheory.renyiCapacity`, `InformationTheory.channelSibsonMutualInfo`, `InformationTheory.natInfoCapacity` (`PaperLib.InformationTheory.RenyiCapacity.Basic`): finite-alphabet Rényi channel capacity $R_\alpha(W)$ for all extended orders $\alpha \in [0, \infty]$ and natural-logarithm Shannon capacity $C_{\mathrm{nat}}(W)$.
- `InformationTheory.renyiCapacity_one_eq_natInfoCapacity`, `InformationTheory.renyiCapacity_top_eq_log_sum_sup'`, `InformationTheory.renyiCapacity_zero_eq_neg_log_min_max`, `InformationTheory.renyiCapacity_zero_eq_log_fractionalPackingNumber` (`PaperLib.InformationTheory.RenyiCapacity.Endpoints`): closed-form evaluations at $\alpha \in \{0, 1, \infty\}$ and strong LP duality $\alpha^*(W) = \tau^*(W)$.
- `InformationTheory.ofReal_renyiCapacity_eq_iInf_iSup_renyiDiv`, `InformationTheory.renyiCapacity_eq_toReal_iInf_iSup_renyiDiv`, `InformationTheory.exists_isMinOn_iSup_renyiDiv` (`PaperLib.InformationTheory.RenyiCapacity.InformationRadius`): unified information-radius characterization across all $\alpha \in [0, \infty]$.
- `InformationTheory.young_inequality_rpow`, `InformationTheory.rpow_eq_iSup_legendre`, `InformationTheory.rpow_eq_iInf_legendre_of_lt_one` (`PaperLib.InformationTheory.RenyiCapacity.Variational`): Young–Legendre representations for $\alpha > 1$ and $0 < \alpha < 1$.
- `InformationTheory.exists_renyiCenter_of_lt_one`, `InformationTheory.exp_sub_one_mul_renyiCapacity_eq_iSup_iInf`, `InformationTheory.exists_renyiCenter_of_one_lt`, `InformationTheory.exp_sub_one_mul_renyiCapacity_eq_iInf_iSup` (`PaperLib.InformationTheory.RenyiCapacity.Minimax`): Csiszár minimax duality and existence of Rényi centers $\widetilde{Q}$.
- `InformationTheory.tendsto_renyiCapacity_ofReal_nhdsGT_zero` (`PaperLib.InformationTheory.RenyiCapacity.Continuity`): right-continuity $\lim_{\alpha \downarrow 0} R_\alpha(W) = R_0(W)$.
- `InformationTheory.renyiCapacity_dmcExtend` (`PaperLib.InformationTheory.RenyiCapacity.Product`): additivity $R_\alpha(W^{\otimes n}) = n\, R_\alpha(W)$ on $n$-fold memoryless channels.

# Paper Fidelity

| Paper Item | Kind | Status | Lean Declaration | Module | Source Ref | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (Eqs. (6)–(8)) | Definition | Formalized | `NonSignalingBox`, `NonSignalingSimulable`, `NonSignalingBox.simulatedChannel` | `Papers.arxiv_2609_34213.NonSignaling` | `sec2prelim.tex` | Non-signaling super-channel $\Pi(x, y' \mid x', y)$ with backward marginal $E(x \mid x')$ and forward marginal $F(y' \mid y)$ |
| Preorder structure of non-signaling simulation | Proposition | Formalized | `NonSignalingSimulable.refl`, `NonSignalingSimulable.trans`, `NonSignalingBox.comp` | `Papers.arxiv_2609_34213.NonSignaling` | `sec2prelim.tex` | Reflexivity via identity box and transitivity via contraction of intermediate alphabets |
| One-way no-forward signaling boxes (Eq. (8)) | Definition | Formalized | `ForwardNonSignalingBox`, `ForwardNonSignalingSimulable`, `NonSignalingBox.toForwardNonSignalingBox`, `NonSignalingSimulable.forwardNonSignalingSimulable` | `Papers.arxiv_2609_34213.NonSignaling` | `sec2prelim.tex`, `sec6alphainf.tex` | Captures one-way forward-non-signaling boxes used in Remark 1 |
| Lemma 1 (Eq. (17)) | Lemma | Formalized | `infoCapacity_le_of_nonSignalingSimulable`, `natInfoCapacity_le_of_nonSignalingSimulable` | `Papers.arxiv_2609_34213.MonotonicityAlphaOne` | `sec3alphaeq1.tex` | Proved via 4-tuple joint law $(X', X, Y, Y')$, chain rule, and conditional independence $I(X; Y' \mid X', Y) = 0$, $I(X'; Y \mid X) = 0$ |
| Lemma 2 (Eq. (44)) | Lemma | Formalized | `renyiCapacity_le_of_nonSignalingSimulable_of_lt_one`, `subcriticalCenter_le_simulated_row`, `subcriticalLocalTestFn_rpow_le` | `Papers.arxiv_2609_34213.MonotonicityAlphaLtOne` | `sec4alphalt1.tex` | Subcritical ($0 < \alpha < 1$) monotonicity via Rényi center $\widetilde{Q}$, pushforward $\widehat{Q}$, Legendre duality, and negative-power Jensen inequality |
| Lemma 3 (Eq. (68)) | Lemma | Formalized | `renyiCapacity_le_of_nonSignalingSimulable_of_one_lt`, `supercriticalSimulatedRow_le_center`, `pushforwardCenter_pos_of_simulatedChannel_pos` | `Papers.arxiv_2609_34213.MonotonicityAlphaGtOne` | `sec5alphagt1.tex` | Supercritical ($1 < \alpha < \infty$) monotonicity via exponentiated surrogate $S_\alpha$, support propagation, and Young–Legendre duality |
| Variational linearization of column-max sum (Eq. (101)) | Proposition | Formalized | `colMaxSum`, `renyiCapacity_top_eq_log_colMaxSum`, `colMaxSum_eq_iSup_reverseChannel` | `Papers.arxiv_2609_34213.MonotonicityAlphaInf` | `sec6alphainf.tex` | Expresses $\sum_y \max_x W(y \mid x)$ as $\sup_\sigma \sum_{x, y} \sigma(x \mid y) W(y \mid x)$ |
| Remark 1 | Remark | Formalized | `renyiCapacity_top_le_of_forwardNonSignalingSimulable` | `Papers.arxiv_2609_34213.MonotonicityAlphaInf` | `sec6alphainf.tex` | Monotonicity of $R_\infty$ requires only the no-forward signaling marginal (Eq. (8)) |
| Lemma 4 (Eq. (95)) | Lemma | Formalized | `renyiCapacity_top_le_of_nonSignalingSimulable` | `Papers.arxiv_2609_34213.MonotonicityAlphaInf` | `sec6alphainf.tex` | Monotonicity $R_\infty(W') \le R_\infty(W)$ under general non-signaling simulation |
| Lemma 5 (Eq. (115)) | Lemma | Formalized | `renyiCapacity_zero_le_of_nonSignalingSimulable`, `fractionalPackingNumber_le_of_nonSignalingSimulable` | `Papers.arxiv_2609_34213.MonotonicityAlphaZero` | `sec6.1alpha0.tex` | Order-$0$ monotonicity $R_0(W') \le R_0(W)$ via right-continuity $\lim_{\alpha \downarrow 0} R_\alpha = R_0$ and fractional packing monotonicity $\alpha^*(W') \le \alpha^*(W)$ |
| Theorem 1 | Theorem | Formalized | `renyiCapacity_le_of_nonSignalingSimulable` | `Papers.arxiv_2609_34213.MainTheorem` | `sec7main.tex` | Unified monotonicity $R_\alpha(W') \le R_\alpha(W)$ across all extended orders $\alpha \in [0, \infty]$ |
| Gallager's $E_0$ & Csiszár's identity (Section 4.1) | Proposition | Formalized | `gallagerE0`, `gallagerE0_eq_mul_channelSibsonMutualInfo`, `csiszar_gallager_eq_renyiCapacity` | `Papers.arxiv_2609_34213.Applications` | `sec8Application.tex` | Exact relation $\rho R_{1/(1+\rho)}(W) = \sup_P E_0(\rho, P, W)$ ($\rho > 0$) and $\inf_P E_0(\rho, P, W)$ ($-1 < \rho < 0$) |
| Corollary 1 | Corollary | Formalized | `randomCodingExponent`, `spherePackingExponent`, `strongConverseExponent`, `exponent_curves_monotone_of_nonSignalingSimulable` | `Papers.arxiv_2609_34213.Applications` | `sec8Application.tex` | Pointwise monotonicity $E_{\mathrm{r}}(R, W') \le E_{\mathrm{r}}(R, W)$, $E_{\mathrm{sp}}(R, W') \le E_{\mathrm{sp}}(R, W)$, and $E_{\mathrm{sc}}(R, W') \ge E_{\mathrm{sc}}(R, W)$ |
| Corollary 2 | Corollary | Formalized | `NonSignalingAssistedCode`, `nsCodeAvgSuccess`, `nonSignaling_strong_converse_of_one_lt`, `nonSignaling_strong_converse_exponent` | `Papers.arxiv_2609_34213.Applications` | `sec8Application.tex` | Finite-blocklength strong converse $1 - \bar\varepsilon(W') \le \exp(-n E_{\mathrm{sc}}(R, W))$ for non-signaling assisted codes |
| Corollary 3 | Corollary | Formalized | `nonSignaling_strong_converse_top` | `Papers.arxiv_2609_34213.Applications` | `sec8Application.tex` | Closed-form order-$\infty$ strong converse bound $1 - \bar\varepsilon(W') \le M^{-1} (\sum_y \max_x W(y \mid x))^n$ |

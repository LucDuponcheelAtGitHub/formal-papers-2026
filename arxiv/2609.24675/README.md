# Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.24675v2`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance Constraints*
- **Author(s)**: Qiaosheng Zhang, Lin Zhou, Xuelong Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.24675 (`arXiv:2609.24675v2`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, and appendix calculation in
`arXiv:2609.24675v2` — together with all cited finite-blocklength converse, Berry–Esseen,
Hoeffding, threshold-decoding, channel-resolvability, and expurgation prerequisites from
Tahmasbi & Bloch (*IEEE Trans. Inf. Theory* 65(6), 2019) — is formalized and proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axioms or open-conjecture hypotheses.

## Main Results

Let `C : BinaryCovertDMC Y Z` be a binary-input discrete memoryless covert communication channel
with legitimate receiver laws $(P_0, P_1)$, warden laws $(Q_0, Q_1)$ satisfying $Q_1 \ll Q_0$,
$Q_1 \neq Q_0$, $P_1 \ll P_0$, $D_P = D(P_1 \Vert P_0) > 0$, $V_P = \mathrm{Var}_{P_1}[\log(P_1/P_0)] > 0$,
$D_Q = D(Q_1 \Vert Q_0) > 0$, and $\chi_2(Q_1 \Vert Q_0) > 0$:

- **Theorem 1 (`theorem1_ppm_tv_approx` in `HighFreqAndTheorem1.lean`)**: For $n = m\ell + r$ with
  $0 \le r < \ell$ and $0 < c_0 \le \ell / m \le c_1 < \infty$, the variational distance between
  the pulse-position modulation (PPM) warden output distribution $P_{Z,\mathrm{PPM}}^{n,\ell}$ and
  the innocent output distribution $Q_0^{\otimes n}$ satisfies
  $$\left\lvert \mathbb{V}\bigl(P_{Z,\mathrm{PPM}}^{n,\ell}, Q_0^{\otimes n}\bigr) -
    \left(1 - 2 Q\!\left(\frac{\ell}{2}\sqrt{\frac{\chi_2(Q_1 \Vert Q_0)}{n}}\right)\right)
  \right\rvert \le \frac{C_{\mathrm{TV}}}{\sqrt{n}}.$$
- **Theorem 2 (`theorem2_maxMsgSizeV_secondOrder` in `CodingAsymptotics.lean`)**: For every
  $0 < \epsilon < 1$ and $0 < \delta < 1$, writing $\Gamma = Q^{-1}((1 - \delta)/2)$, the maximum
  achievable message set size $M_{\mathbb{V}}^*(n, \epsilon, \delta)$ under maximum error
  probability $\epsilon$ and variational-distance covertness $\delta$ satisfies
  $$\left\lvert \log M_{\mathbb{V}}^*(n, \epsilon, \delta) -
    \left(\frac{2 \Gamma D_P}{\sqrt{\chi_2(Q_1 \Vert Q_0)}} n^{1/2} -
      \sqrt{\frac{2 \Gamma V_P}{\sqrt{\chi_2(Q_1 \Vert Q_0)}}} Q^{-1}(\epsilon) n^{1/4}\right)
  \right\rvert \le C_2 \log n.$$
- **Secret-key scaling and keyless regime (Remark 2, `exists_covertCodeV_secondOrder` and
  `exists_keyless_covertCodeV_secondOrder` in `CodingAsymptotics.lean`)**: The second-order
  optimal throughput is achieved by deterministic PPM codes with secret-key length
  $\log K_n = \frac{2\Gamma}{\sqrt{\chi_2(Q_1 \Vert Q_0)}} [D_Q - D_P]^+ n^{1/2} + o(n^{1/2})$,
  and with $K_n = 1$ (no shared secret key) whenever $D_Q < D_P$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_24675/ChannelModel.lean` | Divergences (`klPMF`, `tvPMF`, `chiSqPMF`), `BinaryCovertDMC`, Definitions 1 & 2 (`CovertCode`, `IsReliable`, `IsCovertCodeV`, `IsCovertCodeD`, `maxMsgSizeV`, `maxMsgSizeD`), PPM distributions (`ppmBlockPMF`, `ppmBlockProdPMF`, `ppmInputPMF`, `ppmWardenDist`), and `BSC` witness |
| `Papers/arxiv_2609_24675/FourierKernel.lean` | Overlap kernel `laplaceKernel`, Lemma 4 (`laplaceKernel_perturbation_bound`), exact Fourier transform, Fourier inversion, Parseval smoothing bound, Gaussian expectation formula, and tail integral bound |
| `Papers/arxiv_2609_24675/MidpointAndMoments.lean` | Bhattacharyya coefficient `bhattacharyyaBlock`, midpoint PMF `midpointBlockPMF`, `llrBlock`/`llrSum`, Lemma 1 (`tvPMF_ppmBlockProdPMF_midpoint`), exact 1st–4th moments of `blockRatioMean`, and Hoeffding tail |
| `Papers/arxiv_2609_24675/LLRAsymptotics.lean` | Equation `(A)` (`bhattacharyyaBlock_pow_approx`, `bhattacharyyaBlock_pow_mul_approx`), midpoint mean and variance expansions (`midpoint_llrBlock_mean_approx`, `midpoint_llrBlock_variance_approx`), and third absolute centered moment bound (Appendix G) |
| `Papers/arxiv_2609_24675/LowFreqExpansion.lean` | Complex moment-generating function `momentGenBlock`, Lemma 2 (`log_momentGenBlock_expansion`), `fourierErrDensity`, and Proposition 1 (`proposition1_lowFreq_bound`) |
| `Papers/arxiv_2609_24675/BlockCharFunBounds.lean` | Appendix C.1 quadratic bound (`norm_charFun_llrBlock_le_quadratic`) and Appendix D.1 contraction bound (`norm_charFun_llrBlock_contraction`) |
| `Papers/arxiv_2609_24675/Desmoothing.lean` | Lemma 3 uniform anti-concentration (`llrSum_antiConcentration`) and Proposition 5 desmoothing bounds (`desmoothing_llrSum_le`, `desmoothing_gaussian_le`) |
| `Papers/arxiv_2609_24675/HighFreqAndTheorem1.lean` | Propositions 2, 3, and 4 (`proposition2_medLowFreq_bound`, `proposition3_contraction_bound`, `proposition4_highFreq_bound`), Equation `(B)` (`llrSum_laplaceKernel_approx`), and Theorem 1 (`theorem1_ppm_tv_approx`) |
| `Papers/arxiv_2609_24675/SecondOrderConverse.lean` | Inverse Gaussian tail `gaussianQInv`, bounded-weight subcode extraction (`exists_key_subcode_bounded_weight`), and second-order converse (`maxMsgSizeV_upper_bound`) |
| `Papers/arxiv_2609_24675/RandomCoding.lean` | Main-channel PPM law `ppmMainDist`, codeword Berry–Esseen reliability (`ppmCodeword_infoDensity_berryEsseen`), and second-moment bound (`ppmMainDist_secondMoment_le`) |
| `Papers/arxiv_2609_24675/RandomCodingAchievability.lean` | Warden PPM joint law `ppmWardenJointPMF`, Hoeffding tail (`ppmWarden_llr_hoeffding_of_two_le`), `thresholdDecoder`, and pairwise confusion bound (`random_ppm_pairwise_confusion_le`) |
| `Papers/arxiv_2609_24675/Proposition6Achievability.lean` | Soft-covering resolvability (`ppmRandomCoding_resolvability_le`), two-stage subcode expurgation, Proposition 6 (`exists_covertCodeV_of_ppm_tv_le`), and keyless case (`exists_keyless_covertCodeV_of_ppm_tv_le`) |
| `Papers/arxiv_2609_24675/CodingAsymptotics.lean` | Section IV.B pulse selection (`ppmPulseCount`, `ppm_pulse_selection_tv_le`), Remark 2 (`exists_covertCodeV_secondOrder`, `exists_keyless_covertCodeV_secondOrder`), Theorem 2 (`theorem2_maxMsgSizeV_secondOrder`), and `BSC` witness (`exists_bsc_theorem2_witness`) |
| `Papers/arxiv_2609_24675.lean` | Top-level umbrella re-exporting all modules under `namespace Papers.arxiv_2609_24675` |

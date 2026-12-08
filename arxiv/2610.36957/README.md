# Formalization of `arXiv:2610.36957v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every mathematical definition, cited background theorem, intermediate lemma, proposition, theorem, corollary, and mathematical remark in `Fourier_Char.tex` (`arXiv:2610.36957v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Several compiled hypotheses in the source manuscript exhibit minor mathematical or typographical discrepancies (such as omitted $n \ge 1$ or odd-$n$ bounds, omitted reflections in the triple product definition, and domain/Fourier-dual slips for $e_k$, $\delta_0^k$, and $\mathbb{1}_k$). Every such discrepancy is explicitly witnessed by a compiling counterexample on genuine carriers and paired with its amended theorem statement; see `## Formalization Notes`.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies between the literal TeX source `Fourier_Char.tex` (`arXiv:2610.36957v1`, *Characterization of Fourier transform of Hilbert space Valued functions*, Satyajyoti Achar, Md Hasan Ali Biswas, Ramesh Manna) and the formalized Lean 4 statements in `Papers/arxiv_2610_36957/`. Every discrepancy is verified with explicit counterexamples proved under standard Lean axioms on canonical carriers in `Papers.arxiv_2610_36957.ErrataWitnesses` and `Papers.arxiv_2610_36957.ErrataWitnessesExtra`.

---

### 1. Dimension-zero exclusion in the cited continuous scalar theorems (Theorem 1.1, `Fourier_Char.tex:53-60`; Theorem 1.2, `Fourier_Char.tex:62-68`)

- **Compiled statement**: Theorem 1.1 and Theorem 1.2 state their conclusions for $\mathbb{R}^n$ without explicitly writing $n \ge 1$.
- **Note**: At $n = 0$ (`EuclideanSpace ℝ (Fin 0)`), every Schwartz function is constant and the Fourier transform reduces to the identity. Composing with the continuous multiplicative bijection `Complex.conjNormMulChar` ($z \mapsto |z| \overline{z}$) satisfies all hypotheses of Theorem 1.2 and Theorem 1.1 while failing the conclusions `f ↦ f ∘ B`, `f ↦ conj (f ∘ B)`, `f ↦ 𝓕 (f ∘ B)`, and `f ↦ conj (𝓕 (f ∘ B))`.
- **Formal witness**: `Papers.arxiv_2610_36957.erratum_alesker_dim_zero_th12` and `Papers.arxiv_2610_36957.erratum_alesker_dim_zero` (`ErrataWitnessesExtra.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.th_1_2` and `Papers.arxiv_2610_36957.th_alesker` (`CitedClassical.lean`) explicitly assume `[NeZero n]` ($n \ge 1$). (Note that the main Hilbert-space-valued theorems `th_main_th_r_1`, `th_main_th_r`, `cor_main_th_cor`, and `cor_main_th_involution` hold in all dimensions $n \ge 0$, including $n = 0$.)

### 2. Omitted reflections in the distributional triple product definition (`Fourier_Char.tex:160` vs `Fourier_Char.tex:164`)

- **Compiled statement**: Eq. (1.8) (`L160`) prints $\langle (f \mathbin{\blacksquare} g) \otimes h, \phi\rangle = \langle f, (\phi \times h) \mathbin{\blacksquare} g\rangle$ without reflection $\widetilde{\cdot}$ on $h$ and $g$, whereas Eq. (1.10) (`L164`) states $((f \mathbin{\blacksquare} g) \otimes h)\,\widehat{} = (\widehat{f} \mathbin{\fisheye} \widehat{g}) \circledast \widehat{h}$.
- **Note**: Without the reflections $\widetilde{h}, \widetilde{g}$ in `L160`, the Fourier intertwining identity `L164` fails for every dimension $n \ge 1$ (`distTripleProdUnrefl`).
- **Formal witness**: `Papers.arxiv_2610_36957.erratum_L160_unreflected_fourier_fails` (`ErrataWitnesses.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.distTripleProd` (`Defs.lean`) includes the reflections $\widetilde{h}$ and $\widetilde{g}$ symmetrically with `L156` (`distTripleConv`), making `distFourier_distTripleProd` (`DeltaConvolution.lean`) valid verbatim.

### 3. Literal $U(e_k) \in H$ condition in Theorem 1.6 (`Fourier_Char.tex:185`) and Corollary 3.4 (`Fourier_Char.tex:1362`)

- **Compiled statement**: Condition `(iii)` of Theorem 1.6 (`L185`) and condition `(i)` of Corollary 3.4 (`L1362`) write $U e_k \in H$.
- **Note**: Viewing $e_k$ as a constant tempered distribution (`constDist`), its distributional Fourier transform is $\delta_0^k$ (`distFourier_constDist`), which does not lie in $H$ for $n \ge 1$ (`constDist_notMem_range_embedSchwartz`). In fact, for every $n \ge 1$, no bijection $U$ with bijective extension $U'$ satisfying $U'((f \mathbin{\fisheye} g) \circledast h) = (U' f \mathbin{\blacksquare} U g) \otimes U h$ can satisfy $U'(e_k) \in H$.
- **Formal witness**: `Papers.arxiv_2610_36957.erratum_continuous_Ue_impossible` (`ErrataWitnesses.lean`).
- **Formalization**: Matching the paper's reduction $T = U \circ \mathcal{F}$ (`L1341`, where $T(e_k) \in H$ corresponds to $U(\mathcal{F}(e_k)) = U(\delta_0^k) \in H$), `Papers.arxiv_2610_36957.th_main_th_r`, `Papers.arxiv_2610_36957.cor_main_th_cor`, and `Papers.arxiv_2610_36957.cor_main_th_involution` (`ContinuousChar.lean`) require `∀ k : ℕ, ∃ v : H, U' (deltaCoord e 0 k) = constDist v`.

### 4. Section 3 Step 4 double-shift evaluation (`Fourier_Char.tex:756`) and unit scalar (`Fourier_Char.tex:765`)

- **Compiled statement**: In Section 3 Step 4, `L756` evaluates $\delta_0^k$ via iterated representations of $\delta_p^k$, and `L765` states that the scalar $\gamma_0(0)$ in $T'(\delta_0^k) = \gamma_0(0)\delta_0^k$ equals $\pm 1$.
- **Note**:
  1. In the double-delta evaluation `(L756)`, the inner shift $+p$ and outer shift $-p$ cancel in `S_H`, producing $\delta_0^k$ rather than $\delta_{2p}^k$ whenever $p \ne 0$.
  2. In `L765`, $T(f) = i f$ with extension $T'(\Lambda) = (-i)\Lambda$ satisfies every hypothesis of Theorem 1.8 while $T'(\delta_0^k) = (-i)\delta_0^k$ and $-i \notin \{1, -1\}$.
- **Formal witnesses**: `Papers.arxiv_2610_36957.erratum_L756_shift_witness` (`ErrataWitnessesExtra.lean`) and `Papers.arxiv_2610_36957.erratum_L765_smul_I_witness` (`ErrataWitnesses.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.step4_delta_zero` (`ContinuousSteps4To6.lean`) deduces $u(0) = 0$ directly from point-support preservation and proves $\|\gamma\| = 1$ (unit complex modulus), which suffices throughout Steps 5–9 (`th_main_th_r_1`).

### 5. Lower bound $n > 1$ in the cited discrete scalar characterization (Theorem 1.9, `Fourier_Char.tex:259-270`)

- **Compiled statement**: Theorem 1.9 (`L259-270`) asserts $\eta \in \{1, \dots, n - 1\}$ without stating $n > 1$.
- **Note**: At $n = 1$, the identity operator on $\mathbb{C}^{\mathbb{Z}/1\mathbb{Z}}$ satisfies all hypotheses while `{1, ..., n - 1}` (`Finset.Ico 1 1`) is empty.
- **Formal witness**: `Papers.arxiv_2610_36957.erratum_disc_jaming_n1` (`ErrataWitnessesExtra.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.th_discrete_jaming` and `Papers.arxiv_2610_36957.th_discrete_jaming_unit` (`DiscreteChar.lean`) require `1 < n`.

### 6. Oddness and $n > 1$ in discrete Hilbert-valued theorems Theorem 4.4 (`Fourier_Char.tex:1482-1500`) and Theorem 4.3 (`Fourier_Char.tex:1455-1479`)

- **Compiled statement**: Theorem 4.4 (`L1482-1500`), Theorem 4.3 (`L1455-1479`), Theorem 1.10 (`L284-315`), and Corollary 4.5 (`L1711-1721`) are stated for arbitrary $n$, and Step 3 (`L1544`) deduces $u(0) = 0$ from $|c|^2 \delta_{2 u(0)}^k = \delta_0^k$.
- **Note**: For even $n = 2m \ge 2$, the order-$2$ element $m \in \mathbb{Z}/2m\mathbb{Z}$ satisfies $2m = 0$ with $m \ne 0$. Consequently, the half-period shift `evenHalfShift m` ($a(j) \mapsto a(j - m)$) satisfies all hypotheses of Theorem 4.4 yet fails its inner-product conclusion for every unit $\eta$, and `evenHalfShift m ∘ ZMod.dft` satisfies all hypotheses of Theorem 4.3, Theorem 1.10, and Corollary 4.5 (including $U(\delta_0^{e_k}) = \mathbb{1}_{e_k}$) yet fails their conclusions for every unit $\eta$. At $n = 1$, `{1, ..., n - 1}` is also empty.
- **Formal witnesses**: `Papers.arxiv_2610_36957.erratum_T4_4_even_counterexample` (`ErrataWitnesses.lean`), `Papers.arxiv_2610_36957.erratum_main_discrete_even_counterexample`, and `Papers.arxiv_2610_36957.erratum_cor_main_discrete_even_counterexample` (`ErrataWitnessesExtra.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.th_T4_4_unit`, `Papers.arxiv_2610_36957.th_T4_4`, `Papers.arxiv_2610_36957.th_main_discrete_unit`, `Papers.arxiv_2610_36957.th_main_discrete`, `Papers.arxiv_2610_36957.cor_main_discrete`, and `Papers.arxiv_2610_36957.th_intro_discrete` (`DiscreteChar.lean`) require `1 < n` and `Odd n`.

### 7. Discrete basis continuity and fixed-point normalization (`Fourier_Char.tex:284-315`, `L1456`, `L1711-1721`)

- **Compiled statement**:
  1. Theorem 1.10 (`L285`, `L297`) and Theorem 4.3 (`L1456`) state continuity for $c \mapsto T(\mathbb{1}_{c e_k})$ and constancy of $T(\mathbb{1}_k)$ (using $T$ where the ambient operator is $U$).
  2. Theorem 1.10 (`L305`) and Corollary 4.5 (`L1712-1714`) assume $U(b_k) = b_k$ where $b_k = \mathbb{1}_k + \mathcal{F}\mathbb{1}_k$.
- **Note**:
  1. For $n > 1$, $\mathcal{F}(\mathbb{1}_{e_k}) = n\,\delta_0^{e_k}$ is not constant (`dft_discConst`), and no operator $U$ satisfying the conclusion of Theorem 4.3 can map $\mathbb{1}_{e_k}$ to a constant function (`erratum_disc_1k_const_impossible`, `ErrataWitnesses.lean`); under $T = U \circ \mathcal{F}^{-1}$ (implicit at `L1480`), $\mathcal{F}^{-1}(c\,\mathbb{1}_{e_k}) = c\,\delta_0^{e_k}$, so the hypotheses are $c \mapsto U(c\,\delta_0^{e_k})$ continuous and $U(\delta_0^{e_k})$ constant.
  2. For every $n \ge 2$, $\mathcal{F}(b_k)(0) = 2n\,e_k$ whereas $b_k(0) = (1 + n) e_k$, so $\mathcal{F}(b_k) \ne b_k$ and no operator $U$ satisfying the conclusion of Theorem 4.3 can satisfy $U(b_k) = b_k$.
- **Formal witnesses**: `Papers.arxiv_2610_36957.dft_discConst`, `Papers.arxiv_2610_36957.erratum_disc_1k_const_impossible`, and `Papers.arxiv_2610_36957.erratum_disc_bk_impossible` (`ErrataWitnesses.lean`).
- **Formalization**: `Papers.arxiv_2610_36957.th_main_discrete` uses continuity of $c \mapsto U(c\,\delta_0^{e_k})$ and constancy of $U(\delta_0^{e_k})$, while `Papers.arxiv_2610_36957.cor_main_discrete` and `Papers.arxiv_2610_36957.th_intro_discrete` (`DiscreteChar.lean`) use the normalization `∀ k : ℕ, U (discDelta 0 (e k)) = discConst (e k)` (matching $\mathcal{F}(\delta_0^{e_k}) = \mathbb{1}_{e_k}$).

### 8. Sesquilinear adjoint swap in distributional Fourier transform (`Fourier_Char.tex:147, 151`)

- **Compiled statement**: `L147` defines $\langle \widehat{f}, \phi\rangle = \langle f, \widehat{\phi}\rangle$ and `L151` defines $\langle \widecheck{f}, \phi\rangle = \langle f, \widecheck{\phi}\rangle$.
- **Note**: Under the paper's conjugate-linear vector-valued distribution embedding $\langle f, \phi\rangle = \int_{\mathbb{R}^n} \langle \phi(x), f(x)\rangle\,dx$ (`L224`, in Mathlib `embedSchwartz f φ = ∫ x, inner ℂ (f x) (φ x)`), Plancherel gives $\langle \mathcal{F}f, \phi\rangle = \langle f, \mathcal{F}^{-1}\phi\rangle$ and $\langle \mathcal{F}^{-1}f, \phi\rangle = \langle f, \mathcal{F}\phi\rangle$.
- **Formalization**: `Papers.arxiv_2610_36957.distFourier` and `Papers.arxiv_2610_36957.distFourierInv` (`Defs.lean`) define `distFourier Λ = Λ ∘ 𝓕⁻` and `distFourierInv Λ = Λ ∘ 𝓕`, making `distFourier_embedSchwartz`, `distFourierInv_embedSchwartz`, and the intertwining laws Eq. (1.9)–(1.10) (`L163-164`) hold verbatim.

## Source & Attribution

- **Title**: *Characterization of Fourier transform of Hilbert space Valued functions*
- **Author(s)**: Satyajyoti Achar, Md Hasan Ali Biswas, Ramesh Manna
- **Copyright**: Copyright © 2026 Satyajyoti Achar, Md Hasan Ali Biswas, Ramesh Manna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36957 (`arXiv:2610.36957v1`, arXiv math.FA (2026), October 27, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Supporting Reusable Library Modules

The paper relies on canonical carriers (`SchwartzMap`, `TemperedDistribution`, `EuclideanSpace`, `HilbertBasis`, `lp`, `ZMod.dft`) and reuses or adds the following general modules in `PaperLib/`:

- `PaperLib.Analysis.Complex.MultiplicativeCharacter`: automatic $\mathbb{R}$-linearity/continuity of locally bounded additive maps on normed spaces, classification of continuous multiplicative injective maps on $\mathbb{C}$ (`Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective`), and real-differentiability/ring-endomorphism rigidity (`Complex.eq_id_or_conj_of_continuous_mul_bijective_differentiableAt_zero`, `Complex.conjNormMulChar`).
- `PaperLib.Analysis.Distribution.TemperedPointSupport`: multi-index differentiation on Schwartz spaces and tempered distributions, linear independence of point-supported Dirac derivatives, and Schwartz's structure theorem for point-supported tempered distributions in finite dimensions.
- `PaperLib.Analysis.Distribution.TemperedSupport`, `PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear`, `PaperLib.Analysis.SequenceSpace.FrechetShift`, `PaperLib.Analysis.Fourier.CyclicPlancherel`: distributional support theory, Hilbert-space-valued Schwartz nuclearity/expansions, and cyclic-group DFT Plancherel identities.

## Module Inventory

- [`Defs.lean`](Papers/arxiv_2610_36957/Defs.lean): Schwartz space `S_H = 𝓢(EuclideanSpace ℝ (Fin n), H)`, dual `SchwartzDual n H`, operations `hilbertConv` (`*`), `scalarVecConv` (`⊙`), `hilbertProd` (`×`), `scalarVecMul` (`■`), distributional triple operations `distTripleConv` and `distTripleProd`, `constDist`, `deltaVec`, `deltaCoord`, `IsOrthoTo`, `embedSchwartz`, `distFourier`, `distFourierInv`, `distReflect`, and discrete operations on `ZMod n → H`.
- [`DeltaConvolution.lean`](Papers/arxiv_2610_36957/DeltaConvolution.lean): Fourier and reflection laws for continuous triple operations, injectivity of `embedSchwartz`, and triple-product/triple-convolution distribution extensionality (`distTripleProd_eq_iff`, `distTripleConv_eq_iff`).
- [`DistributionalConv.lean`](Papers/arxiv_2610_36957/DistributionalConv.lean): multi-index derivatives `schwartzMultiDeriv`/`distMultiDeriv`, convergence of Hilbert-basis expansions in `S_H`, point-support structure in `S_H'`, product subalgebra `S₁`, and Step 1 associativity identities (`eq_T_ONB_1`, `eq_T_ONB_2`).
- [`ConvSubalgebra.lean`](Papers/arxiv_2610_36957/ConvSubalgebra.lean): integration by parts, convolution subalgebra `S₂`, `pro_delta_derivative`, associativity identities `eq_conv_asso_1`–`eq_conv_asso_4`, and Step 4/Step 6 convolution identities (`distTripleConv_integral_vec_eq`).
- [`ContinuousStep1.lean`](Papers/arxiv_2610_36957/ContinuousStep1.lean): Hilbert-basis and smooth-bump helpers, Step 1 (`t_zero_dist`, `t_const_ek_unit`), and diagonal unitary normalization (`hilbertDiagUnitary`, `diagUnitary_normalize`).
- [`ContinuousStep2To3.lean`](Papers/arxiv_2610_36957/ContinuousStep2To3.lean): Step 2 constant-distribution closure (`step2_constDist_closed`) and Step 3 singleton point-support derivative expansion (`step3_delta_dsupport_singleton`, `step3_delta_eq_sum`).
- [`ContinuousProdHelpers.lean`](Papers/arxiv_2610_36957/ContinuousProdHelpers.lean): constant-distribution inner-product actions (`T_tensorVec_innerProj`, `tConst_inner_smul`, `inner_T_apply_eq_tConst`) and complex character continuity/polarity lemmas.
- [`ContinuousProdSteps.lean`](Papers/arxiv_2610_36957/ContinuousProdSteps.lean): Steps 7–9 conditional characterization (`th_main_th_r_1_of_delta_action`) and scaled vector-valued Gaussian `dilatedGaussianVec` with its Fourier transform.
- [`ContinuousSteps4To6.lean`](Papers/arxiv_2610_36957/ContinuousSteps4To6.lean): Steps 4–6 (`step4_delta_zero`, `step5_u_add`, `step5_u_additive`, `step6_delta_x`).
- [`ContinuousChar.lean`](Papers/arxiv_2610_36957/ContinuousChar.lean): Main continuous characterizations (`th_main_th_r_1`, `th_main_th_r`), corollaries (`cor_main_th_cor`, `cor_main_th_involution`), Section 3 remarks (`remark_beta_basis_independent`, `remark_additive_beta`), and non-vacuity witnesses on `ℓ²(ℕ, ℂ)` in dimension `n = 2` (`nonvacuity_th_main_th_r_1`, `nonvacuity_th_main_th_r`).
- [`TemperedScalarConv.lean`](Papers/arxiv_2610_36957/TemperedScalarConv.lean): Scalar tempered-Schwartz convolution (`temperedConv`) and Fourier exchange laws.
- [`CitedAleskerLemmas.lean`](Papers/arxiv_2610_36957/CitedAleskerLemmas.lean) and [`CitedAleskerCore.lean`](Papers/arxiv_2610_36957/CitedAleskerCore.lean): distributional annihilator lemmas, lexicographic multi-index induction, and `th12_core_step`.
- [`CitedClassical.lean`](Papers/arxiv_2610_36957/CitedClassical.lean): first-principles proofs of the cited Alesker–Artstein-Avidan–Milman theorems (`th_1_2`, `th_alesker`) for `[NeZero n]`.
- [`CitedJaming.lean`](Papers/arxiv_2610_36957/CitedJaming.lean): `L¹(ℝⁿ, ℂ)` convolution (`l1Conv`) and first-principles proof of Jaming's convolution homomorphism characterization (`th_jaming`).
- [`DiscreteChar.lean`](Papers/arxiv_2610_36957/DiscreteChar.lean): discrete Fourier convolution-product theorems (`th_dis_conv_to_pro`, `th_dis_pro_to_conv`), discrete scalar Jaming characterization (`th_discrete_jaming`, `th_discrete_jaming_unit`), Hilbert-space-valued characterizations (`th_T4_4`, `th_main_discrete`, `cor_main_discrete`, `th_intro_discrete`) for odd `n > 1`, and non-vacuity witnesses on `ZMod 3 → ℓ²(ℕ, ℂ)` (`nonvacuity_th_T4_4`, `nonvacuity_th_main_discrete`).
- [`ErrataWitnesses.lean`](Papers/arxiv_2610_36957/ErrataWitnesses.lean) and [`ErrataWitnessesExtra.lean`](Papers/arxiv_2610_36957/ErrataWitnessesExtra.lean): compiling counterexamples on genuine carriers for every discrepancy logged in `## Formalization Notes`.

## Source Correspondence

| Source item (`Fourier_Char.tex`) | Lean declaration(s) | Status / Notes |
|:--- |:--- |:--- |
| Theorem 1.1 (`L53-60`) | `Papers.arxiv_2610_36957.th_alesker` | Repaired with `[NeZero n]`; `n = 0` witnessed by `erratum_alesker_dim_zero` |
| Theorem 1.2 (`L62-68`) | `Papers.arxiv_2610_36957.th_1_2` | Repaired with `[NeZero n]`; `n = 0` witnessed by `erratum_alesker_dim_zero_th12` |
| Theorem 1.3 (`L75-85`) | `Papers.arxiv_2610_36957.th_jaming` | Faithful on `L¹(ℝⁿ) →L[ℂ] C₀(ℝⁿ)` |
| Definition 1.4 (`L130-134`) | `𝓢(EuclideanSpace ℝ (Fin n), H)` (`Defs.lean`) | Canonical `Mathlib` `SchwartzMap` carrier |
| Definition 1.5 (`L176-178`) | `Papers.arxiv_2610_36957.IsOrthoTo` | Faithful (`Λ (tensorVec φ v) = 0`) |
| Theorem 1.6 (`L180-192`) | `Papers.arxiv_2610_36957.th_main_th_r` | Repaired `U' (δ_0^k) ∈ H`; `L185` witnessed by `erratum_continuous_Ue_impossible` |
| Remark 1.7 (`L197-199`) | — | Prose remark on basis independence of standard convolution |
| Theorem 1.8 (`L206-216`) | `Papers.arxiv_2610_36957.th_main_th_r_1` | Faithful for all `n : ℕ`; Step 4 notes in `## Formalization Notes` |
| Theorem 1.9 (`L259-270`) | `Papers.arxiv_2610_36957.th_discrete_jaming`, `th_discrete_jaming_unit` | Repaired with `1 < n`; `n = 1` witnessed by `erratum_disc_jaming_n1` |
| Theorem 1.10 (`L284-315`) | `Papers.arxiv_2610_36957.th_intro_discrete` | Repaired (`1 < n`, `Odd n`, `U(δ_0^k) = 1_{e_k}`); see `## Formalization Notes` |
| Proposition 2.1 (`L366-369`) | `Papers.arxiv_2610_36957.pro_delta_derivative`, `deltaConvDelta` | Faithful via convolution subalgebra `S₂` |
| Lemma 2.2 (`L475-482`) | `Papers.arxiv_2610_36957.eq_conv_asso_3`, `eq_conv_asso_4` | Faithful (`eq_conv_asso_1`, `eq_conv_asso_2` also proved) |
| Remark 3.1 (`L1327-1329`) | `Papers.arxiv_2610_36957.remark_additive_beta` | Faithful (`β = id ∨ β = starRingEnd ℂ`) |
| Remark 3.2 (`L1331-1337`) | `Papers.arxiv_2610_36957.remark_beta_basis_independent` | Faithful (`T' (constDist (c • e k)) = constDist (β c • e k)`) |
| Corollary 3.3 (`L1344-1357`) | `Papers.arxiv_2610_36957.cor_main_th_cor` | Repaired `U' (δ_0^k) ∈ H`; proves `|det B| = 1` and vector cases |
| Corollary 3.4 (`L1359-1378`) | `Papers.arxiv_2610_36957.cor_main_th_involution` | Repaired `U' (δ_0^k) ∈ H`; deduces second intertwining law |
| Theorem 4.1 (`L1432-1434`) | `Papers.arxiv_2610_36957.th_dis_conv_to_pro` | Faithful on `ZMod n → H` |
| Theorem 4.2 (`L1436-1438`) | `Papers.arxiv_2610_36957.th_dis_pro_to_conv` | Faithful on `ZMod n → H` |
| Theorem 4.3 (`L1455-1479`) | `Papers.arxiv_2610_36957.th_main_discrete`, `th_main_discrete_unit` | Repaired (`1 < n`, `Odd n`, `c ↦ U(c δ_0^k)`); see `## Formalization Notes` |
| Theorem 4.4 (`L1482-1500`) | `Papers.arxiv_2610_36957.th_T4_4`, `th_T4_4_unit` | Repaired (`1 < n`, `Odd n`); even counterexample in `ErrataWitnesses.lean` |
| Corollary 4.5 (`L1711-1721`) | `Papers.arxiv_2610_36957.cor_main_discrete`, `th_intro_discrete` | Repaired (`U(δ_0^k) = 1_{e_k}`); `b_k` & even counterexamples proved |
| Remarks on Hilbert $C^*$-modules (`L1728-1730`) | — | Future-work discussion in prose (no formal claim) |

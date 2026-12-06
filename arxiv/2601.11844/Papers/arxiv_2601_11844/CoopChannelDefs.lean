module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Cooperative and Non-Cooperative Channel Coding, SDoF, and Closed-Form Bounds

Operational definitions for the $\mathsf{r}$-fold transmitter-cooperative wireless interference
channel, non-cooperative sub-IVA wireless channels and MapReduce coding schemes, Sum Degrees of
Freedom ($\mathrm{SDoF}$ and $\mathrm{SDoF}_{\mathrm{nc}}$), and the closed-form $\mathrm{NDT}$
tradeoff bounds.

## Main declarations

- `coopMsgMeasure`, `CoopBlockCode`, `coopSampleMeasure`, `IsAchievableCoopRateTuple`,
  `achievableCoopRates`, `sdof`: operational rate region $\mathcal{C}(\mathsf{P})$ and
  $\mathrm{SDoF}(\mathsf{r})$ of the $\mathsf{r}$-fold cooperative wireless channel.
- `subIvaMsgMeasure`, `NonCoopSubIvaCode`, `nonCoopSampleMeasure`, `IsAchievableNonCoopRateTuple`,
  `achievableNonCoopRates`, `nonCoopSDoF`: operational rate region
  $\mathcal{C}_{\mathrm{nc}}(\mathsf{P})$ and $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r})$ under
  non-cooperative sub-IVA transmissions.
- `extractSubIvaSlice`, `NonCoopMapReduceShuffleCode`, `IsAchievableNonCoopNDT`,
  `nonCoopCombinatorialNDT`: non-cooperative sub-IVA MapReduce shuffle codes and optimal
  non-cooperative $\mathrm{NDT}$.
- `achievableNDTBound`, `nonCoopConverseNDTBound`: closed-form achievable upper bound and
  non-cooperative converse lower bound expressions on $\Delta(\mathsf{r})$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section II-A (lines 215–239): `CoopBlockCode`, `IsAchievableCoopRateTuple`,
  `achievableCoopRates`, `sdof`.
- Section III, Eq. (12) (lines 257–270) and Eq. (13) (lines 309–328): `achievableNDTBound`,
  `nonCoopConverseNDTBound`, `NonCoopMapReduceShuffleCode`, `IsAchievableNonCoopNDT`,
  `nonCoopCombinatorialNDT`.
- Section V (lines 766–785): `NonCoopSubIvaCode`, `IsAchievableNonCoopRateTuple`,
  `achievableNonCoopRates`, `nonCoopSDoF`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Operational $\mathsf{r}$-Fold Cooperative Wireless Channel & SDoF -/

/-- Joint uniform message distribution on
$\prod_{m \in \mathrm{CoopMsgIdx}\;K\;r} \mathrm{Fin}(L_m)$ for positive message alphabet sizes
`L`. -/
def coopMsgMeasure {K r : ℕ} (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m) :
    Measure (∀ m : CoopMsgIdx K r, Fin (L m)) :=
  Measure.pi fun m ↦ (@PMF.uniformFintype (Fin (L m)) inferInstance ⟨⟨0, hL m⟩⟩).toMeasure

lemma coopMsgMeasure_def {K r : ℕ} (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m) :
    coopMsgMeasure L hL = Measure.pi fun m ↦
      (@PMF.uniformFintype (Fin (L m)) inferInstance ⟨⟨0, hL m⟩⟩).toMeasure := by
  rfl

lemma isProbabilityMeasure_coopMsgMeasure {K r : ℕ} (L : CoopMsgIdx K r → ℕ)
    (hL : ∀ m, 1 ≤ L m) : IsProbabilityMeasure (coopMsgMeasure L hL) := by
  unfold coopMsgMeasure
  infer_instance

/-- Blocklength-`n` coding scheme for the $\mathsf{r}$-fold transmitter-cooperative wireless
channel with message alphabet sizes `L`. -/
structure CoopBlockCode (K r n : ℕ) (L : CoopMsgIdx K r → ℕ) where
  /-- Node `u`'s cooperative encoder mapping the messages
  $\{a_{k, \mathcal{T}} : u \in \mathcal{T}\}$ known at `u` and CSI $\mathbf{H}$ to
  $\mathbf{X}_u \in \mathbb{C}^{\mathsf{n}}$. -/
  enc : ∀ u : Fin K,
    (∀ m : {m : CoopMsgIdx K r // u ∈ m.1.2}, Fin (L m.1)) →
    ChannelRealization K n → (Fin n → ℂ)
  /-- Measurability of each encoder in the channel realization. -/
  measurable_enc : ∀ (u : Fin K) (loc : ∀ m : {m : CoopMsgIdx K r // u ∈ m.1.2}, Fin (L m.1)),
    Measurable (enc u loc)
  /-- Decoder for message `m = (k, T)` at receiver `k` using side-information messages known at
  `k`, received signal $\mathbf{Y}_k$, and CSI $\mathbf{H}$. -/
  dec : ∀ m : CoopMsgIdx K r,
    (∀ m' : {m' : CoopMsgIdx K r // m.1.1 ∈ m'.1.2}, Fin (L m'.1)) →
    (Fin n → ℂ) → ChannelRealization K n → Fin (L m)
  /-- Joint measurability of each decoder in $(\mathbf{Y}_k, \mathbf{H})$. -/
  measurable_dec : ∀ (m : CoopMsgIdx K r)
    (loc : ∀ m' : {m' : CoopMsgIdx K r // m.1.1 ∈ m'.1.2}, Fin (L m'.1)),
    Measurable (Function.uncurry (dec m loc))

/-- Underlying probability space for a cooperative block code. -/
def coopSampleMeasure {K r : ℕ} (n : ℕ) (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m)
    (μ : Measure ℝ) :
    Measure ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
  (coopMsgMeasure L hL).prod ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))

lemma coopSampleMeasure_def {K r : ℕ} (n : ℕ) (L : CoopMsgIdx K r → ℕ) (hL : ∀ m, 1 ≤ L m)
    (μ : Measure ℝ) :
    coopSampleMeasure n L hL μ =
      (coopMsgMeasure L hL).prod ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)) := by
  rfl

lemma isProbabilityMeasure_coopSampleMeasure {K r : ℕ} (n : ℕ) (L : CoopMsgIdx K r → ℕ)
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coopSampleMeasure n L hL μ) := by
  let _ : IsProbabilityMeasure (coopMsgMeasure L hL) := isProbabilityMeasure_coopMsgMeasure L hL
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  unfold coopSampleMeasure
  infer_instance

/-- Transmitted signal $\mathbf{X}_u(\omega)$ of a cooperative block code. -/
def CoopBlockCode.txSignal {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (u : Fin K) : Fin n → ℂ :=
  code.enc u (fun m ↦ ω.1 m.1) ω.2.1

@[simp]
lemma CoopBlockCode.txSignal_apply {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (u : Fin K) :
    code.txSignal ω u = code.enc u (fun m ↦ ω.1 m.1) ω.2.1 := by rfl

/-- Received signal $\mathbf{Y}_k(\omega)$ of a cooperative block code. -/
def CoopBlockCode.rxSignal {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) : Fin n → ℂ :=
  channelOutput (code.txSignal ω) ω.2.1 ω.2.2 k

@[simp]
lemma CoopBlockCode.rxSignal_apply {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L)
    (ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) :
    code.rxSignal ω k = channelOutput (code.txSignal ω) ω.2.1 ω.2.2 k := by rfl

/-- Average per-node power constraint for a cooperative block code. -/
def CoopBlockCode.SatisfiesPower {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (hL : ∀ m, 1 ≤ L m) (μ : Measure ℝ) (P : ℝ) : Prop :=
  0 ≤ P ∧
    (∀ (u : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) (coopSampleMeasure n L hL μ)) ∧
    ∀ u : Fin K,
      (∑ t : Fin n, ∫ ω, ‖code.txSignal ω u t‖ ^ 2 ∂coopSampleMeasure n L hL μ) ≤ (n : ℝ) * P

lemma CoopBlockCode.satisfiesPower_iff {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (hL : ∀ m, 1 ≤ L m) (μ : Measure ℝ) (P : ℝ) :
    code.SatisfiesPower hL μ P ↔ 0 ≤ P ∧
      (∀ (u : Fin K) (t : Fin n),
        Integrable (fun ω ↦ ‖code.txSignal ω u t‖ ^ 2) (coopSampleMeasure n L hL μ)) ∧
      ∀ u : Fin K,
        (∑ t : Fin n, ∫ ω, ‖code.txSignal ω u t‖ ^ 2 ∂coopSampleMeasure n L hL μ) ≤
          (n : ℝ) * P := by rfl

/-- Joint decoding error probability $\Pr[\exists m, \hat{a}_m \neq a_m]$ for a cooperative block
code. -/
def CoopBlockCode.errorProb {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (hL : ∀ m, 1 ≤ L m) (μ : Measure ℝ) : ℝ :=
  (coopSampleMeasure n L hL μ).real
    {ω | ∃ m : CoopMsgIdx K r,
      code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m}

lemma CoopBlockCode.errorProb_def {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (hL : ∀ m, 1 ≤ L m) (μ : Measure ℝ) :
    code.errorProb hL μ = (coopSampleMeasure n L hL μ).real
      {ω | ∃ m : CoopMsgIdx K r,
        code.dec m (fun m' ↦ ω.1 m'.1) (code.rxSignal ω m.1.1) ω.2.1 ≠ ω.1 m} := by rfl

/-- Operational achievability of a rate tuple $\mathbf{R} \in \mathcal{C}(\mathsf{P})$ in the
$\mathsf{r}$-fold cooperative wireless channel under power constraint `P`. -/
def IsAchievableCoopRateTuple (K r : ℕ) (μ : Measure ℝ) (P : ℝ)
    (R : CoopMsgIdx K r → ℝ) : Prop :=
  (∀ m, 0 ≤ R m) ∧ ∃ (n : ℕ → ℕ) (L : ℕ → CoopMsgIdx K r → ℕ) (hL : ∀ l m, 1 ≤ L l m)
    (code : ∀ l, CoopBlockCode K r (n l) (L l)),
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    (∀ l, 1 ≤ n l) ∧
    (∀ l, (code l).SatisfiesPower (hL l) μ P) ∧
    (∀ m, (R m : EReal) ≤
      Filter.liminf (fun l ↦ ((Real.logb 2 (L l m) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop) ∧
    Filter.Tendsto (fun l ↦ (code l).errorProb (hL l) μ) Filter.atTop (nhds 0)

lemma isAchievableCoopRateTuple_iff {K r : ℕ} {μ : Measure ℝ} {P : ℝ}
    {R : CoopMsgIdx K r → ℝ} :
    IsAchievableCoopRateTuple K r μ P R ↔
      (∀ m, 0 ≤ R m) ∧ ∃ (n : ℕ → ℕ) (L : ℕ → CoopMsgIdx K r → ℕ) (hL : ∀ l m, 1 ≤ L l m)
        (code : ∀ l, CoopBlockCode K r (n l) (L l)),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ l, 1 ≤ n l) ∧
        (∀ l, (code l).SatisfiesPower (hL l) μ P) ∧
        (∀ m, (R m : EReal) ≤
          Filter.liminf (fun l ↦ ((Real.logb 2 (L l m) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop) ∧
        Filter.Tendsto (fun l ↦ (code l).errorProb (hL l) μ) Filter.atTop (nhds 0) := by
  rfl

/-- The achievable rate region $\mathcal{C}(\mathsf{P})$ of the $\mathsf{r}$-fold cooperative
wireless channel. -/
def achievableCoopRates (K r : ℕ) (μ : Measure ℝ) (P : ℝ) : Set (CoopMsgIdx K r → ℝ) :=
  {R | IsAchievableCoopRateTuple K r μ P R}

@[simp]
lemma mem_achievableCoopRates_iff {K r : ℕ} {μ : Measure ℝ} {P : ℝ}
    {R : CoopMsgIdx K r → ℝ} :
    R ∈ achievableCoopRates K r μ P ↔ IsAchievableCoopRateTuple K r μ P R := Iff.rfl

/-- Sum Degrees of Freedom $\mathrm{SDoF}(\mathsf{r})$ of the $\mathsf{r}$-fold cooperative
wireless channel:
$\varlimsup_{\mathsf{P} \to \infty} \sup_{\mathbf{R} \in \mathcal{C}(\mathsf{P})}
\sum_{m} R_m / \log_2 \mathsf{P}$. -/
def sdof (K r : ℕ) (μ : Measure ℝ) : ℝ :=
  Filter.limsup (fun P : ℝ ↦
    sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) / Real.logb 2 P)
    Filter.atTop

lemma sdof_def (K r : ℕ) (μ : Measure ℝ) :
    sdof K r μ = Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
        Real.logb 2 P) Filter.atTop := by
  rfl

/-! ### 2. Non-Cooperative Sub-IVA Transmissions, Rate Region & NDT -/

/-- Joint uniform message distribution on
$\prod_{a \in \mathcal{V}_{\mathrm{total}}} \mathrm{Fin}(L_a)$ for sub-IVA alphabet sizes `L`. -/
def subIvaMsgMeasure {K r : ℕ} (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a) :
    Measure (∀ a : SubIvaIdx K r, Fin (L a)) :=
  Measure.pi fun a ↦ (@PMF.uniformFintype (Fin (L a)) inferInstance ⟨⟨0, hL a⟩⟩).toMeasure

lemma subIvaMsgMeasure_def {K r : ℕ} (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a) :
    subIvaMsgMeasure L hL = Measure.pi fun a ↦
      (@PMF.uniformFintype (Fin (L a)) inferInstance ⟨⟨0, hL a⟩⟩).toMeasure := by
  rfl

lemma isProbabilityMeasure_subIvaMsgMeasure {K r : ℕ} (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) : IsProbabilityMeasure (subIvaMsgMeasure L hL) := by
  unfold subIvaMsgMeasure
  infer_instance

/-- Blocklength-`n` non-cooperative coding scheme for sub-IVAs
$a^q_{t, \mathcal{T}} \in \mathcal{V}_{\mathrm{total}}$: node `t`'s encoder depends ONLY on the
sub-IVAs assigned to transmitter `t` (`a.1.2.1 = t`), while receiver `q`'s decoder may use ALL
sub-IVAs stored at node `q` (`q ∈ a.1.2.2`). -/
structure NonCoopSubIvaCode (K r n : ℕ) (L : SubIvaIdx K r → ℕ) where
  /-- Node `t`'s non-cooperative encoder depending solely on sub-IVAs transmitted by `t` and CSI. -/
  enc : ∀ t : Fin K,
    (∀ a : {a : SubIvaIdx K r // a.1.2.1 = t}, Fin (L a.1)) →
    ChannelRealization K n → (Fin n → ℂ)
  /-- Measurability of each node's non-cooperative encoder in the channel realization. -/
  measurable_enc : ∀ (t : Fin K) (own : ∀ a : {a : SubIvaIdx K r // a.1.2.1 = t}, Fin (L a.1)),
    Measurable (enc t own)
  /-- Decoder for sub-IVA `a = (q, t, T)` at intended receiver `q`, using all sub-IVAs stored at
  `q` (`q ∈ T'`), received signal $\mathbf{Y}_q$, and CSI $\mathbf{H}$. -/
  dec : ∀ a : SubIvaIdx K r,
    (∀ a' : {a' : SubIvaIdx K r // a.1.1 ∈ a'.1.2.2}, Fin (L a'.1)) →
    (Fin n → ℂ) → ChannelRealization K n → Fin (L a)
  /-- Joint measurability of each sub-IVA decoder in $(\mathbf{Y}_q, \mathbf{H})$. -/
  measurable_dec : ∀ (a : SubIvaIdx K r)
    (loc : ∀ a' : {a' : SubIvaIdx K r // a.1.1 ∈ a'.1.2.2}, Fin (L a'.1)),
    Measurable (Function.uncurry (dec a loc))

/-- Underlying probability space for a non-cooperative sub-IVA block code. -/
def nonCoopSampleMeasure {K r : ℕ} (n : ℕ) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (μ : Measure ℝ) :
    Measure ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
  (subIvaMsgMeasure L hL).prod ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))

lemma nonCoopSampleMeasure_def {K r : ℕ} (n : ℕ) (L : SubIvaIdx K r → ℕ) (hL : ∀ a, 1 ≤ L a)
    (μ : Measure ℝ) :
    nonCoopSampleMeasure n L hL μ =
      (subIvaMsgMeasure L hL).prod
        ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)) := by
  rfl

lemma isProbabilityMeasure_nonCoopSampleMeasure {K r : ℕ} (n : ℕ) (L : SubIvaIdx K r → ℕ)
    (hL : ∀ a, 1 ≤ L a) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (nonCoopSampleMeasure n L hL μ) := by
  let _ : IsProbabilityMeasure (subIvaMsgMeasure L hL) := isProbabilityMeasure_subIvaMsgMeasure L hL
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  unfold nonCoopSampleMeasure
  infer_instance

/-- Transmitted signal $\mathbf{X}_t(\omega)$ under a non-cooperative sub-IVA block code. -/
def NonCoopSubIvaCode.txSignal {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (t : Fin K) : Fin n → ℂ :=
  code.enc t (fun a ↦ ω.1 a.1) ω.2.1

@[simp]
lemma NonCoopSubIvaCode.txSignal_apply {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (t : Fin K) :
    code.txSignal ω t = code.enc t (fun a ↦ ω.1 a.1) ω.2.1 := by rfl

/-- Received signal $\mathbf{Y}_q(\omega)$ under a non-cooperative sub-IVA block code. -/
def NonCoopSubIvaCode.rxSignal {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (q : Fin K) : Fin n → ℂ :=
  channelOutput (code.txSignal ω) ω.2.1 ω.2.2 q

@[simp]
lemma NonCoopSubIvaCode.rxSignal_apply {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L)
    (ω : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (q : Fin K) :
    code.rxSignal ω q = channelOutput (code.txSignal ω) ω.2.1 ω.2.2 q := by rfl

/-- Average per-node power constraint for a non-cooperative sub-IVA block code. -/
def NonCoopSubIvaCode.SatisfiesPower {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) (P : ℝ) : Prop :=
  0 ≤ P ∧
    (∀ (t : Fin K) (s : Fin n),
      Integrable (fun ω ↦ ‖code.txSignal ω t s‖ ^ 2) (nonCoopSampleMeasure n L hL μ)) ∧
    ∀ t : Fin K,
      (∑ s : Fin n, ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ) ≤ (n : ℝ) * P

lemma NonCoopSubIvaCode.satisfiesPower_iff {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) (P : ℝ) :
    code.SatisfiesPower hL μ P ↔ 0 ≤ P ∧
      (∀ (t : Fin K) (s : Fin n),
        Integrable (fun ω ↦ ‖code.txSignal ω t s‖ ^ 2) (nonCoopSampleMeasure n L hL μ)) ∧
      ∀ t : Fin K,
        (∑ s : Fin n, ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ) ≤
          (n : ℝ) * P := by rfl

/-- Joint decoding error probability
$\Pr[\exists a \in \mathcal{V}_{\mathrm{total}}, \hat{a} \neq a]$ for a non-cooperative sub-IVA
block code. -/
def NonCoopSubIvaCode.errorProb {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) : ℝ :=
  (nonCoopSampleMeasure n L hL μ).real
    {ω | ∃ a : SubIvaIdx K r,
      code.dec a (fun a' ↦ ω.1 a'.1) (code.rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a}

lemma NonCoopSubIvaCode.errorProb_def {K r n : ℕ} {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (hL : ∀ a, 1 ≤ L a) (μ : Measure ℝ) :
    code.errorProb hL μ = (nonCoopSampleMeasure n L hL μ).real
      {ω | ∃ a : SubIvaIdx K r,
        code.dec a (fun a' ↦ ω.1 a'.1) (code.rxSignal ω a.1.1) ω.2.1 ≠ ω.1 a} := by rfl

/-- Operational achievability of a non-cooperative sub-IVA rate tuple
$(R_a)_{a \in \mathcal{V}_{\mathrm{total}}}$ under power constraint `P`. -/
def IsAchievableNonCoopRateTuple (K r : ℕ) (μ : Measure ℝ) (P : ℝ)
    (R : SubIvaIdx K r → ℝ) : Prop :=
  (∀ a, 0 ≤ R a) ∧ ∃ (n : ℕ → ℕ) (L : ℕ → SubIvaIdx K r → ℕ) (hL : ∀ l a, 1 ≤ L l a)
    (code : ∀ l, NonCoopSubIvaCode K r (n l) (L l)),
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    (∀ l, 1 ≤ n l) ∧
    (∀ l, (code l).SatisfiesPower (hL l) μ P) ∧
    (∀ a, (R a : EReal) ≤
      Filter.liminf (fun l ↦ ((Real.logb 2 (L l a) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop) ∧
    Filter.Tendsto (fun l ↦ (code l).errorProb (hL l) μ) Filter.atTop (nhds 0)

lemma isAchievableNonCoopRateTuple_iff {K r : ℕ} {μ : Measure ℝ} {P : ℝ}
    {R : SubIvaIdx K r → ℝ} :
    IsAchievableNonCoopRateTuple K r μ P R ↔
      (∀ a, 0 ≤ R a) ∧ ∃ (n : ℕ → ℕ) (L : ℕ → SubIvaIdx K r → ℕ) (hL : ∀ l a, 1 ≤ L l a)
        (code : ∀ l, NonCoopSubIvaCode K r (n l) (L l)),
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        (∀ l, 1 ≤ n l) ∧
        (∀ l, (code l).SatisfiesPower (hL l) μ P) ∧
        (∀ a, (R a : EReal) ≤
          Filter.liminf (fun l ↦ ((Real.logb 2 (L l a) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop) ∧
        Filter.Tendsto (fun l ↦ (code l).errorProb (hL l) μ) Filter.atTop (nhds 0) := by
  rfl

/-- The achievable non-cooperative sub-IVA rate region $\mathcal{C}_{\mathrm{nc}}(\mathsf{P})$. -/
def achievableNonCoopRates (K r : ℕ) (μ : Measure ℝ) (P : ℝ) : Set (SubIvaIdx K r → ℝ) :=
  {R | IsAchievableNonCoopRateTuple K r μ P R}

@[simp]
lemma mem_achievableNonCoopRates_iff {K r : ℕ} {μ : Measure ℝ} {P : ℝ}
    {R : SubIvaIdx K r → ℝ} :
    R ∈ achievableNonCoopRates K r μ P ↔ IsAchievableNonCoopRateTuple K r μ P R := Iff.rfl

/-- Sum Degrees of Freedom $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r})$ under non-cooperative
sub-IVA transmissions. -/
def nonCoopSDoF (K r : ℕ) (μ : Measure ℝ) : ℝ :=
  Filter.limsup (fun P : ℝ ↦
    sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
      Real.logb 2 P) Filter.atTop

lemma nonCoopSDoF_def (K r : ℕ) (μ : Measure ℝ) :
    nonCoopSDoF K r μ = Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) /
        Real.logb 2 P) Filter.atTop := by
  rfl

/-- Extraction of node `t`'s `A_sub`-bit sub-IVA slice from an $(r \cdot A_{\mathrm{sub}})$-bit IVA
associated with bundle $\mathcal{T}$ ($|\mathcal{T}| = r$, $t \in \mathcal{T}$), according to the
canonical order isomorphism of $\mathcal{T}$ with `Fin r`. -/
def extractSubIvaSlice {K r A_sub : ℕ} {T : Finset (Fin K)} (hT : T ∈ rSubsets K r)
    {t : Fin K} (ht : t ∈ T) (v : Fin (r * A_sub) → Bool) : Fin A_sub → Bool :=
  fun j ↦ v (finProdFinEquiv (((T.orderIsoOfFin (mem_rSubsets_iff.mp hT)).symm ⟨t, ht⟩), j))

@[simp]
lemma extractSubIvaSlice_apply {K r A_sub : ℕ} {T : Finset (Fin K)} (hT : T ∈ rSubsets K r)
    {t : Fin K} (ht : t ∈ T) (v : Fin (r * A_sub) → Bool) (j : Fin A_sub) :
    extractSubIvaSlice hT ht v j =
      v (finProdFinEquiv (((T.orderIsoOfFin (mem_rSubsets_iff.mp hT)).symm ⟨t, ht⟩), j)) := by
  rfl

/-- Wireless MapReduce shuffle-phase coding scheme under the combinatorial file assignment and
non-cooperative transmission of equal-length sub-IVAs: each IVA of length
$\mathsf{A} = \mathsf{r} \cdot A_{\mathrm{sub}}$ is partitioned into $\mathsf{r}$ sub-IVAs of
length $A_{\mathrm{sub}}$, and node `t`'s transmit signal depends solely on the sub-IVAs assigned
to transmitter `t`, while decoders use all full IVAs stored locally. -/
structure NonCoopMapReduceShuffleCode (K r B A_sub n : ℕ) where
  /-- Node `t`'s non-cooperative encoder depending only on node `t`'s own sub-IVA slices
  $(a^q_{t, \mathcal{T}})_{t \in \mathcal{T}, q \notin \mathcal{T}}$ and CSI $\mathbf{H}$. -/
  enc : ∀ t : Fin K,
    (({a : SubIvaIdx K r // a.1.2.1 = t} → Fin B → Fin A_sub → Bool)) →
    ChannelRealization K n → (Fin n → ℂ)
  /-- Measurability of each node's non-cooperative encoder in the channel realization. -/
  measurable_enc : ∀ (t : Fin K)
    (own : {a : SubIvaIdx K r // a.1.2.1 = t} → Fin B → Fin A_sub → Bool),
    Measurable (enc t own)
  /-- Node `k`'s decoder for missing file $p \notin \mathcal{M}_k$ using all locally stored full
  IVAs, received signal $\mathbf{Y}_k$, and CSI $\mathbf{H}$. -/
  dec : ∀ (k : Fin K) (p : Fin (Nat.choose K r * B)),
    p ∉ combinatorialFileAssignment K r B k →
    (Fin K → {i : Fin (Nat.choose K r * B) // i ∈ combinatorialFileAssignment K r B k} →
      Fin (r * A_sub) → Bool) →
    (Fin n → ℂ) → ChannelRealization K n → (Fin (r * A_sub) → Bool)
  /-- Joint measurability of each decoder in $(\mathbf{Y}_k, \mathbf{H})$. -/
  measurable_dec : ∀ (k : Fin K) (p : Fin (Nat.choose K r * B))
    (hp : p ∉ combinatorialFileAssignment K r B k)
    (loc : Fin K → {i : Fin (Nat.choose K r * B) // i ∈ combinatorialFileAssignment K r B k} →
      Fin (r * A_sub) → Bool),
    Measurable (Function.uncurry (dec k p hp loc))

/-- Canonical embedding of a non-cooperative sub-IVA MapReduce shuffle code as a valid cooperative
MapReduce shuffle code under `combinatorialFileAssignment K r B`. -/
def NonCoopMapReduceShuffleCode.toMapReduceShuffleCode {K r B A_sub n : ℕ}
    (code : NonCoopMapReduceShuffleCode K r B A_sub n) :
    MapReduceShuffleCode K (Nat.choose K r * B) (r * A_sub) n
      (combinatorialFileAssignment K r B) where
  enc t loc H :=
    code.enc t
      (fun a b ↦
        let p := combinatorialFileEquiv K r B (⟨a.1.1.2.2, a.1.2.1⟩, b)
        have ht : t ∈ a.1.1.2.2 :=
          Eq.subst (motive := fun x ↦ x ∈ a.1.1.2.2) a.2 a.1.2.2.1
        have hp : p ∈ combinatorialFileAssignment K r B t := by
          rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]
          exact ht
        extractSubIvaSlice a.1.2.1 ht (loc a.1.1.1 ⟨p, hp⟩))
      H
  measurable_enc t _ := code.measurable_enc t _
  dec := code.dec
  measurable_dec := code.measurable_dec

@[simp]
lemma NonCoopMapReduceShuffleCode.toMapReduceShuffleCode_dec {K r B A_sub n : ℕ}
    (code : NonCoopMapReduceShuffleCode K r B A_sub n) :
    code.toMapReduceShuffleCode.dec = code.dec := by rfl

@[simp]
lemma NonCoopMapReduceShuffleCode.toMapReduceShuffleCode_enc {K r B A_sub n : ℕ}
    (code : NonCoopMapReduceShuffleCode K r B A_sub n) (t : Fin K)
    (loc : Fin K → {i : Fin (Nat.choose K r * B) // i ∈ combinatorialFileAssignment K r B t} →
      Fin (r * A_sub) → Bool)
    (H : ChannelRealization K n) :
    code.toMapReduceShuffleCode.enc t loc H =
      code.enc t
        (fun a b ↦
          let p := combinatorialFileEquiv K r B (⟨a.1.1.2.2, a.1.2.1⟩, b)
          have ht : t ∈ a.1.1.2.2 :=
            Eq.subst (motive := fun x ↦ x ∈ a.1.1.2.2) a.2 a.1.2.2.1
          have hp : p ∈ combinatorialFileAssignment K r B t := by
            rw [mem_combinatorialFileAssignment_iff, Equiv.symm_apply_apply]; exact ht
          extractSubIvaSlice a.1.2.1 ht (loc a.1.1.1 ⟨p, hp⟩))
        H := by
  rfl

/-- Achievability of Normalized Delivery Time `Δ` under combinatorial file assignments and
non-cooperative transmissions of equal-length sub-IVAs. -/
def IsAchievableNonCoopNDT (K r : ℕ) (μ : Measure ℝ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∃ (B : ℕ) (n : ℝ → ℕ → ℕ)
    (code : ∀ (P : ℝ) (A_sub : ℕ), NonCoopMapReduceShuffleCode K r B A_sub (n P A_sub)),
    1 ≤ B ∧
    (∀ P > 1,
      (∀ A_sub ≥ 1, ((code P A_sub).toMapReduceShuffleCode).SatisfiesPower μ P) ∧
      Filter.Tendsto
        (fun A_sub ↦ ((code P A_sub).toMapReduceShuffleCode).errorProb μ)
        Filter.atTop (nhds 0)) ∧
    Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A_sub : ℕ ↦
      ((((n P A_sub : ℝ) /
        (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
          Real.logb 2 P : ℝ) : EReal))
      Filter.atTop) Filter.atTop ≤ (Δ : EReal)

lemma isAchievableNonCoopNDT_iff {K r : ℕ} {μ : Measure ℝ} {Δ : ℝ} :
    IsAchievableNonCoopNDT K r μ Δ ↔
      0 ≤ Δ ∧ ∃ (B : ℕ) (n : ℝ → ℕ → ℕ)
        (code : ∀ (P : ℝ) (A_sub : ℕ), NonCoopMapReduceShuffleCode K r B A_sub (n P A_sub)),
        1 ≤ B ∧
        (∀ P > 1,
          (∀ A_sub ≥ 1, ((code P A_sub).toMapReduceShuffleCode).SatisfiesPower μ P) ∧
          Filter.Tendsto
            (fun A_sub ↦ ((code P A_sub).toMapReduceShuffleCode).errorProb μ)
            Filter.atTop (nhds 0)) ∧
        Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A_sub : ℕ ↦
          ((((n P A_sub : ℝ) /
            (((r * A_sub : ℕ) : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) *
              Real.logb 2 P : ℝ) : EReal))
          Filter.atTop) Filter.atTop ≤ (Δ : EReal) := by
  rfl

/-- Optimal NDT $\Delta_{\mathrm{nc}}(\mathsf{r})$ under combinatorial file assignments and
non-cooperative transmissions of equal-length sub-IVAs. -/
def nonCoopCombinatorialNDT (K r : ℕ) (μ : Measure ℝ) : ℝ :=
  sInf {Δ : ℝ | IsAchievableNonCoopNDT K r μ Δ}

lemma nonCoopCombinatorialNDT_def (K r : ℕ) (μ : Measure ℝ) :
    nonCoopCombinatorialNDT K r μ = sInf {Δ : ℝ | IsAchievableNonCoopNDT K r μ Δ} := by
  rfl

/-! ### 3. Closed-Form NDT Tradeoff Bounds -/

/-- Closed-form achievable NDT upper bound expression for
$\mathsf{r} = \lfloor(\mathsf{K}-1)/2\rfloor$:
$\frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}})(1 + \frac{4}{(\mathsf{K}-2)^2})$ when
$\mathsf{K}$ is even, and
$\frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}})
(1 + \frac{1}{(\mathsf{K}-1)(\mathsf{K}-2)})$ when $\mathsf{K}$ is odd. -/
def achievableNDTBound (K r : ℕ) : ℝ :=
  if Even K then
    (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) * (1 + 4 / (((K : ℝ) - 2) ^ 2))
  else
    (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) * (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2)))

lemma achievableNDTBound_of_even {K r : ℕ} (hK : Even K) :
    achievableNDTBound K r =
      (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) * (1 + 4 / (((K : ℝ) - 2) ^ 2)) := by
  simp [achievableNDTBound, hK]

lemma achievableNDTBound_of_odd {K r : ℕ} (hK : Odd K) :
    achievableNDTBound K r =
      (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) * (1 + 1 / (((K : ℝ) - 1) * ((K : ℝ) - 2))) := by
  simp [achievableNDTBound, Nat.not_even_iff_odd.mpr hK]

/-- Closed-form converse NDT lower bound expression under non-cooperative sub-IVA transmissions:
$\frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}}) \cdot
\frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)}$. -/
def nonCoopConverseNDTBound (K r : ℕ) : ℝ :=
  (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) *
    ((((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) / ((r : ℝ) * ((K : ℝ) - 1)))

lemma nonCoopConverseNDTBound_def (K r : ℕ) :
    nonCoopConverseNDTBound K r =
      (1 / (K : ℝ)) * (1 - (r : ℝ) / (K : ℝ)) *
        ((((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) / ((r : ℝ) * ((K : ℝ) - 1))) := by
  rfl

end Papers.arxiv_2601_11844

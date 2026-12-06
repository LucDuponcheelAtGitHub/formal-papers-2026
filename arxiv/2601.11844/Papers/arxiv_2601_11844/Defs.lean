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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Wireless MapReduce System, Fading Channel, and Normalized Delivery Time

Core mathematical definitions and canonical probability/channel carriers for the wireless MapReduce
distributed computing framework, continuous bounded fading distributions, circularly symmetric
complex Gaussian channel noise, combinatorial file assignments, and Normalized Delivery Time
($\mathrm{NDT}$).

## Main declarations

- `rSubsets`, `CoopMsgIdx`, `SubIvaIdx`, `OffDiagPair`, `ChannelRealization`: combinatorial index
  sets $[[\mathsf{K}]]^{\mathsf{r}}$, cooperative message pairs $(k, \mathcal{T})$, sub-IVA triples
  $(q, t, \mathcal{T}) \in \mathcal{V}_{\mathrm{total}}$, and wireless link realizations.
- `IsBoundedFadingLaw`, `isBoundedFadingLaw_uniformMeasure`, `complexFadingMeasure`,
  `channelFadingMeasure`, `stdComplexGaussian`, `channelNoiseMeasure`, `channelOutput`: continuous
  bounded fading distributions on $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$, standard circularly
  symmetric complex Gaussian noise, and full-duplex wireless channel input-output relation.
- `MapReduceTask`, `FileAssignment`, `computationLoad`, `combinatorialFileEquiv`,
  `combinatorialFileAssignment`, `computationLoad_combinatorialFileAssignment`: Map-Shuffle-Reduce
  decomposition, computation load, and combinatorial file placement.
- `ivaJointMeasure`, `localIvas`, `MapReduceShuffleCode`, `shuffleSampleMeasure`,
  `IsAchievableNDT`, `optimalNDT`, `IsAchievableCombinatorialNDT`, `combinatorialNDT`: operational
  shuffle-phase coding schemes and optimal $\mathrm{NDT}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Notation $[[\mathsf{K}]]^{\mathsf{r}}$ (lines 120–121): `rSubsets`.
- Section II, Eqs. (3)–(7), Eq. (8), Eq. (9) (`isit2026_ver7.tex:128–214`): `MapReduceTask`,
  `FileAssignment`, `computationLoad`, `combinatorialFileAssignment`,
  `computationLoad_combinatorialFileAssignment`, `MapReduceShuffleCode`, `IsBoundedFadingLaw`,
  `IsAchievableNDT`, `optimalNDT`, `IsAchievableCombinatorialNDT`, `combinatorialNDT`.
- Section II-A (line 218) and Section V (line 768): `CoopMsgIdx`, `SubIvaIdx`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Combinatorial Index Carriers -/

/-- The family $[[\mathsf{K}]]^{\mathsf{r}}$ of all size-$\mathsf{r}$ subsets of `Fin K`. -/
def rSubsets (K r : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard r

lemma rSubsets_def (K r : ℕ) :
    rSubsets K r = (Finset.univ : Finset (Fin K)).powersetCard r := by
  rfl

@[simp]
lemma mem_rSubsets_iff {K r : ℕ} {T : Finset (Fin K)} :
    T ∈ rSubsets K r ↔ T.card = r := by
  simp [rSubsets]

@[simp]
lemma card_rSubsets (K r : ℕ) : (rSubsets K r).card = Nat.choose K r := by
  simp [rSubsets]

/-- Index type for messages $(k, \mathcal{T})$ in the $\mathsf{r}$-fold cooperative channel, where
$\mathcal{T} \in [[\mathsf{K}]]^{\mathsf{r}}$ is the cooperative transmit set and
$k \in [\mathsf{K}] \setminus \mathcal{T}$ is the intended receiver. -/
abbrev CoopMsgIdx (K r : ℕ) : Type :=
  {p : Fin K × Finset (Fin K) // p.2 ∈ rSubsets K r ∧ p.1 ∉ p.2}

/-- Index type $\mathcal{V}_{\mathrm{total}}$ for sub-IVAs $a^q_{t, \mathcal{T}}$, indexed by
$(q, t, \mathcal{T})$ with $|\mathcal{T}| = \mathsf{r}$, transmitter $t \in \mathcal{T}$, and
intended receiver $q \in [\mathsf{K}] \setminus \mathcal{T}$. -/
abbrev SubIvaIdx (K r : ℕ) : Type :=
  {p : Fin K × Fin K × Finset (Fin K) // p.2.2 ∈ rSubsets K r ∧ p.2.1 ∈ p.2.2 ∧ p.1 ∉ p.2.2}

/-- Directed off-diagonal node pairs $(k, k')$ with $k \neq k'$ indexing wireless channel links
$H_{k, k'}$. -/
abbrev OffDiagPair (K : ℕ) : Type :=
  {p : Fin K × Fin K // p.1 ≠ p.2}

/-- Time-varying wireless channel realization over `n` channel uses across all directed links. -/
abbrev ChannelRealization (K n : ℕ) : Type :=
  Fin n → OffDiagPair K → ℂ

/-! ### 2. Continuous Bounded Fading Law and Complex AWGN Channel -/

/-- Standing assumption on the real/imaginary component fading distribution on
$[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$: an atomless (continuous) probability measure supported on
$[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$. -/
structure IsBoundedFadingLaw (H_max : ℕ) (μ : Measure ℝ) : Prop where
  /-- The component fading law is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- The component fading law is supported on $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$. -/
  support_subset : μ (Set.Icc (-(H_max : ℝ)) (H_max : ℝ))ᶜ = 0
  /-- The component fading law is atomless (continuous distribution, `μ {x} = 0` for all `x`). -/
  nullSingleton : NullSingletonClass μ

lemma isBoundedFadingLaw_iff {H_max : ℕ} {μ : Measure ℝ} :
    IsBoundedFadingLaw H_max μ ↔
      IsProbabilityMeasure μ ∧
      μ (Set.Icc (-(H_max : ℝ)) (H_max : ℝ))ᶜ = 0 ∧
      NullSingletonClass μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Concrete intended-domain fading law: the uniform distribution on
$(-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$ satisfies `IsBoundedFadingLaw H_max` for every positive
integer $\mathsf{H}_{\max}$. -/
theorem isBoundedFadingLaw_uniformMeasure {H_max : ℕ} (hH : 0 < H_max) :
    IsBoundedFadingLaw H_max (TauCeti.Probability.uniformMeasure (-(H_max : ℝ)) (H_max : ℝ)) := by
  have hlt : -(H_max : ℝ) < (H_max : ℝ) := by
    have hpos : (0 : ℝ) < (H_max : ℝ) := Nat.cast_pos.mpr hH
    linarith
  refine ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt, ?_, ?_⟩
  · rw [TauCeti.Probability.uniformMeasure_apply]
    have hsub :
        (Set.Icc (-(H_max : ℝ)) (H_max : ℝ))ᶜ ∩ Set.Ioc (-(H_max : ℝ)) (H_max : ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnot, hx1, hx2⟩
      exact hnot ⟨hx1.le, hx2⟩
    simp [hsub]
  · refine ⟨fun x ↦ ?_⟩
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hle : volume ({x} ∩ Set.Ioc (-(H_max : ℝ)) (H_max : ℝ)) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans (by simp)) zero_le
    simp [hle]

/-- Complex link fading law with i.i.d. real and imaginary parts distributed according to `μ`. -/
def complexFadingMeasure (μ : Measure ℝ) : Measure ℂ :=
  (μ.prod μ).map Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv

lemma complexFadingMeasure_def (μ : Measure ℝ) :
    complexFadingMeasure μ =
      (μ.prod μ).map Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv := by
  rfl

lemma isProbabilityMeasure_complexFadingMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (complexFadingMeasure μ) := by
  refine ⟨?_⟩
  rw [complexFadingMeasure, MeasurableEquiv.map_apply]
  simp

lemma IsBoundedFadingLaw.nullSingletonClass_real {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) : NullSingletonClass μ :=
  hμ.nullSingleton

lemma IsBoundedFadingLaw.nullSingletonClass_complex {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) : NullSingletonClass (complexFadingMeasure μ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : NullSingletonClass μ := hμ.nullSingletonClass_real
  refine ⟨fun z ↦ ?_⟩
  rw [complexFadingMeasure, MeasurableEquiv.map_apply]
  have hpre :
      Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv ⁻¹' ({z} : Set ℂ) =
        ({z.re} : Set ℝ) ×ˢ ({z.im} : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
    constructor
    · intro h
      rw [← h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have hp : p = (z.re, z.im) := Prod.ext h1 h2
      rw [hp]
      exact Complex.equivRealProdCLM.symm_apply_apply z
  rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]

lemma IsBoundedFadingLaw.exists_delta_complexFading_norm_le_lt {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ} < ε := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let ν : Measure ℂ := complexFadingMeasure μ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_complexFadingMeasure
  let _ : NullSingletonClass ν := hμ.nullSingletonClass_complex
  let A : ℕ → Set ℂ := fun m ↦ {z : ℂ | ‖z‖ ≤ 1 / ((m : ℝ) + 1)}
  have hA_anti : Antitone A := fun m n hmn z hz ↦ by
    change ‖z‖ ≤ 1 / ((n : ℝ) + 1) at hz
    change ‖z‖ ≤ 1 / ((m : ℝ) + 1)
    exact hz.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hA_meas : ∀ m : ℕ, NullMeasurableSet (A m) ν := fun m ↦
    (measurableSet_le continuous_norm.measurable measurable_const).nullMeasurableSet
  have hA_fin : ∃ m : ℕ, ν (A m) ≠ ⊤ := ⟨0, measure_ne_top ν _⟩
  have hInter : (⋂ m : ℕ, A m) = {(0 : ℂ)} := by
    ext z
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact absurd (hz m) (not_le_of_gt hm)
    · rintro rfl m
      simp only [norm_zero]
      positivity
  have hten : Filter.Tendsto (fun m : ℕ ↦ ν (A m)) Filter.atTop (nhds (ν {(0 : ℂ)})) := by
    rw [← hInter]
    exact tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
  rw [measure_singleton (0 : ℂ)] at hten
  have hten_real : Filter.Tendsto (fun m : ℕ ↦ ν.real (A m)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten
  obtain ⟨m, hm⟩ := (hten_real.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

/-- Joint fading distribution of $\mathbf{H} = \{H_{k, k'}(t)\}$ over `n` channel uses, i.i.d.
across time and directed node pairs. -/
def channelFadingMeasure (K n : ℕ) (μ : Measure ℝ) : Measure (ChannelRealization K n) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ

lemma channelFadingMeasure_def (K n : ℕ) (μ : Measure ℝ) :
    channelFadingMeasure K n μ =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ := by
  rfl

lemma isProbabilityMeasure_channelFadingMeasure (K n : ℕ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (channelFadingMeasure K n μ) := by
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
    isProbabilityMeasure_complexFadingMeasure
  unfold channelFadingMeasure
  infer_instance

/-- Standard circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, 1)$ on `ℂ`. -/
def stdComplexGaussian : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map
    (MeasurableEquiv.funUnique Unit ℂ)

lemma stdComplexGaussian_def :
    stdComplexGaussian =
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map (MeasurableEquiv.funUnique Unit ℂ) := by
  rfl

instance instIsProbabilityMeasureStdComplexGaussian :
    IsProbabilityMeasure stdComplexGaussian := by
  refine ⟨?_⟩
  rw [stdComplexGaussian, MeasurableEquiv.map_apply]
  simp

/-- Joint additive noise distribution of $\mathbf{Z} = \{Z_k(t)\}$, i.i.d. $\mathcal{CN}(0, 1)$
across time slots and nodes. -/
def channelNoiseMeasure (K n : ℕ) : Measure (Fin n → Fin K → ℂ) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin K ↦ stdComplexGaussian

lemma channelNoiseMeasure_def (K n : ℕ) :
    channelNoiseMeasure K n =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin K ↦ stdComplexGaussian := by
  rfl

instance instIsProbabilityMeasureChannelNoiseMeasure (K n : ℕ) :
    IsProbabilityMeasure (channelNoiseMeasure K n) := by
  unfold channelNoiseMeasure
  infer_instance

/-- Full-duplex wireless channel input-output relation at receiver `k` and time slot `t`:
$Y_k(t) = \sum_{k' \neq k} H_{k, k'}(t) X_{k'}(t) + Z_k(t)$. -/
def channelOutput {K n : ℕ} (X : Fin K → Fin n → ℂ) (H : ChannelRealization K n)
    (Z : Fin n → Fin K → ℂ) (k : Fin K) (t : Fin n) : ℂ :=
  (∑ k' : {k' : Fin K // k' ≠ k}, H t ⟨(k, k'.1), k'.2.symm⟩ * X k'.1 t) + Z t k

@[simp]
lemma channelOutput_apply {K n : ℕ} (X : Fin K → Fin n → ℂ) (H : ChannelRealization K n)
    (Z : Fin n → Fin K → ℂ) (k : Fin K) (t : Fin n) :
    channelOutput X H Z k t =
      (∑ k' : {k' : Fin K // k' ≠ k}, H t ⟨(k, k'.1), k'.2.symm⟩ * X k'.1 t) + Z t k := by
  rfl

/-! ### 3. MapReduce Decomposition and Combinatorial File Assignment -/

/-- MapReduce computation specification decomposing `K` output functions over `M` input files via
`A`-bit intermediate values (IVAs). -/
structure MapReduceTask (K M A : ℕ) (File : Type*) (Out : Fin K → Type*) where
  /-- Map function $u_{q, p}$ computing the `A`-bit IVA $a_{q, p} = u_{q, p}(W_p)$. -/
  mapFn : Fin K → Fin M → File → (Fin A → Bool)
  /-- Reduce function $v_q$ assembling output $\phi_q$ from
  $(a_{q, 1}, \dots, a_{q, \mathsf{M}})$. -/
  reduceFn : ∀ q : Fin K, (Fin M → (Fin A → Bool)) → Out q

/-- Composed output function
$\phi_q(W_1, \dots, W_{\mathsf{M}}) = v_q(a_{q, 1}, \dots, a_{q, \mathsf{M}})$
assigned to node `q`. -/
def MapReduceTask.outputFn {K M A : ℕ} {File : Type*} {Out : Fin K → Type*}
    (task : MapReduceTask K M A File Out) (q : Fin K) (files : Fin M → File) : Out q :=
  task.reduceFn q (fun p ↦ task.mapFn q p (files p))

@[simp]
lemma MapReduceTask.outputFn_apply {K M A : ℕ} {File : Type*} {Out : Fin K → Type*}
    (task : MapReduceTask K M A File Out) (q : Fin K) (files : Fin M → File) :
    task.outputFn q files = task.reduceFn q (fun p ↦ task.mapFn q p (files p)) := by rfl

/-- Map-phase file placement assigning each node $k \in [\mathsf{K}]$ a file subset
$\mathcal{M}_k \subseteq [\mathsf{M}]$. -/
abbrev FileAssignment (K M : ℕ) : Type :=
  Fin K → Finset (Fin M)

/-- Normalized computation load
$\mathsf{r} = \sum_{k \in [\mathsf{K}]} |\mathcal{M}_k| / \mathsf{M}$. -/
def computationLoad {K M : ℕ} (assign : FileAssignment K M) : ℝ :=
  (∑ k : Fin K, ((assign k).card : ℝ)) / (M : ℝ)

lemma computationLoad_def {K M : ℕ} (assign : FileAssignment K M) :
    computationLoad assign = (∑ k : Fin K, ((assign k).card : ℝ)) / (M : ℝ) := by
  rfl

/-- Canonical equivalence indexing $\mathsf{M} = \binom{\mathsf{K}}{\mathsf{r}} B$ input files by
pairs $(\mathcal{T}, b)$ with $\mathcal{T} \in [[\mathsf{K}]]^{\mathsf{r}}$ and
$b \in \mathrm{Fin}\;B$. -/
def combinatorialFileEquiv (K r B : ℕ) :
    ({T : Finset (Fin K) // T ∈ rSubsets K r} × Fin B) ≃ Fin (Nat.choose K r * B) :=
  ((Fintype.equivFinOfCardEq (by simp)).prodCongr (Equiv.refl (Fin B))).trans finProdFinEquiv

/-- Combinatorial file assignment partitioning $\binom{\mathsf{K}}{\mathsf{r}} B$ files into
$\binom{\mathsf{K}}{\mathsf{r}}$ disjoint bundles of size `B`, storing bundle $\mathcal{T}$ at the
nodes in $\mathcal{T}$. -/
def combinatorialFileAssignment (K r B : ℕ) : FileAssignment K (Nat.choose K r * B) :=
  fun k ↦ Finset.univ.filter fun p ↦ k ∈ ((combinatorialFileEquiv K r B).symm p).1.1

@[simp]
lemma mem_combinatorialFileAssignment_iff {K r B : ℕ} {k : Fin K}
    {p : Fin (Nat.choose K r * B)} :
    p ∈ combinatorialFileAssignment K r B k ↔
      k ∈ ((combinatorialFileEquiv K r B).symm p).1.1 := by
  simp [combinatorialFileAssignment]

/-- Under the combinatorial file assignment with $B \ge 1$ files per bundle and
$\mathsf{r} \le \mathsf{K}$, the computation load equals $\mathsf{r}$. -/
theorem computationLoad_combinatorialFileAssignment {K r B : ℕ} (hr : r ≤ K) (hB : 1 ≤ B) :
    computationLoad (combinatorialFileAssignment K r B) = (r : ℝ) := by
  rw [computationLoad]
  have hchoose : 0 < Nat.choose K r := Nat.choose_pos hr
  have hMpos : (0 : ℝ) < ((Nat.choose K r * B : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hchoose hB
  have hsum : (∑ k : Fin K, (combinatorialFileAssignment K r B k).card) =
      (Nat.choose K r * B) * r := by
    calc
      (∑ k : Fin K, (combinatorialFileAssignment K r B k).card)
          = ∑ k : Fin K, ∑ p : Fin (Nat.choose K r * B),
              if k ∈ ((combinatorialFileEquiv K r B).symm p).1.1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.card_eq_sum_ones, combinatorialFileAssignment, Finset.sum_filter]
      _ = ∑ p : Fin (Nat.choose K r * B), ∑ k : Fin K,
            if k ∈ ((combinatorialFileEquiv K r B).symm p).1.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ p : Fin (Nat.choose K r * B), r := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones]
            exact mem_rSubsets_iff.mp ((combinatorialFileEquiv K r B).symm p).1.2
      _ = (Nat.choose K r * B) * r := by simp
  have hsumR : (∑ k : Fin K, ((combinatorialFileAssignment K r B k).card : ℝ)) =
      (((Nat.choose K r * B : ℕ) : ℝ) * (r : ℝ)) := by
    exact_mod_cast hsum
  rw [hsumR, mul_div_cancel_left₀ _ (ne_of_gt hMpos)]

/-! ### 4. Operational Wireless MapReduce Shuffle Coding & NDT -/

/-- Joint uniform distribution of all $\mathsf{K} \times \mathsf{M}$ independent `A`-bit IVAs
$a_{q, p} \in \{0, 1\}^{\mathsf{A}}$. -/
def ivaJointMeasure (K M A : ℕ) : Measure (Fin K → Fin M → Fin A → Bool) :=
  Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin M ↦ (PMF.uniformFintype (Fin A → Bool)).toMeasure

lemma ivaJointMeasure_def (K M A : ℕ) :
    ivaJointMeasure K M A = Measure.pi fun _ : Fin K ↦
      Measure.pi fun _ : Fin M ↦ (PMF.uniformFintype (Fin A → Bool)).toMeasure := by
  rfl

instance instIsProbabilityMeasureIvaJointMeasure (K M A : ℕ) :
    IsProbabilityMeasure (ivaJointMeasure K M A) := by
  unfold ivaJointMeasure
  infer_instance

/-- Local IVAs $\{a_{q, p} : q \in [\mathsf{K}], p \in \mathcal{M}_k\}$ computed at node `k`
during the Map phase. -/
def localIvas {K M A : ℕ} (assign : FileAssignment K M)
    (iva : Fin K → Fin M → Fin A → Bool) (k : Fin K) :
    Fin K → {p : Fin M // p ∈ assign k} → Fin A → Bool :=
  fun q p ↦ iva q p.1

@[simp]
lemma localIvas_apply {K M A : ℕ} (assign : FileAssignment K M)
    (iva : Fin K → Fin M → Fin A → Bool) (k q : Fin K) (p : {p : Fin M // p ∈ assign k}) :
    localIvas assign iva k q p = iva q p.1 := by
  rfl

/-- Wireless MapReduce shuffle-phase blocklength-`n` coding scheme with perfect CSI at all nodes. -/
structure MapReduceShuffleCode (K M A n : ℕ) (assign : FileAssignment K M) where
  /-- Node `k`'s measurable transmit encoder $f_k^{(\mathsf{n})}$ mapping local IVAs and CSI to
  $\mathbf{X}_k \in \mathbb{C}^{\mathsf{n}}$. -/
  enc : ∀ k : Fin K,
    (Fin K → {p : Fin M // p ∈ assign k} → Fin A → Bool) →
    ChannelRealization K n → (Fin n → ℂ)
  /-- Measurability of each node's encoder in the channel realization. -/
  measurable_enc : ∀ (k : Fin K) (loc : Fin K → {p : Fin M // p ∈ assign k} → Fin A → Bool),
    Measurable (enc k loc)
  /-- Node `k`'s decoder $g_{k, p}^{(\mathsf{n})}$ for each missing file $p \notin \mathcal{M}_k$
  from local IVAs, received signal $\mathbf{Y}_k$, and CSI. -/
  dec : ∀ (k : Fin K) (p : Fin M), p ∉ assign k →
    (Fin K → {i : Fin M // i ∈ assign k} → Fin A → Bool) →
    (Fin n → ℂ) → ChannelRealization K n → (Fin A → Bool)
  /-- Joint measurability of each node's decoder in $(\mathbf{Y}_k, \mathbf{H})$. -/
  measurable_dec : ∀ (k : Fin K) (p : Fin M) (hp : p ∉ assign k)
    (loc : Fin K → {i : Fin M // i ∈ assign k} → Fin A → Bool),
    Measurable (Function.uncurry (dec k p hp loc))

/-- Underlying probability measure on $(\text{IVAs}, \mathbf{H}, \mathbf{Z})$ for a shuffle-phase
coding scheme. -/
def shuffleSampleMeasure (K M A n : ℕ) (μ : Measure ℝ) :
    Measure ((Fin K → Fin M → Fin A → Bool) × ChannelRealization K n × (Fin n → Fin K → ℂ)) :=
  (ivaJointMeasure K M A).prod ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))

lemma shuffleSampleMeasure_def (K M A n : ℕ) (μ : Measure ℝ) :
    shuffleSampleMeasure K M A n μ =
      (ivaJointMeasure K M A).prod
        ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n)) := by
  rfl

lemma isProbabilityMeasure_shuffleSampleMeasure (K M A n : ℕ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (shuffleSampleMeasure K M A n μ) := by
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  unfold shuffleSampleMeasure
  infer_instance

/-- Transmitted signal vector $\mathbf{X}_k(\omega)$ under `code`. -/
def MapReduceShuffleCode.txSignal {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign)
    (ω : (Fin K → Fin M → Fin A → Bool) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) : Fin n → ℂ :=
  code.enc k (localIvas assign ω.1 k) ω.2.1

@[simp]
lemma MapReduceShuffleCode.txSignal_apply {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign)
    (ω : (Fin K → Fin M → Fin A → Bool) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) :
    code.txSignal ω k = code.enc k (localIvas assign ω.1 k) ω.2.1 := by rfl

/-- Received signal vector $\mathbf{Y}_k(\omega)$ under `code`. -/
def MapReduceShuffleCode.rxSignal {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign)
    (ω : (Fin K → Fin M → Fin A → Bool) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) : Fin n → ℂ :=
  channelOutput (code.txSignal ω) ω.2.1 ω.2.2 k

@[simp]
lemma MapReduceShuffleCode.rxSignal_apply {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign)
    (ω : (Fin K → Fin M → Fin A → Bool) × ChannelRealization K n × (Fin n → Fin K → ℂ))
    (k : Fin K) :
    code.rxSignal ω k = channelOutput (code.txSignal ω) ω.2.1 ω.2.2 k := by rfl

/-- Average per-node transmit power constraint
$\frac{1}{\mathsf{n}} \sum_{t=1}^{\mathsf{n}} \mathbb{E}[|X_k(t)|^2] \le \mathsf{P}$. -/
def MapReduceShuffleCode.SatisfiesPower {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign) (μ : Measure ℝ) (P : ℝ) : Prop :=
  0 ≤ P ∧
    (∀ (k : Fin K) (t : Fin n),
      Integrable (fun ω ↦ ‖code.txSignal ω k t‖ ^ 2) (shuffleSampleMeasure K M A n μ)) ∧
    ∀ k : Fin K,
      (∑ t : Fin n, ∫ ω, ‖code.txSignal ω k t‖ ^ 2 ∂shuffleSampleMeasure K M A n μ) ≤ (n : ℝ) * P

lemma MapReduceShuffleCode.satisfiesPower_iff {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign) (μ : Measure ℝ) (P : ℝ) :
    code.SatisfiesPower μ P ↔ 0 ≤ P ∧
      (∀ (k : Fin K) (t : Fin n),
        Integrable (fun ω ↦ ‖code.txSignal ω k t‖ ^ 2) (shuffleSampleMeasure K M A n μ)) ∧
      ∀ k : Fin K,
        (∑ t : Fin n, ∫ ω, ‖code.txSignal ω k t‖ ^ 2 ∂shuffleSampleMeasure K M A n μ) ≤
          (n : ℝ) * P := by rfl

/-- Joint IVA decoding error probability
$\Pr[\bigcup_{k \in [\mathsf{K}]} \bigcup_{p \notin \mathcal{M}_k}
\hat{a}_{k, p} \neq a_{k, p}]$. -/
def MapReduceShuffleCode.errorProb {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign) (μ : Measure ℝ) : ℝ :=
  (shuffleSampleMeasure K M A n μ).real
    {ω | ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
      code.dec k p hp (localIvas assign ω.1 k) (code.rxSignal ω k) ω.2.1 ≠ ω.1 k p}

lemma MapReduceShuffleCode.errorProb_def {K M A n : ℕ} {assign : FileAssignment K M}
    (code : MapReduceShuffleCode K M A n assign) (μ : Measure ℝ) :
    code.errorProb μ = (shuffleSampleMeasure K M A n μ).real
      {ω | ∃ (k : Fin K) (p : Fin M) (hp : p ∉ assign k),
        code.dec k p hp (localIvas assign ω.1 k) (code.rxSignal ω k) ω.2.1 ≠ ω.1 k p} :=
  by rfl

/-- Achievability of Normalized Delivery Time `Δ` under an arbitrary file assignment satisfying
computation load at most `r`. -/
def IsAchievableNDT (K : ℕ) (r : ℝ) (μ : Measure ℝ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∃ (M : ℕ) (assign : FileAssignment K M) (n : ℝ → ℕ → ℕ)
    (code : ∀ (P : ℝ) (A : ℕ), MapReduceShuffleCode K M A (n P A) assign),
    1 ≤ M ∧ computationLoad assign ≤ r ∧
    (∀ P > 1, (∀ A ≥ 1, (code P A).SatisfiesPower μ P) ∧
      Filter.Tendsto (fun A ↦ (code P A).errorProb μ) Filter.atTop (nhds 0)) ∧
    Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A : ℕ ↦
      ((((n P A : ℝ) / ((A : ℝ) * (K : ℝ) * (M : ℝ))) * Real.logb 2 P : ℝ) : EReal))
      Filter.atTop) Filter.atTop ≤ (Δ : EReal)

lemma isAchievableNDT_iff {K : ℕ} {r : ℝ} {μ : Measure ℝ} {Δ : ℝ} :
    IsAchievableNDT K r μ Δ ↔
      0 ≤ Δ ∧ ∃ (M : ℕ) (assign : FileAssignment K M) (n : ℝ → ℕ → ℕ)
        (code : ∀ (P : ℝ) (A : ℕ), MapReduceShuffleCode K M A (n P A) assign),
        1 ≤ M ∧ computationLoad assign ≤ r ∧
        (∀ P > 1, (∀ A ≥ 1, (code P A).SatisfiesPower μ P) ∧
          Filter.Tendsto (fun A ↦ (code P A).errorProb μ) Filter.atTop (nhds 0)) ∧
        Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A : ℕ ↦
          ((((n P A : ℝ) / ((A : ℝ) * (K : ℝ) * (M : ℝ))) * Real.logb 2 P : ℝ) : EReal))
          Filter.atTop) Filter.atTop ≤ (Δ : EReal) := by
  rfl

/-- Optimal NDT--computation tradeoff $\Delta^*(\mathsf{r})$ over all file assignments of
computation load at most $\mathsf{r}$. -/
def optimalNDT (K : ℕ) (r : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf {Δ : ℝ | IsAchievableNDT K r μ Δ}

lemma optimalNDT_def (K : ℕ) (r : ℝ) (μ : Measure ℝ) :
    optimalNDT K r μ = sInf {Δ : ℝ | IsAchievableNDT K r μ Δ} := by
  rfl

/-- Achievability of Normalized Delivery Time `Δ` under the combinatorial file assignment of
parameter `r`. -/
def IsAchievableCombinatorialNDT (K r : ℕ) (μ : Measure ℝ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∃ (B : ℕ) (n : ℝ → ℕ → ℕ)
    (code : ∀ (P : ℝ) (A : ℕ),
      MapReduceShuffleCode K (Nat.choose K r * B) A (n P A)
        (combinatorialFileAssignment K r B)),
    1 ≤ B ∧
    (∀ P > 1, (∀ A ≥ 1, (code P A).SatisfiesPower μ P) ∧
      Filter.Tendsto (fun A ↦ (code P A).errorProb μ) Filter.atTop (nhds 0)) ∧
    Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A : ℕ ↦
      ((((n P A : ℝ) /
        ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) * Real.logb 2 P : ℝ) : EReal))
      Filter.atTop) Filter.atTop ≤ (Δ : EReal)

lemma isAchievableCombinatorialNDT_iff {K r : ℕ} {μ : Measure ℝ} {Δ : ℝ} :
    IsAchievableCombinatorialNDT K r μ Δ ↔
      0 ≤ Δ ∧ ∃ (B : ℕ) (n : ℝ → ℕ → ℕ)
        (code : ∀ (P : ℝ) (A : ℕ),
          MapReduceShuffleCode K (Nat.choose K r * B) A (n P A)
            (combinatorialFileAssignment K r B)),
        1 ≤ B ∧
        (∀ P > 1, (∀ A ≥ 1, (code P A).SatisfiesPower μ P) ∧
          Filter.Tendsto (fun A ↦ (code P A).errorProb μ) Filter.atTop (nhds 0)) ∧
        Filter.liminf (fun P : ℝ ↦ Filter.liminf (fun A : ℕ ↦
          ((((n P A : ℝ) /
            ((A : ℝ) * (K : ℝ) * ((Nat.choose K r * B : ℕ) : ℝ))) * Real.logb 2 P : ℝ) : EReal))
          Filter.atTop) Filter.atTop ≤ (Δ : EReal) := by
  rfl

/-- Optimal NDT $\Delta(\mathsf{r})$ achieved under the combinatorial file assignment. -/
def combinatorialNDT (K r : ℕ) (μ : Measure ℝ) : ℝ :=
  sInf {Δ : ℝ | IsAchievableCombinatorialNDT K r μ Δ}

lemma combinatorialNDT_def (K r : ℕ) (μ : Measure ℝ) :
    combinatorialNDT K r μ = sInf {Δ : ℝ | IsAchievableCombinatorialNDT K r μ Δ} := by
  rfl

end Papers.arxiv_2601_11844

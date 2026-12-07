module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.DependentDomination
public import Papers.arxiv_2610_18312.BoxCrossing

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Favorable Slab Selection, Geometric Discarded Runs, and Second Domination

Probabilistic selection of favorable horizontal slabs via $1$-dependent Liggett–Schonmann–Stacey
domination, exact i.i.d. geometric distribution of discarded-slab run lengths, floor-division
coupling for the second domination, and joint measurability and Fubini disintegration of infinite
renormalized open paths, formalized under standard Lean axioms:

1. **Favorable slabs, locality, $1$-dependence, and Markov bound**:
   - Indicator `isFavorableSlab` testing whether the quenched probability of the double-transport
     event $C^{\upuparrows}((0, k\ell))$ is at least $1 - \sqrt{\varepsilon_0}$;
   - Spatial-temporal locality `mem_doubleTransportEvent_congr` and environment restriction
     invariance `quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn` on heights
     $[k\ell, k\ell + 18L)$, block-$\sigma$-algebra measurability
     `measurable_blockSigma_isFavorableSlab`, $1$-dependence `isGraphDependent_isFavorableSlab`,
     Markov failure bound `envMeasure_real_isFavorableSlab_false_le`, and horizontal shift lower
     bound `quenchedMeasure_real_doubleTransportEvent_vertexTopMid_ge` on retained slabs.
2. **Liggett–Schonmann–Stacey $1$-dependent slab selection**:
   - Coupling construction `exists_favorable_slab_selection` producing a measurable slab-selection
     map $X : \mathrm{EnvConfig} \times (\mathbb{N} \to [0, 1]) \to (\mathbb{N} \to \mathrm{Bool})$
     pointwise dominated by `isFavorableSlab` with i.i.d. $\mathrm{Ber}(q)$ pushforward law.
3. **Geometric run lengths, almost-surely infinite retained slabs, and second domination**:
   - Measurability of `retainedSlab` and `discardedRun`, measurability and full Bernoulli measure
     of `{X | {k | X k = true}.Infinite}`, and exact pushforward identification
     `map_discardedRun_bernoulliHomMeasure` sending $\mathrm{Ber}(q)^{\otimes \mathbb{N}}$ under
     `discardedRun` to `geometricDefectMeasure (1 - q)`;
   - Exact floor-division pushforward `map_div_geometricDefectMeasure` sending
     `geometricDefectMeasure θ` under $\zeta \mapsto (n \mapsto \zeta_n / J)$ to
     `geometricDefectMeasure (θ ^ J)`, and integral domination
     `integral_quenchedDefectBondMeasure_le_scaled`.
4. **Joint measurability and Fubini bridge for infinite renormalized open paths**:
   - Joint product measurability `measurableSet_renormVertexOpen_prod`,
     `measurableSet_renormEdgeOpen_prod`, and `measurableSet_hasInfiniteRenormOpenPath_prod`,
     together with Fubini disintegration
     `couplingMeasure_real_hasInfiniteRenormOpenPath_eq_integral` over
     `(envMeasure δ).prod uniformAuxMeasure`.

## Main declarations

- `Papers.arxiv_2610_18312.isFavorableSlab`,
  `Papers.arxiv_2610_18312.mem_doubleTransportEvent_congr`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn`,
  `Papers.arxiv_2610_18312.measurable_isFavorableSlab`,
  `Papers.arxiv_2610_18312.measurable_blockSigma_isFavorableSlab`,
  `Papers.arxiv_2610_18312.isGraphDependent_isFavorableSlab`,
  `Papers.arxiv_2610_18312.envMeasure_real_isFavorableSlab_false_le`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_doubleTransportEvent_vertexTopMid_ge`.
- `Papers.arxiv_2610_18312.exists_favorable_slab_selection`.
- `Papers.arxiv_2610_18312.measurable_retainedSlab`,
  `Papers.arxiv_2610_18312.measurable_discardedRun_coord`,
  `Papers.arxiv_2610_18312.measurable_discardedRun`,
  `Papers.arxiv_2610_18312.measurableSet_infinite_true`,
  `Papers.arxiv_2610_18312.bernoulliHomMeasure_ae_infinite_true`,
  `Papers.arxiv_2610_18312.map_discardedRun_bernoulliHomMeasure`,
  `Papers.arxiv_2610_18312.map_div_geometricDefectMeasure`,
  `Papers.arxiv_2610_18312.integral_quenchedDefectBondMeasure_le_scaled`.
- `Papers.arxiv_2610_18312.measurableSet_renormVertexOpen_prod`,
  `Papers.arxiv_2610_18312.measurableSet_renormEdgeOpen_prod`,
  `Papers.arxiv_2610_18312.measurableSet_hasInfiniteRenormOpenPath_prod`,
  `Papers.arxiv_2610_18312.couplingMeasure_real_hasInfiniteRenormOpenPath_eq_integral`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- "The selection of slabs", Equations (29)–(30) (lines 1730–1792):
  `isFavorableSlab`, `quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn`,
  `isGraphDependent_isFavorableSlab`, `envMeasure_real_isFavorableSlab_false_le`,
  `exists_favorable_slab_selection`, `bernoulliHomMeasure_ae_infinite_true`,
  `map_discardedRun_bernoulliHomMeasure`,
  `quenchedMeasure_real_doubleTransportEvent_vertexTopMid_ge`.
- "Second domination" (lines 1892–1907): `map_div_geometricDefectMeasure`,
  `integral_quenchedDefectBondMeasure_le_scaled`.
- Conditional law of $\eta$ given $\sigma(\xi, (X_k)_{k \ge 0})$ on renormalized percolation
  events (lines 1780–1781, 1878–1890): `measurableSet_hasInfiniteRenormOpenPath_prod`,
  `couplingMeasure_real_hasInfiniteRenormOpenPath_eq_integral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Favorable Slabs, Locality, 1-Dependence, and Markov Bound -/

section FavorableSlabs

/-- Boolean indicator testing whether slab $k$ is favorable in environment $\xi$, namely whether
the quenched probability $\mathbb{P}^\xi(C^{\upuparrows}((0, k\ell)))$ is at least
$1 - \sqrt{\varepsilon_0}$. -/
noncomputable def isFavorableSlab (pG : unitInterval) (β : ℝ) (L : ℕ) (ε₀ : ℝ)
    (ξ : EnvConfig) (k : ℕ) : Bool :=
  decide (1 - Real.sqrt ε₀ ≤
    (quenchedMeasure pG orientedSiteCritUnit ξ).real
      (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))))

/-- Definitional expansion of `isFavorableSlab`. -/
theorem isFavorableSlab_def (pG : unitInterval) (β : ℝ) (L : ℕ) (ε₀ : ℝ)
    (ξ : EnvConfig) (k : ℕ) :
    isFavorableSlab pG β L ε₀ ξ k =
      decide (1 - Real.sqrt ε₀ ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ)))) := by
  rfl

/-- Characterization of `isFavorableSlab pG β L ε₀ ξ k = true`. -/
@[simp, grind =]
theorem isFavorableSlab_eq_true_iff {pG : unitInterval} {β : ℝ} {L : ℕ} {ε₀ : ℝ}
    {ξ : EnvConfig} {k : ℕ} :
    isFavorableSlab pG β L ε₀ ξ k = true ↔
      1 - Real.sqrt ε₀ ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))) := by
  rw [isFavorableSlab_def, decide_eq_true_iff]

/-- Characterization of `isFavorableSlab pG β L ε₀ ξ k = false`. -/
@[simp, grind =]
theorem isFavorableSlab_eq_false_iff {pG : unitInterval} {β : ℝ} {L : ℕ} {ε₀ : ℝ}
    {ξ : EnvConfig} {k : ℕ} :
    isFavorableSlab pG β L ε₀ ξ k = false ↔
      (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))) <
        1 - Real.sqrt ε₀ := by
  rw [isFavorableSlab_def, decide_eq_false_iff_not, not_le]

private lemma hasOrientedSitePathIn_congr_step {η₁ η₂ : EvenLatticeSite → Bool}
    {B : Set EvenLatticeSite}
    (heq : ∀ z ∈ B, ∀ u ∈ B, EvenOrientedStep z u → η₁ u = η₂ u)
    {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η₁ B a c ↔ HasOrientedSitePathIn η₂ B a c := by
  have hdir : ∀ {ξ₁ ξ₂ : EvenLatticeSite → Bool},
      (∀ z ∈ B, ∀ u ∈ B, EvenOrientedStep z u → ξ₁ u = ξ₂ u) →
      ∀ {x y : EvenLatticeSite}, HasOrientedSitePathIn ξ₁ B x y →
        HasOrientedSitePathIn ξ₂ B x y := by
    intro ξ₁ ξ₂ h x y hp
    induction hp with
    | refl hz => exact .refl hz
    | step hz hs hu hr ih => exact .step hz hs (h _ hz _ hr.start_mem hs ▸ hu) ih
  exact ⟨hdir heq, hdir fun z hz u hu hs ↦ (heq z hz u hu hs).symm⟩

private lemma mem_vertCrossEvent_congr_step {η₁ η₂ : EvenLatticeSite → Bool}
    {R : Set EvenLatticeSite}
    (heq : ∀ z ∈ R, ∀ u ∈ R, EvenOrientedStep z u → η₁ u = η₂ u) :
    η₁ ∈ vertCrossEvent R ↔ η₂ ∈ vertCrossEvent R := by
  simp only [mem_vertCrossEvent_iff]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ hasOrientedSitePathIn_congr_step heq

/-- Membership in `doubleTransportEvent β L z` depends only on the configuration values inside
`transportBoxPos β L z ∪ transportBoxNeg β L z`. -/
theorem mem_doubleTransportEvent_congr {β : ℝ} {L : ℕ} {z : ℝ × ℝ}
    {η₁ η₂ : EvenLatticeSite → Bool}
    (heq : ∀ u ∈ transportBoxPos β L z ∪ transportBoxNeg β L z, η₁ u = η₂ u) :
    η₁ ∈ doubleTransportEvent β L z ↔ η₂ ∈ doubleTransportEvent β L z := by
  rw [mem_doubleTransportEvent_iff, mem_doubleTransportEvent_iff]
  exact and_congr
    (mem_vertCrossEvent_congr_step fun _ _ u hu _ ↦ heq u (Or.inl hu))
    (mem_vertCrossEvent_congr_step fun _ _ u hu _ ↦ heq u (Or.inr hu))

/-- The combined support `transportBoxPos β L z ∪ transportBoxNeg β L z` of `doubleTransportEvent`
is finite, and when $z_2 = k\ell$ with $1 \le L$ every site in it has height in
$[k\ell, k\ell + 18L)$. -/
theorem finite_and_height_bounds_transportBoxes (β : ℝ) {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    let z : ℝ × ℝ := (0, ((k * slabHeight L : ℕ) : ℝ))
    (transportBoxPos β L z ∪ transportBoxNeg β L z).Finite ∧
      ∀ w ∈ transportBoxPos β L z ∪ transportBoxNeg β L z,
        k * slabHeight L ≤ w.1.2 ∧ w.1.2 < k * slabHeight L + 18 * L := by
  intro z
  refine ⟨?_, ?_⟩
  · rw [transportBoxPos_def, transportBoxNeg_def]
    exact (finite_parallelogramBox _ _ _).union (finite_parallelogramBox _ _ _)
  intro w hw
  have h18_pos : (0 : ℝ) < ((18 * L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hw with hw | hw
  · rw [transportBoxPos_def, mem_parallelogramBox_iff] at hw
    obtain ⟨_, _, t, ⟨ht0, ht1⟩, _, hw2⟩ := hw
    dsimp only [z] at hw2
    have hlo : ((k * slabHeight L : ℕ) : ℝ) ≤ (w.1.2 : ℝ) := by nlinarith
    have hhi : (w.1.2 : ℝ) < ((k * slabHeight L + 18 * L : ℕ) : ℝ) := by
      rw [Nat.cast_add]; nlinarith
    exact ⟨Nat.cast_le.mp hlo, Nat.cast_lt.mp hhi⟩
  · rw [transportBoxNeg_def, mem_parallelogramBox_iff] at hw
    obtain ⟨_, _, t, ⟨ht0, ht1⟩, _, hw2⟩ := hw
    dsimp only [z] at hw2
    have hlo : ((k * slabHeight L : ℕ) : ℝ) ≤ (w.1.2 : ℝ) := by nlinarith
    have hhi : (w.1.2 : ℝ) < ((k * slabHeight L + 18 * L : ℕ) : ℝ) := by
      rw [Nat.cast_add]; nlinarith
    exact ⟨Nat.cast_le.mp hlo, Nat.cast_lt.mp hhi⟩

private lemma step_height_mem_slab_window {β : ℝ} {L k : ℕ} {z u : EvenLatticeSite}
    (hs : EvenOrientedStep z u)
    (hB : (z ∈ transportBoxPos β L (0, ((k * slabHeight L : ℕ) : ℝ)) ∧
        u ∈ transportBoxPos β L (0, ((k * slabHeight L : ℕ) : ℝ))) ∨
      (z ∈ transportBoxNeg β L (0, ((k * slabHeight L : ℕ) : ℝ)) ∧
        u ∈ transportBoxNeg β L (0, ((k * slabHeight L : ℕ) : ℝ)))) :
    k * slabHeight L ≤ u.1.2 ∧ u.1.2 < k * slabHeight L + 18 * L := by
  have hu2 : u.1.2 = z.1.2 + 1 := hs.1
  have haux : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ → t₂ < 1 →
      (z.1.2 : ℝ) = ((k * slabHeight L : ℕ) : ℝ) + t₁ * ((18 * L : ℕ) : ℝ) →
      (u.1.2 : ℝ) = ((k * slabHeight L : ℕ) : ℝ) + t₂ * ((18 * L : ℕ) : ℝ) →
      k * slabHeight L ≤ u.1.2 ∧ u.1.2 < k * slabHeight L + 18 * L := by
    intro t₁ t₂ ht₁0 ht₂0 ht₂1 hz2 hu2_eq
    have h18_nn : (0 : ℝ) ≤ ((18 * L : ℕ) : ℝ) := Nat.cast_nonneg _
    have hz_ge : ((k * slabHeight L : ℕ) : ℝ) ≤ (z.1.2 : ℝ) := by nlinarith
    have hz_ge_nat : k * slabHeight L ≤ z.1.2 := Nat.cast_le.mp hz_ge
    have hu_gt_nat : k * slabHeight L < u.1.2 := by omega
    have hu_gt : ((k * slabHeight L : ℕ) : ℝ) < (u.1.2 : ℝ) := Nat.cast_lt.mpr hu_gt_nat
    have hprod_pos : 0 < t₂ * ((18 * L : ℕ) : ℝ) := by linarith
    have h18_pos : 0 < ((18 * L : ℕ) : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : ((18 * L : ℕ) : ℝ) = 0 := le_antisymm hle h18_nn
      rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hu_lt : (u.1.2 : ℝ) < ((k * slabHeight L + 18 * L : ℕ) : ℝ) := by
      rw [Nat.cast_add]; nlinarith
    exact ⟨hu_gt_nat.le, Nat.cast_lt.mp hu_lt⟩
  rcases hB with ⟨hz, hu⟩ | ⟨hz, hu⟩
  · rw [transportBoxPos_def, mem_parallelogramBox_iff] at hz hu
    obtain ⟨_, _, t₁, ⟨ht₁0, _⟩, _, hz2⟩ := hz
    obtain ⟨_, _, t₂, ⟨ht₂0, ht₂1⟩, _, hu2_eq⟩ := hu
    exact haux ht₁0 ht₂0 ht₂1 hz2 hu2_eq
  · rw [transportBoxNeg_def, mem_parallelogramBox_iff] at hz hu
    obtain ⟨_, _, t₁, ⟨ht₁0, _⟩, _, hz2⟩ := hz
    obtain ⟨_, _, t₂, ⟨ht₂0, ht₂1⟩, _, hu2_eq⟩ := hu
    exact haux ht₁0 ht₂0 ht₂1 hz2 hu2_eq

/-- Quenched probability of `doubleTransportEvent β L (0, k * slabHeight L)` depends on the
environment $\xi$ only through line indices $j \in [k\ell, k\ell + 18L)$. -/
theorem quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn
    {pG : unitInterval} {β : ℝ} {L k : ℕ} {ξ ξ' : EnvConfig}
    (hξ : ∀ j : ℕ, k * slabHeight L ≤ j → j < k * slabHeight L + 18 * L → ξ j = ξ' j) :
    (quenchedMeasure pG orientedSiteCritUnit ξ).real
        (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))) =
      (quenchedMeasure pG orientedSiteCritUnit ξ').real
        (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))) := by
  let E := doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))
  have hE : MeasurableSet E := measurableSet_doubleTransportEvent β L _
  have hpre : coupledConfig pG orientedSiteCritUnit ξ ⁻¹' E =
      coupledConfig pG orientedSiteCritUnit ξ' ⁻¹' E := by
    ext U
    simp only [Set.mem_preimage, E, mem_doubleTransportEvent_iff]
    refine and_congr
      (mem_vertCrossEvent_congr_step fun z hz u hu hs ↦ ?_)
      (mem_vertCrossEvent_congr_step fun z hz u hu hs ↦ ?_)
    · obtain ⟨hlo, hhi⟩ := step_height_mem_slab_window hs (Or.inl ⟨hz, hu⟩)
      simp [coupledConfig_apply, lineProb_apply, hξ u.1.2 hlo hhi]
    · obtain ⟨hlo, hhi⟩ := step_height_mem_slab_window hs (Or.inr ⟨hz, hu⟩)
      simp [coupledConfig_apply, lineProb_apply, hξ u.1.2 hlo hhi]
  rw [← map_coupledConfig_uniformSiteMeasure pG orientedSiteCritUnit ξ,
    ← map_coupledConfig_uniformSiteMeasure pG orientedSiteCritUnit ξ',
    map_measureReal_apply (measurable_coupledConfig _ _ ξ) hE,
    map_measureReal_apply (measurable_coupledConfig _ _ ξ') hE, hpre]

/-- Measurability of `ξ ↦ isFavorableSlab pG β L ε₀ ξ k` on `EnvConfig`. -/
theorem measurable_isFavorableSlab (pG : unitInterval) (β : ℝ) (L : ℕ) (ε₀ : ℝ) (k : ℕ) :
    Measurable (fun ξ : EnvConfig ↦ isFavorableSlab pG β L ε₀ ξ k) := by
  intro s _
  have htrue : MeasurableSet {ξ : EnvConfig | isFavorableSlab pG β L ε₀ ξ k = true} := by
    have heq : {ξ : EnvConfig | isFavorableSlab pG β L ε₀ ξ k = true} =
        (fun ξ : EnvConfig ↦ (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ)))) ⁻¹'
            Set.Ici (1 - Real.sqrt ε₀) := by
      ext ξ; simp
    rw [heq]
    exact measurableSet_Ici.preimage
      (measurable_quenchedMeasure_real_apply pG orientedSiteCritUnit
        (measurableSet_doubleTransportEvent β L _))
  have heq : (fun ξ : EnvConfig ↦ isFavorableSlab pG β L ε₀ ξ k) ⁻¹' s =
      ⋃ b ∈ s, {ξ : EnvConfig | isFavorableSlab pG β L ε₀ ξ k = b} := by ext ξ; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
  cases b
  · convert htrue.compl using 1
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Bool.not_eq_true]
  · exact htrue

/-- Block-$\sigma$-algebra measurability of `isFavorableSlab pG β L ε₀ · k` with respect to the
environment coordinates $(\xi_j)_{k\ell \le j < k\ell + 18L}$. -/
theorem measurable_blockSigma_isFavorableSlab (pG : unitInterval) (β : ℝ) (L : ℕ) (ε₀ : ℝ)
    (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun j (ξ : EnvConfig) ↦ ξ j)
      {j : ℕ | k * slabHeight L ≤ j ∧ j < k * slabHeight L + 18 * L}]
      (fun ξ : EnvConfig ↦ isFavorableSlab pG β L ε₀ ξ k) := by
  let Jfin : Finset ℕ := Finset.Ico (k * slabHeight L) (k * slabHeight L + 18 * L)
  have hJ_coe : (Jfin : Set ℕ) =
      {j : ℕ | k * slabHeight L ≤ j ∧ j < k * slabHeight L + 18 * L} := by
    ext j; simp [Jfin]
  rw [← hJ_coe]
  let extEnv : (Jfin → Bool) → EnvConfig := fun x j ↦ if hj : j ∈ Jfin then x ⟨j, hj⟩ else false
  let g : (Jfin → Bool) → Bool := fun x ↦ isFavorableSlab pG β L ε₀ (extEnv x) k
  have hg_meas : Measurable g := by
    intro s _
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hres_meas : Measurable[TauCeti.Probability.blockSigma (fun j (ξ : EnvConfig) ↦ ξ j) ↑Jfin]
      (fun ξ : EnvConfig ↦ Jfin.restrict ξ) := by
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact Measurable.of_comap_le le_rfl
  have hcomp : (fun ξ : EnvConfig ↦ isFavorableSlab pG β L ε₀ ξ k) =
      g ∘ (fun ξ : EnvConfig ↦ Jfin.restrict ξ) := by
    ext ξ
    simp only [Function.comp_apply, g, isFavorableSlab_def]
    congr 1
    refine propext ⟨fun h ↦ h.trans_eq ?_, fun h ↦ h.trans_eq ?_⟩
    · exact quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn fun j hlo hhi ↦ by
        have hj : j ∈ Jfin := Finset.mem_Ico.mpr ⟨hlo, hhi⟩
        simp [extEnv, hj, Finset.restrict]
    · exact (quenchedMeasure_real_doubleTransportEvent_eq_of_eqOn fun j hlo hhi ↦ by
        have hj : j ∈ Jfin := Finset.mem_Ico.mpr ⟨hlo, hhi⟩
        simp [extEnv, hj, Finset.restrict]).symm
  rw [hcomp]
  exact hg_meas.comp hres_meas

/-- Under `envMeasure δ` and for $1 \le L$, the sequence of favorable-slab indicators
`k ↦ isFavorableSlab pG β L ε₀ · k` is $1$-dependent (`IsGraphDependent SimpleGraph.natLineGraph`).
-/
theorem isGraphDependent_isFavorableSlab (pG δ : unitInterval) (β : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ε₀ : ℝ) :
    IsGraphDependent SimpleGraph.natLineGraph
      (fun k ξ ↦ isFavorableSlab pG β L ε₀ ξ k) (envMeasure δ) := by
  refine ⟨fun k ↦ measurable_isFavorableSlab pG β L ε₀ k, fun v S hvS hadj ↦ ?_⟩
  have hi : iIndepFun (fun j (ξ : EnvConfig) ↦ ξ j) (envMeasure δ) := by
    rw [envMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  let slabLines : ℕ → Set ℕ := fun k ↦
    {j : ℕ | k * slabHeight L ≤ j ∧ j < k * slabHeight L + 18 * L}
  let A : Set ℕ := slabLines v
  let B : Set ℕ := ⋃ u ∈ S, slabLines u
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro j hjA hjB
    obtain ⟨hjv1, hjv2⟩ : v * slabHeight L ≤ j ∧ j < v * slabHeight L + 18 * L := hjA
    obtain ⟨u, huS, hju⟩ := Set.mem_iUnion₂.mp hjB
    obtain ⟨hju1, hju2⟩ : u * slabHeight L ≤ j ∧ j < u * slabHeight L + 18 * L := hju
    have hne : u ≠ v := fun h ↦ hvS (h ▸ huS)
    have hnadj : ¬ SimpleGraph.natLineGraph.Adj v u := hadj u huS
    have hsep : v + 2 ≤ u ∨ u + 2 ≤ v := by
      rw [SimpleGraph.natLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hnadj
      push Not at hnadj
      omega
    rw [slabHeight_def] at hjv1 hjv2 hju1 hju2
    rcases hsep with hvu | huv
    · nlinarith
    · nlinarith
  have hm_A : Measurable[TauCeti.Probability.blockSigma (fun j (ξ : EnvConfig) ↦ ξ j) A]
      (fun ξ : EnvConfig ↦ isFavorableSlab pG β L ε₀ ξ v) :=
    measurable_blockSigma_isFavorableSlab pG β L ε₀ v
  have hm_B : Measurable[TauCeti.Probability.blockSigma (fun j (ξ : EnvConfig) ↦ ξ j) B]
      (fun ξ : EnvConfig ↦ fun u : S ↦ isFavorableSlab pG β L ε₀ ξ u.1) := by
    rw [@measurable_pi_iff EnvConfig S (fun _ ↦ Bool)
      (TauCeti.Probability.blockSigma (fun j (ξ : EnvConfig) ↦ ξ j) B) _]
    intro u
    exact (measurable_blockSigma_isFavorableSlab pG β L ε₀ u.1).mono
      (TauCeti.Probability.blockSigma_mono
        (Set.subset_biUnion_of_mem (u := slabLines) u.2)) le_rfl
  have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint hi
    (fun j ↦ measurable_pi_apply j) hAB
  exact indep_of_indep_of_le hblocks hm_A.comap_le hm_B.comap_le

/-- Markov bound on the probability that slab $k$ is not favorable: whenever
$\mathbb{P}_\delta(C^{\upuparrows}((0, k\ell))) > 1 - \varepsilon_0$ with $\varepsilon_0 > 0$,
`envMeasure δ` assigns probability at most $\sqrt{\varepsilon_0}$ to
`{ξ | isFavorableSlab pG β L ε₀ ξ k = false}`. -/
theorem envMeasure_real_isFavorableSlab_false_le {pG δ : unitInterval} {β : ℝ} {L : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ)
    (hprob : 1 - ε₀ < (couplingMeasure δ).real
      {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈
        doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))}) :
    (envMeasure δ).real {ξ | isFavorableSlab pG β L ε₀ ξ k = false} ≤ Real.sqrt ε₀ := by
  let E := doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))
  have hE : MeasurableSet E := measurableSet_doubleTransportEvent β L _
  have hdis := couplingMeasure_real_coupledConfig_mem_eq_integral pG orientedSiteCritUnit δ hE
  change 1 - ε₀ < (couplingMeasure δ).real
    {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈ E} at hprob
  rw [hdis] at hprob
  let qfn : EnvConfig → ℝ := fun ξ ↦ (quenchedMeasure pG orientedSiteCritUnit ξ).real E
  have hq_le_one : ∀ ξ : EnvConfig, qfn ξ ≤ 1 := fun ξ ↦
    (measureReal_mono (Set.subset_univ E) (measure_ne_top _ _)).trans_eq probReal_univ
  have hq_meas : Measurable qfn :=
    measurable_quenchedMeasure_real_apply pG orientedSiteCritUnit hE
  have hq_int : Integrable qfn (envMeasure δ) := by
    refine Integrable.of_bound hq_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hq_le_one ξ
  let f : EnvConfig → ℝ := fun ξ ↦ 1 - qfn ξ
  have hf_int : Integrable f (envMeasure δ) := (integrable_const 1).sub hq_int
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ ↦ sub_nonneg.mpr (hq_le_one ξ)
  have hint_f : ∫ ξ, f ξ ∂envMeasure δ < ε₀ := by
    have heq : ∫ ξ, f ξ ∂envMeasure δ = 1 - ∫ ξ, qfn ξ ∂envMeasure δ := by
      dsimp [f]
      rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, one_smul]
    linarith
  let F : Set EnvConfig := {ξ | isFavorableSlab pG β L ε₀ ξ k = false}
  have hF_meas : MeasurableSet F :=
    (measurableSet_singleton false).preimage (measurable_isFavorableSlab pG β L ε₀ k)
  have hind_le : ∀ ξ, F.indicator (fun _ ↦ Real.sqrt ε₀) ξ ≤ f ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ F
    · simp only [Set.indicator_of_mem hξ]
      have hlt : qfn ξ < 1 - Real.sqrt ε₀ := isFavorableSlab_eq_false_iff.mp hξ
      dsimp [f]; linarith
    · simp only [Set.indicator_of_notMem hξ]; exact hf_nn ξ
  have hmarkov := integral_mono ((integrable_const _).indicator hF_meas) hf_int hind_le
  rw [integral_indicator_const _ hF_meas, smul_eq_mul, mul_comm] at hmarkov
  have hsq : Real.sqrt ε₀ * Real.sqrt ε₀ = ε₀ := Real.mul_self_sqrt hε₀.le
  have hsqrt_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀
  nlinarith

/-- Horizontal shift invariance along retained slabs: when `X` has infinitely many ones and every
retained slab is favorable in $\xi$, the quenched probability of `doubleTransportEvent` at every
renormalized vertex top midpoint $\tilde z_v$ is at least $1 - \sqrt{\varepsilon_0}$. -/
theorem quenchedMeasure_real_doubleTransportEvent_vertexTopMid_ge
    {pG : unitInterval} {β : ℝ} {L : ℕ} {ε₀ : ℝ} {ξ : EnvConfig} {X : ℕ → Bool}
    (hX : {k : ℕ | X k = true}.Infinite)
    (hfav : ∀ k : ℕ, X k = true → isFavorableSlab pG β L ε₀ ξ k = true)
    (v : EvenLatticeSite) :
    1 - Real.sqrt ε₀ ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
      (doubleTransportEvent β L (vertexTopMid β L X v)) := by
  have hb : Even (v.1.1 * colSpacing β) := by
    obtain ⟨m, hm⟩ := even_colSpacing β
    exact ⟨v.1.1 * m, by rw [hm]; ring⟩
  have htop : vertexTopMid β L X v =
      ((0 : ℝ) + ((v.1.1 * colSpacing β : ℤ) : ℝ),
        ((retainedSlab X v.1.2 * slabHeight L : ℕ) : ℝ)) := by
    rw [vertexTopMid_def, floorTopHeight_def, zero_add]
  rw [htop, quenchedMeasure_real_doubleTransportEvent_horizShift pG orientedSiteCritUnit ξ β L
    (z := (0, ((retainedSlab X v.1.2 * slabHeight L : ℕ) : ℝ))) (Nat.cast_nonneg _) hb]
  exact isFavorableSlab_eq_true_iff.mp (hfav _ (retainedSlab_eq_true hX v.1.2))

end FavorableSlabs

/-! ### Section 2: Liggett–Schonmann–Stacey 1-Dependent Slab Selection -/

section SlabSelectionLSS

/-- Liggett–Schonmann–Stacey $1$-dependent slab selection: under $1 \le L$, $\varepsilon_0 > 0$,
$q < 1$, $\sqrt{\varepsilon_0} \le \mathrm{lssThreshold}(2, q)$, and annealed double-transport
probability $> 1 - \varepsilon_0$ at every slab $k$, there exists a measurable map
$X : \mathrm{EnvConfig} \times (\mathbb{N} \to [0, 1]) \to (\mathbb{N} \to \mathrm{Bool})$
dominated pointwise by `isFavorableSlab` whose law under
`(envMeasure δ).prod uniformAuxMeasure` is `bernoulliHomMeasure ℕ q`. -/
theorem exists_favorable_slab_selection
    {pG δ : unitInterval} {β : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {q : unitInterval} (hq_lt : (q : ℝ) < 1)
    (hε₀_lss : Real.sqrt ε₀ ≤ lssThreshold 2 (q : ℝ))
    (hprob : ∀ k : ℕ, 1 - ε₀ < (couplingMeasure δ).real
      {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈
        doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))}) :
    ∃ X : EnvConfig × (ℕ → unitInterval) → (ℕ → Bool),
      Measurable X ∧
      (∀ p k, X p k ≤ isFavorableSlab pG β L ε₀ p.1 k) ∧
      ((envMeasure δ).prod uniformAuxMeasure).map X = bernoulliHomMeasure ℕ q := by
  let Ω' := EnvConfig × (ℕ → unitInterval)
  let Q : Measure Ω' := (envMeasure δ).prod uniformAuxMeasure
  let Y : ℕ → EnvConfig → Bool := fun k ξ ↦ isFavorableSlab pG β L ε₀ ξ k
  have hY : IsGraphDependent SimpleGraph.natLineGraph Y (envMeasure δ) :=
    isGraphDependent_isFavorableSlab pG δ β hL ε₀
  have hmarg : ∀ k : ℕ, (envMeasure δ).real {ξ | Y k ξ = false} ≤ lssThreshold 2 (q : ℝ) :=
    fun k ↦ (envMeasure_real_isFavorableSlab_false_le hε₀ k (hprob k)).trans hε₀_lss
  let Y' : ℕ → Ω' → Bool := fun k p ↦ Y k p.1
  let U' : ℕ → Ω' → unitInterval := fun n p ↦ p.2 n
  have hY'_meas : ∀ k : ℕ, Measurable (Y' k) := fun k ↦ (hY.1 k).comp measurable_fst
  have hU'_meas : ∀ n : ℕ, Measurable (U' n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hY'_dep : IsGraphDependent SimpleGraph.natLineGraph Y' Q := by
    refine ⟨hY'_meas, fun v S hvS hadj ↦ ?_⟩
    have hind := hY.2 v S hvS hadj
    have hm_S : Measurable (fun ξ (u : S) ↦ Y u.1 ξ) :=
      measurable_pi_iff.mpr fun u ↦ hY.1 u.1
    have hm_S' : Measurable (fun p : Ω' ↦ fun u : S ↦ Y' u.1 p) :=
      measurable_pi_iff.mpr fun u ↦ hY'_meas u.1
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY.1 v).aemeasurable hm_S.aemeasurable] at hind
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY'_meas v).aemeasurable hm_S'.aemeasurable]
    have hL_eq : Q.map (fun p : Ω' ↦ (Y' v p, fun u : S ↦ Y' u.1 p)) =
        (envMeasure δ).map (fun ξ ↦ (Y v ξ, fun u : S ↦ Y u.1 ξ)) := by
      change Q.map ((fun ξ ↦ (Y v ξ, fun u : S ↦ Y u.1 ξ)) ∘ Prod.fst) = _
      rw [← Measure.map_map ((hY.1 v).prodMk hm_S) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
    have hR1 : Q.map (Y' v) = (envMeasure δ).map (Y v) := by
      change Q.map ((Y v) ∘ Prod.fst) = _
      rw [← Measure.map_map (hY.1 v) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hR2 : Q.map (fun p : Ω' ↦ fun u : S ↦ Y' u.1 p) =
        (envMeasure δ).map (fun ξ (u : S) ↦ Y u.1 ξ) := by
      change Q.map ((fun ξ (u : S) ↦ Y u.1 ξ) ∘ Prod.fst) = _
      rw [← Measure.map_map hm_S measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hL_eq, hR1, hR2]
    exact hind
  have hY'_marg : ∀ k : ℕ, Q.real {p | Y' k p = false} ≤ lssThreshold 2 (q : ℝ) := by
    intro k
    have hpre : {p : Ω' | Y' k p = false} = Prod.fst ⁻¹' {ξ | Y k ξ = false} := rfl
    have hm_f : MeasurableSet {ξ | Y k ξ = false} :=
      (measurableSet_singleton false).preimage (hY.1 k)
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst hm_f, Measure.map_fst_prod,
      measure_univ, one_smul, ← measureReal_def]
    exact hmarg k
  have hU'_indep : iIndepFun U' Q := by
    have hi : iIndepFun (fun n (x : ℕ → unitInterval) ↦ x n) uniformAuxMeasure := by
      rw [uniformAuxMeasure_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ volume
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S f hf
    have hpre : ∀ i ∈ S, U' i ⁻¹' f i = Prod.snd ⁻¹' ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      fun _ _ ↦ rfl
    simp_rw [Set.iInter₂_congr hpre]
    rw [← Set.preimage_iInter₂]
    have hm_i : ∀ i ∈ S, MeasurableSet ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      fun i hi_mem ↦ (hf i hi_mem).preimage (measurable_pi_apply i)
    have hm_int : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      MeasurableSet.biInter S.countable_toSet hm_i
    rw [← Measure.map_apply measurable_snd hm_int, Measure.map_snd_prod, measure_univ, one_smul]
    trans ∏ i ∈ S, uniformAuxMeasure ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i)
    · exact hi S hf
    · refine Finset.prod_congr rfl fun i hi_mem ↦ ?_
      change uniformAuxMeasure ((fun x ↦ x i) ⁻¹' f i) =
        Q (Prod.snd ⁻¹' ((fun x ↦ x i) ⁻¹' f i))
      rw [← Measure.map_apply measurable_snd (hm_i i hi_mem), Measure.map_snd_prod,
        measure_univ, one_smul]
  have hU'_law : ∀ n : ℕ, Q.map (U' n) = volume := by
    intro n
    have hcomp : U' n = (fun x : ℕ → unitInterval ↦ x n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, uniformAuxMeasure_def, Measure.infinitePi_map_eval]
  have hU'_ext : Indep (⨆ k : ℕ, MeasurableSpace.comap (Y' k) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U' n) inferInstance) Q := by
    have hind_fun : IndepFun (Prod.fst : Ω' → EnvConfig) (Prod.snd : Ω' → ℕ → unitInterval) Q :=
      indepFun_prod measurable_id measurable_id
    refine indep_of_indep_of_le hind_fun ?_ ?_
    · refine iSup_le fun k ↦ ?_
      change MeasurableSpace.comap ((Y k) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hY.1 k).comap_le
    · refine iSup_le fun n ↦ ?_
      change MeasurableSpace.comap ((fun x : ℕ → unitInterval ↦ x n) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply n).comap_le
  obtain ⟨ψ, hψ_meas, _, hψ_le, hψ_map⟩ :=
    exists_bernoulliHomMeasure_le_of_graphDependent Q SimpleGraph.natLineGraph 2
      neighborSet_natLineGraph_finite_and_ncard_le_two hY'_dep q hq_lt hY'_marg
      hU'_meas hU'_indep hU'_law hU'_ext
  exact ⟨fun p k ↦ ψ k p, measurable_pi_iff.mpr hψ_meas, fun p k ↦ hψ_le k p, hψ_map⟩

end SlabSelectionLSS

/-! ### Section 3: Geometric Run Lengths, Infinite Ones, and Second Domination -/

section GeometricRunsAndSecondDomination

private lemma measurable_nat_sInf {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hP : ∀ k : ℕ, MeasurableSet {ω | P ω k}) :
    Measurable (fun ω ↦ sInf {k : ℕ | P ω k}) := by
  intro s _
  have heq_pre : (fun ω ↦ sInf {k : ℕ | P ω k}) ⁻¹' s =
      ⋃ m ∈ s, {ω | sInf {k : ℕ | P ω k} = m} := by ext ω; simp
  rw [heq_pre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ ?_
  cases m with
  | zero =>
    have h0 : {ω | sInf {k : ℕ | P ω k} = 0} =
        {ω | P ω 0} ∪ ⋂ k : ℕ, {ω | P ω k}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
      refine ⟨fun hs ↦ ?_, fun h ↦ ?_⟩
      · rcases Set.eq_empty_or_nonempty {k : ℕ | P ω k} with hemp | hne
        · right; intro k hk
          have : k ∈ (∅ : Set ℕ) := hemp ▸ hk
          exact this
        · left
          have hmem := Nat.sInf_mem hne
          rwa [hs] at hmem
      · rcases h with hp0 | hall
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le hp0)
        · have hemp : {k : ℕ | P ω k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hall
          rw [hemp, Nat.sInf_empty]
    rw [h0]
    exact (hP 0).union (MeasurableSet.iInter fun k ↦ (hP k).compl)
  | succ m =>
    have hm1 : {ω | sInf {k : ℕ | P ω k} = m + 1} =
        {ω | P ω (m + 1)} ∩ ⋂ j ∈ Finset.range (m + 1), {ω | P ω j}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Set.mem_compl_iff]
      refine ⟨fun hs ↦ ?_, fun ⟨hm, hlt⟩ ↦ ?_⟩
      · have hne : {k : ℕ | P ω k}.Nonempty := by
          rcases Set.eq_empty_or_nonempty {k : ℕ | P ω k} with hemp | hne
          · rw [hemp, Nat.sInf_empty] at hs; omega
          · exact hne
        have hmem : P ω (m + 1) := hs ▸ Nat.sInf_mem hne
        refine ⟨hmem, fun j hj hPj ↦ ?_⟩
        have hle := Nat.sInf_le (s := {k : ℕ | P ω k}) hPj
        omega
      · have hne : {k : ℕ | P ω k}.Nonempty := ⟨m + 1, hm⟩
        have hle : sInf {k : ℕ | P ω k} ≤ m + 1 := Nat.sInf_le (s := {k : ℕ | P ω k}) hm
        have hmem : P ω (sInf {k : ℕ | P ω k}) := Nat.sInf_mem hne
        by_contra hneq
        exact hlt (sInf {k : ℕ | P ω k}) (by omega) hmem
    rw [hm1]
    exact (hP (m + 1)).inter ((Finset.range (m + 1)).measurableSet_biInter fun j _ ↦ (hP j).compl)

/-- Measurability of the $n$-th retained slab index `X ↦ retainedSlab X n`. -/
theorem measurable_retainedSlab (n : ℕ) : Measurable (fun X : ℕ → Bool ↦ retainedSlab X n) := by
  induction n with
  | zero =>
    have heq : (fun X : ℕ → Bool ↦ retainedSlab X 0) =
        fun X ↦ sInf {k : ℕ | X k = true} := by ext X; exact retainedSlab_zero X
    rw [heq]
    exact measurable_nat_sInf fun k ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply k)
  | succ n ih =>
    have heq : (fun X : ℕ → Bool ↦ retainedSlab X (n + 1)) =
        fun X ↦ sInf {k : ℕ | retainedSlab X n < k ∧ X k = true} := by
      ext X; exact retainedSlab_succ X n
    rw [heq]
    exact measurable_nat_sInf fun k ↦
      ((MeasurableSet.of_discrete (s := Set.Iio k)).preimage ih).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply k))

/-- Measurability of the $n$-th discarded-slab run length `X ↦ discardedRun X n`. -/
theorem measurable_discardedRun_coord (n : ℕ) :
    Measurable (fun X : ℕ → Bool ↦ discardedRun X n) := by
  cases n with
  | zero =>
    have heq : (fun X : ℕ → Bool ↦ discardedRun X 0) = fun X ↦ retainedSlab X 0 := by
      ext X; exact discardedRun_zero X
    rw [heq]; exact measurable_retainedSlab 0
  | succ n =>
    have heq : (fun X : ℕ → Bool ↦ discardedRun X (n + 1)) =
        (fun q : ℕ × ℕ ↦ q.1 - q.2 - 1) ∘
          fun X ↦ (retainedSlab X (n + 1), retainedSlab X n) := by
      ext X; exact discardedRun_succ X n
    rw [heq]
    exact (measurable_of_countable _).comp
      ((measurable_retainedSlab (n + 1)).prodMk (measurable_retainedSlab n))

/-- Product measurability of `discardedRun : (ℕ → Bool) → (ℕ → ℕ)`. -/
theorem measurable_discardedRun : Measurable (fun X : ℕ → Bool ↦ discardedRun X) := by
  exact measurable_pi_iff.mpr measurable_discardedRun_coord

private lemma infinite_true_iff_forall_exists_ge (X : ℕ → Bool) :
    {k : ℕ | X k = true}.Infinite ↔ ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ X k = true := by
  refine ⟨fun hinf m ↦ ?_, fun hall hfin ↦ ?_⟩
  · obtain ⟨k, hk, hgt⟩ := hinf.exists_gt m
    exact ⟨k, hgt.le, hk⟩
  · let M : ℕ := hfin.toFinset.sup id + 1
    obtain ⟨k, hkM, hkt⟩ := hall M
    have hle : k ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hkt)
    omega

/-- Measurability of `{X : ℕ → Bool | {k : ℕ | X k = true}.Infinite}`. -/
theorem measurableSet_infinite_true :
    MeasurableSet {X : ℕ → Bool | {k : ℕ | X k = true}.Infinite} := by
  have heq : {X : ℕ → Bool | {k : ℕ | X k = true}.Infinite} =
      ⋂ m : ℕ, ⋃ k : ℕ, ⋃ (_ : m ≤ k), {X | X k = true} := by
    ext X
    simp [infinite_true_iff_forall_exists_ge]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ (measurableSet_singleton true).preimage (measurable_pi_apply k)

/-- Under `bernoulliHomMeasure ℕ q` with $q > 0$, almost every sequence $X$ has infinitely many
`true` entries. -/
theorem bernoulliHomMeasure_ae_infinite_true {q : unitInterval} (hq : 0 < (q : ℝ)) :
    ∀ᵐ X ∂bernoulliHomMeasure ℕ q, {k : ℕ | X k = true}.Infinite := by
  rw [ae_iff]
  have hcompl : {X : ℕ → Bool | ¬ {k : ℕ | X k = true}.Infinite} =
      ⋃ m : ℕ, {X | ∀ k : ℕ, m ≤ k → X k = false} := by
    ext X
    simp [infinite_true_iff_forall_exists_ge]
  rw [hcompl, measure_iUnion_null_iff]
  intro m
  refine (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp ?_
  refine le_antisymm ?_ measureReal_nonneg
  have hbound : ∀ N : ℕ,
      (bernoulliHomMeasure ℕ q).real {X | ∀ k : ℕ, m ≤ k → X k = false} ≤
        (1 - (q : ℝ)) ^ N := by
    intro N
    let S : Finset ℕ := Finset.Ico m (m + N)
    have hsub : {X : ℕ → Bool | ∀ k : ℕ, m ≤ k → X k = false} ⊆
        Set.pi (S : Set ℕ) (fun _ ↦ ({false} : Set Bool)) := by
      intro X hX k hk
      have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
      exact hX k hkm
    have hle := measureReal_mono hsub (measure_ne_top (bernoulliHomMeasure ℕ q) _)
    refine hle.trans_eq ?_
    rw [bernoulliHomMeasure_def, measureReal_def, bernoulliProdMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_const]
    have hcard : S.card = N := by simp [S]
    have hsing : bernoulliMeasure true false q {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem q MeasurableSet.of_discrete
        (by simp) (Set.mem_singleton false),
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [hcard, hsing, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr q.2.2)]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr q.2.2) (by linarith)) hbound

private def runPrefixLen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => runPrefixLen a n + a n + 1

private def runCyl (a : ℕ → ℕ) : ℕ → Set (ℕ → Bool)
  | 0 => Set.univ
  | n + 1 =>
    runCyl a n ∩
      {X | (∀ k, runPrefixLen a n ≤ k → k < runPrefixLen a n + a n → X k = false) ∧
        X (runPrefixLen a n + a n) = true}

private lemma retainedSlab_and_discardedRun_of_mem_runCyl (a : ℕ → ℕ) :
    ∀ (m : ℕ) {X : ℕ → Bool}, X ∈ runCyl a m →
      ∀ j < m, retainedSlab X j = runPrefixLen a j + a j ∧ discardedRun X j = a j
  | 0, _, _, j, hj => by omega
  | m + 1, X, ⟨hprev, hfalse, htrue⟩, j, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact retainedSlab_and_discardedRun_of_mem_runCyl a m hprev j hlt
    · cases j with
      | zero =>
        dsimp [runPrefixLen] at hfalse htrue ⊢
        rw [zero_add] at hfalse htrue ⊢
        have hret0 : retainedSlab X 0 = a 0 := by
          rw [retainedSlab_zero]
          have hle : sInf {k : ℕ | X k = true} ≤ a 0 :=
            Nat.sInf_le (s := {k : ℕ | X k = true}) htrue
          have hmem : X (sInf {k : ℕ | X k = true}) = true :=
            Nat.sInf_mem (s := {k : ℕ | X k = true}) ⟨a 0, htrue⟩
          by_contra hne
          have hlt0 : sInf {k : ℕ | X k = true} < a 0 := by omega
          have hf := hfalse (sInf {k : ℕ | X k = true}) (Nat.zero_le _) hlt0
          rw [hf] at hmem; exact Bool.false_ne_true hmem
        exact ⟨hret0, by rw [discardedRun_zero]; exact hret0⟩
      | succ m' =>
        obtain ⟨hret_m, _⟩ :=
          retainedSlab_and_discardedRun_of_mem_runCyl a (m' + 1) hprev m' (Nat.lt_succ_self m')
        have hpref_eq : runPrefixLen a (m' + 1) = retainedSlab X m' + 1 := by
          dsimp [runPrefixLen]; omega
        have hgt : retainedSlab X m' < runPrefixLen a (m' + 1) + a (m' + 1) := by omega
        have hret_succ : retainedSlab X (m' + 1) = runPrefixLen a (m' + 1) + a (m' + 1) := by
          rw [retainedSlab_succ]
          have hmem_target : runPrefixLen a (m' + 1) + a (m' + 1) ∈
              {k : ℕ | retainedSlab X m' < k ∧ X k = true} := ⟨hgt, htrue⟩
          have hle : sInf {k : ℕ | retainedSlab X m' < k ∧ X k = true} ≤
              runPrefixLen a (m' + 1) + a (m' + 1) := Nat.sInf_le hmem_target
          obtain ⟨hgt_s, htrue_s⟩ := Nat.sInf_mem ⟨_, hmem_target⟩
          by_contra hne
          have hf := hfalse (sInf {k : ℕ | retainedSlab X m' < k ∧ X k = true})
            (by omega) (by omega)
          rw [hf] at htrue_s; exact Bool.false_ne_true htrue_s
        exact ⟨hret_succ, by
          rw [discardedRun_succ, hret_succ, hret_m]; dsimp [runPrefixLen]; omega⟩

private lemma mem_runCyl_of_discardedRun_eq {X : ℕ → Bool}
    (hX : {k : ℕ | X k = true}.Infinite) (a : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j < m, discardedRun X j = a j) →
      X ∈ runCyl a m ∧ ∀ j < m, retainedSlab X j = runPrefixLen a j + a j
  | 0, _ => ⟨trivial, fun _ hj ↦ by omega⟩
  | m + 1, hall => by
    obtain ⟨hprev_cyl, hprev_ret⟩ :=
      mem_runCyl_of_discardedRun_eq hX a m fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
    have hm_eq : discardedRun X m = a m := hall m (Nat.lt_succ_self m)
    have hret_m : retainedSlab X m = runPrefixLen a m + a m := by
      cases m with
      | zero =>
        dsimp [runPrefixLen]; rw [zero_add, ← discardedRun_zero, hm_eq]
      | succ m' =>
        have hprev_m' := hprev_ret m' (Nat.lt_succ_self m')
        have hstep := retainedSlab_succ_eq_add_discardedRun hX m'
        rw [hstep, hprev_m', hm_eq]; dsimp [runPrefixLen]; omega
    refine ⟨⟨hprev_cyl, ⟨fun k hk1 hk2 ↦ ?_, ?_⟩⟩, fun j hj ↦ ?_⟩
    · cases m with
      | zero =>
        dsimp [runPrefixLen] at hk2
        exact retainedSlab_zero_false_of_lt (by omega)
      | succ m' =>
        have hprev_m' := hprev_ret m' (Nat.lt_succ_self m')
        have hpref_eq : runPrefixLen a (m' + 1) = retainedSlab X m' + 1 := by
          dsimp [runPrefixLen]; omega
        exact retainedSlab_false_of_lt (n := m') (by omega) (by omega)
    · rw [← hret_m]; exact retainedSlab_eq_true hX m
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev_ret j hlt
      · exact hret_m

private def runPattern (a : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | m + 1, k =>
    if k < runPrefixLen a m then runPattern a m k
    else if k < runPrefixLen a m + a m then false
    else true

private lemma runCyl_eq_pi (a : ℕ → ℕ) (m : ℕ) :
    runCyl a m =
      Set.pi (Finset.range (runPrefixLen a m) : Set ℕ) (fun k ↦ {runPattern a m k}) := by
  induction m with
  | zero => ext X; simp [runCyl, runPrefixLen]
  | succ m ih =>
    ext X
    simp only [runCyl, ih, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ k hk ↦ ?_, fun hall ↦ ⟨fun k hk ↦ ?_, ⟨fun k hk1 hk2 ↦ ?_, ?_⟩⟩⟩
    · dsimp [runPattern]
      split_ifs with hlt1 hlt2
      · exact h1 k hlt1
      · exact h2 k (by omega) hlt2
      · have heq_k : k = runPrefixLen a m + a m := by dsimp [runPrefixLen] at hk; omega
        rw [heq_k]; exact h3
    · have h := hall k (by dsimp [runPrefixLen]; omega)
      simpa [runPattern, hk] using h
    · have h := hall k (by dsimp [runPrefixLen]; omega)
      have hnot : ¬ k < runPrefixLen a m := by omega
      simpa [runPattern, hnot, hk2] using h
    · have h := hall (runPrefixLen a m + a m) (by dsimp [runPrefixLen]; omega)
      have hnot1 : ¬ runPrefixLen a m + a m < runPrefixLen a m := by omega
      have hnot2 : ¬ runPrefixLen a m + a m < runPrefixLen a m + a m := lt_irrefl _
      simpa [runPattern, hnot1, hnot2] using h

private lemma bernoulliHomMeasure_runCyl (q : unitInterval) (a : ℕ → ℕ) (m : ℕ) :
    bernoulliHomMeasure ℕ q (runCyl a m) =
      ∏ j ∈ Finset.range m, ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ a j) := by
  induction m with
  | zero => simp [runCyl]
  | succ m ih =>
    have hμ_m : bernoulliHomMeasure ℕ q (runCyl a m) =
        ∏ k ∈ Finset.range (runPrefixLen a m),
          bernoulliMeasure true false q {runPattern a m k} := by
      rw [runCyl_eq_pi a m, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    rw [runCyl_eq_pi a (m + 1), bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    let F₁ : Finset ℕ := Finset.range (runPrefixLen a m)
    let F₂ : Finset ℕ := Finset.Ico (runPrefixLen a m) (runPrefixLen a m + a m)
    let F₃ : Finset ℕ := {runPrefixLen a m + a m}
    have hsplit : Finset.range (runPrefixLen a (m + 1)) = (F₁ ∪ F₂) ∪ F₃ := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        F₁, F₂, F₃, runPrefixLen]
      omega
    have hd12 : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    have hd123 : Disjoint (F₁ ∪ F₂) F₃ := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_union hd123, Finset.prod_union hd12]
    have hprod1 : (∏ k ∈ F₁, bernoulliMeasure true false q {runPattern a (m + 1) k}) =
        bernoulliHomMeasure ℕ q (runCyl a m) := by
      rw [hμ_m]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk_lt : k < runPrefixLen a m := Finset.mem_range.mp hk
      simp [runPattern, hk_lt]
    have hfalse_mass : bernoulliMeasure true false q {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem q MeasurableSet.of_discrete
        (by simp) (Set.mem_singleton false),
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have htrue_mass : bernoulliMeasure true false q {true} = ENNReal.ofReal (q : ℝ) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem q MeasurableSet.of_discrete
        (Set.mem_singleton true) Bool.false_ne_true, ENNReal.ofReal_eq_coe_nnreal q.2.1]
      rfl
    have hprod2 : (∏ k ∈ F₂, bernoulliMeasure true false q {runPattern a (m + 1) k}) =
        (ENNReal.ofReal (1 - (q : ℝ))) ^ a m := by
      have heq2 : (∏ k ∈ F₂, bernoulliMeasure true false q {runPattern a (m + 1) k}) =
          ∏ _ ∈ F₂, bernoulliMeasure true false q {false} := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        have hnot1 : ¬ k < runPrefixLen a m := by omega
        simp [runPattern, hnot1, hk2]
      rw [heq2, Finset.prod_const, hfalse_mass]
      have hcard : F₂.card = a m := by simp [F₂]
      rw [hcard]
    have hprod3 : (∏ k ∈ F₃, bernoulliMeasure true false q {runPattern a (m + 1) k}) =
        ENNReal.ofReal (q : ℝ) := by
      simp only [F₃, Finset.prod_singleton]
      have hnot1 : ¬ runPrefixLen a m + a m < runPrefixLen a m := by omega
      simp [runPattern, hnot1, htrue_mass]
    rw [hprod1, ih, hprod2, hprod3, Finset.prod_range_succ, mul_assoc]
    congr 1
    rw [mul_comm, ← ENNReal.ofReal_pow (sub_nonneg.mpr q.2.2),
      ← ENNReal.ofReal_mul q.2.1]

private lemma tsum_prod_fin_ennreal :
    ∀ (m : ℕ) (f : ℕ → ℕ → ℝ≥0∞),
      (∑' w : Fin m → ℕ, ∏ i : Fin m, f i.1 (w i)) =
        ∏ j ∈ Finset.range m, ∑' k : ℕ, f j k
  | 0, _ => by simp
  | m + 1, f => by
    let e : ((Fin m → ℕ) × ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last m))
        left_inv := fun ⟨u, x⟩ ↦ by simp
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← e.tsum_eq]
    have hprod_snoc : ∀ p : (Fin m → ℕ) × ℕ,
        (∏ i : Fin (m + 1), f i.1 (e p i)) =
          (∏ i : Fin m, f i.1 (p.1 i)) * f m p.2 := by
      intro ⟨u, x⟩
      change (∏ i : Fin (m + 1), f i.1 (Fin.snoc (α := fun _ ↦ ℕ) u x i)) = _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hprod_snoc]
    rw [tsum_prod', Finset.prod_range_succ]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [tsum_prod_fin_ennreal m f]

/-- Under `bernoulliHomMeasure ℕ q` with $q > 0$, the sequence of discarded-slab run lengths
`discardedRun` has exact law `geometricDefectMeasure (1 - q)`. -/
theorem map_discardedRun_bernoulliHomMeasure {q : unitInterval} (hq : 0 < (q : ℝ)) :
    (bernoulliHomMeasure ℕ q).map discardedRun = geometricDefectMeasure (1 - (q : ℝ)) := by
  classical
  have hθ0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have hθ1 : 1 - (q : ℝ) < 1 := by linarith
  let ν : ℕ → Measure ℕ := fun _ ↦ (geometricDefectPMF (1 - (q : ℝ)) hθ0 hθ1).toMeasure
  rw [geometricDefectMeasure_eq_of_bounds hθ0 hθ1]
  have hrange : ∀ (m : ℕ) (C : ℕ → Set ℕ),
      ((bernoulliHomMeasure ℕ q).map discardedRun) (Set.pi (Finset.range m : Set ℕ) C) =
        ∏ j ∈ Finset.range m, ν j (C j) := by
    intro m C
    have hm_pi : MeasurableSet (Set.pi (Finset.range m : Set ℕ) C) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
    rw [Measure.map_apply measurable_discardedRun hm_pi]
    let InfT : Set (ℕ → Bool) := {X | {k : ℕ | X k = true}.Infinite}
    have hInfT_compl : bernoulliHomMeasure ℕ q InfTᶜ = 0 :=
      ae_iff.mp (bernoulliHomMeasure_ae_infinite_true hq)
    let Pre : Set (ℕ → Bool) := discardedRun ⁻¹' Set.pi (Finset.range m : Set ℕ) C
    have hinter_eq : bernoulliHomMeasure ℕ q Pre = bernoulliHomMeasure ℕ q (InfT ∩ Pre) := by
      have hle1 : bernoulliHomMeasure ℕ q (InfT ∩ Pre) ≤ bernoulliHomMeasure ℕ q Pre :=
        measure_mono Set.inter_subset_right
      have hsub : Pre ⊆ (InfT ∩ Pre) ∪ InfTᶜ := fun X hX ↦ by
        by_cases h : X ∈ InfT
        · exact Or.inl ⟨h, hX⟩
        · exact Or.inr h
      have hle2 : bernoulliHomMeasure ℕ q Pre ≤ bernoulliHomMeasure ℕ q (InfT ∩ Pre) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hInfT_compl, add_zero]))
      exact le_antisymm hle2 hle1
    change bernoulliHomMeasure ℕ q Pre = _
    rw [hinter_eq]
    let extW : (Fin m → ℕ) → (ℕ → ℕ) := fun w j ↦ if hj : j < m then w ⟨j, hj⟩ else 0
    let piece : (Fin m → ℕ) → Set (ℕ → Bool) := fun w ↦
      if ∀ i : Fin m, w i ∈ C i.1 then InfT ∩ runCyl (extW w) m else ∅
    have hpart : InfT ∩ Pre = ⋃ w : Fin m → ℕ, piece w := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Pre, Set.mem_preimage, Set.mem_pi,
        Finset.mem_coe, Finset.mem_range]
      refine ⟨fun ⟨hinf, hC⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · let w : Fin m → ℕ := fun i ↦ discardedRun X i.1
        refine ⟨w, ?_⟩
        have hwC : ∀ i : Fin m, w i ∈ C i.1 := fun i ↦ hC i.1 i.2
        dsimp only [piece]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hwC).elim]
        refine ⟨hinf, (mem_runCyl_of_discardedRun_eq hinf (extW w) m ?_).1⟩
        intro j hj; simp [extW, hj, w]
      · dsimp [piece] at hw
        split_ifs at hw with hwC
        · obtain ⟨hinf, hcyl⟩ := hw
          refine ⟨hinf, fun j hj ↦ ?_⟩
          have hd := (retainedSlab_and_discardedRun_of_mem_runCyl (extW w) m hcyl j hj).2
          rw [hd]; simpa [extW, hj] using hwC ⟨j, hj⟩
        · exact hw.elim
    have hdisj : Pairwise (Function.onFun Disjoint piece) := by
      intro w₁ w₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro X h1 h2
      dsimp [piece] at h1 h2
      split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
      · apply hne; ext ⟨j, hj⟩
        have hd1 := (retainedSlab_and_discardedRun_of_mem_runCyl (extW w₁) m h1.2 j hj).2
        have hd2 := (retainedSlab_and_discardedRun_of_mem_runCyl (extW w₂) m h2.2 j hj).2
        have he1 : discardedRun X j = w₁ ⟨j, hj⟩ := by simpa [extW, hj] using hd1
        have he2 : discardedRun X j = w₂ ⟨j, hj⟩ := by simpa [extW, hj] using hd2
        rw [← he1, he2]
      · exact h2
      · exact h1
      · exact h1
    have hm_piece : ∀ w : Fin m → ℕ, MeasurableSet (piece w) := by
      intro w
      dsimp [piece]
      split_ifs
      · rw [runCyl_eq_pi (extW w) m]
        exact measurableSet_infinite_true.inter
          (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete)
      · exact MeasurableSet.empty
    rw [hpart, measure_iUnion hdisj hm_piece]
    let f : ℕ → ℕ → ℝ≥0∞ := fun j k ↦
      (C j).indicator (fun k ↦ ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ k)) k
    have hterm : ∀ w : Fin m → ℕ,
        bernoulliHomMeasure ℕ q (piece w) = ∏ i : Fin m, f i.1 (w i) := by
      intro w
      dsimp [piece]
      split_ifs with hwC
      · have hnull_inter : bernoulliHomMeasure ℕ q (InfT ∩ runCyl (extW w) m) =
            bernoulliHomMeasure ℕ q (runCyl (extW w) m) := by
          refine le_antisymm (measure_mono Set.inter_subset_right) ?_
          have hsub : runCyl (extW w) m ⊆ (InfT ∩ runCyl (extW w) m) ∪ InfTᶜ := fun X hX ↦ by
            by_cases h : X ∈ InfT
            · exact Or.inl ⟨h, hX⟩
            · exact Or.inr h
          exact (measure_mono hsub).trans
            ((measure_union_le _ _).trans_eq (by rw [hInfT_compl, add_zero]))
        rw [hnull_inter, bernoulliHomMeasure_runCyl, ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [f, extW, i.2, Set.indicator_of_mem (hwC i)]
      · rw [measure_empty]
        push Not at hwC
        obtain ⟨i, hi⟩ := hwC
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])).symm
    simp_rw [hterm]
    rw [tsum_prod_fin_ennreal m f]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [ν]
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    congr 1 with k
    by_cases hk : k ∈ C j
    · simp only [f, Set.indicator_of_mem hk, geometricDefectPMF_apply]
      congr 1; ring
    · simp [f, Set.indicator_of_notMem hk]
  refine Measure.eq_infinitePi ν fun F C _ ↦ ?_
  let m : ℕ := F.sup (fun j ↦ j + 1)
  have hF_sub : F ⊆ Finset.range m := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_of_succ_le (Finset.le_sup (f := fun i ↦ i + 1) hj))
  let C' : ℕ → Set ℕ := fun j ↦ if j ∈ F then C j else Set.univ
  have hpi_eq : Set.pi (F : Set ℕ) C = Set.pi (Finset.range m : Set ℕ) C' := by
    ext κ
    simp only [Set.mem_pi, Finset.mem_coe]
    refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · dsimp [C']; split_ifs with hjF
      · exact h j hjF
      · trivial
    · have := h j (hF_sub hj)
      simpa [C', hj] using this
  rw [hpi_eq, hrange m C']
  rw [← Finset.prod_subset hF_sub (fun j _ hjF ↦ by simp [C', hjF, ν])]
  exact Finset.prod_congr rfl fun j hjF ↦ by simp [C', hjF]

/-- Under `geometricDefectMeasure θ` with $0 \le \theta < 1$ and $1 \le J$, coordinatewise floor
division $\zeta \mapsto (n \mapsto \zeta_n / J)$ has exact law `geometricDefectMeasure (θ ^ J)`. -/
theorem map_div_geometricDefectMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {J : ℕ}
    (hJ : 1 ≤ J) :
    (geometricDefectMeasure θ).map (fun ζ n ↦ ζ n / J) = geometricDefectMeasure (θ ^ J) := by
  have hθJ0 : 0 ≤ θ ^ J := pow_nonneg hθ0 J
  have hθJ1 : θ ^ J < 1 := pow_lt_one₀ hθ0 hθ1 (by omega)
  rw [geometricDefectMeasure_eq_of_bounds hθ0 hθ1,
    geometricDefectMeasure_eq_of_bounds hθJ0 hθJ1,
    Measure.infinitePi_map_pi _ (f := fun (_ : ℕ) (m : ℕ) ↦ m / J)
      (fun _ ↦ measurable_of_countable _)]
  congr 1; funext _
  have hcoord : ∀ k : ℕ,
      ((geometricDefectPMF θ hθ0 hθ1).toMeasure.map (· / J)) {k} =
        (geometricDefectPMF (θ ^ J) hθJ0 hθJ1).toMeasure {k} := by
    intro k
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
      geometricDefectPMF_toMeasure_singleton]
    have hpre : (· / J) ⁻¹' ({k} : Set ℕ) = (Finset.Ico (J * k) (J * (k + 1)) : Set ℕ) := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_Ico]
      have hJ_pos : 0 < J := by omega
      refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
      · subst h
        exact ⟨Nat.mul_div_le m J, by
          rw [mul_comm J (m / J + 1), ← Nat.div_lt_iff_lt_mul hJ_pos]; omega⟩
      · have h1 : k ≤ m / J := (Nat.le_div_iff_mul_le hJ_pos).mpr (by rwa [mul_comm])
        have h2 : m / J < k + 1 := (Nat.div_lt_iff_lt_mul hJ_pos).mpr (by rwa [mul_comm])
        omega
    have hpart : (Finset.Ico (J * k) (J * (k + 1)) : Set ℕ) =
        ⋃ r ∈ Finset.range J, ({J * k + r} : Set ℕ) := by
      ext m
      simp only [Finset.mem_coe, Finset.mem_Ico, Set.mem_iUnion, Finset.mem_range,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨m - J * k, by ring_nf at hhi ⊢; omega, by omega⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩
      exact ⟨by omega, by ring_nf; omega⟩
    have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint (fun r ↦ ({J * k + r} : Set ℕ)) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_singleton]
      omega
    rw [hpre, hpart, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [geometricDefectPMF_toMeasure_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
      mul_nonneg (sub_nonneg.mpr hθ1.le) (pow_nonneg hθ0 _)]
    congr 1
    have hsum_eq : (∑ r ∈ Finset.range J, (1 - θ) * θ ^ (J * k + r)) =
        (θ ^ J) ^ k * ((∑ r ∈ Finset.range J, θ ^ r) * (1 - θ)) := by
      calc
        (∑ r ∈ Finset.range J, (1 - θ) * θ ^ (J * k + r))
          = ∑ r ∈ Finset.range J, (θ ^ J) ^ k * (θ ^ r * (1 - θ)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [pow_add, pow_mul]; ring
        _ = (θ ^ J) ^ k * ∑ r ∈ Finset.range J, θ ^ r * (1 - θ) := by
              rw [← Finset.mul_sum]
        _ = (θ ^ J) ^ k * ((∑ r ∈ Finset.range J, θ ^ r) * (1 - θ)) := by
              rw [← Finset.sum_mul]
    have hgeom : ∀ n : ℕ, (∑ r ∈ Finset.range n, θ ^ r) * (1 - θ) = 1 - θ ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    rw [hsum_eq, hgeom J, mul_comm]
  ext s _
  have hs_union : s = ⋃ k ∈ s, ({k} : Set ℕ) := by ext k; simp
  have hs_disj : s.PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hs_union, measure_biUnion (Set.to_countable s) hs_disj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion (Set.to_countable s) hs_disj (fun _ _ ↦ measurableSet_singleton _)]
  exact tsum_congr fun k ↦ hcoord k.1

/-- Second domination: for $p \in [0, 1]$, $0 \le \theta < 1$, and $1 \le J$, the annealed
infinite-ray probability under `geometricDefectMeasure θ` is bounded above by the annealed
infinite-ray probability in the $J$-scaled environment $n \mapsto J \kappa_n$ under
`geometricDefectMeasure (θ ^ J)`. -/
theorem integral_quenchedDefectBondMeasure_le_scaled (p : unitInterval)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {J : ℕ} (hJ : 1 ≤ J) :
    ∫ ζ, (quenchedDefectBondMeasure p ζ).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite} ∂geometricDefectMeasure θ ≤
      ∫ κ, (quenchedDefectBondMeasure p (fun n ↦ J * κ n)).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite} ∂geometricDefectMeasure (θ ^ J) := by
  let R : Set (EvenLatticeSite × Bool → Bool) :=
    {ω | HasInfiniteOrientedBondRay ω originEvenSite}
  let g : (ℕ → ℕ) → ℝ := fun ζ ↦ (quenchedDefectBondMeasure p ζ).real R
  have hg_meas : Measurable g := measurable_quenchedDefectBondMeasure_real_ray p originEvenSite
  let divJ : (ℕ → ℕ) → (ℕ → ℕ) := fun ζ n ↦ ζ n / J
  let mulJ : (ℕ → ℕ) → (ℕ → ℕ) := fun κ n ↦ J * κ n
  have hdiv_meas : Measurable divJ :=
    Measurable.of_eval fun n ↦
      (measurable_of_countable fun m : ℕ ↦ m / J).comp (measurable_pi_apply n)
  have hmul_meas : Measurable mulJ :=
    Measurable.of_eval fun n ↦
      (measurable_of_countable fun m : ℕ ↦ J * m).comp (measurable_pi_apply n)
  have hg_bdd : ∀ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ → Integrable g μ := by
    intro μ _
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ R) (measure_ne_top _ _)).trans_eq probReal_univ
  have hpt : ∀ ζ : ℕ → ℕ, g ζ ≤ g (mulJ (divJ ζ)) := by
    intro ζ
    dsimp [g]
    rw [quenchedDefectBondMeasure_def, quenchedDefectBondMeasure_def]
    refine bernoulliProdMeasure_real_mono_of_isUpperSet (fun e ↦ ?_)
      (isUpperSet_hasInfiniteOrientedBondRay originEvenSite)
      (measurableSet_hasInfiniteOrientedBondRay originEvenSite)
    change (p : ℝ) ^ (1 + ζ e.1.1.2) ≤ (p : ℝ) ^ (1 + J * (ζ e.1.1.2 / J))
    exact pow_le_pow_of_le_one p.2.1 p.2.2 (Nat.add_le_add_left (Nat.mul_div_le _ J) 1)
  have hint_mono : ∫ ζ, g ζ ∂geometricDefectMeasure θ ≤
      ∫ ζ, g (mulJ (divJ ζ)) ∂geometricDefectMeasure θ :=
    integral_mono (hg_bdd _ inferInstance)
      ((hg_bdd _ inferInstance).comp_measurable (hmul_meas.comp hdiv_meas)) hpt
  have hmap_int : ∫ κ, g (mulJ κ) ∂geometricDefectMeasure (θ ^ J) =
      ∫ ζ, g (mulJ (divJ ζ)) ∂geometricDefectMeasure θ := by
    rw [← map_div_geometricDefectMeasure hθ0 hθ1 hJ]
    exact integral_map (φ := divJ) hdiv_meas.aemeasurable
      (f := fun κ ↦ g (mulJ κ)) (hg_meas.comp hmul_meas).aestronglyMeasurable
  exact hint_mono.trans_eq hmap_int.symm

end GeometricRunsAndSecondDomination

/-! ### Section 4: Joint Measurability of `HasInfiniteRenormOpenPath` and Fubini Bridge -/

section RenormMeasurabilityAndFubini

private lemma measurable_floorBottomHeight (L : ℕ) (n : ℕ) :
    Measurable (fun X : ℕ → Bool ↦ floorBottomHeight L X n) := by
  cases n with
  | zero =>
    have heq : (fun X : ℕ → Bool ↦ floorBottomHeight L X 0) = fun _ ↦ 0 := by ext X; simp
    rw [heq]; exact measurable_const
  | succ n =>
    have heq : (fun X : ℕ → Bool ↦ floorBottomHeight L X (n + 1)) =
        (fun m : ℕ ↦ (m + 1) * slabHeight L) ∘ fun X ↦ retainedSlab X n := by
      ext X; exact floorBottomHeight_succ L X n
    rw [heq]; exact (measurable_of_countable _).comp (measurable_retainedSlab n)

/-- Joint product measurability of `{(X, η) | η ∈ renormVertexOpen β L w X v}`. -/
theorem measurableSet_renormVertexOpen_prod (β : ℝ) (L : ℕ) (w : ℤ) (v : EvenLatticeSite) :
    MeasurableSet {q : (ℕ → Bool) × (EvenLatticeSite → Bool) |
      q.2 ∈ renormVertexOpen β L w q.1 v} := by
  let ev : ℕ × ℕ → Set (EvenLatticeSite → Bool) := fun p ↦
    if p.1 = 0 then Set.univ
    else ladderEvent L w p.1
      (((v.1.1 * colSpacing β : ℤ) : ℝ) - (3 : ℝ) / 2 * (w : ℝ), (p.2 : ℝ))
  have heq : {q : (ℕ → Bool) × (EvenLatticeSite → Bool) |
      q.2 ∈ renormVertexOpen β L w q.1 v} =
      ⋃ p : ℕ × ℕ,
        {X : ℕ → Bool | discardedRun X v.1.2 = p.1 ∧ floorBottomHeight L X v.1.2 = p.2} ×ˢ
          ev p := by
    ext ⟨X, η⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, renormVertexOpen_def,
      vertexBottomMid_fst, vertexBottomMid_snd]
    refine ⟨fun h ↦ ⟨(discardedRun X v.1.2, floorBottomHeight L X v.1.2), ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · simpa [ev, Int.cast_mul] using h
    · rintro ⟨⟨k, h⟩, ⟨rfl, rfl⟩, hmem⟩
      simpa [ev, Int.cast_mul] using hmem
  rw [heq]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.prod ?_ ?_
  · exact ((measurableSet_singleton p.1).preimage (measurable_discardedRun_coord v.1.2)).inter
      ((measurableSet_singleton p.2).preimage (measurable_floorBottomHeight L v.1.2))
  · dsimp [ev]
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_ladderEvent L w p.1 _

/-- Joint product measurability of `{(X, η) | η ∈ renormEdgeOpen β L X v d}`. -/
theorem measurableSet_renormEdgeOpen_prod (β : ℝ) (L : ℕ) (v : EvenLatticeSite) (d : Bool) :
    MeasurableSet {q : (ℕ → Bool) × (EvenLatticeSite → Bool) |
      q.2 ∈ renormEdgeOpen β L q.1 v d} := by
  let zAt : ℕ → ℝ × ℝ := fun m ↦
    (((v.1.1 * colSpacing β : ℤ) : ℝ), ((m * slabHeight L : ℕ) : ℝ))
  let ev : ℕ → Set (EvenLatticeSite → Bool) := fun m ↦
    vertCrossEvent (transportBox β L d (zAt m)) ∩
      vertCrossEvent (truncTransportBox β L (!d) (zAt m))
  have heq : {q : (ℕ → Bool) × (EvenLatticeSite → Bool) | q.2 ∈ renormEdgeOpen β L q.1 v d} =
      ⋃ m : ℕ, {X : ℕ → Bool | retainedSlab X v.1.2 = m} ×ˢ ev m := by
    ext ⟨X, η⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, renormEdgeOpen_def,
      vertexTransportBox_def, vertexTruncTransportBox_def, vertexTopMid_def, floorTopHeight_def]
    exact ⟨fun h ↦ ⟨retainedSlab X v.1.2, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.prod
    ((measurableSet_singleton m).preimage (measurable_retainedSlab v.1.2)) ?_
  dsimp [ev]
  refine MeasurableSet.inter ?_ ?_
  · cases d
    · rw [transportBox_false, transportBoxNeg_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
    · rw [transportBox_true, transportBoxPos_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
  · cases d
    · rw [Bool.not_false, truncTransportBox_true, truncTransportBoxPos_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
    · rw [Bool.not_true, truncTransportBox_false, truncTransportBoxNeg_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _

/-- Joint product measurability of `{(X, η) | HasInfiniteRenormOpenPath β L w X η v₀}` on
`(ℕ → Bool) × (EvenLatticeSite → Bool)`. -/
theorem measurableSet_hasInfiniteRenormOpenPath_prod (β : ℝ) (L : ℕ) (w : ℤ)
    (v₀ : EvenLatticeSite) :
    MeasurableSet {q : (ℕ → Bool) × (EvenLatticeSite → Bool) |
      HasInfiniteRenormOpenPath β L w q.1 q.2 v₀} := by
  classical
  let toBond : (ℕ → Bool) × (EvenLatticeSite → Bool) → (EvenLatticeSite × Bool → Bool) :=
    fun q e ↦ decide (q.2 ∈ renormVertexOpen β L w q.1 e.1 ∧ q.2 ∈ renormEdgeOpen β L q.1 e.1 e.2)
  have hm_toBond : Measurable toBond := by
    refine Measurable.of_eval fun e ↦ ?_
    intro s _
    have htrue : MeasurableSet {q | toBond q e = true} := by
      have heq : {q : (ℕ → Bool) × (EvenLatticeSite → Bool) | toBond q e = true} =
          {q | q.2 ∈ renormVertexOpen β L w q.1 e.1} ∩
            {q | q.2 ∈ renormEdgeOpen β L q.1 e.1 e.2} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, toBond, decide_eq_true_iff]
      rw [heq]
      exact (measurableSet_renormVertexOpen_prod β L w e.1).inter
        (measurableSet_renormEdgeOpen_prod β L e.1 e.2)
    have heq : (fun q ↦ toBond q e) ⁻¹' s = ⋃ b ∈ s, {q | toBond q e = b} := by ext q; simp
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
    cases b
    · convert htrue.compl using 1
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Bool.not_eq_true]
    · exact htrue
  have hpre : {q : (ℕ → Bool) × (EvenLatticeSite → Bool) |
      HasInfiniteRenormOpenPath β L w q.1 q.2 v₀} =
      toBond ⁻¹' {ω | HasInfiniteOrientedBondRay ω v₀} := by
    ext ⟨X, η⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hasInfiniteRenormOpenPath_def,
      hasInfiniteOrientedBondRay_def, toBond, decide_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, h0, hv, he⟩
      refine ⟨γ, h0, fun n ↦ ?_⟩
      obtain ⟨d, hd, hmem⟩ := he n
      exact ⟨d, hd, hv n, hmem⟩
    · rintro ⟨γ, h0, hall⟩
      exact ⟨γ, h0, fun n ↦ let ⟨_, _, hv, _⟩ := hall n; hv,
        fun n ↦ let ⟨d, hd, _, he⟩ := hall n; ⟨d, hd, he⟩⟩
  rw [hpre]
  exact (measurableSet_hasInfiniteOrientedBondRay v₀).preimage hm_toBond

private lemma map_reassoc_couplingMeasure (δ : unitInterval) :
    (couplingMeasure δ).map (fun ω : CouplingSpace ↦ ((ω.1, ω.2.2), ω.2.1)) =
      ((envMeasure δ).prod uniformAuxMeasure).prod uniformSiteMeasure := by
  let reassoc : CouplingSpace → (EnvConfig × (ℕ → unitInterval)) ×
      (EvenLatticeSite → unitInterval) := fun ω ↦ ((ω.1, ω.2.2), ω.2.1)
  have hm_reassoc : Measurable reassoc :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hm_reassoc (hs.prod ht), couplingMeasure_def,
    Measure.prod_apply ((hs.prod ht).preimage hm_reassoc)]
  have hsec : ∀ ξ : EnvConfig,
      (uniformSiteMeasure.prod uniformAuxMeasure) (Prod.mk ξ ⁻¹' (reassoc ⁻¹' (s ×ˢ t))) =
        uniformSiteMeasure t * uniformAuxMeasure (Prod.mk ξ ⁻¹' s) := by
    intro ξ
    have hrect : Prod.mk ξ ⁻¹' (reassoc ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk ξ ⁻¹' s) := by
      ext ⟨U, V⟩
      simp [reassoc, Set.mem_prod, and_comm]
    rw [hrect, Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs, mul_comm]

/-- Fubini disintegration of `couplingMeasure δ` for the renormalized percolation event
`HasInfiniteRenormOpenPath` when the slab-selection process $X$ is measurable on
`EnvConfig × (ℕ → unitInterval)` (hence independent of the site uniforms `ω.2.1`). -/
theorem couplingMeasure_real_hasInfiniteRenormOpenPath_eq_integral
    (pG δ : unitInterval) (β : ℝ) (L : ℕ) (w : ℤ)
    {X : EnvConfig × (ℕ → unitInterval) → (ℕ → Bool)} (hX_meas : Measurable X) :
    (couplingMeasure δ).real
        {ω | HasInfiniteRenormOpenPath β L w (X (ω.1, ω.2.2))
          (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) originEvenSite} =
      ∫ p, (quenchedMeasure pG orientedSiteCritUnit p.1).real
        {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}
        ∂((envMeasure δ).prod uniformAuxMeasure) := by
  let P_aux := (envMeasure δ).prod uniformAuxMeasure
  let reassoc : CouplingSpace → (EnvConfig × (ℕ → unitInterval)) ×
      (EvenLatticeSite → unitInterval) := fun ω ↦ ((ω.1, ω.2.2), ω.2.1)
  have hm_reassoc : Measurable reassoc :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  let S_renorm : Set ((ℕ → Bool) × (EvenLatticeSite → Bool)) :=
    {q | HasInfiniteRenormOpenPath β L w q.1 q.2 originEvenSite}
  have hS_meas : MeasurableSet S_renorm :=
    measurableSet_hasInfiniteRenormOpenPath_prod β L w originEvenSite
  let Φ : (EnvConfig × (ℕ → unitInterval)) × (EvenLatticeSite → unitInterval) →
      (ℕ → Bool) × (EvenLatticeSite → Bool) :=
    fun r ↦ (X r.1, coupledConfig pG orientedSiteCritUnit r.1.1 r.2)
  have hΦ_meas : Measurable Φ :=
    (hX_meas.comp measurable_fst).prodMk
      ((measurable_coupledConfig_uncurry pG orientedSiteCritUnit).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let E_prod := Φ ⁻¹' S_renorm
  have hE_meas : MeasurableSet E_prod := hS_meas.preimage hΦ_meas
  have hev_eq : {ω : CouplingSpace | HasInfiniteRenormOpenPath β L w (X (ω.1, ω.2.2))
      (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) originEvenSite} =
      reassoc ⁻¹' E_prod := rfl
  have hsec_eq : ∀ p : EnvConfig × (ℕ → unitInterval),
      uniformSiteMeasure (Prod.mk p ⁻¹' E_prod) =
        quenchedMeasure pG orientedSiteCritUnit p.1
          {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite} := by
    intro p
    let Ep : Set (EvenLatticeSite → Bool) := Prod.mk (X p) ⁻¹' S_renorm
    have hEp_meas : MeasurableSet Ep := hS_meas.preimage (measurable_const.prodMk measurable_id)
    have hpre_p : Prod.mk p ⁻¹' E_prod = coupledConfig pG orientedSiteCritUnit p.1 ⁻¹' Ep := rfl
    rw [hpre_p, ← Measure.map_apply (measurable_coupledConfig _ _ p.1) hEp_meas,
      map_coupledConfig_uniformSiteMeasure]
    rfl
  have hlint : couplingMeasure δ (reassoc ⁻¹' E_prod) =
      ∫⁻ p, quenchedMeasure pG orientedSiteCritUnit p.1
        {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite} ∂P_aux := by
    rw [← Measure.map_apply hm_reassoc hE_meas, map_reassoc_couplingMeasure δ,
      Measure.prod_apply hE_meas]
    exact lintegral_congr hsec_eq
  have hm_fn : Measurable (fun p : EnvConfig × (ℕ → unitInterval) ↦
      quenchedMeasure pG orientedSiteCritUnit p.1
        {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}) := by
    have hfn_eq : (fun p : EnvConfig × (ℕ → unitInterval) ↦
        quenchedMeasure pG orientedSiteCritUnit p.1
          {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}) =
        fun p ↦ uniformSiteMeasure (Prod.mk p ⁻¹' E_prod) := by
      ext p; exact (hsec_eq p).symm
    rw [hfn_eq]
    exact measurable_measure_prodMk_left hE_meas
  rw [hev_eq, measureReal_def, hlint, ← integral_toReal hm_fn.aemeasurable
    (Eventually.of_forall fun p ↦ measure_lt_top _ _)]
  rfl

end RenormMeasurabilityAndFubini

end Papers.arxiv_2610_18312

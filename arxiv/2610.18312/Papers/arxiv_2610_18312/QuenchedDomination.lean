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

public import Papers.arxiv_2610_18312.RenormLocality

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Quenched First Domination via Conditional Liggett–Schonmann–Stacey and Corridor Splitting

Quenched domination of the inhomogeneous defect oriented bond percolation model
`quenchedDefectBondMeasure` by the renormalized open-path event `HasInfiniteRenormOpenPath` under
`quenchedMeasure`, formalized under standard Lean axioms:

1. **Conditional Harris–FKG failure bound**:
   conditioning on $\sigma(Y_v : v \in \mathbb{V})$, the endpoint-decoupled edge variables
   $\widetilde{Z}_e$ have conditional failure probability bounded by
   `lssThreshold renormEdgeDepDeg p`.
2. **Conditional bounded-degree dependence**:
   conditionally on $\sigma(Y_v : v \in \mathbb{V})$, the family $(\widetilde{Z}_e)_e$ is
   `renormEdgeDepGraph`-dependent (`IsCondGraphDependent`), allowing conditional
   Liggett–Schonmann–Stacey domination by i.i.d. $\mathrm{Ber}(p)$ edge variables $\psi_e$
   independent of $\sigma(Y_v)$.
3. **Corridor-cost sharing and path assembly**:
   splitting each open corridor indicator $Y_v$ into two independent
   $\mathrm{Ber}(\varepsilon^{4\kappa_n})$ edge indicators $\chi_{(v, \pm)} \le Y_v$ independent of
   $\psi$, and assembling $\chi_e \wedge \psi_e$ into
   `quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath`.

## Main declarations

- `Papers.arxiv_2610_18312.quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath`
  (main quenched first-domination inequality).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`), Section 7.2.3
("First domination", lines 1793–1890):
- Endpoint-decoupled edge field $\widetilde{Z}_e$, conditional Harris–FKG bound, conditional
  Liggett–Schonmann–Stacey domination, corridor-cost sharing $\chi_e$, and quenched path comparison:
  `quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Quenched First Domination -/

section QuenchedFirstDomination

private abbrev QuenchedExtSpace : Type :=
  ((EvenLatticeSite → Bool) × (ℕ → unitInterval)) × (ℕ → unitInterval)

private noncomputable def quenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    Measure QuenchedExtSpace :=
  ((quenchedMeasure pG orientedSiteCritUnit ξ).prod uniformAuxMeasure).prod uniformAuxMeasure

private instance instIsProbabilityMeasureQuenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    IsProbabilityMeasure (quenchedExtMeasure pG ξ) := by
  dsimp [quenchedExtMeasure]; infer_instance

private def extSiteProj (ω : QuenchedExtSpace) : EvenLatticeSite → Bool := ω.1.1
private def extU₁Proj (ω : QuenchedExtSpace) : ℕ → unitInterval := ω.1.2
private def extU₂Proj (ω : QuenchedExtSpace) : ℕ → unitInterval := ω.2
private def extSiteCoord (z : EvenLatticeSite) (ω : QuenchedExtSpace) : Bool := ω.1.1 z
private def extU₁ (n : ℕ) (ω : QuenchedExtSpace) : unitInterval := ω.1.2 n
private def extU₂ (n : ℕ) (ω : QuenchedExtSpace) : unitInterval := ω.2 n

private lemma measurable_extSiteProj : Measurable extSiteProj :=
  measurable_fst.comp measurable_fst

private lemma measurable_extU₁Proj : Measurable extU₁Proj :=
  measurable_snd.comp measurable_fst

private lemma measurable_extU₂Proj : Measurable extU₂Proj := measurable_snd

private lemma measurable_extSiteCoord (z : EvenLatticeSite) : Measurable (extSiteCoord z) :=
  (measurable_pi_apply z).comp measurable_extSiteProj

private lemma measurable_extU₁ (n : ℕ) : Measurable (extU₁ n) :=
  (measurable_pi_apply n).comp measurable_extU₁Proj

private lemma measurable_extU₂ (n : ℕ) : Measurable (extU₂ n) :=
  (measurable_pi_apply n).comp measurable_extU₂Proj

private lemma map_fst_quenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    (quenchedExtMeasure pG ξ).map Prod.fst =
      (quenchedMeasure pG orientedSiteCritUnit ξ).prod uniformAuxMeasure := by
  dsimp [quenchedExtMeasure]; rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_extSiteProj_quenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    (quenchedExtMeasure pG ξ).map extSiteProj = quenchedMeasure pG orientedSiteCritUnit ξ := by
  have hcomp : extSiteProj = Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, map_fst_quenchedExtMeasure,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_extU₁Proj_quenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    (quenchedExtMeasure pG ξ).map extU₁Proj = uniformAuxMeasure := by
  have hcomp : extU₁Proj = Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, map_fst_quenchedExtMeasure,
    Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_extU₂Proj_quenchedExtMeasure (pG : unitInterval) (ξ : EnvConfig) :
    (quenchedExtMeasure pG ξ).map extU₂Proj = uniformAuxMeasure := by
  have hcomp : extU₂Proj = Prod.snd := rfl
  rw [hcomp]; dsimp [quenchedExtMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma iIndepFun_extSiteCoord (pG : unitInterval) (ξ : EnvConfig) :
    iIndepFun extSiteCoord (quenchedExtMeasure pG ξ) := by
  refine iIndepFun_comp_of_map_eq measurable_extSiteProj
    (map_extSiteProj_quenchedExtMeasure pG ξ) (fun z ↦ measurable_pi_apply z) ?_
  rw [quenchedMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _

private lemma iIndepFun_extU₁ (pG : unitInterval) (ξ : EnvConfig) :
    iIndepFun extU₁ (quenchedExtMeasure pG ξ) := by
  refine iIndepFun_comp_of_map_eq measurable_extU₁Proj
    (map_extU₁Proj_quenchedExtMeasure pG ξ) (fun n ↦ measurable_pi_apply n) ?_
  rw [uniformAuxMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _

private lemma iIndepFun_extU₂ (pG : unitInterval) (ξ : EnvConfig) :
    iIndepFun extU₂ (quenchedExtMeasure pG ξ) := by
  refine iIndepFun_comp_of_map_eq measurable_extU₂Proj
    (map_extU₂Proj_quenchedExtMeasure pG ξ) (fun n ↦ measurable_pi_apply n) ?_
  rw [uniformAuxMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _

private lemma map_extU₁_eq_volume (pG : unitInterval) (ξ : EnvConfig) (n : ℕ) :
    (quenchedExtMeasure pG ξ).map (extU₁ n) = volume := by
  have hcomp : extU₁ n = (fun x : ℕ → unitInterval ↦ x n) ∘ extU₁Proj := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_extU₁Proj,
    map_extU₁Proj_quenchedExtMeasure, uniformAuxMeasure_def]
  exact Measure.infinitePi_map_eval _ n

private lemma map_extU₂_eq_volume (pG : unitInterval) (ξ : EnvConfig) (n : ℕ) :
    (quenchedExtMeasure pG ξ).map (extU₂ n) = volume := by
  have hcomp : extU₂ n = (fun x : ℕ → unitInterval ↦ x n) ∘ extU₂Proj := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_extU₂Proj,
    map_extU₂Proj_quenchedExtMeasure, uniformAuxMeasure_def]
  exact Measure.infinitePi_map_eval _ n

private lemma indep_fst_extU₂Proj (pG : unitInterval) (ξ : EnvConfig) :
    Indep (MeasurableSpace.comap (Prod.fst : QuenchedExtSpace → _) inferInstance)
      (MeasurableSpace.comap extU₂Proj inferInstance) (quenchedExtMeasure pG ξ) :=
  indep_comap_fst_snd_prod _ _

private lemma indep_extSiteProj_extU₁Proj (pG : unitInterval) (ξ : EnvConfig) :
    Indep (MeasurableSpace.comap extSiteProj inferInstance)
      (MeasurableSpace.comap extU₁Proj inferInstance) (quenchedExtMeasure pG ξ) := by
  rw [Indep_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hind0 := indep_comap_fst_snd_prod (quenchedMeasure pG orientedSiteCritUnit ξ)
    uniformAuxMeasure
  have hpre_st : extSiteProj ⁻¹' s ∩ extU₁Proj ⁻¹' t =
      (Prod.fst : QuenchedExtSpace → _) ⁻¹' ((Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t)) := rfl
  have hpre_s : extSiteProj ⁻¹' s = (Prod.fst : QuenchedExtSpace → _) ⁻¹' (Prod.fst ⁻¹' s) := rfl
  have hpre_t : extU₁Proj ⁻¹' t = (Prod.fst : QuenchedExtSpace → _) ⁻¹' (Prod.snd ⁻¹' t) := rfl
  rw [hpre_st, hpre_s, hpre_t,
    ← Measure.map_apply measurable_fst ((hs.preimage measurable_fst).inter
      (ht.preimage measurable_snd)),
    ← Measure.map_apply measurable_fst (hs.preimage measurable_fst),
    ← Measure.map_apply measurable_fst (ht.preimage measurable_snd),
    map_fst_quenchedExtMeasure]
  exact (Indep_iff _ _ _).mp hind0 _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

private noncomputable def renormY (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) (ω : QuenchedExtSpace) : Bool :=
  @decide (ω.1.1 ∈ renormVertexOpen β L w X v) (Classical.propDecidable _)

private noncomputable def renormZ (β : ℝ) (L : ℕ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) (ω : QuenchedExtSpace) : Bool :=
  @decide (ω.1.1 ∈ renormEdgeOpen β L X e.1 e.2) (Classical.propDecidable _)

private noncomputable def renormZtilde (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) (ω : QuenchedExtSpace) : Bool :=
  if renormY β L w X e.1 ω && renormY β L w X (stepTarget e.1 e.2) ω then
    renormZ β L X e ω
  else true

@[instance_reducible]
private noncomputable def renormYSigma (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) :
    MeasurableSpace QuenchedExtSpace :=
  ⨆ v : EvenLatticeSite, MeasurableSpace.comap (renormY β L w X v) inferInstance

private lemma lift_blockSigma_extSiteCoord {R : Set EvenLatticeSite}
    {E : Set (EvenLatticeSite → Bool)}
    (hE : MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (η : EvenLatticeSite → Bool) ↦ η z) R] E) :
    MeasurableSet[TauCeti.Probability.blockSigma extSiteCoord R] (extSiteProj ⁻¹' E) := by
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict] at hE ⊢
  rcases hE with ⟨ES, hmES, rfl⟩; exact ⟨ES, hmES, rfl⟩

private lemma blockSigma_extSiteCoord_le_comap_extSiteProj (R : Set EvenLatticeSite) :
    TauCeti.Probability.blockSigma extSiteCoord R ≤
      MeasurableSpace.comap extSiteProj inferInstance := by
  rw [TauCeti.Probability.blockSigma_le_iff]
  intro z _
  exact @Measurable.of_comap_le _ _ _ _ _ (comap_comp_le extSiteProj (measurable_pi_apply z))

private lemma measurable_blockSigma_renormY (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    Measurable[TauCeti.Probability.blockSigma extSiteCoord (corridorRegion β L w X v)]
      (renormY β L w X v) := by
  classical
  exact measurable_decide_mem
    (lift_blockSigma_extSiteCoord (measurableSet_blockSigma_renormVertexOpen β L w X v))

private lemma measurable_blockSigma_renormZ (β : ℝ) (L : ℕ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) :
    Measurable[TauCeti.Probability.blockSigma extSiteCoord (edgeRegion β L X e.1 e.2)]
      (renormZ β L X e) := by
  classical
  exact measurable_decide_mem
    (lift_blockSigma_extSiteCoord (measurableSet_blockSigma_renormEdgeOpen β L X e.1 e.2))

private lemma measurable_blockSigma_renormZtilde (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) :
    Measurable[TauCeti.Probability.blockSigma extSiteCoord (extEdgeRegion β L w X e.1 e.2)]
      (renormZtilde β L w X e) := by
  let mExt := TauCeti.Probability.blockSigma extSiteCoord (extEdgeRegion β L w X e.1 e.2)
  have hsubE : edgeRegion β L X e.1 e.2 ⊆ extEdgeRegion β L w X e.1 e.2 := by
    rw [extEdgeRegion_def]; exact Set.subset_union_left.trans Set.subset_union_left
  have hsubV1 : corridorRegion β L w X e.1 ⊆ extEdgeRegion β L w X e.1 e.2 := by
    rw [extEdgeRegion_def]; exact Set.subset_union_right.trans Set.subset_union_left
  have hsubV2 : corridorRegion β L w X (stepTarget e.1 e.2) ⊆ extEdgeRegion β L w X e.1 e.2 := by
    rw [extEdgeRegion_def]; exact Set.subset_union_right
  have hm1 : Measurable[mExt] (renormY β L w X e.1) :=
    (measurable_blockSigma_renormY β L w X e.1).mono
      (TauCeti.Probability.blockSigma_mono hsubV1) le_rfl
  have hm2 : Measurable[mExt] (renormY β L w X (stepTarget e.1 e.2)) :=
    (measurable_blockSigma_renormY β L w X (stepTarget e.1 e.2)).mono
      (TauCeti.Probability.blockSigma_mono hsubV2) le_rfl
  have hm3 : Measurable[mExt] (renormZ β L X e) :=
    (measurable_blockSigma_renormZ β L X e).mono
      (TauCeti.Probability.blockSigma_mono hsubE) le_rfl
  exact measurable_comp_sub
    (g := fun t : (Bool × Bool) × Bool ↦ if t.1.1 && t.1.2 then t.2 else true)
    (measurable_of_countable _)
    (measurable_prodMk_sub (measurable_prodMk_sub hm1 hm2) hm3)

private lemma measurable_renormY (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    Measurable (renormY β L w X v) :=
  (measurable_blockSigma_renormY β L w X v).mono
    (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z) le_rfl

private lemma measurable_renormZtilde (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) :
    Measurable (renormZtilde β L w X e) :=
  (measurable_blockSigma_renormZtilde β L w X e).mono
    (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z) le_rfl

private lemma renormYSigma_le (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool) :
    renormYSigma β L w X ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
  iSup_le fun v ↦ (measurable_renormY β L w X v).comap_le

private lemma comap_renormY_le_extSiteProj (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    MeasurableSpace.comap (renormY β L w X v) inferInstance ≤
      MeasurableSpace.comap extSiteProj inferInstance :=
  (measurable_blockSigma_renormY β L w X v).comap_le.trans
    (blockSigma_extSiteCoord_le_comap_extSiteProj _)

private lemma comap_renormZtilde_le_extSiteProj (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (e : EvenLatticeSite × Bool) :
    MeasurableSpace.comap (renormZtilde β L w X e) inferInstance ≤
      MeasurableSpace.comap extSiteProj inferInstance :=
  (measurable_blockSigma_renormZtilde β L w X e).comap_le.trans
    (blockSigma_extSiteCoord_le_comap_extSiteProj _)

private lemma blockSigma_renormY_endpoints_le_extEdgeRegion (β : ℝ) (L : ℕ) (w : ℤ)
    (X : ℕ → Bool) (e : EvenLatticeSite × Bool) :
    TauCeti.Probability.blockSigma (renormY β L w X)
        ({e.1, stepTarget e.1 e.2} : Set EvenLatticeSite) ≤
      TauCeti.Probability.blockSigma extSiteCoord (extEdgeRegion β L w X e.1 e.2) := by
  rw [TauCeti.Probability.blockSigma_le_iff]
  rintro v (rfl | rfl)
  · exact (measurable_blockSigma_renormY β L w X e.1).mono
      (TauCeti.Probability.blockSigma_mono
        (by rw [extEdgeRegion_def]; exact Set.subset_union_right.trans Set.subset_union_left))
      le_rfl
  · exact (measurable_blockSigma_renormY β L w X (stepTarget e.1 e.2)).mono
      (TauCeti.Probability.blockSigma_mono
        (by rw [extEdgeRegion_def]; exact Set.subset_union_right)) le_rfl

private lemma disjoint_extEdgeRegion_corridorRegion_of_ne {β : ℝ} {L : ℕ} {w : ℤ} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) (e : EvenLatticeSite × Bool) {v : EvenLatticeSite}
    (hv1 : v ≠ e.1) (hv2 : v ≠ stepTarget e.1 e.2) :
    Disjoint (extEdgeRegion β L w X e.1 e.2) (corridorRegion β L w X v) := by
  rw [extEdgeRegion_def, Set.disjoint_union_left, Set.disjoint_union_left]
  exact ⟨⟨disjoint_edgeRegion_corridorRegion_of_ne hL hw hwβ hX hv1 hv2,
    pairwise_disjoint_corridorRegion hL hw hwβ hX hv1.symm⟩,
    pairwise_disjoint_corridorRegion hL hw hwβ hX hv2.symm⟩

-- Step A: Conditional Harris–FKG failure bound for `renormZtilde` given `renormYSigma`
private lemma condExp_renormZtilde_false_le {pG : unitInterval} {β : ℝ} {L : ℕ} {w : ℤ}
    {ξ : EnvConfig} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite)
    {p : unitInterval} (hp_lt : (p : ℝ) < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_lss : Real.sqrt ε₀ ≤ lssThreshold renormEdgeDepDeg (p : ℝ))
    (hZ_lb : ∀ v : EvenLatticeSite,
      1 - Real.sqrt ε₀ ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (vertexTopMid β L X v)))
    (e : EvenLatticeSite × Bool) :
    (quenchedExtMeasure pG ξ)[Set.indicator {ω | renormZtilde β L w X e ω = false}
      (1 : QuenchedExtSpace → ℝ) | renormYSigma β L w X] ≤ᵐ[quenchedExtMeasure pG ξ]
      fun _ ↦ lssThreshold renormEdgeDepDeg (p : ℝ) := by
  classical
  have hw_r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hβ1 : 1 ≤ β := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀
  let Q := quenchedExtMeasure pG ξ
  let μ₀ := quenchedMeasure pG orientedSiteCritUnit ξ
  let V₁ : Finset EvenLatticeSite := {e.1, stepTarget e.1 e.2}
  let mY₁ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma (renormY β L w X) (V₁ : Set EvenLatticeSite)
  let mY₂ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma (renormY β L w X) ((V₁ : Set EvenLatticeSite)ᶜ)
  have hmY_split : renormYSigma β L w X = mY₁ () ⊔ mY₂ () := by
    rw [renormYSigma, ← blockSigma_univ (renormY β L w X), ← blockSigma_union,
      Set.union_compl_self]
  have hmY₁_0 : mY₁ () ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
    TauCeti.Probability.blockSigma_le _ fun v _ ↦ measurable_renormY β L w X v
  have hmY₂_0 : mY₂ () ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
    TauCeti.Probability.blockSigma_le _ fun v _ ↦ measurable_renormY β L w X v
  let B_fail : Set QuenchedExtSpace := {ω | renormZtilde β L w X e ω = false}
  have hB_meas : MeasurableSet B_fail :=
    (measurableSet_singleton false).preimage (measurable_renormZtilde β L w X e)
  let R₁ : Set EvenLatticeSite := extEdgeRegion β L w X e.1 e.2
  let R₂ : Set EvenLatticeSite := ⋃ v ∈ ((V₁ : Set EvenLatticeSite)ᶜ), corridorRegion β L w X v
  have hdisj_R : Disjoint R₂ R₁ := by
    rw [Set.disjoint_iUnion₂_left]
    intro v hv
    simp only [V₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    exact (disjoint_extEdgeRegion_corridorRegion_of_ne hL hw hwβ hX e hv.1 hv.2).symm
  have hmY₂_le_R₂ : mY₂ () ≤ TauCeti.Probability.blockSigma extSiteCoord R₂ := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro v hv
    exact (measurable_blockSigma_renormY β L w X v).mono
      (TauCeti.Probability.blockSigma_mono fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨v, hv, hz⟩) le_rfl
  have hmY₁B_le_R₁ : mY₁ () ⊔ MeasurableSpace.generateFrom {B_fail} ≤
      TauCeti.Probability.blockSigma extSiteCoord R₁ := by
    refine sup_le ?_ (MeasurableSpace.generateFrom_le fun _ hs ↦ hs ▸
      (measurableSet_singleton false).preimage (measurable_blockSigma_renormZtilde β L w X e))
    simpa [mY₁, V₁] using blockSigma_renormY_endpoints_le_extEdgeRegion β L w X e
  have hind_drop : Indep (mY₂ ()) (mY₁ () ⊔ MeasurableSpace.generateFrom {B_fail}) Q :=
    indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord hdisj_R)
      hmY₂_le_R₂ hmY₁B_le_R₁
  have hce_drop : Q[B_fail.indicator (1 : QuenchedExtSpace → ℝ) | renormYSigma β L w X] =ᵐ[Q]
      Q[B_fail.indicator (1 : QuenchedExtSpace → ℝ) | mY₁ ()] := by
    rw [hmY_split]
    exact condExp_indicator_sup_eq_of_indep hmY₁_0 hmY₂_0 hB_meas hind_drop
  have hce_le : Q[B_fail.indicator (1 : QuenchedExtSpace → ℝ) | mY₁ ()] ≤ᵐ[Q]
      fun _ ↦ lssThreshold renormEdgeDepDeg (p : ℝ) := by
    refine condExp_indicator_ae_le_of_forall_measureReal_le hmY₁_0 hB_meas fun E hE ↦ ?_
    have hint_ineq : ∀ E' : Set QuenchedExtSpace, MeasurableSet[⊥ ⊔ mY₁ ()] E' →
        ∫ ω in E', B_fail.indicator (1 : QuenchedExtSpace → ℝ) ω ∂Q ≤
          ∫ _ in E', lssThreshold renormEdgeDepDeg (p : ℝ) ∂Q := by
      refine forall_measurableSet_sup_blockSigma_bool
        (bot_le : (⊥ : MeasurableSpace QuenchedExtSpace) ≤ _) V₁
        (fun v _ ↦ measurable_renormY β L w X v)
        (integrable_indicator_one hB_meas)
        (integrable_const _) fun G₀ hG₀ γ ↦ ?_
      rcases MeasurableSpace.measurableSet_bot_iff.mp hG₀ with rfl | rfl
      · simp
      · rw [Set.univ_inter]
        change ∫ ω in boolCylEvent (renormY β L w X) V₁ γ,
            B_fail.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q ≤
          ∫ _ in boolCylEvent (renormY β L w X) V₁ γ,
            lssThreshold renormEdgeDepDeg (p : ℝ) ∂Q
        rw [setIntegral_indicator hB_meas, setIntegral_const, setIntegral_const, smul_eq_mul,
          smul_eq_mul, mul_one]
        have he1_mem : e.1 ∈ V₁ := Finset.mem_insert_self _ _
        have he2_mem : stepTarget e.1 e.2 ∈ V₁ :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        by_cases hboth : γ ⟨e.1, he1_mem⟩ = true ∧ γ ⟨stepTarget e.1 e.2, he2_mem⟩ = true
        · let C_site : Set (EvenLatticeSite → Bool) :=
            renormVertexOpen β L w X e.1 ∩ renormVertexOpen β L w X (stepTarget e.1 e.2)
          let A_edge : Set (EvenLatticeSite → Bool) := renormEdgeOpen β L X e.1 e.2
          have hmC : MeasurableSet C_site :=
            (measurableSet_renormVertexOpen β L w X e.1).inter
              (measurableSet_renormVertexOpen β L w X (stepTarget e.1 e.2))
          have hmA : MeasurableSet A_edge := measurableSet_renormEdgeOpen β L X e.1 e.2
          have hcyl_eq : boolCylEvent (renormY β L w X) V₁ γ =
              extSiteProj ⁻¹' C_site := by
            ext ω
            change (∀ u : V₁, renormY β L w X u.1 ω = γ u) ↔
              ω.1.1 ∈ renormVertexOpen β L w X e.1 ∧
                ω.1.1 ∈ renormVertexOpen β L w X (stepTarget e.1 e.2)
            refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ⟨u, hu⟩ ↦ ?_⟩
            · have h1 := h ⟨e.1, he1_mem⟩; rw [hboth.1] at h1
              have h2 := h ⟨stepTarget e.1 e.2, he2_mem⟩; rw [hboth.2] at h2
              exact ⟨decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩
            · simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · rw [hboth.1]; exact decide_eq_true h1
              · rw [hboth.2]; exact decide_eq_true h2
          have hinter_eq : boolCylEvent (renormY β L w X) V₁ γ ∩ B_fail =
              extSiteProj ⁻¹' (C_site ∩ A_edgeᶜ) := by
            ext ω
            rw [Set.mem_inter_iff, hcyl_eq]
            simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, B_fail,
              Set.mem_ofPred_eq, renormZtilde, renormY, renormZ, C_site, A_edge, extSiteProj]
            refine ⟨fun ⟨⟨h1, h2⟩, hzf⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, hna⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩⟩
            · simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte,
                decide_eq_false_iff_not] at hzf
              exact hzf
            · have hna' : decide (ω.1.1 ∈ renormEdgeOpen β L X e.1 e.2) = false :=
                decide_eq_false hna
              simp only [decide_eq_true h1, decide_eq_true h2, hna', Bool.and_self, ↓reduceIte]
          rw [hinter_eq, hcyl_eq, ← map_measureReal_apply measurable_extSiteProj hmC,
            ← map_measureReal_apply measurable_extSiteProj (hmC.inter hmA.compl),
            map_extSiteProj_quenchedExtMeasure]
          have hfkg : μ₀.real A_edge * μ₀.real C_site ≤ μ₀.real (A_edge ∩ C_site) := by
            dsimp [μ₀]; rw [quenchedMeasure_def]
            exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
              (isUpperSet_renormEdgeOpen β L X e.1 e.2)
              ((isUpperSet_renormVertexOpen β L w X e.1).inter
                (isUpperSet_renormVertexOpen β L w X (stepTarget e.1 e.2)))
              hmA hmC
          have hpart_C : μ₀.real (C_site ∩ A_edge) + μ₀.real (C_site ∩ A_edgeᶜ) =
              μ₀.real C_site := by
            have hd : Disjoint (C_site ∩ A_edge) (C_site ∩ A_edgeᶜ) :=
              Disjoint.mono_left Set.inter_subset_right
                (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
            have hun : (C_site ∩ A_edge) ∪ (C_site ∩ A_edgeᶜ) = C_site := by
              ext η; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
            rw [← measureReal_union hd (hmC.inter hmA.compl), hun]
          have hA_lb : 1 - Real.sqrt ε₀ ≤ μ₀.real A_edge :=
            (hZ_lb e.1).trans (ENNReal.toReal_mono (measure_ne_top μ₀ _)
              (measure_mono (doubleTransportEvent_subset_renormEdgeOpen hβ1 hL X e.1 e.2)))
          have h1_sub : 1 - μ₀.real A_edge ≤ lssThreshold renormEdgeDepDeg (p : ℝ) := by
            linarith [hsqrt_pos]
          rw [Set.inter_comm A_edge C_site] at hfkg
          have hC_nn : 0 ≤ μ₀.real C_site := measureReal_nonneg
          nlinarith
        · have hempty :
              boolCylEvent (renormY β L w X) V₁ γ ∩ B_fail = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hcyl hzf
            have h1 := hcyl ⟨e.1, he1_mem⟩
            have h2 := hcyl ⟨stepTarget e.1 e.2, he2_mem⟩
            change renormZtilde β L w X e ω = false at hzf
            dsimp [renormZtilde] at hzf
            by_cases hb : renormY β L w X e.1 ω = true ∧
                renormY β L w X (stepTarget e.1 e.2) ω = true
            · exact hboth ⟨h1.symm.trans hb.1, h2.symm.trans hb.2⟩
            · have hfalse :
                  (renormY β L w X e.1 ω && renormY β L w X (stepTarget e.1 e.2) ω) = false := by
                simpa [Bool.and_eq_true] using hb
              simp [hfalse] at hzf
          rw [hempty, measureReal_empty]
          exact mul_nonneg measureReal_nonneg (lssThreshold_nonneg renormEdgeDepDeg hp_lt.le)
    have hE' : MeasurableSet[⊥ ⊔ mY₁ ()] E := by rwa [bot_sup_eq]
    have h := hint_ineq E hE'
    change ∫ ω in E, B_fail.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q ≤
      ∫ _ in E, lssThreshold renormEdgeDepDeg (p : ℝ) ∂Q at h
    rw [setIntegral_indicator hB_meas, setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one] at h
    rwa [mul_comm]
  exact hce_drop.le.trans hce_le

-- Step B: Conditional `renormEdgeDepGraph`-dependence of `renormZtilde` given `renormYSigma`
private lemma isCondGraphDependent_renormZtilde {pG : unitInterval} {β : ℝ} {L : ℕ} {w : ℤ}
    {ξ : EnvConfig} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite) :
    IsCondGraphDependent renormEdgeDepGraph (renormYSigma β L w X)
      (renormZtilde β L w X) (quenchedExtMeasure pG ξ) := by
  classical
  let Q := quenchedExtMeasure pG ξ
  refine ⟨measurable_renormZtilde β L w X, fun e S heS hadj ηS ↦ ?_⟩
  have hsep_S : ∀ u ∈ S,
      2 ≤ |(e.1.1.2 : ℤ) - (u.1.1.2 : ℤ)| ∨ 4 ≤ |e.1.1.1 - u.1.1.1| := by
    intro u hu
    have hne : e ≠ u := fun h ↦ heS (h ▸ hu)
    have hnadj := hadj u hu
    rw [renormEdgeDepGraph_adj_iff] at hnadj
    by_contra hnot; push Not at hnot
    exact hnadj ⟨hne, by omega, by omega⟩
  let V₁ : Set EvenLatticeSite := {e.1, stepTarget e.1 e.2}
  let V₂ : Set EvenLatticeSite := ⋃ u ∈ S, ({u.1, stepTarget u.1 u.2} : Set EvenLatticeSite)
  let V₃ : Set EvenLatticeSite := (V₁ ∪ V₂)ᶜ
  let R₁ : Set EvenLatticeSite := extEdgeRegion β L w X e.1 e.2
  let R₂ : Set EvenLatticeSite := ⋃ u ∈ S, extEdgeRegion β L w X u.1 u.2
  let R₃ : Set EvenLatticeSite := ⋃ v ∈ V₃, corridorRegion β L w X v
  have hdisj_R₁₂ : Disjoint R₁ R₂ :=
    Set.disjoint_iUnion₂_right.mpr fun u hu ↦
      disjoint_extEdgeRegion_of_sep hL hw hwβ hX e.2 u.2 (hsep_S u hu)
  have hdisj_R₁₃ : Disjoint R₁ R₃ := by
    rw [Set.disjoint_iUnion₂_right]; intro v hv
    have hv_not : v ∉ V₁ := fun h ↦ hv (.inl h)
    simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_not
    exact disjoint_extEdgeRegion_corridorRegion_of_ne hL hw hwβ hX e hv_not.1 hv_not.2
  have hdisj_R₂₃ : Disjoint R₂ R₃ := by
    rw [Set.disjoint_iUnion₂_left]; intro u hu
    rw [Set.disjoint_iUnion₂_right]; intro v hv
    have hv_not : v ∉ ({u.1, stepTarget u.1 u.2} : Set EvenLatticeSite) :=
      fun h ↦ hv (.inr (Set.mem_iUnion₂.mpr ⟨u, hu, h⟩))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_not
    exact disjoint_extEdgeRegion_corridorRegion_of_ne hL hw hwβ hX u hv_not.1 hv_not.2
  let m₁ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma extSiteCoord R₁
  let m₂ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma extSiteCoord R₂
  let m₃ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma extSiteCoord R₃
  let mY₁ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma (renormY β L w X) V₁
  let mY₂ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma (renormY β L w X) V₂
  let mY₃ : Unit → MeasurableSpace QuenchedExtSpace :=
    fun _ ↦ TauCeti.Probability.blockSigma (renormY β L w X) V₃
  have hm₁0 : m₁ () ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
    TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z
  have hm₂0 : m₂ () ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
    TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z
  have hm₃0 : m₃ () ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) :=
    TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z
  have hmY₁_le : mY₁ () ≤ m₁ () := blockSigma_renormY_endpoints_le_extEdgeRegion β L w X e
  have hmY₂_le : mY₂ () ≤ m₂ () := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro v hv
    obtain ⟨u, huS, hvu⟩ := Set.mem_iUnion₂.mp hv
    have hsub_u : extEdgeRegion β L w X u.1 u.2 ⊆ R₂ :=
      fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨u, huS, hz⟩
    exact (blockSigma_renormY_endpoints_le_extEdgeRegion β L w X u).trans
      (TauCeti.Probability.blockSigma_mono hsub_u) |>
        fun hle ↦ (TauCeti.Probability.blockSigma_le_iff.mp hle) v hvu
  have hmY₃_le : mY₃ () ≤ m₃ () := by
    rw [TauCeti.Probability.blockSigma_le_iff]; intro v hv
    exact (measurable_blockSigma_renormY β L w X v).mono
      (TauCeti.Probability.blockSigma_mono fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨v, hv, hz⟩) le_rfl
  have hmY_eq : renormYSigma β L w X = (mY₁ () ⊔ mY₂ ()) ⊔ mY₃ () := by
    rw [renormYSigma, ← blockSigma_univ (renormY β L w X), ← blockSigma_union,
      ← blockSigma_union, Set.union_compl_self]
  let A₁ : Set QuenchedExtSpace := {ω | renormZtilde β L w X e ω = false}
  let A₂ : Set QuenchedExtSpace := {ω | ∀ u : S, renormZtilde β L w X u.1 ω = ηS u}
  have hA₁_m₁ : MeasurableSet[m₁ ()] A₁ :=
    (measurableSet_singleton false).preimage (measurable_blockSigma_renormZtilde β L w X e)
  have hA₂_m₂ : MeasurableSet[m₂ ()] A₂ :=
    measurableSet_boolCylEvent S
      (fun u hu ↦ (measurable_blockSigma_renormZtilde β L w X u).mono
        (TauCeti.Probability.blockSigma_mono fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨u, hu, hz⟩) le_rfl) ηS
  have hA₁0 : MeasurableSet A₁ := hm₁0 _ hA₁_m₁
  have hA₂0 : MeasurableSet A₂ := hm₂0 _ hA₂_m₂
  have hce₁ : Q[A₁.indicator (1 : QuenchedExtSpace → ℝ) | renormYSigma β L w X] =ᵐ[Q]
      Q[A₁.indicator (1 : QuenchedExtSpace → ℝ) | mY₁ ()] := by
    have hmY_re : renormYSigma β L w X = mY₁ () ⊔ (mY₂ () ⊔ mY₃ ()) := by rw [hmY_eq]; ac_rfl
    rw [hmY_re]
    have hdisj : Disjoint (R₂ ∪ R₃) R₁ :=
      Set.disjoint_union_left.mpr ⟨hdisj_R₁₂.symm, hdisj_R₁₃.symm⟩
    refine condExp_indicator_sup_eq_of_indep (hmY₁_le.trans hm₁0)
      (sup_le (hmY₂_le.trans hm₂0) (hmY₃_le.trans hm₃0)) hA₁0 ?_
    refine indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord hdisj) ?_
      (sup_le hmY₁_le (MeasurableSpace.generateFrom_le fun _ hs ↦ hs ▸ hA₁_m₁))
    change mY₂ () ⊔ mY₃ () ≤ TauCeti.Probability.blockSigma extSiteCoord (R₂ ∪ R₃)
    rw [blockSigma_union]
    exact sup_le (hmY₂_le.trans le_sup_left) (hmY₃_le.trans le_sup_right)
  have hce₂ : Q[A₂.indicator (1 : QuenchedExtSpace → ℝ) | renormYSigma β L w X] =ᵐ[Q]
      Q[A₂.indicator (1 : QuenchedExtSpace → ℝ) | mY₂ ()] := by
    have hmY_re : renormYSigma β L w X = mY₂ () ⊔ (mY₁ () ⊔ mY₃ ()) := by rw [hmY_eq]; ac_rfl
    rw [hmY_re]
    have hdisj : Disjoint (R₁ ∪ R₃) R₂ :=
      Set.disjoint_union_left.mpr ⟨hdisj_R₁₂, hdisj_R₂₃.symm⟩
    refine condExp_indicator_sup_eq_of_indep (hmY₂_le.trans hm₂0)
      (sup_le (hmY₁_le.trans hm₁0) (hmY₃_le.trans hm₃0)) hA₂0 ?_
    refine indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord hdisj) ?_
      (sup_le hmY₂_le (MeasurableSpace.generateFrom_le fun _ hs ↦ hs ▸ hA₂_m₂))
    change mY₁ () ⊔ mY₃ () ≤ TauCeti.Probability.blockSigma extSiteCoord (R₁ ∪ R₃)
    rw [blockSigma_union]
    exact sup_le (hmY₁_le.trans le_sup_left) (hmY₃_le.trans le_sup_right)
  have hce₁₂_drop : Q[(A₁ ∩ A₂).indicator (1 : QuenchedExtSpace → ℝ) | renormYSigma β L w X] =ᵐ[Q]
      Q[(A₁ ∩ A₂).indicator (1 : QuenchedExtSpace → ℝ) | mY₁ () ⊔ mY₂ ()] := by
    rw [hmY_eq]
    have hdisj : Disjoint R₃ (R₁ ∪ R₂) :=
      Set.disjoint_union_right.mpr ⟨hdisj_R₁₃.symm, hdisj_R₂₃.symm⟩
    refine condExp_indicator_sup_eq_of_indep
      (sup_le (hmY₁_le.trans hm₁0) (hmY₂_le.trans hm₂0)) (hmY₃_le.trans hm₃0)
      (hA₁0.inter hA₂0) ?_
    refine indep_of_indep_of_le
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord hdisj) hmY₃_le ?_
    rw [blockSigma_union]
    refine sup_le (sup_le_sup (show mY₁ () ≤ _ from hmY₁_le) (show mY₂ () ≤ _ from hmY₂_le)) ?_
    refine MeasurableSpace.generateFrom_le fun _ hs ↦ hs ▸ ?_
    exact (le_sup_left (a := m₁ ()) (b := m₂ ()) _ hA₁_m₁).inter
      (le_sup_right (a := m₁ ()) (b := m₂ ()) _ hA₂_m₂)
  have hce₁₂_fac : Q[(A₁ ∩ A₂).indicator (1 : QuenchedExtSpace → ℝ) | mY₁ () ⊔ mY₂ ()] =ᵐ[Q]
      Q[A₁.indicator (1 : QuenchedExtSpace → ℝ) | mY₁ ()] *
        Q[A₂.indicator (1 : QuenchedExtSpace → ℝ) | mY₂ ()] :=
    condExp_indicator_inter_sup_eq_mul_of_indep hmY₁_le hmY₂_le hm₁0 hm₂0
      (TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord hdisj_R₁₂)
      hA₁_m₁ hA₂_m₂
  filter_upwards [hce₁₂_drop, hce₁₂_fac, hce₁, hce₂] with ω hd hf h1 h2
  rw [hd, hf, Pi.mul_apply, Pi.mul_apply, h1, h2]

-- Step D: Corridor-cost sharing producing independent edge variables `χ_e ≤ Y_{a(e)}`
private lemma exists_corridorSplit_bernoulliProdMeasure {pG : unitInterval} {β : ℝ} {L : ℕ}
    {w : ℤ} {ξ : EnvConfig} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hY_lb : ∀ v : EvenLatticeSite,
      ε ^ (2 * discardedRun X v.1.2) ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real (renormVertexOpen β L w X v)) :
    let hε1 : ε ≤ 1 := hε_half.trans (by norm_num)
    let qUnit : EvenLatticeSite → unitInterval := fun v ↦
      ⟨ε ^ (4 * discardedRun X v.1.2), pow_nonneg hε0.le _, pow_le_one₀ hε0.le hε1⟩
    ∃ χ : EvenLatticeSite × Bool → QuenchedExtSpace → Bool,
      (∀ e, Measurable (χ e)) ∧
      (∀ e, Measurable[renormYSigma β L w X ⊔
        MeasurableSpace.comap extU₂Proj inferInstance] (χ e)) ∧
      (∀ e ω, χ e ω ≤ renormY β L w X e.1 ω) ∧
      (quenchedExtMeasure pG ξ).map (fun ω e ↦ χ e ω) =
        bernoulliProdMeasure (fun e : EvenLatticeSite × Bool ↦ qUnit e.1) := by
  classical
  intro hε1 qUnit
  let Q := quenchedExtMeasure pG ξ
  let μ₀ := quenchedMeasure pG orientedSiteCritUnit ξ
  let encInst : Encodable EvenLatticeSite := Encodable.ofCountable EvenLatticeSite
  let enc : EvenLatticeSite → ℕ := @Encodable.encode EvenLatticeSite encInst
  have henc_inj : Function.Injective enc := @Encodable.encode_injective EvenLatticeSite encInst
  let rVal : EvenLatticeSite → ℝ := fun v ↦ μ₀.real (renormVertexOpen β L w X v)
  let splitRule : EvenLatticeSite → Bool × ℝ → Bool × Bool := fun v p ↦
    if p.1 = false then (false, false)
    else if discardedRun X v.1.2 = 0 then (true, true)
    else
      let q := (qUnit v : ℝ)
      let r := rVal v
      if p.2 < q ^ 2 / r then (true, true)
      else if p.2 < q / r then (true, false)
      else if p.2 < (2 * q - q ^ 2) / r then (false, true)
      else (false, false)
  have hsplit_m : ∀ v : EvenLatticeSite, Measurable (splitRule v) := fun v ↦ by
    refine Measurable.ite ((measurableSet_singleton false).preimage measurable_fst)
      measurable_const ?_
    by_cases hk0 : discardedRun X v.1.2 = 0
    · simp only [hk0, ↓reduceIte]; exact measurable_const
    · simp only [hk0, ↓reduceIte]
      exact Measurable.ite (measurableSet_Iio.preimage measurable_snd) measurable_const
        (Measurable.ite (measurableSet_Iio.preimage measurable_snd) measurable_const
          (Measurable.ite (measurableSet_Iio.preimage measurable_snd) measurable_const
            measurable_const))
  let χPair : EvenLatticeSite → QuenchedExtSpace → Bool × Bool := fun v ω ↦
    splitRule v (renormY β L w X v ω, (extU₂ (enc v) ω : ℝ))
  let χ : EvenLatticeSite × Bool → QuenchedExtSpace → Bool := fun e ω ↦
    if e.2 then (χPair e.1 ω).2 else (χPair e.1 ω).1
  have hχ_le_Y : ∀ (e : EvenLatticeSite × Bool) (ω : QuenchedExtSpace),
      χ e ω ≤ renormY β L w X e.1 ω := by
    rintro ⟨v, d⟩ ω
    cases hYv : renormY β L w X v ω
    · cases d <;> simp [χ, χPair, splitRule, hYv]
    · simp
  let mCell : EvenLatticeSite → MeasurableSpace QuenchedExtSpace := fun v ↦
    TauCeti.Probability.blockSigma extSiteCoord (corridorRegion β L w X v) ⊔
      TauCeti.Probability.blockSigma extU₂ {enc v}
  have hχPair_mCell : ∀ v : EvenLatticeSite, Measurable[mCell v] (χPair v) := fun v ↦ by
    have hY_cell : Measurable[mCell v] (renormY β L w X v) :=
      (measurable_blockSigma_renormY β L w X v).mono le_sup_left le_rfl
    have hU₂_cell : Measurable[mCell v] (extU₂ (enc v)) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := extU₂)
        (Set.mem_singleton (enc v))).mono le_sup_right le_rfl
    have hU₂_coe : Measurable[mCell v] (fun ω ↦ (extU₂ (enc v) ω : ℝ)) :=
      measurable_comp_sub (g := Subtype.val) measurable_subtype_coe hU₂_cell
    exact measurable_comp_sub (hsplit_m v) (measurable_prodMk_sub hY_cell hU₂_coe)
  have hmCell0 : ∀ v, mCell v ≤ (inferInstance : MeasurableSpace QuenchedExtSpace) := fun v ↦
    sup_le (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z)
      (TauCeti.Probability.blockSigma_le _ fun n _ ↦ measurable_extU₂ n)
  have hχ_meas : ∀ e : EvenLatticeSite × Bool, Measurable (χ e) := by
    rintro ⟨v, d⟩
    have hm := (hχPair_mCell v).mono (hmCell0 v) le_rfl
    cases d <;> [exact measurable_fst.comp hm; exact measurable_snd.comp hm]
  have hχ_sub_meas : ∀ e : EvenLatticeSite × Bool,
      Measurable[renormYSigma β L w X ⊔
        MeasurableSpace.comap extU₂Proj inferInstance] (χ e) := by
    rintro ⟨v, d⟩
    let mSub : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ renormYSigma β L w X ⊔ MeasurableSpace.comap extU₂Proj inferInstance
    have hYv_m : Measurable[mSub ()] (renormY β L w X v) :=
      (@Measurable.of_comap_le _ _ (MeasurableSpace.comap (renormY β L w X v) inferInstance) _ _
        le_rfl).mono ((le_iSup (fun u ↦ MeasurableSpace.comap (renormY β L w X u) inferInstance)
          v).trans le_sup_left) le_rfl
    have hU₂Proj_m : Measurable[mSub ()] extU₂Proj :=
      (@Measurable.of_comap_le _ _ (MeasurableSpace.comap extU₂Proj inferInstance) _ _
        le_rfl).mono le_sup_right le_rfl
    have hU₂_m : Measurable[mSub ()] (extU₂ (enc v)) :=
      measurable_comp_sub (g := fun x : ℕ → unitInterval ↦ x (enc v))
        (measurable_pi_apply (enc v)) hU₂Proj_m
    have hUv_m : Measurable[mSub ()] (fun ω ↦ (extU₂ (enc v) ω : ℝ)) :=
      measurable_comp_sub (g := Subtype.val) measurable_subtype_coe hU₂_m
    have hpair_m : Measurable[mSub ()] (χPair v) :=
      measurable_comp_sub (hsplit_m v) (measurable_prodMk_sub hYv_m hUv_m)
    cases d <;>
      [exact measurable_comp_sub measurable_fst hpair_m;
       exact measurable_comp_sub measurable_snd hpair_m]
  have hind_χPair : iIndepFun χPair Q := by
    refine iIndepFun_of_finset_indep hχPair_mCell fun F v hvF ↦ ?_
    let a₁ : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ TauCeti.Probability.blockSigma extSiteCoord (corridorRegion β L w X v)
    let a₂ : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ TauCeti.Probability.blockSigma extSiteCoord (⋃ u ∈ F, corridorRegion β L w X u)
    let b₁ : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ TauCeti.Probability.blockSigma extU₂ {enc v}
    let b₂ : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ TauCeti.Probability.blockSigma extU₂ (enc '' (F : Set EvenLatticeSite))
    have ha_disj : Disjoint (corridorRegion β L w X v) (⋃ u ∈ F, corridorRegion β L w X u) :=
      Set.disjoint_iUnion₂_right.mpr fun u hu ↦
        pairwise_disjoint_corridorRegion hL hw hwβ hX fun hvu ↦ hvF (hvu ▸ hu)
    have hb_disj : Disjoint ({enc v} : Set ℕ) (enc '' (F : Set EvenLatticeSite)) := by
      rw [Set.disjoint_singleton_left]; rintro ⟨u, hu, heq⟩; exact hvF (henc_inj heq ▸ hu)
    have ha_ind : Indep (a₁ ()) (a₂ ()) Q :=
      TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extSiteCoord pG ξ)
        measurable_extSiteCoord ha_disj
    have hb_ind : Indep (b₁ ()) (b₂ ()) Q :=
      TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_extU₂ pG ξ)
        measurable_extU₂ hb_disj
    have hle_fst : ∀ R, TauCeti.Probability.blockSigma extSiteCoord R ≤
        MeasurableSpace.comap (Prod.fst : QuenchedExtSpace → _) inferInstance := fun R ↦
      (blockSigma_extSiteCoord_le_comap_extSiteProj R).trans (comap_comp_le Prod.fst measurable_fst)
    have hle_snd : ∀ S, TauCeti.Probability.blockSigma extU₂ S ≤
        MeasurableSpace.comap extU₂Proj inferInstance := fun S ↦
      TauCeti.Probability.blockSigma_le_iff.mpr fun n _ ↦
        @Measurable.of_comap_le _ _ _ _ _ (comap_comp_le extU₂Proj (measurable_pi_apply n))
    have hab_ind : Indep (a₁ () ⊔ a₂ ()) (b₁ () ⊔ b₂ ()) Q :=
      indep_of_indep_of_le (indep_fst_extU₂Proj pG ξ)
        (sup_le (hle_fst _) (hle_fst _)) (sup_le (hle_snd _) (hle_snd _))
    have hsup_ind := indep_sup_sup_of_indep
      (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z)
      (TauCeti.Probability.blockSigma_le _ fun z _ ↦ measurable_extSiteCoord z)
      (TauCeti.Probability.blockSigma_le _ fun n _ ↦ measurable_extU₂ n)
      (TauCeti.Probability.blockSigma_le _ fun n _ ↦ measurable_extU₂ n)
      ha_ind hb_ind hab_ind
    refine indep_of_indep_of_le hsup_ind le_rfl (iSup₂_le fun u hu ↦ sup_le_sup ?_ ?_)
    · exact TauCeti.Probability.blockSigma_mono fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨u, hu, hz⟩
    · exact TauCeti.Probability.blockSigma_mono (Set.singleton_subset_iff.mpr ⟨u, hu, rfl⟩)
  have hχ_pair_law : ∀ (v : EvenLatticeSite) (b₀ b₁ : Bool),
      Q {ω | χ (v, false) ω = b₀ ∧ χ (v, true) ω = b₁} =
        (if b₀ then ENNReal.ofReal (qUnit v : ℝ) else ENNReal.ofReal (1 - (qUnit v : ℝ))) *
          (if b₁ then ENNReal.ofReal (qUnit v : ℝ) else ENNReal.ofReal (1 - (qUnit v : ℝ))) := by
    intro v b₀ b₁
    have hpair_ev : {ω | χ (v, false) ω = b₀ ∧ χ (v, true) ω = b₁} =
        {ω | χPair v ω = (b₀, b₁)} := by ext ω; simp [χ, Prod.ext_iff]
    rw [hpair_ev]
    let q := (qUnit v : ℝ)
    let r := rVal v
    have hq0 : 0 ≤ q := (qUnit v).2.1
    have hq1 : q ≤ 1 := (qUnit v).2.2
    rcases eq_or_ne (discardedRun X v.1.2) 0 with hk0 | hkne
    · have hY_true : ∀ ω, renormY β L w X v ω = true := fun ω ↦ by
        simp [renormY, renormVertexOpen_of_discardedRun_eq_zero β L w X hk0]
      have hq_eq1 : q = 1 := by simp [q, qUnit, hk0]
      have hχ_tt : ∀ ω, χPair v ω = (true, true) := fun ω ↦ by
        simp [χPair, splitRule, hY_true ω, hk0]
      cases b₀ <;> cases b₁ <;> simp [hχ_tt, q, hq_eq1]
    · have hk_pos : 1 ≤ discardedRun X v.1.2 := Nat.pos_of_ne_zero hkne
      have hr_ge : ε ^ (2 * discardedRun X v.1.2) ≤ r := hY_lb v
      have hr_pos : 0 < r := (pow_pos hε0 _).trans_le hr_ge
      have h2q_le : 2 * q - q ^ 2 ≤ r := by
        have hε2k_le : ε ^ (2 * discardedRun X v.1.2) ≤ 1 / 2 :=
          (pow_le_pow_of_le_one hε0.le hε1 (by omega)).trans ((pow_one ε).le.trans hε_half)
        have hq_sq : q = ε ^ (2 * discardedRun X v.1.2) * ε ^ (2 * discardedRun X v.1.2) := by
          dsimp [q, qUnit]; rw [← pow_add]; congr 1; omega
        have h2q : 2 * q ≤ ε ^ (2 * discardedRun X v.1.2) := by
          rw [hq_sq]; nlinarith [pow_nonneg hε0.le (2 * discardedRun X v.1.2)]
        nlinarith [sq_nonneg q]
      let t₁ : ℝ := q ^ 2 / r
      let t₂ : ℝ := q / r
      let t₃ : ℝ := (2 * q - q ^ 2) / r
      have ht01 : 0 ≤ t₁ := div_nonneg (sq_nonneg q) hr_pos.le
      have ht12 : t₁ ≤ t₂ := div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
      have ht23 : t₂ ≤ t₃ := div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
      have ht31 : t₃ ≤ 1 := (div_le_one hr_pos).mpr h2q_le
      have hYv_true_prob : Q.real {ω | renormY β L w X v ω = true} = r := by
        have hpre : {ω : QuenchedExtSpace | renormY β L w X v ω = true} =
            extSiteProj ⁻¹' renormVertexOpen β L w X v := by ext ω; simp [renormY, extSiteProj]
        rw [hpre, ← map_measureReal_apply measurable_extSiteProj
          (measurableSet_renormVertexOpen β L w X v), map_extSiteProj_quenchedExtMeasure]
      have hind_YU : Indep (MeasurableSpace.comap (renormY β L w X v) inferInstance)
          (MeasurableSpace.comap (extU₂ (enc v)) inferInstance) Q :=
        indep_of_indep_of_le (indep_fst_extU₂Proj pG ξ)
          ((comap_renormY_le_extSiteProj β L w X v).trans (comap_comp_le Prod.fst measurable_fst))
          (comap_comp_le extU₂Proj (measurable_pi_apply (enc v)))
      have hU_Ico : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
          Q.real ({ω | renormY β L w X v ω = true} ∩
            {ω | a ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < b}) = r * (b - a) := by
        intro a b ha hab hb
        let Ia : Set unitInterval := Set.Iio ⟨a, ha, hab.trans hb⟩
        let Ib : Set unitInterval := Set.Iio ⟨b, ha.trans hab, hb⟩
        have hdiff : {ω | a ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < b} =
            extU₂ (enc v) ⁻¹' (Ib \ Ia) := by
          ext ω
          change (a ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < b) ↔
            ((extU₂ (enc v) ω : ℝ) < b ∧ ¬(extU₂ (enc v) ω : ℝ) < a)
          rw [not_lt, and_comm]
        have hm_diff : MeasurableSet (Ib \ Ia) := measurableSet_Iio.diff measurableSet_Iio
        have hind_ev : Q ({ω | renormY β L w X v ω = true} ∩ extU₂ (enc v) ⁻¹' (Ib \ Ia)) =
            Q {ω | renormY β L w X v ω = true} * Q (extU₂ (enc v) ⁻¹' (Ib \ Ia)) :=
          (Indep_iff _ _ Q).mp hind_YU _ _
            ⟨{true}, measurableSet_singleton true, rfl⟩ ⟨Ib \ Ia, hm_diff, rfl⟩
        rw [hdiff, measureReal_def, hind_ev, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def, hYv_true_prob]
        congr 1
        have hpart_I : (extU₂ (enc v) ⁻¹' Ia) ∪ (extU₂ (enc v) ⁻¹' (Ib \ Ia)) =
            extU₂ (enc v) ⁻¹' Ib := by
          rw [← Set.preimage_union, Set.union_sdiff_cancel (fun _ hx ↦ lt_of_lt_of_le hx hab)]
        have hdisj_I : Disjoint (extU₂ (enc v) ⁻¹' Ia) (extU₂ (enc v) ⁻¹' (Ib \ Ia)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
        have hsum_I : Q.real (extU₂ (enc v) ⁻¹' Ia) + Q.real (extU₂ (enc v) ⁻¹' (Ib \ Ia)) =
            Q.real (extU₂ (enc v) ⁻¹' Ib) := by
          rw [← measureReal_union hdisj_I (hm_diff.preimage (measurable_extU₂ (enc v))), hpart_I]
        have hIa_r : Q.real (extU₂ (enc v) ⁻¹' Ia) = a :=
          uniform_real_lt (measurable_extU₂ (enc v))
            (map_extU₂_eq_volume pG ξ (enc v)) ha (hab.trans hb)
        have hIb_r : Q.real (extU₂ (enc v) ⁻¹' Ib) = b :=
          uniform_real_lt (measurable_extU₂ (enc v))
            (map_extU₂_eq_volume pG ξ (enc v)) (ha.trans hab) hb
        linarith
      have hreal_to_enn : ∀ {S : Set QuenchedExtSpace} {x : ℝ}, Q.real S = x →
          Q S = ENNReal.ofReal x := fun hx ↦ by
        rw [← hx, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      have hm_pair : ∀ p : Bool × Bool, MeasurableSet {ω | χPair v ω = p} :=
        fun p ↦ (measurableSet_singleton p).preimage ((hχPair_mCell v).mono (hmCell0 v) le_rfl)
      have hprob_tt : Q.real {ω | χPair v ω = (true, true)} = q * q := by
        have heq : {ω | χPair v ω = (true, true)} =
            {ω | renormY β L w X v ω = true} ∩ {ω | (0 : ℝ) ≤ (extU₂ (enc v) ω : ℝ) ∧
              (extU₂ (enc v) ω : ℝ) < t₁} := by
          ext ω
          change splitRule v (renormY β L w X v ω, (extU₂ (enc v) ω : ℝ)) = (true, true) ↔
            renormY β L w X v ω = true ∧ (0 : ℝ) ≤ (extU₂ (enc v) ω : ℝ) ∧
              (extU₂ (enc v) ω : ℝ) < t₁
          cases hYω : renormY β L w X v ω
          · simp [splitRule]
          · simp only [splitRule, Bool.true_eq_false, ↓reduceIte, hkne,
              (extU₂ (enc v) ω).2.1, true_and]
            change (if (extU₂ (enc v) ω : ℝ) < t₁ then (true, true)
              else if (extU₂ (enc v) ω : ℝ) < t₂ then (true, false)
              else if (extU₂ (enc v) ω : ℝ) < t₃ then (false, true)
              else (false, false)) = (true, true) ↔ (extU₂ (enc v) ω : ℝ) < t₁
            split_ifs with h1 <;> simp [h1]
        rw [heq, hU_Ico le_rfl ht01 (ht12.trans (ht23.trans ht31)), sub_zero]
        dsimp [t₁]; rw [mul_div_cancel₀ _ hr_pos.ne', sq]
      have hprob_tf : Q.real {ω | χPair v ω = (true, false)} = q * (1 - q) := by
        have heq : {ω | χPair v ω = (true, false)} =
            {ω | renormY β L w X v ω = true} ∩
              {ω | t₁ ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < t₂} := by
          ext ω
          change splitRule v (renormY β L w X v ω, (extU₂ (enc v) ω : ℝ)) = (true, false) ↔
            renormY β L w X v ω = true ∧ t₁ ≤ (extU₂ (enc v) ω : ℝ) ∧
              (extU₂ (enc v) ω : ℝ) < t₂
          cases hYω : renormY β L w X v ω
          · simp [splitRule]
          · simp only [splitRule, Bool.true_eq_false, ↓reduceIte, hkne, true_and]
            change (if (extU₂ (enc v) ω : ℝ) < t₁ then (true, true)
              else if (extU₂ (enc v) ω : ℝ) < t₂ then (true, false)
              else if (extU₂ (enc v) ω : ℝ) < t₃ then (false, true)
              else (false, false)) = (true, false) ↔
              t₁ ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < t₂
            split_ifs with h1 h2 h3
            · simp [not_le_of_gt h1]
            · simp [not_lt.mp h1, h2]
            · simp [h2]
            · simp [h2]
        rw [heq, hU_Ico ht01 ht12 (ht23.trans ht31)]
        dsimp [t₁, t₂]; field_simp [hr_pos.ne']
      have hprob_ft : Q.real {ω | χPair v ω = (false, true)} = (1 - q) * q := by
        have heq : {ω | χPair v ω = (false, true)} =
            {ω | renormY β L w X v ω = true} ∩
              {ω | t₂ ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < t₃} := by
          ext ω
          change splitRule v (renormY β L w X v ω, (extU₂ (enc v) ω : ℝ)) = (false, true) ↔
            renormY β L w X v ω = true ∧ t₂ ≤ (extU₂ (enc v) ω : ℝ) ∧
              (extU₂ (enc v) ω : ℝ) < t₃
          cases hYω : renormY β L w X v ω
          · simp [splitRule]
          · simp only [splitRule, Bool.true_eq_false, ↓reduceIte, hkne, true_and]
            change (if (extU₂ (enc v) ω : ℝ) < t₁ then (true, true)
              else if (extU₂ (enc v) ω : ℝ) < t₂ then (true, false)
              else if (extU₂ (enc v) ω : ℝ) < t₃ then (false, true)
              else (false, false)) = (false, true) ↔
              t₂ ≤ (extU₂ (enc v) ω : ℝ) ∧ (extU₂ (enc v) ω : ℝ) < t₃
            split_ifs with h1 h2 h3
            · simp [not_le_of_gt (lt_of_lt_of_le h1 ht12)]
            · simp [not_le_of_gt h2]
            · simp [not_lt.mp h2, h3]
            · simp [h3]
        rw [heq, hU_Ico (ht01.trans ht12) ht23 ht31]
        dsimp [t₂, t₃]; field_simp [hr_pos.ne']; ring
      have hprob_ff : Q.real {ω | χPair v ω = (false, false)} = (1 - q) * (1 - q) := by
        have hpart_all : (⋃ p : Bool × Bool, {ω | χPair v ω = p}) = Set.univ := by ext ω; simp
        have hdisj_all : Pairwise
            (Function.onFun Disjoint fun p : Bool × Bool ↦ {ω | χPair v ω = p}) :=
          fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
        have hsum1 : ∑ p : Bool × Bool, Q.real {ω | χPair v ω = p} = 1 := by
          rw [← measureReal_iUnion_fintype hdisj_all hm_pair, hpart_all, probReal_univ]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum1
        rw [hprob_tt, hprob_tf, hprob_ft] at hsum1
        linarith
      cases b₀ <;> cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hreal_to_enn hprob_ff, ENNReal.ofReal_mul (sub_nonneg.mpr hq1)]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hreal_to_enn hprob_ft, ENNReal.ofReal_mul (sub_nonneg.mpr hq1)]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hreal_to_enn hprob_tf, ENNReal.ofReal_mul hq0]
      · simp only [↓reduceIte]
        rw [hreal_to_enn hprob_tt, ENNReal.ofReal_mul hq0]
  exact ⟨χ, hχ_meas, hχ_sub_meas, hχ_le_Y,
    map_eq_bernoulliProdMeasure_of_pair hχ_meas hind_χPair qUnit hχ_pair_law⟩

/-- **Quenched first domination**: for fixed environment $\xi$ and slab-selection sequence $X$ with
infinitely many retained slabs, assuming corridor ladder lower bounds `hY_lb`, double-transport
lower bounds `hZ_lb`, Liggett–Schonmann–Stacey threshold condition `hε₀_lss`, and exponent relation
$p^J \le \varepsilon^4$, the survival probability of the inhomogeneous defect bond percolation
`quenchedDefectBondMeasure p (fun n ↦ J * discardedRun X n)` is bounded above by the quenched
probability of an infinite renormalized open path from `originEvenSite`. -/
theorem quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath
    {pG : unitInterval} {β : ℝ} {L : ℕ} {w : ℤ} {ξ : EnvConfig} {X : ℕ → Bool}
    (hL : 1 ≤ L) (hw : 2 ≤ w) (hwβ : 3 * (w : ℝ) + 4 ≤ 2 * β)
    (hX : {k : ℕ | X k = true}.Infinite)
    {p : unitInterval} (hp_lt : (p : ℝ) < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {J : ℕ} (hJ : (p : ℝ) ^ J ≤ ε ^ 4)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_lss : Real.sqrt ε₀ ≤ lssThreshold renormEdgeDepDeg (p : ℝ))
    (hY_lb : ∀ v : EvenLatticeSite,
      ε ^ (2 * discardedRun X v.1.2) ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real (renormVertexOpen β L w X v))
    (hZ_lb : ∀ v : EvenLatticeSite,
      1 - Real.sqrt ε₀ ≤
        (quenchedMeasure pG orientedSiteCritUnit ξ).real
          (doubleTransportEvent β L (vertexTopMid β L X v))) :
    (quenchedDefectBondMeasure p (fun n ↦ J * discardedRun X n)).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite} ≤
      (quenchedMeasure pG orientedSiteCritUnit ξ).real
        {η | HasInfiniteRenormOpenPath β L w X η originEvenSite} := by
  classical
  let Q := quenchedExtMeasure pG ξ
  -- Step C: Conditional Liggett–Schonmann–Stacey domination producing `ψ`
  have hU₁_ext : Indep
      (renormYSigma β L w X ⊔
        ⨆ e, MeasurableSpace.comap (renormZtilde β L w X e) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (extU₁ n) inferInstance) Q :=
    indep_of_indep_of_le (indep_extSiteProj_extU₁Proj pG ξ)
      (sup_le (iSup_le (comap_renormY_le_extSiteProj β L w X))
        (iSup_le (comap_renormZtilde_le_extSiteProj β L w X)))
      (iSup_le fun n ↦ comap_comp_le extU₁Proj (measurable_pi_apply n))
  obtain ⟨ψ, hψ_meas, hψ_sub_meas, hψ_le, hψ_ind_mY, hψ_law⟩ :=
    exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent (renormYSigma_le β L w X) Q
      renormEdgeDepGraph renormEdgeDepDeg neighborSet_renormEdgeDepGraph_finite_and_ncard_le
      (isCondGraphDependent_renormZtilde hL hw hwβ hX) p hp_lt
      (condExp_renormZtilde_false_le hL hw hwβ hX hp_lt hε₀ hε₀_lss hZ_lb)
      measurable_extU₁ (iIndepFun_extU₁ pG ξ) (map_extU₁_eq_volume pG ξ) hU₁_ext
  -- Step D: Corridor-cost sharing `χ` and independence from `ψ`
  have hε1 : ε ≤ 1 := hε_half.trans (by norm_num)
  let qUnit : EvenLatticeSite → unitInterval := fun v ↦
    ⟨ε ^ (4 * discardedRun X v.1.2), pow_nonneg hε0.le _, pow_le_one₀ hε0.le hε1⟩
  obtain ⟨χ, hχ_meas, hχ_sub_meas, hχ_le_Y, hχ_law⟩ :=
    exists_corridorSplit_bernoulliProdMeasure hL hw hwβ hX hε0 hε_half hY_lb
  have hind_χ_ψ : Indep (MeasurableSpace.comap (fun ω e ↦ χ e ω) inferInstance)
      (MeasurableSpace.comap (fun ω e ↦ ψ e ω) inferInstance) Q := by
    let mψ : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ MeasurableSpace.comap (fun ω e ↦ ψ e ω) inferInstance
    let mU₂_all : Unit → MeasurableSpace QuenchedExtSpace :=
      fun _ ↦ MeasurableSpace.comap extU₂Proj inferInstance
    have hmY_le_fst : renormYSigma β L w X ≤
        MeasurableSpace.comap (Prod.fst : QuenchedExtSpace → _) inferInstance :=
      iSup_le fun v ↦ (comap_renormY_le_extSiteProj β L w X v).trans
        (comap_comp_le Prod.fst measurable_fst)
    have hmψ_le_fst : mψ () ≤
        MeasurableSpace.comap (Prod.fst : QuenchedExtSpace → _) inferInstance := by
      refine (measurable_pi_sub hψ_sub_meas).comap_le.trans (sup_le (sup_le hmY_le_fst ?_) ?_)
      · exact iSup_le fun e ↦ (comap_renormZtilde_le_extSiteProj β L w X e).trans
          (comap_comp_le Prod.fst measurable_fst)
      · exact iSup_le fun n ↦ (comap_comp_le extU₁Proj (measurable_pi_apply n)).trans
          (comap_comp_le Prod.fst measurable_snd)
    have hind_U₂_mYψ : Indep (mU₂_all ()) (renormYSigma β L w X ⊔ mψ ()) Q :=
      indep_of_indep_of_le (indep_fst_extU₂Proj pG ξ).symm le_rfl (sup_le hmY_le_fst hmψ_le_fst)
    have hind_mYU₂_ψ : Indep (renormYSigma β L w X ⊔ mU₂_all ()) (mψ ()) Q :=
      Indep.sup_left hψ_ind_mY hind_U₂_mYψ (renormYSigma_le β L w X) measurable_extU₂Proj.comap_le
        (measurable_pi_iff.mpr hψ_meas).comap_le
    exact indep_of_indep_of_le_left hind_mYU₂_ψ (measurable_pi_sub hχ_sub_meas).comap_le
  -- Step E: Combined bond field `B = χ && ψ`, law identification, and path comparison
  let B : QuenchedExtSpace → EvenLatticeSite × Bool → Bool := fun ω e ↦ χ e ω && ψ e ω
  have hB_meas : Measurable B :=
    measurable_pi_iff.mpr fun e ↦
      (measurable_of_countable fun r : Bool × Bool ↦ r.1 && r.2).comp
        ((hχ_meas e).prodMk (hψ_meas e))
  have hB_law : Q.map B =
      bernoulliProdMeasure (fun e : EvenLatticeSite × Bool ↦ qUnit e.1 * p) := by
    rw [bernoulliHomMeasure_def] at hψ_law
    exact map_and_eq_bernoulliProdMeasure_of_indep (measurable_pi_iff.mpr hχ_meas)
      (measurable_pi_iff.mpr hψ_meas) hχ_law hψ_law hind_χ_ψ
  have hp_dom : (fun e : EvenLatticeSite × Bool ↦
      (⟨(p : ℝ) ^ (1 + J * discardedRun X e.1.1.2),
        pow_nonneg p.2.1 _, pow_le_one₀ p.2.1 p.2.2⟩ : unitInterval)) ≤
      (fun e : EvenLatticeSite × Bool ↦ qUnit e.1 * p) := by
    intro e
    change (p : ℝ) ^ (1 + J * discardedRun X e.1.1.2) ≤ (qUnit e.1 : ℝ) * (p : ℝ)
    rw [mul_comm (qUnit e.1 : ℝ)]
    dsimp [qUnit]
    calc
      (p : ℝ) ^ (1 + J * discardedRun X e.1.1.2)
        = (p : ℝ) * ((p : ℝ) ^ J) ^ discardedRun X e.1.1.2 := by
          rw [pow_add, pow_one, pow_mul]
      _ ≤ (p : ℝ) * (ε ^ 4) ^ discardedRun X e.1.1.2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (pow_nonneg p.2.1 J) hJ _) p.2.1
      _ = (p : ℝ) * ε ^ (4 * discardedRun X e.1.1.2) := by rw [← pow_mul]
  have hpath_incl : B ⁻¹' {b | HasInfiniteOrientedBondRay b originEvenSite} ⊆
      extSiteProj ⁻¹' {η | HasInfiniteRenormOpenPath β L w X η originEvenSite} := by
    rintro ω ⟨γ, h0, hstep⟩
    choose d hd_eq hd_open using hstep
    have hY_path : ∀ n : ℕ, renormY β L w X (γ n) ω = true := by
      intro n
      have hχn : χ (γ n, d n) ω = true := ((Bool.and_eq_true _ _).mp (hd_open n)).1
      exact Bool.le_iff_imp.mp (hχ_le_Y (γ n, d n) ω) hχn
    refine ⟨γ, h0, fun n ↦ decide_eq_true_iff.mp (hY_path n), fun n ↦ ⟨d n, hd_eq n, ?_⟩⟩
    have hψn : ψ (γ n, d n) ω = true := ((Bool.and_eq_true _ _).mp (hd_open n)).2
    have hZtn : renormZtilde β L w X (γ n, d n) ω = true :=
      Bool.le_iff_imp.mp (hψ_le (γ n, d n) ω) hψn
    have hYn : renormY β L w X (γ n) ω = true := hY_path n
    have hYn1 : renormY β L w X (stepTarget (γ n) (d n)) ω = true :=
      hd_eq n ▸ hY_path (n + 1)
    dsimp [renormZtilde] at hZtn
    rw [hYn, hYn1] at hZtn
    exact decide_eq_true_iff.mp hZtn
  calc
    (quenchedDefectBondMeasure p (fun n ↦ J * discardedRun X n)).real
        {ω | HasInfiniteOrientedBondRay ω originEvenSite}
      ≤ (bernoulliProdMeasure (fun e : EvenLatticeSite × Bool ↦ qUnit e.1 * p)).real
          {ω | HasInfiniteOrientedBondRay ω originEvenSite} := by
        rw [quenchedDefectBondMeasure_def]
        exact bernoulliProdMeasure_real_mono_of_isUpperSet hp_dom
          (isUpperSet_hasInfiniteOrientedBondRay originEvenSite)
          (measurableSet_hasInfiniteOrientedBondRay originEvenSite)
    _ = Q.real (B ⁻¹' {ω | HasInfiniteOrientedBondRay ω originEvenSite}) := by
        rw [← hB_law, map_measureReal_apply hB_meas
          (measurableSet_hasInfiniteOrientedBondRay originEvenSite)]
    _ ≤ Q.real (extSiteProj ⁻¹' {η | HasInfiniteRenormOpenPath β L w X η originEvenSite}) :=
        ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono hpath_incl)
    _ = (quenchedMeasure pG orientedSiteCritUnit ξ).real
          {η | HasInfiniteRenormOpenPath β L w X η originEvenSite} := by
        rw [← map_measureReal_apply measurable_extSiteProj
          (measurableSet_hasInfiniteRenormOpenPath β L w X originEvenSite),
          map_extSiteProj_quenchedExtMeasure]

end QuenchedFirstDomination

end Papers.arxiv_2610_18312

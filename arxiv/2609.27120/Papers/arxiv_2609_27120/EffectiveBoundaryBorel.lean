module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2609_27120.Reducibility

/-!
# Borel and Standard-Borel Structure on `EffectiveBoundary` and `TotalEffectiveBoundary`

This module equips `EffectiveBoundary p` and `TotalEffectiveBoundary X` with measurable space
structures compatible with measure-theoretic conditional mutual information:

1. `EffectiveBoundary p` receives the quotient σ-algebra from `X → ℝ` via `effectiveOfWeight p`.
2. For every finite outcome space `X`, `TotalEffectiveBoundary X` embeds injectively into
   `(X → ℝ) × (X → ℝ)` via the canonical $L^2$-normalized unit-sphere representative
   `totalEffectiveEmbed`. Its range is a Borel subset of `(X → ℝ) × (X → ℝ)`, so the pullback
   σ-algebra `instMeasurableSpaceTotalEffectiveBoundary` makes `TotalEffectiveBoundary X` a
   `StandardBorelSpace` (`instStandardBorelSpaceTotalEffectiveBoundary`).
3. Measurability of `effectiveBoundary`, `aemeasurable_effectiveBoundary`, `effectiveOfOutput`,
   `totalEffectiveMk`, `dbciOperator`, `dbciOfEffective`, and `totalDBCI` holds for arbitrary
   measurable spaces `Ω`.

## Main declarations

- `Papers.arxiv_2609_27120.instMeasurableSpaceEffectiveBoundary`,
  `Papers.arxiv_2609_27120.totalEffectiveEmbed`: quotient σ-algebra and canonical Borel embedding.
- `Papers.arxiv_2609_27120.instMeasurableSpaceTotalEffectiveBoundary`,
  `Papers.arxiv_2609_27120.instStandardBorelSpaceTotalEffectiveBoundary`,
  `Papers.arxiv_2609_27120.instNonemptyTotalEffectiveBoundary`: Borel and standard-Borel instances.
- `Papers.arxiv_2609_27120.measurable_effectiveBoundary`,
  `Papers.arxiv_2609_27120.aemeasurable_effectiveBoundary`,
  `Papers.arxiv_2609_27120.measurable_totalEffectiveMk`,
  `Papers.arxiv_2609_27120.measurable_pair_effectiveOfOutput`,
  `Papers.arxiv_2609_27120.measurable_totalDBCI`,
  `Papers.arxiv_2609_27120.measurable_totalEffectiveFst`: measurability API.

## Formalization Notes

- Pullback along `totalEffectiveEmbed` avoids `Sigma.instMeasurableSpace` (which would include
  arbitrary `V ×ˢ Set.univ` for non-Borel `V` and break measurability of `effectiveBoundary` and
  standard-Borel structure).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open scoped BigOperators Topology
open MeasureTheory

section MeasurableInstances

variable {X : Type*}

/-- Quotient measurable space on `EffectiveBoundary p`. -/
instance instMeasurableSpaceEffectiveBoundary (p : X → ℝ) :
    MeasurableSpace (EffectiveBoundary p) :=
  @Quotient.instMeasurableSpace (X → ℝ) (supportPropSetoid p) inferInstance

/-- `effectiveOfWeight p` is measurable into the quotient σ-algebra. -/
lemma measurable_effectiveOfWeight (p : X → ℝ) :
    Measurable (effectiveOfWeight p) :=
  fun _ hs ↦ hs

/-- Canonical $L^2$-normalized unit-sphere representative of a backward weight `b` on
`Function.support p`. -/
def unitSphereRep [Fintype X] (p b : X → ℝ) (x : X) : ℝ :=
  if p x = 0 then 0 else
    let r := Real.sqrt (∑ y : X, if p y = 0 then 0 else b y ^ 2)
    if r = 0 then 0 else b x / r

private lemma supportProportional_unitSphereRep [Fintype X] (p b : X → ℝ) :
    SupportProportional p b (unitSphereRep p b) := by
  let S : ℝ := ∑ y : X, if p y = 0 then 0 else b y ^ 2
  let r : ℝ := Real.sqrt S
  by_cases hr : r = 0
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hpx : p x ≠ 0 := hx
    have hS0 : S = 0 := by
      have hSnn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
      have hsq : r ^ 2 = S := Real.sq_sqrt hSnn
      rw [hr] at hsq
      simpa using hsq.symm
    have hterm : ∀ y ∈ Finset.univ, (if p y = 0 then 0 else b y ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by split_ifs <;> positivity).mp hS0
    have hbx : b x = 0 := by
      have hx0 := hterm x (Finset.mem_univ x)
      simp only [hpx, ↓reduceIte] at hx0
      exact sq_eq_zero_iff.mp hx0
    simp only [unitSphereRep, hpx, ↓reduceIte, r, S, hr, mul_zero, hbx]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg S) (Ne.symm hr)
    refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
    have hpx : p x ≠ 0 := hx
    simp only [unitSphereRep, hpx, ↓reduceIte, S, r, hr]
    exact (mul_div_cancel₀ _ hr).symm

private lemma unitSphereRep_eq_of_supportProportional [Fintype X] {p b b' : X → ℝ}
    (h : SupportProportional p b b') :
    unitSphereRep p b = unitSphereRep p b' := by
  obtain ⟨c, hc, hprop⟩ := h
  ext x
  by_cases hpx : p x = 0
  · simp [unitSphereRep, hpx]
  · have hsum : (∑ y : X, if p y = 0 then 0 else b y ^ 2) =
        c ^ 2 * ∑ y : X, if p y = 0 then 0 else b' y ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hpy : p y = 0
      · simp [hpy]
      · simp only [hpy, ↓reduceIte, hprop y hpy]
        ring
    have hr : Real.sqrt (∑ y : X, if p y = 0 then 0 else b y ^ 2) =
        c * Real.sqrt (∑ y : X, if p y = 0 then 0 else b' y ^ 2) := by
      rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    simp only [unitSphereRep, hpx, ↓reduceIte, hr, mul_eq_zero, hc.ne', false_or]
    split_ifs with hr'
    · rfl
    · rw [hprop x hpx, mul_div_mul_left _ _ hc.ne']

/-- Descended canonical unit-sphere representative on `EffectiveBoundary p`. -/
private def unitSphereRepQuot [Fintype X] (p : X → ℝ) : EffectiveBoundary p → (X → ℝ) :=
  Quotient.lift (unitSphereRep p) fun _ _ h ↦ unitSphereRep_eq_of_supportProportional h

@[simp]
private lemma unitSphereRepQuot_effectiveOfWeight [Fintype X] (p b : X → ℝ) :
    unitSphereRepQuot p (effectiveOfWeight p b) = unitSphereRep p b :=
  rfl

private lemma measurable_unitSphereRep [Fintype X] (p : X → ℝ) :
    Measurable (unitSphereRep p) := by
  refine Measurable.of_eval fun x ↦ ?_
  by_cases hpx : p x = 0
  · simp [unitSphereRep, hpx]
  · have hS : Measurable fun b : X → ℝ ↦ ∑ y : X, if p y = 0 then 0 else b y ^ 2 :=
      Finset.measurable_sum _ fun y _ ↦ by
        by_cases hpy : p y = 0
        · simp [hpy]
        · simpa [hpy] using ((measurable_pi_apply y).pow_const 2)
    have hr : Measurable fun b : X → ℝ ↦
        Real.sqrt (∑ y : X, if p y = 0 then 0 else b y ^ 2) :=
      hS.sqrt
    simp only [unitSphereRep, hpx, ↓reduceIte]
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      ((measurable_pi_apply x).div hr)

private lemma measurable_unitSphereRep_pair [Fintype X] :
    Measurable (fun pb : (X → ℝ) × (X → ℝ) ↦ unitSphereRep pb.1 pb.2) := by
  refine Measurable.of_eval fun x ↦ ?_
  have hp : ∀ y : X, Measurable fun pb : (X → ℝ) × (X → ℝ) ↦ pb.1 y := fun y ↦
    (measurable_pi_apply y).comp measurable_fst
  have hb : ∀ y : X, Measurable fun pb : (X → ℝ) × (X → ℝ) ↦ pb.2 y := fun y ↦
    (measurable_pi_apply y).comp measurable_snd
  have hS : Measurable fun pb : (X → ℝ) × (X → ℝ) ↦
      ∑ y : X, if pb.1 y = 0 then 0 else pb.2 y ^ 2 :=
    Finset.measurable_sum _ fun y _ ↦
      Measurable.ite (measurableSet_eq_fun (hp y) measurable_const) measurable_const
        ((hb y).pow_const 2)
  have hr : Measurable fun pb : (X → ℝ) × (X → ℝ) ↦
      Real.sqrt (∑ y : X, if pb.1 y = 0 then 0 else pb.2 y ^ 2) :=
    hS.sqrt
  simp only [unitSphereRep]
  exact Measurable.ite (measurableSet_eq_fun (hp x) measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      ((hb x).div hr))

/-- Canonical injective embedding of `TotalEffectiveBoundary X` into `(X → ℝ) × (X → ℝ)`. -/
def totalEffectiveEmbed [Fintype X] (q : TotalEffectiveBoundary X) : (X → ℝ) × (X → ℝ) :=
  (q.1, unitSphereRepQuot q.1 q.2)

private lemma totalEffectiveEmbed_injective [Fintype X] :
    Function.Injective (totalEffectiveEmbed (X := X)) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  have hp : p₁ = p₂ := congrArg Prod.fst h
  subst hp
  induction q₁ using Quotient.inductionOn with
  | h b₁ =>
    induction q₂ using Quotient.inductionOn with
    | h b₂ =>
      have hu : unitSphereRep p₁ b₁ = unitSphereRep p₁ b₂ := congrArg Prod.snd h
      have h1 := supportProportional_unitSphereRep p₁ b₁
      have h2 := supportProportional_unitSphereRep p₁ b₂
      rw [hu] at h1
      have hprop := supportProportional_trans h1 (supportProportional_symm h2)
      exact congrArg (Sigma.mk p₁) ((effectiveOfWeight_eq_iff p₁ b₁ b₂).mpr hprop)

private lemma range_totalEffectiveEmbed_eq [Fintype X] :
    Set.range (totalEffectiveEmbed (X := X)) =
      {pu : (X → ℝ) × (X → ℝ) |
        (∀ x : X, pu.1 x = 0 → pu.2 x = 0) ∧
          ((∀ x : X, pu.2 x = 0) ∨ ∑ y : X, pu.2 y ^ 2 = 1)} := by
  ext ⟨p, u⟩
  constructor
  · rintro ⟨⟨p', q⟩, h⟩
    have hp : p' = p := congrArg Prod.fst h
    subst p'
    induction q using Quotient.inductionOn with
    | h b =>
      have hu : unitSphereRep p b = u := congrArg Prod.snd h
      subst u
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · dsimp only at hx
        simp [unitSphereRep, hx]
      · dsimp only
        let S : ℝ := ∑ y : X, if p y = 0 then 0 else b y ^ 2
        let r : ℝ := Real.sqrt S
        by_cases hr : r = 0
        · left
          intro x
          by_cases hx : p x = 0 <;> simp [unitSphereRep, hx, S, r, hr]
        · right
          have hSnn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
          have hr2 : r ^ 2 = S := Real.sq_sqrt hSnn
          calc
            ∑ y : X, unitSphereRep p b y ^ 2
                = ∑ y : X, (if p y = 0 then 0 else b y ^ 2) / r ^ 2 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              by_cases hy : p y = 0
              · simp [unitSphereRep, hy]
              · simp [unitSphereRep, hy, S, r, hr, div_pow]
            _ = S / r ^ 2 := by rw [← Finset.sum_div]
            _ = 1 := by
              rw [hr2, div_self]
              intro h0
              exact hr (by simp [r, h0])
  · rintro ⟨hzero, hnorm⟩
    dsimp only at hzero hnorm
    refine ⟨⟨p, effectiveOfWeight p u⟩, ?_⟩
    simp only [totalEffectiveEmbed, unitSphereRepQuot_effectiveOfWeight]
    congr 1
    ext x
    have hS : (∑ y : X, if p y = 0 then 0 else u y ^ 2) = ∑ y : X, u y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · simp [hzero y hy]
      · rfl
    rcases hnorm with hall0 | hsum1
    · have hS0 : (∑ y : X, u y ^ 2) = 0 := by simp [hall0]
      simp [unitSphereRep, hS, hS0, hall0 x]
    · by_cases hpx : p x = 0
      · simp [unitSphereRep, hpx, hzero x hpx]
      · simp [unitSphereRep, hpx, hS, hsum1]

private lemma measurableSet_range_totalEffectiveEmbed [Fintype X] :
    MeasurableSet (Set.range (totalEffectiveEmbed (X := X))) := by
  rw [range_totalEffectiveEmbed_eq]
  have h1 : MeasurableSet {pu : (X → ℝ) × (X → ℝ) | ∀ x : X, pu.1 x = 0 → pu.2 x = 0} := by
    have heq : {pu : (X → ℝ) × (X → ℝ) | ∀ x : X, pu.1 x = 0 → pu.2 x = 0} =
        ⋂ x : X, ({pu : (X → ℝ) × (X → ℝ) | pu.1 x = 0}ᶜ ∪
          {pu : (X → ℝ) × (X → ℝ) | pu.2 x = 0}) := by
      ext pu
      simp [imp_iff_not_or]
    rw [heq]
    refine MeasurableSet.iInter fun x ↦ MeasurableSet.union ?_ ?_
    · exact (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst)
        measurable_const).compl
    · exact measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const
  have h2 : MeasurableSet
      {pu : (X → ℝ) × (X → ℝ) | (∀ x : X, pu.2 x = 0) ∨ ∑ y : X, pu.2 y ^ 2 = 1} := by
    have h2a : MeasurableSet {pu : (X → ℝ) × (X → ℝ) | ∀ x : X, pu.2 x = 0} := by
      have heq : {pu : (X → ℝ) × (X → ℝ) | ∀ x : X, pu.2 x = 0} =
          ⋂ x : X, {pu : (X → ℝ) × (X → ℝ) | pu.2 x = 0} := by
        ext pu; simp
      rw [heq]
      exact MeasurableSet.iInter fun x ↦
        measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const
    have h2b : MeasurableSet {pu : (X → ℝ) × (X → ℝ) | ∑ y : X, pu.2 y ^ 2 = 1} :=
      measurableSet_eq_fun
        (Finset.measurable_sum _ fun y _ ↦
          ((measurable_pi_apply y).comp measurable_snd).pow_const 2)
        measurable_const
    exact h2a.union h2b
  exact h1.inter h2

/-- Borel measurable space on `TotalEffectiveBoundary X` pulled back along `totalEffectiveEmbed`. -/
instance instMeasurableSpaceTotalEffectiveBoundary [Fintype X] :
    MeasurableSpace (TotalEffectiveBoundary X) :=
  MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance

private lemma standardBorel_of_measurableEquiv {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] [StandardBorelSpace β] (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let _ := upgradeStandardBorel β
  let _ : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have hind : Topology.IsInducing (e : α → β) := ⟨rfl⟩
  let f : α → β := e
  have hhomeo : α ≃ₜ β :=
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_induced_dom
      continuous_invFun := hind.continuous_iff.mpr (by
        have heq : f ∘ e.invFun = id := funext e.right_inv
        rw [heq]
        exact continuous_id) }
  have hpol : PolishSpace α := hhomeo.isClosedEmbedding.polishSpace
  have hborel : BorelSpace α := by
    constructor
    have hbb : mβ = borel β := BorelSpace.measurable_eq
    have hcomap : mα = MeasurableSpace.comap f mβ := by
      ext s
      refine ⟨fun hs ↦ ⟨e '' s, ?_, ?_⟩, fun ⟨t, ht, hts⟩ ↦ ?_⟩
      · rw [show e '' s = e.symm ⁻¹' s from e.toEquiv.image_eq_preimage_symm s]
        exact e.symm.measurable hs
      · exact e.toEquiv.preimage_image s
      · rw [← hts]
        exact e.measurable ht
    rw [hcomap, hbb, ← borel_comap]
  exact ⟨⟨_, hborel, hpol⟩⟩

/-- `TotalEffectiveBoundary X` is a `StandardBorelSpace` for every finite outcome space `X`. -/
instance instStandardBorelSpaceTotalEffectiveBoundary [Fintype X] :
    StandardBorelSpace (TotalEffectiveBoundary X) := by
  let e0 : TotalEffectiveBoundary X ≃ Set.range (totalEffectiveEmbed (X := X)) :=
    Equiv.ofInjective (totalEffectiveEmbed (X := X)) totalEffectiveEmbed_injective
  have he_meas : Measurable e0 := by
    change Measurable[MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance] e0
    refine measurable_iff_comap_le.mpr ?_
    change MeasurableSpace.comap e0 (MeasurableSpace.comap Subtype.val inferInstance) ≤
      MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  have he_symm_meas : Measurable e0.symm := by
    change @Measurable _ _ _
      (MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance) e0.symm
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hpre : e0.symm ⁻¹' (totalEffectiveEmbed ⁻¹' t) = Subtype.val ⁻¹' t := by
      ext ⟨y, x, rfl⟩
      simp [e0]
    rw [hpre]
    exact ht.preimage measurable_subtype_coe
  let e : TotalEffectiveBoundary X ≃ᵐ Set.range (totalEffectiveEmbed (X := X)) :=
    { toEquiv := e0
      measurable_toFun := he_meas
      measurable_invFun := he_symm_meas }
  have : StandardBorelSpace (Set.range (totalEffectiveEmbed (X := X))) :=
    measurableSet_range_totalEffectiveEmbed.standardBorel
  exact standardBorel_of_measurableEquiv e

/-- `TotalEffectiveBoundary X` is nonempty for every type `X`. -/
instance instNonemptyTotalEffectiveBoundary : Nonempty (TotalEffectiveBoundary X) :=
  ⟨⟨0, effectiveOfWeight 0 0⟩⟩

/-- Canonical pairing into `TotalEffectiveBoundary X` preserving the
`TotalEffectiveBoundary` type. -/
@[expose]
def totalEffectiveMk (p : X → ℝ) (q : EffectiveBoundary p) : TotalEffectiveBoundary X :=
  ⟨p, q⟩

/-- Definitional unfolding of `totalEffectiveMk`. -/
lemma totalEffectiveMk_eq (p : X → ℝ) (q : EffectiveBoundary p) :
    totalEffectiveMk p q = ⟨p, q⟩ :=
  rfl

/-- `totalEffectiveEmbed` is measurable into `(X → ℝ) × (X → ℝ)`. -/
lemma measurable_totalEffectiveEmbed [Fintype X] :
    Measurable (totalEffectiveEmbed (X := X)) :=
  measurable_iff_comap_le.mpr le_rfl

/-- First projection `(q : TotalEffectiveBoundary X) ↦ q.1` is measurable. -/
lemma measurable_totalEffectiveFst [Fintype X] :
    Measurable (fun q : TotalEffectiveBoundary X ↦ q.1) :=
  measurable_fst.comp measurable_totalEffectiveEmbed

/-- `totalEffectiveMk p` is measurable `EffectiveBoundary p → TotalEffectiveBoundary X`. -/
lemma measurable_totalEffectiveMk [Fintype X] (p : X → ℝ) :
    Measurable (totalEffectiveMk p) := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap (totalEffectiveMk p)
      (MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  have hcomp : (totalEffectiveEmbed (X := X) ∘ totalEffectiveMk p) =
      fun q : EffectiveBoundary p ↦ (p, unitSphereRepQuot p q) := rfl
  rw [hcomp]
  exact measurable_const.prodMk fun _ hs ↦ (measurable_unitSphereRep p) hs

/-- `effectiveBoundary P B` is measurable whenever `P` and `B` are measurable. -/
lemma measurable_effectiveBoundary [Fintype X] {Ω : Type*} [MeasurableSpace Ω]
    {P B : Ω → X → ℝ} (hP : Measurable P) (hB : Measurable B) :
    Measurable (effectiveBoundary P B) := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap (effectiveBoundary P B)
      (MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  have hcomp : (totalEffectiveEmbed (X := X) ∘ effectiveBoundary P B) =
      fun ω ↦ (P ω, unitSphereRep (P ω) (B ω)) := rfl
  rw [hcomp]
  exact hP.prodMk (measurable_unitSphereRep_pair.comp (hP.prodMk hB))

/-- `effectiveBoundary P B` is `AEMeasurable` whenever `P` and `B` are `AEMeasurable`. -/
lemma aemeasurable_effectiveBoundary [Fintype X] {Ω : Type*} [MeasurableSpace Ω]
    {law : Measure Ω} {P B : Ω → X → ℝ}
    (hP : AEMeasurable P law) (hB : AEMeasurable B law) :
    AEMeasurable (effectiveBoundary P B) law := by
  refine ⟨effectiveBoundary (hP.mk P) (hB.mk B),
    measurable_effectiveBoundary hP.measurable_mk hB.measurable_mk, ?_⟩
  filter_upwards [hP.ae_eq_mk, hB.ae_eq_mk] with ω h1 h2
  rw [effectiveBoundary_def, effectiveBoundary_def, h1, h2]

/-- `effectiveOfOutput p` is measurable `(X → ℝ) → EffectiveBoundary p`. -/
lemma measurable_effectiveOfOutput (p : X → ℝ) :
    Measurable (effectiveOfOutput p) := by
  have heq : effectiveOfOutput p = effectiveOfWeight p ∘ fun d x ↦ d x / p x :=
    funext fun d ↦ effectiveOfOutput_def p d
  have hdiv : Measurable (fun (d : X → ℝ) (x : X) ↦ d x / p x) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply (X := fun _ ↦ ℝ) x).div_const (p x)
  rw [heq]
  exact (measurable_effectiveOfWeight p).comp hdiv

/-- Joint recovery map `(p, d) ↦ totalEffectiveMk p (effectiveOfOutput p d)` is measurable. -/
lemma measurable_pair_effectiveOfOutput [Fintype X] :
    Measurable (fun pd : (X → ℝ) × (X → ℝ) ↦
      totalEffectiveMk pd.1 (effectiveOfOutput pd.1 pd.2)) := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap
      (fun pd : (X → ℝ) × (X → ℝ) ↦ totalEffectiveMk pd.1 (effectiveOfOutput pd.1 pd.2))
      (MeasurableSpace.comap (totalEffectiveEmbed (X := X)) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  have hcomp : (totalEffectiveEmbed (X := X) ∘ fun pd : (X → ℝ) × (X → ℝ) ↦
      totalEffectiveMk pd.1 (effectiveOfOutput pd.1 pd.2)) =
      fun pd : (X → ℝ) × (X → ℝ) ↦
        (pd.1, unitSphereRep pd.1 (fun x ↦ pd.2 x / pd.1 x)) := rfl
  rw [hcomp]
  have hdiv : Measurable fun pd : (X → ℝ) × (X → ℝ) ↦ (fun x ↦ pd.2 x / pd.1 x) :=
    Measurable.of_eval fun x ↦
      ((measurable_pi_apply x).comp measurable_snd).div
        ((measurable_pi_apply x).comp measurable_fst)
  exact measurable_fst.prodMk (measurable_unitSphereRep_pair.comp (measurable_fst.prodMk hdiv))

/-- `dbciOperator p` is measurable `(X → ℝ) → (X → ℝ)` for finite `X`. -/
lemma measurable_dbciOperator_right [Fintype X] (p : X → ℝ) :
    Measurable (dbciOperator p) := by
  refine Measurable.of_eval fun x ↦ ?_
  simp only [dbciOperator_apply]
  have hnum : Measurable fun b : X → ℝ ↦ p x * b x :=
    measurable_const.mul (measurable_pi_apply x)
  have hden : Measurable fun b : X → ℝ ↦ ∑ y : X, p y * b y :=
    Finset.measurable_sum _ fun y _ ↦ measurable_const.mul (measurable_pi_apply y)
  exact hnum.div hden

/-- `dbciOfEffective p` is measurable `EffectiveBoundary p → (X → ℝ)`. -/
lemma measurable_dbciOfEffective [Fintype X] (p : X → ℝ) :
    Measurable (dbciOfEffective p) :=
  fun _ hs ↦ measurable_dbciOperator_right p hs

/-- Evaluation `totalDBCI` is measurable `TotalEffectiveBoundary X → (X → ℝ)`. -/
lemma measurable_totalDBCI [Fintype X] :
    Measurable (totalDBCI (X := X)) := by
  have heq : totalDBCI (X := X) =
      (fun pu : (X → ℝ) × (X → ℝ) ↦ dbciOperator pu.1 pu.2) ∘ totalEffectiveEmbed := by
    ext q x
    rcases q with ⟨p, q'⟩
    induction q' using Quotient.inductionOn with
    | h b =>
      change dbciOfEffective p (effectiveOfWeight p b) x =
        dbciOperator p (unitSphereRepQuot p (effectiveOfWeight p b)) x
      rw [dbciOfEffective_effectiveOfWeight, unitSphereRepQuot_effectiveOfWeight,
        dbciOperator_eq_of_supportProportional (supportProportional_unitSphereRep p b)]
  rw [heq]
  refine Measurable.comp ?_ measurable_totalEffectiveEmbed
  refine Measurable.of_eval fun x ↦ ?_
  have hnum : Measurable fun pu : (X → ℝ) × (X → ℝ) ↦ pu.1 x * pu.2 x :=
    ((measurable_pi_apply x).comp measurable_fst).mul
      ((measurable_pi_apply x).comp measurable_snd)
  have hden : Measurable fun pu : (X → ℝ) × (X → ℝ) ↦ ∑ y : X, pu.1 y * pu.2 y :=
    Finset.measurable_sum _ fun y _ ↦
      ((measurable_pi_apply y).comp measurable_fst).mul
        ((measurable_pi_apply y).comp measurable_snd)
  simp only [dbciOperator_apply]
  exact hnum.div hden

end MeasurableInstances

end Papers.arxiv_2609_27120

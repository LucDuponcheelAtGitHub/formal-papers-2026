module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_06299.Filtration

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Exact Marked Renewal, Bernoulli Jump Indicators, and Conditional Projective Marks

This module proves the exact marked renewal theorem for minimal common-denominator profiles of
independent Haar-random fractional Laurent series in $\mathfrak{p}^r$, showing that the residual
vectors $(\rho_n^{(r)})_{n \ge 0}$ are mutually independent and uniformly distributed on $F^r$,
the jump indicators $(J_n^{(r)})_{n \ge 0}$ are mutually independent Bernoulli variables with
parameter $p_r = 1 - q^{-r}$ (with each $J_n^{(r)}$ independent of $\mathcal{F}_{T_n}$), and the
projective residual mark $[\rho_n^{(r)}] \in \mathbb{P}^{r-1}(\mathbb{F}_q)$ is conditionally
uniform given $J_n^{(r)} = 1$, adapted from Sanghoon Kwon, *Exact Renewal Laws for Minimal
Common-Denominator Profiles in Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Countable cylinder independence utilities**: `measure_eq_of_singleton_countable`,
  `iIndepFun_of_cylinder_countable`, `discreteMeasurableSpace_fin_pi`.
- **Exact marked renewal and Bernoulli jump indicators**: `haarProd_residualVec_cylinder`,
  `measurable_residualVec_of_measurableSpace`, `iIndepFun_residualVec`, `hasLaw_residualVec`,
  `jumpProb`, `coe_jumpProb`, `jumpProb_pos`, `jumpProb_lt_one`, `haarProd_inter_jumpInd_eq_zero`,
  `haarProd_inter_jumpInd_eq_one`, `haarProd_real_inter_jumpInd_eq_one`,
  `haarProd_jumpInd_eq_zero`, `haarProd_jumpInd_eq_one`, `haarProd_real_jumpInd_eq_one`,
  `measurable_jumpInd_stopped_add_one`, `measurable_jumpInd`, `indepFun_jumpInd_stopped`,
  `iIndepFun_jumpInd`, and `hasLaw_jumpInd`.
- **Conditional projective residual marks**: `instMeasurableSpaceProjectivization`,
  `instDiscreteMeasurableSpaceProjectivization`, `natCard_projectivization`,
  `natCard_projectivization_pos`, `lineFinset`, `mem_lineFinset_iff`,
  `haarProd_inter_residualVec_projectivization_eq`, and `cond_residualVec_projectivization_eq`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 1 (`\label{thm:intro-renewal}`): i.i.d. uniform residual law, i.i.d. Bernoulli jump
  indicators, and conditional uniformity of $[\rho_n^{(r)}] \in \mathbb{P}^{r-1}(\mathbb{F}_q)$
  given $J_n^{(r)} = 1$ (`cond_residualVec_projectivization_eq`).
- Section 4 (`\label{thm:renewal}`): exact marked renewal (`haarProd_residualVec_cylinder`,
  `iIndepFun_residualVec`, `hasLaw_residualVec`, `iIndepFun_jumpInd`, `hasLaw_jumpInd`,
  `indepFun_jumpInd_stopped`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2608_06299

section CountableIndependence

/-- Two measures on a countable discrete measurable space coincide whenever they agree on all
singletons. -/
theorem measure_eq_of_singleton_countable {β : Type*} [Countable β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] {μ ν : Measure β} (h : ∀ b : β, μ {b} = ν {b}) : μ = ν := by
  ext s _
  have hs : s = ⋃ x : ↥s, ({x.1} : Set β) := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun hb ↦ ⟨b, hb, rfl⟩, fun ⟨a, ha, hba⟩ ↦ hba ▸ ha⟩
  have hdisj : Pairwise fun x₁ x₂ : ↥s ↦ Disjoint ({x₁.1} : Set β) {x₂.1} := by
    intro x₁ x₂ hne
    exact Set.disjoint_singleton.mpr fun heq ↦ hne (Subtype.ext heq)
  rw [hs, measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete),
    measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  exact tsum_congr fun x ↦ h x.1

/-- Mutual independence of a sequence of measurable maps into a countable measurable-singleton
codomain follows from finite-prefix singleton-cylinder factorization. -/
theorem iIndepFun_of_cylinder_countable {Ω β : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (X : ℕ → Ω → β) (hX : ∀ n, Measurable (X n))
    (hcyl : ∀ (M : ℕ) (c : Fin M → β),
      μ {ω | ∀ k : Fin M, X k.1 ω = c k} = ∏ k : Fin M, μ {ω | X k.1 ω = c k}) :
    iIndepFun X μ := by
  classical
  have hω₀ : Nonempty Ω := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hempty]
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  let b₀ : β := X 0 (Classical.arbitrary Ω)
  have hstep : ∀ (M m : ℕ), m ≤ M → ∀ (A : Fin M → Set β) (c : Fin M → β),
      (∀ k, MeasurableSet (A k)) → (∀ k : Fin M, m ≤ k.1 → A k = {c k}) →
      μ {ω | ∀ k : Fin M, X k.1 ω ∈ A k} = ∏ k : Fin M, μ (X k.1 ⁻¹' A k) := by
    intro M m
    induction m with
    | zero =>
      intro _ A c _ hAc
      have hset : {ω | ∀ k : Fin M, X k.1 ω ∈ A k} = {ω | ∀ k : Fin M, X k.1 ω = c k} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        exact forall_congr' fun k ↦ by rw [hAc k (Nat.zero_le _), Set.mem_singleton_iff]
      rw [hset, hcyl M c]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hAc k (Nat.zero_le _)]; rfl
    | succ m ih =>
      intro hmM A c hAm hAc
      let k₀ : Fin M := ⟨m, hmM⟩
      have hunion : {ω | ∀ k : Fin M, X k.1 ω ∈ A k} =
          ⋃ x : ↥(A k₀), {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x.1} k} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          refine ⟨⟨X m ω, h k₀⟩, fun k ↦ ?_⟩
          by_cases hk : k = k₀
          · subst hk; simp [k₀]
          · rw [Function.update_of_ne hk]; exact h k
        · rintro ⟨x, hx⟩ k
          by_cases hk : k = k₀
          · subst hk
            have hx₀ := hx k₀
            rw [Function.update_self, Set.mem_singleton_iff] at hx₀
            rw [hx₀]; exact x.2
          · have hxk := hx k
            rwa [Function.update_of_ne hk] at hxk
      have hdisj : Pairwise fun x₁ x₂ : ↥(A k₀) ↦ Disjoint
          {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x₁.1} k}
          {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x₂.1} k} := by
        intro x₁ x₂ hne
        refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Subtype.ext ?_)
        have e₁ := h₁ k₀; rw [Function.update_self, Set.mem_singleton_iff] at e₁
        have e₂ := h₂ k₀; rw [Function.update_self, Set.mem_singleton_iff] at e₂
        exact e₁.symm.trans e₂
      have hmeas_upd : ∀ (x : ↥(A k₀)) (k : Fin M),
          MeasurableSet (Function.update A k₀ {x.1} k) := by
        intro x k
        by_cases hk : k = k₀
        · subst hk; rw [Function.update_self]; exact measurableSet_singleton x.1
        · rw [Function.update_of_ne hk]; exact hAm k
      have hmeas_piece : ∀ x : ↥(A k₀),
          MeasurableSet {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x.1} k} := by
        intro x
        have heq : {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x.1} k} =
            ⋂ k : Fin M, X k.1 ⁻¹' Function.update A k₀ {x.1} k := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.iInter fun k ↦ hX k.1 (hmeas_upd x k)
      rw [hunion, measure_iUnion hdisj hmeas_piece]
      have hpiece_eq : ∀ x : ↥(A k₀),
          μ {ω | ∀ k : Fin M, X k.1 ω ∈ Function.update A k₀ {x.1} k} =
            μ (X m ⁻¹' {x.1}) * ∏ k ∈ Finset.univ.erase k₀, μ (X k.1 ⁻¹' A k) := by
        intro x
        rw [ih (Nat.le_of_succ_le hmM) (Function.update A k₀ {x.1})
          (Function.update c k₀ x.1) (hmeas_upd x) (by
            intro k hmk
            by_cases hk : k = k₀
            · subst hk; simp
            · have hk_ne : k.1 ≠ m := fun heq ↦ hk (Fin.ext heq)
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
              exact hAc k (by omega)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        congr 1
        · simp [k₀]
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp_rw [hpiece_eq, ENNReal.tsum_mul_right]
      have hpre_union : X m ⁻¹' A k₀ = ⋃ x : ↥(A k₀), X m ⁻¹' ({x.1} : Set β) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
        exact ⟨fun h ↦ ⟨X m ω, h, rfl⟩, fun ⟨a, ha, heq⟩ ↦ heq ▸ ha⟩
      have hpre_disj : Pairwise fun x₁ x₂ : ↥(A k₀) ↦
          Disjoint (X m ⁻¹' ({x₁.1} : Set β)) (X m ⁻¹' {x₂.1}) := by
        intro x₁ x₂ hne
        exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
      rw [← measure_iUnion hpre_disj (fun x ↦ hX m (measurableSet_singleton x.1)), ← hpre_union]
      change μ (X k₀.1 ⁻¹' A k₀) * ∏ k ∈ Finset.univ.erase k₀, μ (X k.1 ⁻¹' A k) =
        ∏ k : Fin M, μ (X k.1 ⁻¹' A k)
      exact Finset.mul_prod_erase Finset.univ
        (fun k : Fin M ↦ μ (X k.1 ⁻¹' A k)) (Finset.mem_univ k₀)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let M : ℕ := S.sup id + 1
  have hltM : ∀ i ∈ S, i < M := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let A : Fin M → Set β := fun k ↦ if k.1 ∈ S then sets k.1 else Set.univ
  have hAm : ∀ k : Fin M, MeasurableSet (A k) := by
    intro k; dsimp only [A]; split_ifs with hk
    · exact hsets k.1 hk
    · exact MeasurableSet.univ
  have hinter_eq : (⋂ i ∈ S, X i ⁻¹' sets i) = {ω | ∀ k : Fin M, X k.1 ω ∈ A k} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, A]
    constructor
    · intro h k; split_ifs with hk
      · exact h k.1 hk
      · trivial
    · intro h i hi
      have hk := h ⟨i, hltM i hi⟩
      simpa [hi] using hk
  rw [hinter_eq, hstep M M le_rfl A (fun _ ↦ b₀) hAm (fun k hk ↦ absurd k.2 (not_lt_of_ge hk)),
    Fin.prod_univ_eq_prod_range (fun m ↦ μ (X m ⁻¹' (if m ∈ S then sets m else Set.univ)))]
  symm
  refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans
    (Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (hltM i hi)) ?_)
  · simp only [hi, ↓reduceIte]
  · intro m _ hmS
    simp only [hmS, ↓reduceIte, Set.preimage_univ, measure_univ]

/-- A finite product of a finite discrete measurable space carries the discrete measurable space. -/
theorem discreteMeasurableSpace_fin_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (r : ℕ) :
    DiscreteMeasurableSpace (Fin r → α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨fun s ↦ ?_⟩
  have hs : s = ⋃ v ∈ s.toFinset, Set.univ.pi fun i : Fin r ↦ ({v i} : Set α) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_toFinset, Set.mem_univ_pi, Set.mem_singleton_iff,
      ← funext_iff]
    exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv⟩
  rw [hs]
  exact Finset.measurableSet_biUnion _ fun v _ ↦
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete

end CountableIndependence

section ProjectivizationMeasurable

/-- Scoped measurable space on `Projectivization K V` coinduced by `Projectivization.mk K`. -/
scoped instance instMeasurableSpaceProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [MeasurableSpace V] :
    MeasurableSpace (Projectivization K V) :=
  MeasurableSpace.map (fun v : {v : V // v ≠ 0} ↦ Projectivization.mk K v.1 v.2) inferInstance

/-- Scoped discrete measurable space on `Projectivization K V` when `V` is discrete. -/
scoped instance instDiscreteMeasurableSpaceProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    DiscreteMeasurableSpace (Projectivization K V) := by
  refine ⟨fun s ↦ ?_⟩
  let t : Set {v : V // v ≠ 0} :=
    (fun v : {v : V // v ≠ 0} ↦ Projectivization.mk K v.1 v.2) ⁻¹' s
  have ht : t = Subtype.val ⁻¹' (Subtype.val '' t) := by
    ext x
    simp
  change MeasurableSet t
  rw [ht]
  exact measurable_subtype_coe MeasurableSet.of_discrete

end ProjectivizationMeasurable

section MarkedRenewal

/-- Measurability of the residual vector $\rho_n^{(r)}$ on $\mathfrak{p}^r$ over a finite field. -/
theorem measurable_residualVec_of_measurableSpace {F : Type*} [Field F] [Finite F]
    [MeasurableSpace F] {r : ℕ} (n : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦ residualVec (toLaurentVec α) n) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact fun s _ ↦ (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _
    (@measurable_residualVec F _ _ r n s trivial)

/-- Measurability of the jump indicator $J_n^{(r)}$ on $\mathfrak{p}^r$ over a finite field. -/
theorem measurable_jumpInd {F : Type*} [Field F] [Finite F] {r : ℕ} (n : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦ jumpInd (toLaurentVec α) n) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro s _
  refine (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _ ?_
  have hpre : (fun α : Fin r → LaurentSeries.FracIdeal F ↦ jumpInd (toLaurentVec α) n) ⁻¹' s =
      (fun α ↦ residualVec (toLaurentVec α) n) ⁻¹'
        {v : Fin r → F | (if v ≠ 0 then 1 else 0) ∈ s} := by
    ext α
    simp [jumpInd_eq_ite_residualVec_ne_zero]
  rw [hpre]
  exact @measurable_residualVec F _ _ r n _ trivial

/-- Bernoulli jump probability $p_r = 1 - q^{-r} \in [0, 1]$ at each cancellation depth. -/
noncomputable def jumpProb (F : Type*) [Fintype F] (r : ℕ) : unitInterval :=
  ⟨1 - ((Fintype.card F : ℝ) ^ r)⁻¹, by
    by_cases h0 : Fintype.card F = 0
    · cases r with
      | zero => simp [h0]
      | succ k => simp [h0, zero_pow (Nat.succ_ne_zero k)]
    · have hq : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ r :=
        one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
      exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hq), sub_le_self _ (by positivity)⟩⟩

/-- Real coercion formula for `jumpProb`. -/
@[simp, grind =] theorem coe_jumpProb (F : Type*) [Fintype F] (r : ℕ) :
    ((jumpProb F r : unitInterval) : ℝ) = 1 - ((Fintype.card F : ℝ) ^ r)⁻¹ := by rfl

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Exact joint cylinder law of the first $M$ residual vectors:
$\mathbb{P}(\rho_0^{(r)} = a_0, \dots, \rho_{M-1}^{(r)} = a_{M-1}) = (q^{-r})^M$. -/
theorem haarProd_residualVec_cylinder (M : ℕ) (a : Fin M → Fin r → F) :
    haarProd F r {α | ∀ k : Fin M, residualVec (toLaurentVec α) k.1 = a k} =
      (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ M := by
  induction M with
  | zero =>
    have huniv : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin 0, residualVec (toLaurentVec α) k.1 = a k} = Set.univ := by
      ext α; simp
    rw [huniv, measure_univ, pow_zero]
  | succ M ih =>
    have hsplit : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin (M + 1), residualVec (toLaurentVec α) k.1 = a k} =
        {α | ∀ j : Fin M, residualVec (toLaurentVec α) j.1 = a (Fin.castSucc j)} ∩
          {α | residualVec (toLaurentVec α) M = a (Fin.last M)} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ h (Fin.castSucc j), h (Fin.last M)⟩,
        fun ⟨h₁, h₂⟩ k ↦ Fin.lastCases h₂ h₁ k⟩
    have hA_stopped :
        MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace]
          {α : Fin r → LaurentSeries.FracIdeal F |
            ∀ j : Fin M, residualVec (toLaurentVec α) j.1 = a (Fin.castSucc j)} := by
      have hiInter : {α : Fin r → LaurentSeries.FracIdeal F |
          ∀ j : Fin M, residualVec (toLaurentVec α) j.1 = a (Fin.castSucc j)} =
          ⋂ j : Fin M, {α | residualVec (toLaurentVec α) j.1 = a (Fin.castSucc j)} := by
        ext α; simp
      rw [hiInter]
      refine MeasurableSet.iInter (m :=
        (isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace) fun j ↦ ?_
      have hmono : (isStoppingTime_stopHorizon_add (F := F) (r := r) j.1 1).measurableSpace ≤
          (isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace :=
        IsStoppingTime.measurableSpace_mono
          (isStoppingTime_stopHorizon_add j.1 1) (isStoppingTime_stopHorizon M)
          fun α ↦ Nat.cast_le.mpr (stopHorizon_add_one_le_of_lt (toLaurentVec α) j.2)
      exact hmono _ (@measurable_residualVec F _ _ r j.1 {a (Fin.castSucc j)} trivial)
    rw [hsplit, haarProd_inter_residualVec_eq M hA_stopped (a (Fin.last M)),
      ih (fun j ↦ a (Fin.castSucc j)), pow_succ']

/-- Mutual independence of the sequence of residual vectors $(\rho_n^{(r)})_{n \ge 0}$ under
`haarProd F r`. -/
theorem iIndepFun_residualVec [MeasurableSpace F] [DiscreteMeasurableSpace F] :
    iIndepFun (fun (n : ℕ) α ↦ residualVec (toLaurentVec α) n) (haarProd F r) := by
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  refine iIndepFun_of_cylinder_countable _ measurable_residualVec_of_measurableSpace fun M c ↦ ?_
  rw [haarProd_residualVec_cylinder]
  simp_rw [haarProd_residualVec_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Each residual vector $\rho_n^{(r)}$ is uniformly distributed on $F^r$ under `haarProd F r`. -/
theorem hasLaw_residualVec [MeasurableSpace F] [DiscreteMeasurableSpace F] (n : ℕ) :
    HasLaw (fun α ↦ residualVec (toLaurentVec α) n)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin r → F))) (haarProd F r) := by
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  have hm := measurable_residualVec_of_measurableSpace (F := F) (r := r) n
  refine ⟨hm.aemeasurable, measure_eq_of_singleton_countable fun v ↦ ?_⟩
  rw [Measure.map_apply hm MeasurableSet.of_discrete,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact haarProd_residualVec_eq n v

/-- For $r \ge 1$ over a finite field, $0 < p_r$. -/
theorem jumpProb_pos (hr : 1 ≤ r) : 0 < ((jumpProb F r : unitInterval) : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hqr : (1 : ℝ) < (Fintype.card F : ℝ) ^ r := one_lt_pow₀ hq (by omega)
  rw [coe_jumpProb]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hqr)

/-- Over a finite field, $p_r < 1$. -/
theorem jumpProb_lt_one : ((jumpProb F r : unitInterval) : ℝ) < 1 := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  rw [coe_jumpProb]
  exact sub_lt_self 1 (by positivity)

/-- Stopped-event factorization for $\{J_n^{(r)} = 0\}$: for $A \in \mathcal{F}_{T_n}$,
$\mathbb{P}(A \cap \{J_n^{(r)} = 0\}) = q^{-r} \mathbb{P}(A)$. -/
theorem haarProd_inter_jumpInd_eq_zero (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A) :
    haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = 0}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
  have heq : {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 0} =
      {α | residualVec (toLaurentVec α) n = 0} := by
    ext α; exact jumpInd_eq_zero_iff
  rw [heq, haarProd_inter_residualVec_eq n hA 0]

/-- Stopped-event factorization for $\{J_n^{(r)} = 1\}$: for $A \in \mathcal{F}_{T_n}$,
$\mathbb{P}(A \cap \{J_n^{(r)} = 1\}) = (1 - q^{-r}) \mathbb{P}(A)$. -/
theorem haarProd_inter_jumpInd_eq_one (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A) :
    haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) =
      (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) * haarProd F r A := by
  have hA_meas : MeasurableSet A :=
    (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace_le _ hA
  have h0_meas : MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 0} :=
    measurable_jumpInd n (measurableSet_singleton 0)
  have h1_eq_compl : {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} =
      {α | jumpInd (toLaurentVec α) n = 0}ᶜ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    have := jumpInd_le_one (toLaurentVec α) n
    omega
  have hpart : A = (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) ∪
      (A ∩ {α | jumpInd (toLaurentVec α) n = 0}) := by
    rw [h1_eq_compl, ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
  have hdisj : Disjoint (A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
      jumpInd (toLaurentVec α) n = 1}) (A ∩ {α | jumpInd (toLaurentVec α) n = 0}) := by
    rw [h1_eq_compl]
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_left
  have hsum : haarProd F r A =
      haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) +
        ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj (hA_meas.inter h0_meas), haarProd_inter_jumpInd_eq_zero n hA]
  have hfin : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) (measure_ne_top _ _)
  rw [ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul]
  exact ENNReal.eq_sub_of_add_eq hfin hsum.symm

/-- Real-valued stopped-event factorization for $\{J_n^{(r)} = 1\}$. -/
theorem haarProd_real_inter_jumpInd_eq_one (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A) :
    (haarProd F r).real (A ∩ {α | jumpInd (toLaurentVec α) n = 1}) =
      (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) * (haarProd F r).real A := by
  have hq_ge : (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞) ^ r :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
  have hinv_le : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq_ge
  rw [Measure.real_def, haarProd_inter_jumpInd_eq_one n hA, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← Measure.real_def]

/-- Unconditional probability $\mathbb{P}(J_n^{(r)} = 0) = q^{-r}$. -/
theorem haarProd_jumpInd_eq_zero (n : ℕ) :
    haarProd F r {α | jumpInd (toLaurentVec α) n = 0} =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
  simpa using haarProd_inter_jumpInd_eq_zero (F := F) (r := r) n
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace)

/-- Unconditional probability $\mathbb{P}(J_n^{(r)} = 1) = 1 - q^{-r}$. -/
theorem haarProd_jumpInd_eq_one (n : ℕ) :
    haarProd F r {α | jumpInd (toLaurentVec α) n = 1} =
      1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
  simpa using haarProd_inter_jumpInd_eq_one (F := F) (r := r) n
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace)

/-- Real-valued jump probability $\mathbb{P}(J_n^{(r)} = 1) = 1 - q^{-r}$. -/
theorem haarProd_real_jumpInd_eq_one (n : ℕ) :
    (haarProd F r).real {α | jumpInd (toLaurentVec α) n = 1} =
      1 - ((Fintype.card F : ℝ) ^ r)⁻¹ := by
  simpa using haarProd_real_inter_jumpInd_eq_one (F := F) (r := r) n
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace)

/-- Stopped $\mathcal{F}_{T_n + 1}$-measurability of the jump indicator $J_n^{(r)}$. -/
theorem measurable_jumpInd_stopped_add_one (n : ℕ) :
    @Measurable _ ℕ
      (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace inferInstance
      (fun α ↦ jumpInd (toLaurentVec α) n) := by
  classical
  intro s _
  have hpre : (fun α : Fin r → LaurentSeries.FracIdeal F ↦ jumpInd (toLaurentVec α) n) ⁻¹' s =
      (fun α ↦ residualVec (toLaurentVec α) n) ⁻¹'
        {v : Fin r → F | (if v ≠ 0 then 1 else 0) ∈ s} := by
    ext α
    simp [jumpInd_eq_ite_residualVec_ne_zero]
  rw [hpre]
  exact @measurable_residualVec F _ _ r n _ trivial

private theorem haarProd_inter_jumpInd_eq_mul (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A)
    (b : ℕ) :
    haarProd F r (A ∩ {α | jumpInd (toLaurentVec α) n = b}) =
      haarProd F r {α | jumpInd (toLaurentVec α) n = b} * haarProd F r A := by
  rcases b with _ | _ | m
  · rw [haarProd_inter_jumpInd_eq_zero n hA, haarProd_jumpInd_eq_zero]
  · rw [haarProd_inter_jumpInd_eq_one n hA, haarProd_jumpInd_eq_one]
  · have hempty : {α : Fin r → LaurentSeries.FracIdeal F |
        jumpInd (toLaurentVec α) n = m + 2} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := jumpInd_le_one (toLaurentVec α) n; omega
    rw [hempty, Set.inter_empty, measure_empty, zero_mul]

/-- Independence of the jump indicator $J_n^{(r)}$ from the stopped $\sigma$-algebra
$\mathcal{F}_{T_n}$. -/
theorem indepFun_jumpInd_stopped (n : ℕ) :
    Indep (MeasurableSpace.comap (fun α ↦ jumpInd (toLaurentVec α) n) inferInstance)
      (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace (haarProd F r) := by
  rw [Indep_iff]
  rintro _ A ⟨s, _, rfl⟩ hA
  have hs : ((fun α : Fin r → LaurentSeries.FracIdeal F ↦ jumpInd (toLaurentVec α) n) ⁻¹' s) =
      ⋃ b : ↥s, {α | jumpInd (toLaurentVec α) n = b.1} := by
    ext α
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun h ↦ ⟨jumpInd (toLaurentVec α) n, h, rfl⟩, fun ⟨a, ha, heq⟩ ↦ heq ▸ ha⟩
  have hdisj : Pairwise fun b₁ b₂ : ↥s ↦ Disjoint
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = b₁.1}
      {α | jumpInd (toLaurentVec α) n = b₂.1} := by
    intro b₁ b₂ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hdisj_inter : Pairwise fun b₁ b₂ : ↥s ↦ Disjoint
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = b₁.1})
      (A ∩ {α | jumpInd (toLaurentVec α) n = b₂.1}) :=
    fun b₁ b₂ hne ↦ (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hA_meas : MeasurableSet A :=
    (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace_le _ hA
  have hb_meas : ∀ b : ↥s,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        jumpInd (toLaurentVec α) n = b.1} :=
    fun b ↦ measurable_jumpInd n (measurableSet_singleton b.1)
  rw [Set.inter_comm, hs, Set.inter_iUnion,
    measure_iUnion hdisj_inter (fun b ↦ hA_meas.inter (hb_meas b)),
    measure_iUnion hdisj hb_meas]
  simp_rw [haarProd_inter_jumpInd_eq_mul n hA, ENNReal.tsum_mul_right]

/-- Mutual independence of the Bernoulli jump indicators $(J_n^{(r)})_{n \ge 0}$ under
`haarProd F r`. -/
theorem iIndepFun_jumpInd :
    iIndepFun (fun (n : ℕ) α ↦ jumpInd (toLaurentVec α) n) (haarProd F r) := by
  refine iIndepFun_of_cylinder_countable _ measurable_jumpInd fun M b ↦ ?_
  induction M with
  | zero =>
    have huniv : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin 0, jumpInd (toLaurentVec α) k.1 = b k} = Set.univ := by
      ext α; simp
    rw [huniv, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ M ih =>
    have hsplit : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin (M + 1), jumpInd (toLaurentVec α) k.1 = b k} =
        {α | ∀ j : Fin M, jumpInd (toLaurentVec α) j.1 = b (Fin.castSucc j)} ∩
          {α | jumpInd (toLaurentVec α) M = b (Fin.last M)} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ h (Fin.castSucc j), h (Fin.last M)⟩,
        fun ⟨h₁, h₂⟩ k ↦ Fin.lastCases h₂ h₁ k⟩
    have hA_stopped :
        MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace]
          {α : Fin r → LaurentSeries.FracIdeal F |
            ∀ j : Fin M, jumpInd (toLaurentVec α) j.1 = b (Fin.castSucc j)} := by
      have hiInter : {α : Fin r → LaurentSeries.FracIdeal F |
          ∀ j : Fin M, jumpInd (toLaurentVec α) j.1 = b (Fin.castSucc j)} =
          ⋂ j : Fin M, {α | jumpInd (toLaurentVec α) j.1 = b (Fin.castSucc j)} := by
        ext α; simp
      rw [hiInter]
      refine MeasurableSet.iInter (m :=
        (isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace) fun j ↦ ?_
      have hmono : (isStoppingTime_stopHorizon_add (F := F) (r := r) j.1 1).measurableSpace ≤
          (isStoppingTime_stopHorizon (F := F) (r := r) M).measurableSpace :=
        IsStoppingTime.measurableSpace_mono
          (isStoppingTime_stopHorizon_add j.1 1) (isStoppingTime_stopHorizon M)
          fun α ↦ Nat.cast_le.mpr (stopHorizon_add_one_le_of_lt (toLaurentVec α) j.2)
      exact hmono _ (measurable_jumpInd_stopped_add_one j.1 (measurableSet_singleton _))
    rw [hsplit, haarProd_inter_jumpInd_eq_mul M hA_stopped (b (Fin.last M)),
      ih (fun j ↦ b (Fin.castSucc j)), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_comm]

/-- Each jump indicator $J_n^{(r)}$ has Bernoulli distribution with parameter $p_r = 1 - q^{-r}$
under `haarProd F r`. -/
theorem hasLaw_jumpInd (n : ℕ) :
    HasLaw (fun α ↦ jumpInd (toLaurentVec α) n)
      (bernoulliMeasure 1 0 (jumpProb F r)) (haarProd F r) := by
  have hm := measurable_jumpInd (F := F) (r := r) n
  refine ⟨hm.aemeasurable, measure_eq_of_singleton_countable fun b ↦ ?_⟩
  rw [Measure.map_apply hm MeasurableSet.of_discrete,
    bernoulliMeasure_apply (jumpProb F r) MeasurableSet.of_discrete]
  have hinv_real_nonneg : 0 ≤ ((Fintype.card F : ℝ) ^ r)⁻¹ := by positivity
  have htoNN_p : ((unitInterval.toNNReal (jumpProb F r) : ℝ≥0) : ℝ≥0∞) =
      1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((jumpProb F r : unitInterval) : ℝ) = _
    rw [coe_jumpProb, ENNReal.ofReal_sub _ hinv_real_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  have htoNN_symm : ((unitInterval.toNNReal (unitInterval.symm (jumpProb F r)) : ℝ≥0) : ℝ≥0∞) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (1 - ((jumpProb F r : unitInterval) : ℝ)) = _
    rw [coe_jumpProb, sub_sub_cancel, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  rcases b with _ | _ | m
  · simp only [Set.mem_singleton_iff, Nat.one_ne_zero, ↓reduceIte]
    rw [htoNN_symm]; exact haarProd_jumpInd_eq_zero n
  · simp only [Set.mem_singleton_iff, ↓reduceIte]
    rw [htoNN_p]; exact haarProd_jumpInd_eq_one n
  · have h1 : (1 : ℕ) ≠ m + 2 := by omega
    have h0 : (0 : ℕ) ≠ m + 2 := by omega
    simp only [Set.mem_singleton_iff, h1, h0, ↓reduceIte]
    have hempty : ((fun α : Fin r → LaurentSeries.FracIdeal F ↦
        jumpInd (toLaurentVec α) n) ⁻¹' {m + 2}) = ∅ := by
      ext α
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := jumpInd_le_one (toLaurentVec α) n; omega
    rw [hempty, measure_empty]

variable (F r) in
/-- Cardinality formula $\#\mathbb{P}^{r-1}(\mathbb{F}_q) = (q^r - 1) / (q - 1)$. -/
theorem natCard_projectivization :
    Nat.card (Projectivization F (Fin r → F)) =
      (Fintype.card F ^ r - 1) / (Fintype.card F - 1) := by
  rw [Projectivization.card'', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

omit [Fintype F] in
/-- For $r \ge 1$ over a finite field, `#ℙ^{r-1}(𝔽_q) > 0`. -/
theorem natCard_projectivization_pos [Finite F] (hr : 1 ≤ r) :
    0 < Nat.card (Projectivization F (Fin r → F)) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  have hqr_gt_one : 1 < Fintype.card F ^ r := one_lt_pow₀ hq_gt_one (by omega)
  have hpcard_nat : Fintype.card F ^ r - 1 =
      Nat.card (Projectivization F (Fin r → F)) * (Fintype.card F - 1) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Projectivization.card F (Fin r → F)
  by_contra h0; simp only [not_lt, Nat.le_zero] at h0
  rw [h0, zero_mul] at hpcard_nat; omega

/-- Finite set of the $q - 1$ nonzero scalar multiples representing a projective line
$\xi \in \mathbb{P}^{r-1}(\mathbb{F}_q)$. -/
noncomputable def lineFinset (ξ : Projectivization F (Fin r → F)) :
    Finset (Fin r → F) := by
  classical
  exact (Finset.univ : Finset Fˣ).image fun u : Fˣ ↦ (u : F) • ξ.rep

/-- Membership characterization for `lineFinset`: $v \in \mathrm{lineFinset}(\xi)$ iff $v \neq 0$
and $[v] = \xi$. -/
theorem mem_lineFinset_iff {ξ : Projectivization F (Fin r → F)} {v : Fin r → F} :
    v ∈ lineFinset ξ ↔ ∃ hv : v ≠ 0, Projectivization.mk F v hv = ξ := by
  classical
  simp only [lineFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    have hv : (u : F) • ξ.rep ≠ 0 := smul_ne_zero u.ne_zero ξ.rep_ne_zero
    have hmk : Projectivization.mk F ((u : F) • ξ.rep) hv =
        Projectivization.mk F ξ.rep ξ.rep_ne_zero := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨u, rfl⟩
    exact ⟨hv, hmk.trans ξ.mk_rep⟩
  · rintro ⟨hv, hmk⟩
    have hmk' : Projectivization.mk F v hv = Projectivization.mk F ξ.rep ξ.rep_ne_zero :=
      hmk.trans ξ.mk_rep.symm
    rwa [Projectivization.mk_eq_mk_iff] at hmk'

private theorem card_lineFinset (ξ : Projectivization F (Fin r → F)) :
    (lineFinset ξ).card = Fintype.card F - 1 := by
  classical
  rw [lineFinset, Finset.card_image_of_injective _ fun u₁ u₂ heq ↦ ?_, Finset.card_univ,
    Fintype.card_units]
  exact Units.ext (smul_left_injective F ξ.rep_ne_zero heq)

private theorem one_sub_inv_card_pow_eq_mul_inv_projectivization (hr : 1 ≤ r) :
    ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ =
      (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ := by
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  have hqr_gt_one : 1 < Fintype.card F ^ r := one_lt_pow₀ hq_gt_one (by omega)
  have hpcard_nat : Fintype.card F ^ r - 1 =
      Nat.card (Projectivization F (Fin r → F)) * (Fintype.card F - 1) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Projectivization.card F (Fin r → F)
  have hpcard_pos : 0 < Nat.card (Projectivization F (Fin r → F)) :=
    natCard_projectivization_pos hr
  have hp_ne_zero : (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞) ≠ 0 := by positivity
  have hp_ne_top : (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  have h1_sub : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ =
      ((Fintype.card F ^ r - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
    have hqr_ne_zero : (Fintype.card F : ℝ≥0∞) ^ r ≠ 0 := by positivity
    have hqr_ne_top : (Fintype.card F : ℝ≥0∞) ^ r ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hcast : ((Fintype.card F ^ r - 1 : ℕ) : ℝ≥0∞) =
        (Fintype.card F : ℝ≥0∞) ^ r - 1 := by
      rw [ENNReal.natCast_sub, Nat.cast_pow, Nat.cast_one]
    rw [hcast, ENNReal.sub_mul (fun _ _ ↦ ENNReal.inv_ne_top.mpr hqr_ne_zero),
      ENNReal.mul_inv_cancel hqr_ne_zero hqr_ne_top, one_mul]
  calc
    ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹
      = ((Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞) *
          (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) *
          (((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hp_ne_zero hp_ne_top, one_mul]
    _ = (((Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞) *
          ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)) * ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ := by ring
    _ = (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ := by
            rw [← Nat.cast_mul, ← hpcard_nat, ← h1_sub]

/-- Stopped-event factorization for a nonzero residual vector lying in a prescribed projective line
$\xi \in \mathbb{P}^{r-1}(\mathbb{F}_q)$ ($r \ge 1$). -/
theorem haarProd_inter_residualVec_projectivization_eq (hr : 1 ≤ r) (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A)
    (ξ : Projectivization F (Fin r → F)) :
    haarProd F r
        (A ∩ {α | ∃ h : residualVec (toLaurentVec α) n ≠ 0,
          Projectivization.mk F (residualVec (toLaurentVec α) n) h = ξ}) =
      (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ * haarProd F r A := by
  classical
  have hA_meas : MeasurableSet A :=
    (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace_le _ hA
  have hres_meas : ∀ v : Fin r → F,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        residualVec (toLaurentVec α) n = v} :=
    fun v ↦ (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _
      (@measurable_residualVec F _ _ r n {v} trivial)
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      ∃ h : residualVec (toLaurentVec α) n ≠ 0,
        Projectivization.mk F (residualVec (toLaurentVec α) n) h = ξ} =
      ⋃ v ∈ lineFinset ξ, {α | residualVec (toLaurentVec α) n = v} := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← mem_lineFinset_iff]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨v, hv, heq⟩ ↦ heq ▸ hv⟩
  have hdisj : ((lineFinset ξ : Finset (Fin r → F)) : Set (Fin r → F)).PairwiseDisjoint
      (fun v ↦ A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        residualVec (toLaurentVec α) n = v}) := by
    intro v₁ _ v₂ _ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hunion, Set.inter_iUnion₂,
    measure_biUnion_finset hdisj (fun v _ ↦ hA_meas.inter (hres_meas v))]
  simp_rw [haarProd_inter_residualVec_eq n hA, Finset.sum_const, nsmul_eq_mul,
    card_lineFinset ξ, ← mul_assoc, one_sub_inv_card_pow_eq_mul_inv_projectivization hr]

/-- Conditional uniformity of the projective residual mark
$[\rho_n^{(r)}] \in \mathbb{P}^{r-1}(\mathbb{F}_q)$ given $J_n^{(r)} = 1$ (for $r \ge 1$). -/
theorem cond_residualVec_projectivization_eq (hr : 1 ≤ r) (n : ℕ)
    (ξ : Projectivization F (Fin r → F)) :
    (ProbabilityTheory.cond (haarProd F r) {α | jumpInd (toLaurentVec α) n = 1})
        {α | ∃ h : residualVec (toLaurentVec α) n ≠ 0,
          Projectivization.mk F (residualVec (toLaurentVec α) n) h = ξ} =
      (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ := by
  have hJ_meas : MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | jumpInd (toLaurentVec α) n = 1} :=
    measurable_jumpInd n (measurableSet_singleton 1)
  have hsub : {α : Fin r → LaurentSeries.FracIdeal F |
      ∃ h : residualVec (toLaurentVec α) n ≠ 0,
        Projectivization.mk F (residualVec (toLaurentVec α) n) h = ξ} ⊆
      {α | jumpInd (toLaurentVec α) n = 1} := by
    rintro α ⟨hne, -⟩
    exact jumpInd_eq_one_iff.mpr hne
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  have hqr_gt_one : 1 < (Fintype.card F : ℝ≥0∞) ^ r := by
    exact_mod_cast one_lt_pow₀ hq_gt_one (by omega)
  have hinv_lt_one : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr hqr_gt_one
  have h1_sub_ne_zero : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ 0 :=
    tsub_pos_iff_lt.mpr hinv_lt_one |>.ne'
  have h1_sub_ne_top : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ProbabilityTheory.cond_apply hJ_meas, Set.inter_eq_self_of_subset_right hsub,
    haarProd_jumpInd_eq_one]
  have huniv := haarProd_inter_residualVec_projectivization_eq (F := F) hr n
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace) ξ
  rw [Set.univ_inter, measure_univ, mul_one] at huniv
  rw [huniv, ← mul_assoc, ENNReal.inv_mul_cancel h1_sub_ne_zero h1_sub_ne_top, one_mul]

end MarkedRenewal

end Papers.arxiv_2608_06299

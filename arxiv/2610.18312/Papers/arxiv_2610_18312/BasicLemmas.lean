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

public import Papers.arxiv_2610_18312.Filtration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Basic Reachability, Exponential Left Tail, Integrability, and One-Point Gain

Almost sure nonemptiness of reachable sets, exponential left-tail bounds on edges, uniform $L^1$
integrability under both quenched and annealed laws, and the one-point expected gain lemma,
formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2610_18312.quenchedMeasure_reachSet_eq_empty`,
  `Papers.arxiv_2610_18312.ae_reachSet_nonempty_quenchedMeasure`,
  `Papers.arxiv_2610_18312.ae_reachSet_nonempty_couplingMeasure`.
- `Papers.arxiv_2610_18312.quenchedMeasure_real_maxReachInt_le`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_maxReachEReal_le`,
  `Papers.arxiv_2610_18312.lintegral_enorm_maxReachInt_le`.
- `Papers.arxiv_2610_18312.integrable_maxReachInt_quenchedMeasure`,
  `Papers.arxiv_2610_18312.integrable_rightEdgeInt_quenchedMeasure`,
  `Papers.arxiv_2610_18312.integrable_rightEdgeInt_couplingMeasure`,
  `Papers.arxiv_2610_18312.integral_rightEdgeInt_couplingMeasure_eq_integral_quenched`.
- `Papers.arxiv_2610_18312.integral_maxReachInt_sub_two`,
  `Papers.arxiv_2610_18312.ae_maxReachInt_sub_le_csSup_reachSet_sub`,
  `Papers.arxiv_2610_18312.two_le_lintegral_csSup_reachSet_sub`,
  `Papers.arxiv_2610_18312.two_le_integral_csSup_reachSet_sub_of_integrable`,
  `Papers.arxiv_2610_18312.two_le_integral_maxReachInt_sub`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- `\label{lem:basic}` (Lemma 3.2): `quenchedMeasure_reachSet_eq_empty`,
  `quenchedMeasure_real_maxReachInt_le`, `quenchedMeasure_real_maxReachEReal_le`,
  `integrable_maxReachInt_quenchedMeasure`, `integrable_rightEdgeInt_quenchedMeasure`,
  `integrable_rightEdgeInt_couplingMeasure`.
- `\label{lem:gain}` (Lemma 3.3): `integral_maxReachInt_sub_two`,
  `ae_maxReachInt_sub_le_csSup_reachSet_sub`, `two_le_lintegral_csSup_reachSet_sub`,
  `two_le_integral_csSup_reachSet_sub_of_integrable`, `two_le_integral_maxReachInt_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 4: Basic Reachability, Exponential Left Tail, Integrability, and Gain -/

section BasicAndGainLemmas

private def diagSite (x : ℤ) (m : ℕ) (hx : Even (x + (m : ℤ))) (i : ℕ) : EvenLatticeSite :=
  ⟨(x + (i : ℤ), m + i), by obtain ⟨k, hk⟩ := hx; exact ⟨k + i, by push_cast; omega⟩⟩

private def diagFinset (x : ℤ) (m n : ℕ) (hx : Even (x + (m : ℤ))) : Finset EvenLatticeSite :=
  (Finset.Icc 1 (n - m)).image (diagSite x m hx)

private lemma sub_snd_of_mem_diagFinset {x : ℤ} {m n : ℕ} {hx : Even (x + (m : ℤ))}
    {u : EvenLatticeSite} (hu : u ∈ diagFinset x m n hx) :
    u.1.1 - (u.1.2 : ℤ) = x - (m : ℤ) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  dsimp [diagSite]; omega

private lemma disjoint_diagFinset {x₁ x₂ : ℤ} {m n : ℕ} (hx₁ : Even (x₁ + (m : ℤ)))
    (hx₂ : Even (x₂ + (m : ℤ))) (hne : x₁ ≠ x₂) :
    Disjoint (diagFinset x₁ m n hx₁) (diagFinset x₂ m n hx₂) := by
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  have h1 := sub_snd_of_mem_diagFinset hu₁
  have h2 := sub_snd_of_mem_diagFinset hu₂
  omega

private lemma card_diagFinset (x : ℤ) (m n : ℕ) (hx : Even (x + (m : ℤ))) :
    (diagFinset x m n hx).card = n - m := by
  rw [diagFinset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h := congrArg (fun u : EvenLatticeSite ↦ u.1.2) hij
    dsimp [diagSite] at h; omega

private lemma mem_reachSet_of_diagFinset_open {η : EvenLatticeSite → Bool} {x : ℤ} {m n : ℕ}
    (hmn : m ≤ n) {A : Set ℤ} (hxA : x ∈ A) (hx : Even (x + (m : ℤ)))
    (hopen : ∀ u ∈ diagFinset x m n hx, η u = true) :
    x + ((n : ℤ) - (m : ℤ)) ∈ reachSet η m n A := by
  have hpath : ∀ j : ℕ, j ≤ n - m →
      HasOrientedSitePath η (diagSite x m hx 0) (diagSite x m hx j) := by
    intro j; induction j with
    | zero => intro _; exact .refl _
    | succ j ih =>
      intro hj
      have hstep : EvenOrientedStep (diagSite x m hx j) (diagSite x m hx (j + 1)) := by
        refine ⟨by dsimp [diagSite]; omega, .inl (by dsimp [diagSite]; omega)⟩
      have hu : η (diagSite x m hx (j + 1)) = true :=
        hopen _ (Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, hj⟩, rfl⟩)
      exact (ih (by omega)).snoc hstep hu
  have hp := hpath (n - m) le_rfl
  have hev_end : Even ((x + ((n : ℤ) - (m : ℤ))) + (n : ℤ)) := by
    obtain ⟨k, hk⟩ := hx; exact ⟨k + (n - m), by omega⟩
  refine ⟨hev_end, x, hxA, hx, ?_⟩
  have h0 : diagSite x m hx 0 = ⟨(x, m), hx⟩ := EvenLatticeSite.ext (by simp [diagSite]) rfl
  have hnm_cast : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub hmn
  have h1 : diagSite x m hx (n - m) = ⟨(x + ((n : ℤ) - (m : ℤ)), n), hev_end⟩ :=
    EvenLatticeSite.ext (by dsimp [diagSite]; rw [hnm_cast]) (by dsimp [diagSite]; omega)
  rwa [h0, h1] at hp

private lemma quenchedMeasure_real_diag_not_open_le {pG pB : unitInterval} (hle : pB ≤ pG)
    (ξ : EnvConfig) {x : ℤ} {m n : ℕ} (hx : Even (x + (m : ℤ))) :
    (quenchedMeasure pG pB ξ).real {η | ¬ ∀ u ∈ diagFinset x m n hx, η u = true} ≤
      1 - (pB : ℝ) ^ (n - m) := by
  let S : Set EvenLatticeSite := (diagFinset x m n hx : Set EvenLatticeSite)
  let _ : Fintype S := (diagFinset x m n hx).fintypeCoeSort
  let E : Set (EvenLatticeSite → Bool) := {η | ∀ u ∈ diagFinset x m n hx, η u = true}
  have hm : Measurable (S.domRestrict : (EvenLatticeSite → Bool) → (S → Bool)) :=
    Measurable.of_eval fun u : S ↦ measurable_pi_apply u.1
  have hpre : E = S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext η; simp [E, S, funext_iff]
  have hE_meas : MeasurableSet E := hpre ▸ (measurableSet_singleton _).preimage hm
  have hE_ge : (pB : ℝ) ^ (n - m) ≤ (quenchedMeasure pG pB ξ).real E := by
    rw [hpre, ← map_measureReal_apply hm (measurableSet_singleton _), quenchedMeasure_def,
      map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_singleton]
    simp only [↓reduceIte]
    calc
      (pB : ℝ) ^ (n - m) = ∏ _u : S, (pB : ℝ) := by
          simp [S, card_diagFinset x m n hx]
      _ ≤ ∏ u : S, (lineProb pG pB ξ u.1 : ℝ) := by
          gcongr with u
          · exact fun _ _ ↦ pB.2.1
          · exact le_lineProb_of_le hle ξ u.1
  have hcompl : {η : EvenLatticeSite → Bool | ¬ ∀ u ∈ diagFinset x m n hx, η u = true} = Eᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hE_meas]
  linarith

private lemma quenchedMeasure_real_biInter_diag_not_open_le {pG pB : unitInterval} (hle : pB ≤ pG)
    (ξ : EnvConfig) (m n : ℕ) (F : Finset {x : ℤ // x ∈ lineCoords m}) :
    (quenchedMeasure pG pB ξ).real
        (⋂ x ∈ F, {η | ¬ ∀ u ∈ diagFinset x.1 m n x.2, η u = true}) ≤
      (1 - (pB : ℝ) ^ (n - m)) ^ F.card := by
  classical
  let Z : EvenLatticeSite → (EvenLatticeSite → Bool) → Bool := fun u η ↦ η u
  let Ev : {x : ℤ // x ∈ lineCoords m} → Set (EvenLatticeSite → Bool) :=
    fun x ↦ {η | ¬ ∀ u ∈ diagFinset x.1 m n x.2, η u = true}
  have hEv_block : ∀ x : {x : ℤ // x ∈ lineCoords m},
      MeasurableSet[TauCeti.Probability.blockSigma Z (diagFinset x.1 m n x.2 : Set EvenLatticeSite)]
        (Ev x) := by
    intro x
    let mB := TauCeti.Probability.blockSigma Z (diagFinset x.1 m n x.2 : Set EvenLatticeSite)
    have hall : MeasurableSet[mB] {η | ∀ u ∈ diagFinset x.1 m n x.2, η u = true} := by
      have heq : {η : EvenLatticeSite → Bool | ∀ u ∈ diagFinset x.1 m n x.2, η u = true} =
          ⋂ u ∈ (diagFinset x.1 m n x.2 : Set EvenLatticeSite), Z u ⁻¹' {true} := by
        ext η; simp [Z]
      rw [heq]
      exact @MeasurableSet.biInter _ _ mB _ _ (Set.to_countable _) fun u hu ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) hu)
          (measurableSet_singleton true)
    exact hall.compl
  have hprod : (quenchedMeasure pG pB ξ).real (⋂ x ∈ F, Ev x) =
      ∏ x ∈ F, (quenchedMeasure pG pB ξ).real (Ev x) := by
    induction F using Finset.induction with
    | empty => simp [measureReal_def]
    | insert a s ha ih =>
      let B_s : Set EvenLatticeSite := ⋃ x ∈ s, (diagFinset x.1 m n x.2 : Set EvenLatticeSite)
      have hdisj : Disjoint (diagFinset a.1 m n a.2 : Set EvenLatticeSite) B_s := by
        refine Set.disjoint_iUnion₂_right.mpr fun x hxs ↦ ?_
        have hne : a.1 ≠ x.1 := fun h ↦ ha (Subtype.ext h ▸ hxs)
        exact Finset.disjoint_coe.mpr (disjoint_diagFinset a.2 x.2 hne)
      have hind_base : iIndepFun Z (quenchedMeasure pG pB ξ) := by
        rw [quenchedMeasure_def]
        exact iIndepFun_eval_bernoulliProdMeasure _
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hind_base
        (fun u ↦ measurable_pi_apply u) hdisj
      have hs_block : MeasurableSet[TauCeti.Probability.blockSigma Z B_s] (⋂ x ∈ s, Ev x) := by
        refine @MeasurableSet.biInter _ _ (TauCeti.Probability.blockSigma Z B_s) _ _
          (Set.to_countable _) fun x hxs ↦ ?_
        exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hxs) _ (hEv_block x)
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, measureReal_def,
        ((Indep_iff _ _ _).mp hind) (Ev a) (⋂ x ∈ s, Ev x) (hEv_block a) hs_block,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih]
  rw [hprod]
  calc
    ∏ x ∈ F, (quenchedMeasure pG pB ξ).real (Ev x)
      ≤ ∏ _x ∈ F, (1 - (pB : ℝ) ^ (n - m)) := by
        gcongr with x
        exact quenchedMeasure_real_diag_not_open_le hle ξ x.2
    _ = (1 - (pB : ℝ) ^ (n - m)) ^ F.card := by simp

/-- Almost sure nonemptiness of $\zeta_{m, n}(A)$: for $0 < p_B \le p_G$, $m \le n$, and any
infinite unbounded-below subset $A \subseteq H_m$, $\mathbb{P}^\xi(\zeta_{m, n}(A) = \emptyset) =
0$. -/
theorem quenchedMeasure_reachSet_eq_empty {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ}
    (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite) (_hA_nbdd : ¬ BddBelow A) :
    quenchedMeasure pG pB ξ {η | reachSet η m n A = ∅} = 0 := by
  have hreal : (quenchedMeasure pG pB ξ).real {η | reachSet η m n A = ∅} = 0 := by
    let q : ℝ := 1 - (pB : ℝ) ^ (n - m)
    have hpow_pos : 0 < (pB : ℝ) ^ (n - m) := pow_pos hpB (n - m)
    have hpow_le : (pB : ℝ) ^ (n - m) ≤ 1 := pow_le_one₀ pB.2.1 pB.2.2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hbound : ∀ j : ℕ,
        (quenchedMeasure pG pB ξ).real {η | reachSet η m n A = ∅} ≤ q ^ j := by
      intro j
      obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := hA_inf.exists_subset_card_eq j
      let F : Finset {x : ℤ // x ∈ lineCoords m} :=
        F₀.attach.map ⟨fun x : {x : ℤ // x ∈ F₀} ↦ (⟨x.1, hAm (hF₀_sub x.2)⟩ :
            {x : ℤ // x ∈ lineCoords m}),
          fun x₁ x₂ h ↦ Subtype.ext (congrArg (Subtype.val :
            {x : ℤ // x ∈ lineCoords m} → ℤ) h)⟩
      have hF_card : F.card = j := by simp [F, hF₀_card]
      have hsub : {η : EvenLatticeSite → Bool | reachSet η m n A = ∅} ⊆
          ⋂ x ∈ F, {η | ¬ ∀ u ∈ diagFinset x.1 m n x.2, η u = true} := by
        intro η hempty
        refine Set.mem_biInter fun x hxF hopen ↦ ?_
        obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hxF
        have hxA : x.1 ∈ A := by
          have : y.1 = x.1 := congrArg (Subtype.val : {x : ℤ // x ∈ lineCoords m} → ℤ) hyx
          exact this ▸ hF₀_sub y.2
        have hmem := mem_reachSet_of_diagFinset_open hmn hxA x.2 hopen
        rw [hempty] at hmem; exact hmem
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (hF_card ▸ quenchedMeasure_real_biInter_diag_not_open_le hle ξ m n F)
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) (Eventually.of_forall hbound))
      measureReal_nonneg
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hreal

/-- Filter form of `quenchedMeasure_reachSet_eq_empty`: $\zeta_{m, n}(A)$ is $\mathbb{P}^\xi$-a.e.
nonempty. -/
theorem ae_reachSet_nonempty_quenchedMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ}
    (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A) :
    ∀ᵐ η ∂quenchedMeasure pG pB ξ, (reachSet η m n A).Nonempty := by
  rw [ae_iff]
  have heq : {η : EvenLatticeSite → Bool | ¬ (reachSet η m n A).Nonempty} =
      {η | reachSet η m n A = ∅} := by ext η; simp [Set.not_nonempty_iff_eq_empty]
  rw [heq]
  exact quenchedMeasure_reachSet_eq_empty hpB hle ξ hmn hAm hA_inf hA_nbdd

/-- Annealed almost sure nonemptiness of $\zeta_{m, n}(A)$ under `couplingMeasure δ`. -/
theorem ae_reachSet_nonempty_couplingMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ}
    (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A) :
    ∀ᵐ ω ∂couplingMeasure δ,
      (reachSet (coupledConfig pG pB ω.1 ω.2.1) m n A).Nonempty := by
  rw [ae_iff]
  have heq : {ω : CouplingSpace | ¬ (reachSet (coupledConfig pG pB ω.1 ω.2.1) m n A).Nonempty} =
      {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ {η | reachSet η m n A = ∅}} := by
    ext ω; simp [Set.not_nonempty_iff_eq_empty]
  rw [heq, couplingMeasure_coupledConfig_mem_eq_lintegral pG pB δ
    (measurableSet_reachSet_eq_empty m n A)]
  simp [quenchedMeasure_reachSet_eq_empty hpB hle _ hmn hAm hA_inf hA_nbdd]

/-- Under `quenchedMeasure pG pB ξ`, `maxReachInt η m n b = sSup (reachSet η m n (halfLineLe m b))`
almost everywhere for $m \le n$. -/
theorem ae_maxReachInt_eq_csSup_quenchedMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) (b : ℤ) :
    ∀ᵐ η ∂quenchedMeasure pG pB ξ,
      maxReachInt η m n b = sSup (reachSet η m n (halfLineLe m b)) := by
  filter_upwards [ae_reachSet_nonempty_quenchedMeasure hpB hle ξ hmn
    (halfLineLe_subset_lineCoords m b) (infinite_halfLineLe m b) (not_bddBelow_halfLineLe m b)]
    with η hne
  exact maxReachInt_of_nonempty hne

/-- Under `quenchedMeasure pG pB ξ`, `rightEdgeEReal η n = (rightEdgeInt η n : EReal)` almost
everywhere. -/
theorem ae_rightEdgeEReal_eq_coe_rightEdgeInt_quenchedMeasure {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (ξ : EnvConfig) (n : ℕ) :
    ∀ᵐ η ∂quenchedMeasure pG pB ξ, rightEdgeEReal η n = ((rightEdgeInt η n : ℝ) : EReal) := by
  filter_upwards [ae_reachSet_nonempty_quenchedMeasure hpB hle ξ (Nat.zero_le n)
    (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0)]
    with η hne
  exact rightEdgeEReal_eq_coe_rightEdgeInt hne

/-- Under `couplingMeasure δ`, `rightEdgeEReal` and `(rightEdgeInt : EReal)` agree almost
everywhere. -/
theorem ae_rightEdgeEReal_eq_coe_rightEdgeInt_couplingMeasure {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    ∀ᵐ ω ∂couplingMeasure δ,
      rightEdgeEReal (coupledConfig pG pB ω.1 ω.2.1) n =
        ((rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) : EReal) := by
  filter_upwards [ae_reachSet_nonempty_couplingMeasure hpB hle δ (Nat.zero_le n)
    (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0)]
    with ω hne
  exact rightEdgeEReal_eq_coe_rightEdgeInt hne

/-- Exponential left-tail bound for `maxReachInt`: for $p_B \le p_G$, $m \le n$, $b \in H_m$, and
$k \in \mathbb{N}$, $\mathbb{P}^\xi(\max \zeta_{m, n}(H_m^b) \le b - 2k) \le (1 - p_B^{n - m})^k$.
-/
theorem quenchedMeasure_real_maxReachInt_le {pG pB : unitInterval} (hle : pB ≤ pG)
    (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) (k : ℕ) :
    (quenchedMeasure pG pB ξ).real {η | maxReachInt η m n b ≤ b - 2 * (k : ℤ)} ≤
      (1 - (pB : ℝ) ^ (n - m)) ^ k := by
  let F : Finset {x : ℤ // x ∈ lineCoords m} :=
    (Finset.range k).map ⟨fun i : ℕ ↦ ⟨b - 2 * (i : ℤ), (sub_two_mul_mem_lineCoords_iff _).mpr hb⟩,
      fun i j hij ↦ by
        have h := congrArg (Subtype.val : {x : ℤ // x ∈ lineCoords m} → ℤ) hij
        dsimp at h
        have hij' : (i : ℤ) = (j : ℤ) := by linarith
        exact Int.ofNat.inj hij'⟩
  have hF_card : F.card = k := by simp [F]
  have hsub : {η : EvenLatticeSite → Bool | maxReachInt η m n b ≤ b - 2 * (k : ℤ)} ⊆
      ⋂ x ∈ F, {η | ¬ ∀ u ∈ diagFinset x.1 m n x.2, η u = true} := by
    intro η hle_edge
    refine Set.mem_biInter fun x hxF hopen ↦ ?_
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_map.mp hxF
    have hi_lt : i < k := Finset.mem_range.mp hi_mem
    have hx_half : b - 2 * (i : ℤ) ∈ halfLineLe m b :=
      ⟨(sub_two_mul_mem_lineCoords_iff _).mpr hb, by omega⟩
    have hmem := mem_reachSet_of_diagFinset_open hmn hx_half hx_half.1 hopen
    have hge : (b - 2 * (i : ℤ)) + ((n : ℤ) - (m : ℤ)) ≤ maxReachInt η m n b := by
      rw [maxReachInt_of_nonempty ⟨_, hmem⟩]
      exact le_csSup (bddAbove_reachSet_halfLineLe η m n b) hmem
    change maxReachInt η m n b ≤ b - 2 * (k : ℤ) at hle_edge
    have hik : (i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hi_lt
    have hnm : (0 : ℤ) ≤ (n : ℤ) - (m : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr hmn)
    omega
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hF_card ▸ quenchedMeasure_real_biInter_diag_not_open_le hle ξ m n F)

/-- Exponential left-tail bound for `maxReachEReal` on $H_m^b$: for $p_B \le p_G$, $m \le n$,
$b \in H_m$, and $k \in \mathbb{N}$,
$\mathbb{P}^\xi(\max \zeta_{m, n}(H_m^b) \le b - 2k) \le (1 - p_B^{n - m})^k$. -/
theorem quenchedMeasure_real_maxReachEReal_le {pG pB : unitInterval} (hle : pB ≤ pG)
    (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) (k : ℕ) :
    (quenchedMeasure pG pB ξ).real
        {η | maxReachEReal η m n (halfLineLe m b) ≤ (((b - 2 * (k : ℤ) : ℤ) : ℝ) : EReal)} ≤
      (1 - (pB : ℝ) ^ (n - m)) ^ k := by
  let F : Finset {x : ℤ // x ∈ lineCoords m} :=
    (Finset.range k).map ⟨fun i : ℕ ↦ ⟨b - 2 * (i : ℤ), (sub_two_mul_mem_lineCoords_iff _).mpr hb⟩,
      fun i j hij ↦ by
        have h := congrArg (Subtype.val : {x : ℤ // x ∈ lineCoords m} → ℤ) hij
        dsimp at h
        have hij' : (i : ℤ) = (j : ℤ) := by linarith
        exact Int.ofNat.inj hij'⟩
  have hF_card : F.card = k := by simp [F]
  have hsub : {η : EvenLatticeSite → Bool |
      maxReachEReal η m n (halfLineLe m b) ≤ (((b - 2 * (k : ℤ) : ℤ) : ℝ) : EReal)} ⊆
      ⋂ x ∈ F, {η | ¬ ∀ u ∈ diagFinset x.1 m n x.2, η u = true} := by
    intro η hle_edge
    refine Set.mem_biInter fun x hxF hopen ↦ ?_
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_map.mp hxF
    have hi_lt : i < k := Finset.mem_range.mp hi_mem
    have hx_half : b - 2 * (i : ℤ) ∈ halfLineLe m b :=
      ⟨(sub_two_mul_mem_lineCoords_iff _).mpr hb, by omega⟩
    have hmem := mem_reachSet_of_diagFinset_open hmn hx_half hx_half.1 hopen
    change maxReachEReal η m n (halfLineLe m b) ≤ _ at hle_edge
    rw [maxReachEReal_halfLineLe_eq_coe_maxReachInt ⟨_, hmem⟩, EReal.coe_le_coe_iff,
      Int.cast_le] at hle_edge
    have hge : (b - 2 * (i : ℤ)) + ((n : ℤ) - (m : ℤ)) ≤ maxReachInt η m n b := by
      rw [maxReachInt_of_nonempty ⟨_, hmem⟩]
      exact le_csSup (bddAbove_reachSet_halfLineLe η m n b) hmem
    have hik : (i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hi_lt
    have hnm : (0 : ℤ) ≤ (n : ℤ) - (m : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr hmn)
    omega
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hF_card ▸ quenchedMeasure_real_biInter_diag_not_open_le hle ξ m n F)

/-- Exponential left-tail bound for `sSup (reachSet η m n (halfLineLe m b))` when $0 < p_B \le
p_G$. -/
theorem quenchedMeasure_real_csSup_reachSet_le {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m)
    (k : ℕ) :
    (quenchedMeasure pG pB ξ).real
        {η | sSup (reachSet η m n (halfLineLe m b)) ≤ b - 2 * (k : ℤ)} ≤
      (1 - (pB : ℝ) ^ (n - m)) ^ k := by
  have hae : ({η | sSup (reachSet η m n (halfLineLe m b)) ≤ b - 2 * (k : ℤ)} : Set _) =ᵐ[
      quenchedMeasure pG pB ξ] {η | maxReachInt η m n b ≤ b - 2 * (k : ℤ)} := by
    filter_upwards [ae_maxReachInt_eq_csSup_quenchedMeasure hpB hle ξ hmn b] with η hη
    simp only [hη]
  rw [measureReal_def, measure_congr hae, ← measureReal_def]
  exact quenchedMeasure_real_maxReachInt_le hle ξ hmn hb k

/-- Uniform `ℝ≥0∞` $L^1$ bound on `maxReachInt` independent of the environment $\xi$. -/
theorem lintegral_enorm_maxReachInt_le {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) :
    (∫⁻ η, ‖(maxReachInt η m n b : ℝ)‖ₑ ∂quenchedMeasure pG pB ξ) ≤
      ENNReal.ofReal (|(b : ℝ) + ((n : ℝ) - (m : ℝ))| + ((n : ℝ) - (m : ℝ)) +
        2 / (pB : ℝ) ^ (n - m)) := by
  let L : ℤ := (n : ℤ) - (m : ℤ)
  let Ik : ℕ → Set (EvenLatticeSite → Bool) :=
    fun k ↦ {η | maxReachInt η m n b ≤ b - 2 * (k : ℤ)}
  have hIk_meas : ∀ k, MeasurableSet (Ik k) := fun k ↦
    (measurableSet_Iic (a := b - 2 * (k : ℤ))).preimage (measurable_maxReachInt m n b)
  let C₀ : ℝ≥0∞ := ENNReal.ofReal |(b : ℝ) + (L : ℝ)| + ENNReal.ofReal (L : ℝ)
  have hpt : ∀ η : EvenLatticeSite → Bool,
      ‖(maxReachInt η m n b : ℝ)‖ₑ ≤ C₀ + 2 * ∑' k : ℕ, (Ik k).indicator 1 η := by
    intro η
    let x : ℤ := maxReachInt η m n b
    have hx_le : x ≤ b + L := maxReachInt_le η hmn b
    have hw_nonneg : (0 : ℝ) ≤ ((b + L - x : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ b + L - x)
    have habs : |(x : ℝ)| ≤ |(b : ℝ) + (L : ℝ)| + ((b + L - x : ℤ) : ℝ) := by
      have hid : (x : ℝ) = ((b : ℝ) + (L : ℝ)) - ((b + L - x : ℤ) : ℝ) := by push_cast; ring
      rw [hid]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hw_nonneg])
    have henorm : ‖(x : ℝ)‖ₑ ≤ ENNReal.ofReal |(b : ℝ) + (L : ℝ)| +
        ENNReal.ofReal ((b + L - x : ℤ) : ℝ) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) hw_nonneg]
      exact ENNReal.ofReal_le_ofReal habs
    refine henorm.trans ?_
    dsimp [C₀]
    rw [add_assoc]
    refine add_le_add_right ?_ (ENNReal.ofReal |(b : ℝ) + (L : ℝ)|)
    by_cases hxb : b < x
    · have hlt : ((b + L - x : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + L - x ≤ L)
      exact (ENNReal.ofReal_le_ofReal hlt).trans le_self_add
    · push Not at hxb
      let m₀ : ℕ := (b - x).toNat / 2
      have hcard_le : ((m₀ + 1 : ℕ) : ℝ≥0∞) ≤ ∑' k : ℕ, (Ik k).indicator 1 η := by
        calc
          ((m₀ + 1 : ℕ) : ℝ≥0∞) = ∑ _k ∈ Finset.range (m₀ + 1), (1 : ℝ≥0∞) := by simp
          _ ≤ ∑ k ∈ Finset.range (m₀ + 1), (Ik k).indicator 1 η := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hmem : η ∈ Ik k := by
                change x ≤ b - 2 * (k : ℤ)
                dsimp [m₀] at hk_le; omega
              simp [hmem]
           _ ≤ ∑' k : ℕ, (Ik k).indicator 1 η := sum_le_tsum _
      have hw_le : ((b + L - x : ℤ) : ℝ) ≤ (L : ℝ) + 2 * ((m₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [m₀]; omega : b + L - x ≤ L + 2 * ((m₀ + 1 : ℕ) : ℤ))
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := by
        dsimp [L]; push_cast; exact sub_nonneg.mpr (Nat.cast_le.mpr hmn)
      calc
        ENNReal.ofReal ((b + L - x : ℤ) : ℝ)
          ≤ ENNReal.ofReal ((L : ℝ) + 2 * ((m₀ + 1 : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hw_le
        _ = ENNReal.ofReal (L : ℝ) + 2 * ((m₀ + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add hL0 (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (L : ℝ) + 2 * ∑' k : ℕ, (Ik k).indicator 1 η := by gcongr
  let q : ℝ := 1 - (pB : ℝ) ^ (n - m)
  have hpow_pos : 0 < (pB : ℝ) ^ (n - m) := pow_pos hpB (n - m)
  have hpow_le : (pB : ℝ) ^ (n - m) ≤ 1 := pow_le_one₀ pB.2.1 pB.2.2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hmeas_ind : ∀ k, AEMeasurable ((Ik k).indicator (1 : (EvenLatticeSite → Bool) → ℝ≥0∞))
      (quenchedMeasure pG pB ξ) :=
    fun k ↦ (measurable_const.indicator (hIk_meas k)).aemeasurable
  have htsum_le : (∑' k : ℕ, quenchedMeasure pG pB ξ (Ik k)) ≤
      ENNReal.ofReal (1 / (pB : ℝ) ^ (n - m)) := by
    calc
      (∑' k : ℕ, quenchedMeasure pG pB ξ (Ik k))
        ≤ ∑' k : ℕ, ENNReal.ofReal (q ^ k) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            CompleteLattice.summable CompleteLattice.summable
          rw [← ENNReal.ofReal_toReal (measure_ne_top (quenchedMeasure pG pB ξ) (Ik k)),
            ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (quenchedMeasure_real_maxReachInt_le hle ξ hmn hb k)
      _ = ENNReal.ofReal (∑' k : ℕ, q ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq0 k)
            (summable_geometric_of_lt_one hq0 hq1)).symm
      _ = ENNReal.ofReal (1 / (pB : ℝ) ^ (n - m)) := by
          rw [tsum_geometric_of_lt_one hq0 hq1]
          congr 1; dsimp [q]; ring
  have hL_real : (L : ℝ) = (n : ℝ) - (m : ℝ) := by dsimp [L]; push_cast; rfl
  have hL_nn : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  calc
    (∫⁻ η, ‖(maxReachInt η m n b : ℝ)‖ₑ ∂quenchedMeasure pG pB ξ)
      ≤ ∫⁻ η, (C₀ + 2 * ∑' k : ℕ, (Ik k).indicator (1 : (EvenLatticeSite → Bool) → ℝ≥0∞) η)
          ∂quenchedMeasure pG pB ξ :=
        lintegral_mono hpt
    _ = C₀ + 2 * ∑' k : ℕ, quenchedMeasure pG pB ξ (Ik k) := by
        have hsum_meas : Measurable
            (fun η ↦ ∑' k : ℕ, (Ik k).indicator (1 : (EvenLatticeSite → Bool) → ℝ≥0∞) η) :=
          Measurable.tsum fun k ↦ measurable_const.indicator (hIk_meas k)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul 2 hsum_meas, lintegral_tsum hmeas_ind]
        simp_rw [lintegral_indicator_one (hIk_meas _)]
    _ ≤ C₀ + 2 * ENNReal.ofReal (1 / (pB : ℝ) ^ (n - m)) := by gcongr
    _ = ENNReal.ofReal (|(b : ℝ) + ((n : ℝ) - (m : ℝ))| + ((n : ℝ) - (m : ℝ)) +
          2 / (pB : ℝ) ^ (n - m)) := by
        dsimp [C₀]
        rw [hL_real, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (abs_nonneg _) hL_nn,
          ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) hL_nn) (by positivity)]
        congr 1; ring

/-- Quenched integrability of `maxReachInt η m n b` for $0 < p_B \le p_G$, $m \le n$, and
$b \in H_m$. -/
theorem integrable_maxReachInt_quenchedMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) :
    Integrable (fun η ↦ (maxReachInt η m n b : ℝ)) (quenchedMeasure pG pB ξ) := by
  refine ⟨((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (measurable_maxReachInt m n b)).aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (lintegral_enorm_maxReachInt_le hpB hle ξ hmn hb) ENNReal.ofReal_lt_top

/-- Quenched integrability of `rightEdgeInt η n` for $0 < p_B \le p_G$. -/
theorem integrable_rightEdgeInt_quenchedMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) (n : ℕ) :
    Integrable (fun η ↦ (rightEdgeInt η n : ℝ)) (quenchedMeasure pG pB ξ) :=
  integrable_maxReachInt_quenchedMeasure hpB hle ξ (Nat.zero_le n) zero_mem_lineCoords_zero

/-- Quenched integrability of `sSup (reachSet η m n (halfLineLe m b))` for $0 < p_B \le p_G$,
$m \le n$, and $b \in H_m$. -/
theorem integrable_csSup_halfLineLe_quenchedMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) :
    Integrable (fun η ↦ ((sSup (reachSet η m n (halfLineLe m b)) : ℤ) : ℝ))
      (quenchedMeasure pG pB ξ) :=
  (integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hb).congr
    ((ae_maxReachInt_eq_csSup_quenchedMeasure hpB hle ξ hmn b).mono fun η h ↦ by
      change (maxReachInt η m n b : ℝ) = ((sSup (reachSet η m n (halfLineLe m b)) : ℤ) : ℝ)
      rw [h])

/-- Annealed integrability of `maxReachInt` under `couplingMeasure δ` for $0 < p_B \le p_G$,
$m \le n$, and $b \in H_m$. -/
theorem integrable_maxReachInt_couplingMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) :
    Integrable (fun ω : CouplingSpace ↦
      (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) m n b : ℝ)) (couplingMeasure δ) := by
  let g : (EvenLatticeSite → Bool) → ℝ := fun η ↦ (maxReachInt η m n b : ℝ)
  have hg : Measurable g :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_maxReachInt m n b)
  refine ⟨(hg.comp (measurable_coupledConfig_coupling pG pB)).aestronglyMeasurable, ?_⟩
  change (∫⁻ ω, ‖g (coupledConfig pG pB ω.1 ω.2.1)‖ₑ ∂couplingMeasure δ) < ⊤
  rw [couplingMeasure_def,
    lintegral_prod (fun ω : CouplingSpace ↦ ‖g (coupledConfig pG pB ω.1 ω.2.1)‖ₑ)
      (hg.eNorm.comp (measurable_coupledConfig_coupling pG pB)).aemeasurable]
  let C : ℝ≥0∞ := ENNReal.ofReal (|(b : ℝ) + ((n : ℝ) - (m : ℝ))| + ((n : ℝ) - (m : ℝ)) +
    2 / (pB : ℝ) ^ (n - m))
  have hsec : ∀ ξ : EnvConfig,
      (∫⁻ q : (EvenLatticeSite → unitInterval) × (ℕ → unitInterval),
        ‖g (coupledConfig pG pB ξ q.1)‖ₑ ∂uniformSiteMeasure.prod uniformAuxMeasure) ≤ C := by
    intro ξ
    have hfst : uniformSiteMeasure = (uniformSiteMeasure.prod uniformAuxMeasure).map Prod.fst := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h1 : (∫⁻ q : (EvenLatticeSite → unitInterval) × (ℕ → unitInterval),
        ‖g (coupledConfig pG pB ξ q.1)‖ₑ ∂uniformSiteMeasure.prod uniformAuxMeasure) =
        ∫⁻ η, ‖g η‖ₑ ∂quenchedMeasure pG pB ξ := by
      rw [← map_coupledConfig_uniformSiteMeasure pG pB ξ,
        lintegral_map hg.eNorm (measurable_coupledConfig pG pB ξ)]
      conv_rhs => rw [hfst]
      rw [lintegral_map (f := fun a ↦ ‖g (coupledConfig pG pB ξ a)‖ₑ)
        (hg.eNorm.comp (measurable_coupledConfig pG pB ξ)) measurable_fst]
    rw [h1]
    exact lintegral_enorm_maxReachInt_le hpB hle ξ hmn hb
  calc
    (∫⁻ ξ, ∫⁻ q, ‖g (coupledConfig pG pB ξ q.1)‖ₑ ∂uniformSiteMeasure.prod uniformAuxMeasure
        ∂envMeasure δ)
      ≤ ∫⁻ _ξ, C ∂envMeasure δ := lintegral_mono hsec
    _ = C := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Annealed integrability of `rightEdgeInt` under `couplingMeasure δ` for $0 < p_B \le p_G$. -/
theorem integrable_rightEdgeInt_couplingMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    Integrable (fun ω : CouplingSpace ↦
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ)) (couplingMeasure δ) :=
  integrable_maxReachInt_couplingMeasure hpB hle δ (Nat.zero_le n) zero_mem_lineCoords_zero

/-- Fubini expectation formula for `rightEdgeInt` under `couplingMeasure δ`. -/
theorem integral_rightEdgeInt_couplingMeasure_eq_integral_quenched {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    (∫ ω, (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) n : ℝ) ∂couplingMeasure δ) =
      ∫ ξ, (∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB ξ) ∂envMeasure δ := by
  have hint := integrable_rightEdgeInt_couplingMeasure hpB hle δ n
  rw [couplingMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  congr 1 with ξ
  let g : (EvenLatticeSite → Bool) → ℝ := fun η ↦ (rightEdgeInt η n : ℝ)
  have hg : Measurable g :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt n)
  have hfst : uniformSiteMeasure = (uniformSiteMeasure.prod uniformAuxMeasure).map Prod.fst := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← map_coupledConfig_uniformSiteMeasure pG pB ξ,
    integral_map (measurable_coupledConfig pG pB ξ).aemeasurable hg.aestronglyMeasurable]
  conv_rhs => rw [hfst]
  rw [integral_map (f := fun x ↦ g (coupledConfig pG pB ξ x)) measurable_fst.aemeasurable
      (hg.comp (measurable_coupledConfig pG pB ξ)).aestronglyMeasurable]

private lemma maxReachInt_shift_two_eq (η : EvenLatticeSite → Bool) (m n : ℕ) {b : ℤ}
    (hb : b ∈ lineCoords m) :
    maxReachInt (η ∘ shiftEvenSite 2 0 (by decide)) m n (b - 2) = maxReachInt η m n b - 2 := by
  have hset : reachSet (η ∘ shiftEvenSite 2 0 (by decide)) m n (halfLineLe m (b - 2)) =
      (· - 2) '' reachSet η m n (halfLineLe m b) := by
    have himg := image_add_reachSet_shiftEvenSite η 2 0 (by decide) m n (halfLineLe m (b - 2))
    rw [Nat.add_zero, Nat.add_zero] at himg
    have hhalf : (· + (2 : ℤ)) '' halfLineLe m (b - 2) = halfLineLe m b := by
      ext x
      simp only [Set.mem_image, mem_halfLineLe_iff]
      refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      · subst hyx
        obtain ⟨k, hk⟩ := hy1
        exact ⟨⟨k + 1, by omega⟩, by omega⟩
      · exact ⟨x - 2, ⟨(sub_two_mul_mem_lineCoords_iff 1).mpr hx1, by omega⟩, by omega⟩
    rw [hhalf] at himg
    ext x
    simp only [Set.mem_image]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · have hx2 : x + 2 ∈ reachSet η m n (halfLineLe m b) := by
        rw [← himg]; exact ⟨x, hx, rfl⟩
      exact ⟨x + 2, hx2, by omega⟩
    · subst hyx
      have hy_in : (y - 2) + 2 ∈ (· + (2 : ℤ)) ''
          reachSet (η ∘ shiftEvenSite 2 0 (by decide)) m n (halfLineLe m (b - 2)) := by
        rw [himg]; simpa using hy
      obtain ⟨z, hz, hzy⟩ := hy_in
      have hzeq : z = y - 2 := by dsimp at hzy; omega
      exact hzeq ▸ hz
  let _ := hb
  by_cases hne : (reachSet η m n (halfLineLe m b)).Nonempty
  · have hne' : (reachSet (η ∘ shiftEvenSite 2 0 (by decide)) m n
        (halfLineLe m (b - 2))).Nonempty := hset ▸ hne.image (· - 2)
    rw [maxReachInt_of_nonempty hne', maxReachInt_of_nonempty hne]
    have hbdd := bddAbove_reachSet_halfLineLe η m n b
    have hbdd' := bddAbove_reachSet_halfLineLe (η ∘ shiftEvenSite 2 0 (by decide)) m n (b - 2)
    refine le_antisymm ?_ ?_
    · refine csSup_le hne' ?_
      rw [hset]
      rintro _ ⟨y, hy, rfl⟩
      exact sub_le_sub_right (le_csSup hbdd hy) 2
    · have hmem := Int.csSup_mem hne hbdd
      refine le_csSup hbdd' ?_
      rw [hset]; exact ⟨_, hmem, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne' : reachSet (η ∘ shiftEvenSite 2 0 (by decide)) m n (halfLineLe m (b - 2)) = ∅ := by
      simp [hset, hne]
    rw [maxReachInt_of_eq_empty hne', maxReachInt_of_eq_empty hne]
    omega

/-- Exact horizontal-shift expectation gain of $2$ between $H_m^b$ and $H_m^{b - 2}$ for
$0 < p_B \le p_G$, $m \le n$, and $b \in H_m$. -/
theorem integral_maxReachInt_sub_two {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ} (hb : b ∈ lineCoords m) :
    (∫ η, ((maxReachInt η m n b : ℝ) - (maxReachInt η m n (b - 2) : ℝ))
        ∂quenchedMeasure pG pB ξ) = 2 := by
  have hb2 : b - 2 ∈ lineCoords m := (sub_two_mul_mem_lineCoords_iff 1).mpr hb
  have hint1 := integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hb
  have hint2 := integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hb2
  rw [integral_sub hint1 hint2]
  have hshift := map_horizShift_quenchedMeasure pG pB ξ 2 (by decide)
  have hm_sh : Measurable (fun η : EvenLatticeSite → Bool ↦
      η ∘ shiftEvenSite 2 0 (by decide)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply (shiftEvenSite 2 0 (by decide) z)
  have hm_f : Measurable (fun η : EvenLatticeSite → Bool ↦ (maxReachInt η m n (b - 2) : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_maxReachInt m n (b - 2))
  have hid : (∫ η, (maxReachInt η m n (b - 2) : ℝ) ∂quenchedMeasure pG pB ξ) =
      (∫ η, (maxReachInt η m n b : ℝ) ∂quenchedMeasure pG pB ξ) - 2 := by
    nth_rw 1 [← hshift]
    rw [integral_map hm_sh.aemeasurable hm_f.aestronglyMeasurable]
    have hpt : (fun η : EvenLatticeSite → Bool ↦
        (maxReachInt (η ∘ shiftEvenSite 2 0 (by decide)) m n (b - 2) : ℝ)) =
        fun η ↦ (maxReachInt η m n b : ℝ) - 2 := by
      ext η
      rw [maxReachInt_shift_two_eq η m n hb]; push_cast; rfl
    rw [hpt, integral_sub hint1 (integrable_const 2), integral_const, probReal_univ, one_smul]
  linarith

/-- Pointwise almost-everywhere lower bound comparing $\max \zeta_{m, n}(B) - \max \zeta_{m, n}(A)$
against $\max \zeta_{m, n}(H_m^{\max B}) - \max \zeta_{m, n}(H_m^{\max B - 2})$ whenever
$A \subseteq B \subseteq H_m$ with $A$ infinite, unbounded below, $B$ bounded above, and
$\max A < \max B$. -/
theorem ae_maxReachInt_sub_le_csSup_reachSet_sub {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A B : Set ℤ}
    (hAB : A ⊆ B) (hBm : B ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A)
    (hB_bdd : BddAbove B) (hmax : sSup A < sSup B) :
    ∀ᵐ η ∂quenchedMeasure pG pB ξ,
      0 ≤ (maxReachInt η m n (sSup B) : ℝ) - (maxReachInt η m n (sSup B - 2) : ℝ) ∧
        (maxReachInt η m n (sSup B) : ℝ) - (maxReachInt η m n (sSup B - 2) : ℝ) ≤
          ((sSup (reachSet η m n B) : ℤ) : ℝ) - ((sSup (reachSet η m n A) : ℤ) : ℝ) := by
  let xstar : ℤ := sSup B
  have hA_bdd : BddAbove A := hB_bdd.mono hAB
  have hB_ne : B.Nonempty := hA_inf.nonempty.mono hAB
  have hxstar_B : xstar ∈ B := Int.csSup_mem hB_ne hB_bdd
  have hxstar_m : xstar ∈ lineCoords m := hBm hxstar_B
  have hA_sub_diff : A ⊆ B \ {xstar} := by
    intro a ha
    refine ⟨hAB ha, fun heq ↦ ?_⟩
    have hle_sup : a ≤ sSup A := le_csSup hA_bdd ha
    have ha_eq : a = xstar := heq
    have hlt : sSup A < xstar := hmax
    omega
  have hdiff_sub_half : B \ {xstar} ⊆ halfLineLe m (xstar - 2) := by
    rintro y ⟨hyB, hy_ne⟩
    have hym : y ∈ lineCoords m := hBm hyB
    have hy_le : y ≤ xstar := le_csSup hB_bdd hyB
    have hy_lt : y < xstar := lt_of_le_of_ne hy_le hy_ne
    obtain ⟨k₁, hk₁⟩ := id hxstar_m; obtain ⟨k₂, hk₂⟩ := id hym
    exact ⟨hym, by omega⟩
  have hB_split : B = {xstar} ∪ (B \ {xstar}) := by
    ext y; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    exact ⟨fun hy ↦ by by_cases h : y = xstar <;> [exact .inl h; exact .inr ⟨hy, h⟩],
      fun h ↦ h.elim (fun hy ↦ hy ▸ hxstar_B) And.left⟩
  have hhalf_split : halfLineLe m xstar = {xstar} ∪ halfLineLe m (xstar - 2) := by
    ext y
    simp only [mem_halfLineLe_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨hym, hyle⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hy : y = xstar
      · exact .inl hy
      · obtain ⟨k₁, hk₁⟩ := id hxstar_m; obtain ⟨k₂, hk₂⟩ := id hym
        exact .inr ⟨hym, by omega⟩
    · rcases h with rfl | ⟨hym, hyle⟩
      · exact ⟨hxstar_m, le_rfl⟩
      · exact ⟨hym, by omega⟩
  filter_upwards [ae_reachSet_nonempty_quenchedMeasure hpB hle ξ hmn (hAB.trans hBm) hA_inf
    hA_nbdd] with η hne_A
  let SA : Set ℤ := reachSet η m n A
  let SB : Set ℤ := reachSet η m n B
  let SB' : Set ℤ := reachSet η m n (B \ {xstar})
  let Sx : Set ℤ := reachSet η m n {xstar}
  let H0 : Set ℤ := reachSet η m n (halfLineLe m (xstar - 2))
  let H1 : Set ℤ := reachSet η m n (halfLineLe m xstar)
  have hSA_SB' : SA ⊆ SB' := reachSet_mono_set η m n hA_sub_diff
  have hSB'_H0 : SB' ⊆ H0 := reachSet_mono_set η m n hdiff_sub_half
  have hH0_H1 : H0 ⊆ H1 := reachSet_mono_set η m n (halfLineLe_mono (by omega))
  have hne_SB' : SB'.Nonempty := hne_A.mono hSA_SB'
  have hne_H0 : H0.Nonempty := hne_SB'.mono hSB'_H0
  have hne_H1 : H1.Nonempty := hne_H0.mono hH0_H1
  have hbdd_SB' : BddAbove SB' :=
    bddAbove_reachSet_of_bddAbove η m n (hB_bdd.mono Set.sdiff_subset)
  have hbdd_Sx : BddAbove Sx :=
    bddAbove_reachSet_of_bddAbove η m n (Set.finite_singleton _).bddAbove
  have hbdd_H0 : BddAbove H0 := bddAbove_reachSet_halfLineLe η m n (xstar - 2)
  have hbdd_H1 : BddAbove H1 := bddAbove_reachSet_halfLineLe η m n xstar
  have hSB_eq : SB = Sx ∪ SB' := by dsimp [SB, Sx, SB']; rw [← reachSet_union, ← hB_split]
  have hH1_eq : H1 = Sx ∪ H0 := by dsimp [H1, Sx, H0]; rw [← reachSet_union, ← hhalf_split]
  change 0 ≤ (maxReachInt η m n xstar : ℝ) - (maxReachInt η m n (xstar - 2) : ℝ) ∧
    (maxReachInt η m n xstar : ℝ) - (maxReachInt η m n (xstar - 2) : ℝ) ≤
      ((sSup SB : ℤ) : ℝ) - ((sSup SA : ℤ) : ℝ)
  rw [maxReachInt_of_nonempty hne_H1, maxReachInt_of_nonempty hne_H0]
  have hH0_le_H1 : sSup H0 ≤ sSup H1 := csSup_le_csSup hbdd_H1 hne_H0 hH0_H1
  have hA_le_SB' : sSup SA ≤ sSup SB' := csSup_le_csSup hbdd_SB' hne_A hSA_SB'
  have hSB'_le_H0 : sSup SB' ≤ sSup H0 := csSup_le_csSup hbdd_H0 hne_SB' hSB'_H0
  have hint_ineq : sSup H1 - sSup H0 ≤ sSup SB - sSup SA := by
    by_cases hne_Sx : Sx.Nonempty
    · have hsup_SB : sSup SB = max (sSup Sx) (sSup SB') := by
        rw [hSB_eq]; exact csSup_union hbdd_Sx hne_Sx hbdd_SB' hne_SB'
      have hsup_H1 : sSup H1 = max (sSup Sx) (sSup H0) := by
        rw [hH1_eq]; exact csSup_union hbdd_Sx hne_Sx hbdd_H0 hne_H0
      rw [hsup_SB, hsup_H1]; omega
    · have hemp_Sx : Sx = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_Sx
      have hSB_eq' : SB = SB' := by rw [hSB_eq, hemp_Sx, Set.empty_union]
      have hH1_eq' : H1 = H0 := by rw [hH1_eq, hemp_Sx, Set.empty_union]
      rw [hSB_eq', hH1_eq']; omega
  exact ⟨by exact_mod_cast Int.sub_nonneg_of_le hH0_le_H1, by exact_mod_cast hint_ineq⟩

/-- One-point expected gain (`ℝ≥0∞` Lebesgue integral form, requiring no extra integrability
assumption on $\max \zeta_{m, n}(A)$): for $0 < p_B \le p_G$, $m \le n$, and
$A \subseteq B \subseteq H_m$ with $A$ infinite, not bounded below, $B$ bounded above, and
$\max A < \max B$, $\mathbb{E}^\xi[\max \zeta_{m, n}(B) - \max \zeta_{m, n}(A)] \ge 2$. -/
theorem two_le_lintegral_csSup_reachSet_sub {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A B : Set ℤ}
    (hAB : A ⊆ B) (hBm : B ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A)
    (hB_bdd : BddAbove B) (hmax : sSup A < sSup B) :
    (2 : ℝ≥0∞) ≤ ∫⁻ η, ENNReal.ofReal
      (((sSup (reachSet η m n B) : ℤ) : ℝ) - ((sSup (reachSet η m n A) : ℤ) : ℝ))
      ∂quenchedMeasure pG pB ξ := by
  let xstar : ℤ := sSup B
  have hB_ne : B.Nonempty := hA_inf.nonempty.mono hAB
  have hxstar_m : xstar ∈ lineCoords m := hBm (Int.csSup_mem hB_ne hB_bdd)
  have hxstar2_m : xstar - 2 ∈ lineCoords m := (sub_two_mul_mem_lineCoords_iff 1).mpr hxstar_m
  let Z : (EvenLatticeSite → Bool) → ℝ :=
    fun η ↦ (maxReachInt η m n xstar : ℝ) - (maxReachInt η m n (xstar - 2) : ℝ)
  have hZ_int : Integrable Z (quenchedMeasure pG pB ξ) :=
    (integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hxstar_m).sub
      (integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hxstar2_m)
  have hae := ae_maxReachInt_sub_le_csSup_reachSet_sub hpB hle ξ hmn hAB hBm hA_inf hA_nbdd
    hB_bdd hmax
  have hZ_nonneg : 0 ≤ᵐ[quenchedMeasure pG pB ξ] Z := hae.mono fun _ h ↦ h.1
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (∫ η, Z η ∂quenchedMeasure pG pB ξ) := by
    rw [integral_maxReachInt_sub_two hpB hle ξ hmn hxstar_m, ENNReal.ofReal_ofNat]
  rw [h2, ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nonneg]
  exact lintegral_mono_ae (hae.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2)

/-- Bochner-integral form of the one-point expected gain whenever the nonnegative difference
$\max \zeta_{m, n}(B) - \max \zeta_{m, n}(A)$ is integrable under `quenchedMeasure pG pB ξ`. -/
theorem two_le_integral_csSup_reachSet_sub_of_integrable {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A B : Set ℤ}
    (hAB : A ⊆ B) (hBm : B ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A)
    (hB_bdd : BddAbove B) (hmax : sSup A < sSup B)
    (hint : Integrable (fun η ↦ ((sSup (reachSet η m n B) : ℤ) : ℝ) -
      ((sSup (reachSet η m n A) : ℤ) : ℝ)) (quenchedMeasure pG pB ξ)) :
    2 ≤ ∫ η, (((sSup (reachSet η m n B) : ℤ) : ℝ) - ((sSup (reachSet η m n A) : ℤ) : ℝ))
      ∂quenchedMeasure pG pB ξ := by
  let xstar : ℤ := sSup B
  have hB_ne : B.Nonempty := hA_inf.nonempty.mono hAB
  have hxstar_m : xstar ∈ lineCoords m := hBm (Int.csSup_mem hB_ne hB_bdd)
  have hxstar2_m : xstar - 2 ∈ lineCoords m := (sub_two_mul_mem_lineCoords_iff 1).mpr hxstar_m
  have hZ_int : Integrable
      (fun η ↦ (maxReachInt η m n xstar : ℝ) - (maxReachInt η m n (xstar - 2) : ℝ))
      (quenchedMeasure pG pB ξ) :=
    (integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hxstar_m).sub
      (integrable_maxReachInt_quenchedMeasure hpB hle ξ hmn hxstar2_m)
  have hae := (ae_maxReachInt_sub_le_csSup_reachSet_sub hpB hle ξ hmn hAB hBm hA_inf hA_nbdd
    hB_bdd hmax).mono fun _ h ↦ h.2
  calc
    (2 : ℝ) = ∫ η, ((maxReachInt η m n xstar : ℝ) - (maxReachInt η m n (xstar - 2) : ℝ))
        ∂quenchedMeasure pG pB ξ := (integral_maxReachInt_sub_two hpB hle ξ hmn hxstar_m).symm
    _ ≤ ∫ η, (((sSup (reachSet η m n B) : ℤ) : ℝ) - ((sSup (reachSet η m n A) : ℤ) : ℝ))
        ∂quenchedMeasure pG pB ξ := integral_mono_ae hZ_int hint hae

/-- Unconditional Bochner-integral gain of at least $2$ between half-lines $H_m^{b_1}$ and
$H_m^{b_2}$ whenever $b_1, b_2 \in H_m$ satisfy $b_1 < b_2$. -/
theorem two_le_integral_maxReachInt_sub {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b₁ b₂ : ℤ}
    (hb₁ : b₁ ∈ lineCoords m) (hb₂ : b₂ ∈ lineCoords m) (hlt : b₁ < b₂) :
    2 ≤ ∫ η, ((maxReachInt η m n b₂ : ℝ) - (maxReachInt η m n b₁ : ℝ))
      ∂quenchedMeasure pG pB ξ := by
  have hsup1 : sSup (halfLineLe m b₁) = b₁ :=
    le_antisymm (csSup_le ⟨b₁, hb₁, le_rfl⟩ fun _ hx ↦ hx.2)
      (le_csSup (bddAbove_halfLineLe m b₁) ⟨hb₁, le_rfl⟩)
  have hsup2 : sSup (halfLineLe m b₂) = b₂ :=
    le_antisymm (csSup_le ⟨b₂, hb₂, le_rfl⟩ fun _ hx ↦ hx.2)
      (le_csSup (bddAbove_halfLineLe m b₂) ⟨hb₂, le_rfl⟩)
  have hae1 := ae_maxReachInt_eq_csSup_quenchedMeasure hpB hle ξ hmn b₁
  have hae2 := ae_maxReachInt_eq_csSup_quenchedMeasure hpB hle ξ hmn b₂
  have hint_sup : Integrable (fun η ↦ ((sSup (reachSet η m n (halfLineLe m b₂)) : ℤ) : ℝ) -
      ((sSup (reachSet η m n (halfLineLe m b₁)) : ℤ) : ℝ)) (quenchedMeasure pG pB ξ) :=
    (integrable_csSup_halfLineLe_quenchedMeasure hpB hle ξ hmn hb₂).sub
      (integrable_csSup_halfLineLe_quenchedMeasure hpB hle ξ hmn hb₁)
  have hcongr : (∫ η, ((maxReachInt η m n b₂ : ℝ) - (maxReachInt η m n b₁ : ℝ))
      ∂quenchedMeasure pG pB ξ) =
      ∫ η, (((sSup (reachSet η m n (halfLineLe m b₂)) : ℤ) : ℝ) -
        ((sSup (reachSet η m n (halfLineLe m b₁)) : ℤ) : ℝ)) ∂quenchedMeasure pG pB ξ :=
    integral_congr_ae ((hae1.and hae2).mono fun η ⟨h1, h2⟩ ↦ by
      change (maxReachInt η m n b₂ : ℝ) - (maxReachInt η m n b₁ : ℝ) =
        ((sSup (reachSet η m n (halfLineLe m b₂)) : ℤ) : ℝ) -
          ((sSup (reachSet η m n (halfLineLe m b₁)) : ℤ) : ℝ)
      rw [h1, h2])
  rw [hcongr]
  exact two_le_integral_csSup_reachSet_sub_of_integrable hpB hle ξ hmn
    (halfLineLe_mono hlt.le) (halfLineLe_subset_lineCoords m b₂) (infinite_halfLineLe m b₁)
    (not_bddBelow_halfLineLe m b₁) (bddAbove_halfLineLe m b₂) (by rw [hsup1, hsup2]; exact hlt)
    hint_sup

/-! #### Specializations to Critical Bad Lines ($p_B = \widetilde{p}_c^{\mathrm{site}}$) -/

/-- Critical-bad-line specialization of `quenchedMeasure_reachSet_eq_empty`. -/
theorem quenchedMeasure_crit_reachSet_eq_empty {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ}
    (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A) :
    quenchedMeasure pG orientedSiteCritUnit ξ {η | reachSet η m n A = ∅} = 0 :=
  quenchedMeasure_reachSet_eq_empty orientedSiteCritProb_pos hle ξ hmn hAm hA_inf hA_nbdd

/-- Critical-bad-line specialization of `quenchedMeasure_real_maxReachInt_le`. -/
theorem quenchedMeasure_crit_real_maxReachInt_le {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ}
    (hb : b ∈ lineCoords m) (k : ℕ) :
    (quenchedMeasure pG orientedSiteCritUnit ξ).real
        {η | maxReachInt η m n b ≤ b - 2 * (k : ℤ)} ≤
      (1 - orientedSiteCritProb ^ (n - m)) ^ k :=
  quenchedMeasure_real_maxReachInt_le hle ξ hmn hb k

/-- Critical-bad-line specialization of `integrable_maxReachInt_quenchedMeasure`. -/
theorem integrable_maxReachInt_crit_quenchedMeasure {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {b : ℤ}
    (hb : b ∈ lineCoords m) :
    Integrable (fun η ↦ (maxReachInt η m n b : ℝ)) (quenchedMeasure pG orientedSiteCritUnit ξ) :=
  integrable_maxReachInt_quenchedMeasure orientedSiteCritProb_pos hle ξ hmn hb

/-- Critical-bad-line specialization of `integrable_rightEdgeInt_quenchedMeasure`. -/
theorem integrable_rightEdgeInt_crit_quenchedMeasure {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig) (n : ℕ) :
    Integrable (fun η ↦ (rightEdgeInt η n : ℝ)) (quenchedMeasure pG orientedSiteCritUnit ξ) :=
  integrable_rightEdgeInt_quenchedMeasure orientedSiteCritProb_pos hle ξ n

/-- Critical-bad-line specialization of `integrable_rightEdgeInt_couplingMeasure`. -/
theorem integrable_rightEdgeInt_crit_couplingMeasure {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) (n : ℕ) :
    Integrable (fun ω : CouplingSpace ↦
      (rightEdgeInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n : ℝ))
      (couplingMeasure δ) :=
  integrable_rightEdgeInt_couplingMeasure orientedSiteCritProb_pos hle δ n

/-- Critical-bad-line specialization of `two_le_lintegral_csSup_reachSet_sub`. -/
theorem two_le_lintegral_crit_csSup_reachSet_sub {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A B : Set ℤ}
    (hAB : A ⊆ B) (hBm : B ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A)
    (hB_bdd : BddAbove B) (hmax : sSup A < sSup B) :
    (2 : ℝ≥0∞) ≤ ∫⁻ η, ENNReal.ofReal
      (((sSup (reachSet η m n B) : ℤ) : ℝ) - ((sSup (reachSet η m n A) : ℤ) : ℝ))
      ∂quenchedMeasure pG orientedSiteCritUnit ξ :=
  two_le_lintegral_csSup_reachSet_sub orientedSiteCritProb_pos hle ξ hmn hAB hBm hA_inf hA_nbdd
    hB_bdd hmax

end BasicAndGainLemmas

end Papers.arxiv_2610_18312

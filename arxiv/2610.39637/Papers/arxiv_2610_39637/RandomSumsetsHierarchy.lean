module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.RandomSumsetsRigid
public import Papers.arxiv_2610_39637.RandomSumsetsStrategies

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sufficient and Necessary Conditions `(F)` and `(N)`, Hierarchy Theorem, and Strictness Examples

This module formalizes conditions `(F)` (`CondF`) and `(N)` (`CondN`), the implication chain
`(F) ⇒ P_p(E_{BC}) = 1 ⇒ (N) ⇒ P_p(E_{<ω}) = 1` (`thm_hierarchy`), the level-set and scaled
indicator corollaries (`condF_of_levelSet`, `qInd_iff`), and the three dissociated-set examples
(`ex_tree`, `ex_half`, `ex_rigid`, combined in `thm_hierarchy_strict`) proving that none of the
three implications can be reversed, from Section 12 (`sections/integers_B.tex`) of Shisheng Li and
Yong Su, *Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`):

* **Conditions `(F)` and `(N)` and `thm_hierarchy`**: `(F)` (`CondF p`) requires infinite
  `B₀, C₀ ⊆ posNatSet` with `∑_{c ∈ C₀} w_U(c) = ∞` for finite `U ⊆ B₀` and
  `∑_{b ∈ B₀} w_V(b) = ∞` for finite `V ⊆ C₀`; `(N)` (`CondN p`) requires infinite
  `B₀, C₀ ⊆ posNatSet` with `S_G = ∞` for all finite nonempty `G ⊆ B₀` and `G ⊆ C₀`.
* **Level-set and scaled indicator corollaries (`condF_of_levelSet`, `qInd_iff`)**: if
  `{n | p_n ≥ δ}` (`δ > 0`) contains `B₀ + C₀` for infinite `B₀, C₀ ⊆ posNatSet`, then `CondF p`
  holds; in particular for `p = q 1_D` (`0 < q ≤ 1`), `P_p(E_{BC}) = 1 ↔ HasPosSumset D`.
* **Strictness examples (`ex_tree`, `ex_half`, `ex_rigid`, `thm_hierarchy_strict`)**:
  * `ex_tree`: binary-tree comparability weights `p_{β_σ + γ_τ} = 1 / (max(|σ|, |τ|) + 1)` satisfy
    `P_p(E_{BC}) = 1` while `¬ CondF p`.
  * `ex_half`: deterministic set `D = {β_{k, m} + γ_i : i ≤ k}` satisfies `CondN (1_D)` and
    `E_{<ω}` while `P_{1_D}(E_{BC}) = 0` (`¬ HasPosSumset D`).
  * `ex_rigid`: deterministic set `D = {β_{k, m} + γ_{k, i} : i < k}` satisfies
    `P_{1_D}(E_{<ω}) = 1` while `¬ CondN (1_D)`.

## Main declarations

* `Papers.arxiv_2610_39637.CondF`, `Papers.arxiv_2610_39637.CondN`: sufficient condition `(F)`
  and necessary condition `(N)`.
* `Papers.arxiv_2610_39637.thm_hierarchy`, `Papers.arxiv_2610_39637.thm_hierarchy_ae`,
  `Papers.arxiv_2610_39637.condF_of_levelSet`, `Papers.arxiv_2610_39637.qInd`,
  `Papers.arxiv_2610_39637.qInd_iff`: hierarchy implications and level-set consequences.
* `Papers.arxiv_2610_39637.PrefixComparable`, `Papers.arxiv_2610_39637.treeProb`,
  `Papers.arxiv_2610_39637.ex_tree`: binary-tree separation between `(F)` and `P(E_{BC}) = 1`.
* `Papers.arxiv_2610_39637.halfSet`, `Papers.arxiv_2610_39637.ex_half`: deterministic
  separation between `P(E_{BC}) = 1` and `(N)`.
* `Papers.arxiv_2610_39637.rigidCounterSet`, `Papers.arxiv_2610_39637.ex_rigid`,
  `Papers.arxiv_2610_39637.thm_hierarchy_strict`: deterministic separation between `(N)` and
  `P(E_{<ω}) = 1`, and combined strictness theorem instantiated on `nineRigidSeq`.

## Source correspondence

* `sections/integers_B.tex`:
  * `\label{IB:thm:hierarchy}` and remarks (lines 700–719, 961–975): `CondF`, `CondN`,
    `thm_hierarchy`, `condF_of_levelSet`, `qInd_iff`.
  * `\label{IB:ex:tree}` (lines 977–1006): `treeProb`, `ex_tree`.
  * `\label{IB:ex:half}` (lines 1008–1018): `halfSet`, `ex_half`.
  * `\label{IB:ex:rigid}` (lines 1020–1035): `rigidCounterSet`, `ex_rigid`, `thm_hierarchy_strict`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Conditions `(F)` and `(N)`, `thm_hierarchy`, and Level-Set Consequences -/

section HierarchyTheorem

/-- **Condition `(F)` (`CondF p`)**: there exist infinite subsets `B₀, C₀ ⊆ posNatSet` such that
`∑_{c ∈ C₀} w_U(c) = ∞` for every finite `U ⊆ B₀` and `∑_{b ∈ B₀} w_V(b) = ∞` for every finite
`V ⊆ C₀`. -/
def CondF (p : ℕ → unitInterval) : Prop :=
  ∃ B₀ C₀ : Set ℕ, B₀ ⊆ posNatSet ∧ C₀ ⊆ posNatSet ∧ B₀.Infinite ∧ C₀.Infinite ∧
    (∀ U : Finset ℕ, (U : Set ℕ) ⊆ B₀ → weightSum p U C₀ = ∞) ∧
    (∀ V : Finset ℕ, (V : Set ℕ) ⊆ C₀ → weightSum p V B₀ = ∞)

lemma condF_def (p : ℕ → unitInterval) :
    CondF p =
      (∃ B₀ C₀ : Set ℕ, B₀ ⊆ posNatSet ∧ C₀ ⊆ posNatSet ∧ B₀.Infinite ∧ C₀.Infinite ∧
        (∀ U : Finset ℕ, (U : Set ℕ) ⊆ B₀ → weightSum p U C₀ = ∞) ∧
        (∀ V : Finset ℕ, (V : Set ℕ) ⊆ C₀ → weightSum p V B₀ = ∞)) := by
  rfl

/-- **Condition `(N)` (`CondN p`)**: there exist infinite subsets `B₀, C₀ ⊆ posNatSet` such that
`S_G = ∞` for every finite nonempty `G ⊆ B₀` and for every finite nonempty `G ⊆ C₀`. -/
def CondN (p : ℕ → unitInterval) : Prop :=
  ∃ B₀ C₀ : Set ℕ, B₀ ⊆ posNatSet ∧ C₀ ⊆ posNatSet ∧ B₀.Infinite ∧ C₀.Infinite ∧
    (∀ G : Finset ℕ, G.Nonempty → (G : Set ℕ) ⊆ B₀ → seriesNat p G = ∞) ∧
    (∀ G : Finset ℕ, G.Nonempty → (G : Set ℕ) ⊆ C₀ → seriesNat p G = ∞)

lemma condN_def (p : ℕ → unitInterval) :
    CondN p =
      (∃ B₀ C₀ : Set ℕ, B₀ ⊆ posNatSet ∧ C₀ ⊆ posNatSet ∧ B₀.Infinite ∧ C₀.Infinite ∧
        (∀ G : Finset ℕ, G.Nonempty → (G : Set ℕ) ⊆ B₀ → seriesNat p G = ∞) ∧
        (∀ G : Finset ℕ, G.Nonempty → (G : Set ℕ) ⊆ C₀ → seriesNat p G = ∞)) := by
  rfl

/-- First implication of `thm_hierarchy`: `CondF p` implies `P_p(E_{BC}) = 1` (almost surely
`HasPosSumset (randPosSet ω)`). -/
theorem condF_imp_ae_hasPosSumset {p : ℕ → unitInterval} (h : CondF p) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω) := by
  rcases h with ⟨B₀, C₀, hBp, hCp, _, _, hU, hV⟩
  refine ae_hasPosSumset_of_isBCStrategy
    (isBCStrategy_pairsOf hBp hCp fun U V hUB hVC ↦ ⟨?_, ?_⟩)
  · rw [weightSum_def]
    exact tsum_indicator_sdiff_eq_top (weightPos_le_one p U)
      (by rw [← weightSum_def]; exact hU U hUB) V
  · rw [weightSum_def]
    exact tsum_indicator_sdiff_eq_top (weightPos_le_one p V)
      (by rw [← weightSum_def]; exact hV V hVC) U

/-- Second implication of `thm_hierarchy`: if `HasPosSumset (randPosSet ω)` holds almost surely
(`P_p(E_{BC}) = 1`), then `CondN p` holds. -/
theorem condN_of_ae_hasPosSumset {p : ℕ → unitInterval}
    (h : ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω)) : CondN p := by
  have h0 : ∀ᵐ ω ∂bernoulliProdMeasure p, ∀ G : Finset ℕ, G.Nonempty →
      seriesNat p G ≠ ∞ → ¬ HasPosFiniteShift (G.map Nat.castEmbedding) (randPosSet ω) := by
    rw [ae_all_iff]
    intro G
    by_cases hG : G.Nonempty ∧ seriesNat p G ≠ ∞
    · have hne : (G.map (Nat.castEmbedding (R := ℤ))).Nonempty := Finset.map_nonempty.mpr hG.1
      have hG2 : seriesInt p (G.map Nat.castEmbedding) ≠ ∞ := by
        rw [← seriesNat_def]
        exact hG.2
      exact ((thm_finite_ae p hne).2 hG2).mono fun _ hω _ _ ↦ hω
    · exact ae_of_all _ fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hG
  obtain ⟨ω, hBCω, hω⟩ := (h.and h0).exists
  rw [hasPosSumset_def] at hBCω
  rcases hBCω with ⟨B, C, hBp, hCp, hB, hC, hBC⟩
  refine ⟨B, C, hBp, hCp, hB, hC, fun G hGne hGB ↦ ?_, fun G hGne hGC ↦ ?_⟩
  · by_contra hne
    refine hω G hGne hne ((hasPosFiniteShift_cast_iff G (randPosSet ω)).mpr ⟨C, hCp, hC, ?_⟩)
    rintro _ ⟨c, hc, g, hg, rfl⟩
    change c + g ∈ randPosSet ω
    rw [add_comm]
    exact hBC ⟨g, hGB hg, c, hc, rfl⟩
  · by_contra hne
    refine hω G hGne hne ((hasPosFiniteShift_cast_iff G (randPosSet ω)).mpr ⟨B, hBp, hB, ?_⟩)
    rintro _ ⟨b, hb, g, hg, rfl⟩
    exact hBC ⟨b, hb, g, hGC hg, rfl⟩

/-- Third implication of `thm_hierarchy`: `CondN p` implies `P_p(E_{<ω}) = 1` (almost surely
`HasAllPosCardShift (randPosSet ω)`). -/
theorem condN_imp_eventAllCardShift {p : ℕ → unitInterval} (h : CondN p) :
    bernoulliProdMeasure p eventAllCardShift = 1 := by
  rcases h with ⟨_, C₀, _, hCp, _, hC, _, hGC⟩
  refine (thm_finite_all p).2.mpr fun k hk ↦ ?_
  obtain ⟨F, hFC, hFk⟩ := hC.exists_subset_card_eq k
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨F, hFC.trans hCp, hFk, hGC F hFne hFC⟩

/-- **Hierarchy theorem (`thm_hierarchy`)**:
`CondF p ⇒ P_p(E_{BC}) = 1 ⇒ CondN p ⇒ P_p(E_{<ω}) = 1`. -/
theorem thm_hierarchy (p : ℕ → unitInterval) :
    (CondF p → bernoulliProdMeasure p eventBC = 1) ∧
      (bernoulliProdMeasure p eventBC = 1 → CondN p) ∧
      (CondN p → bernoulliProdMeasure p eventAllCardShift = 1) := by
  have hm := nullMeasurableSet_eventBC p
  refine ⟨fun hF ↦ (prob_eq_one_iff_ae hm).mpr ((condF_imp_ae_hasPosSumset hF).mono
      fun _ h ↦ mem_eventBC_iff.mpr h),
    fun hp1 ↦ condN_of_ae_hasPosSumset (((prob_eq_one_iff_ae hm).mp hp1).mono
      fun _ h ↦ mem_eventBC_iff.mp h),
    condN_imp_eventAllCardShift⟩

/-- Almost-sure form of `thm_hierarchy`. -/
theorem thm_hierarchy_ae (p : ℕ → unitInterval) :
    (CondF p → ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω)) ∧
      ((∀ᵐ ω ∂bernoulliProdMeasure p, HasPosSumset (randPosSet ω)) → CondN p) ∧
      (CondN p → ∀ᵐ ω ∂bernoulliProdMeasure p, HasAllPosCardShift (randPosSet ω)) := by
  refine ⟨condF_imp_ae_hasPosSumset, condN_of_ae_hasPosSumset, fun hN ↦ ?_⟩
  have hm := measurableSet_eventAllCardShift.nullMeasurableSet (μ := bernoulliProdMeasure p)
  exact ((prob_eq_one_iff_ae hm).mp (condN_imp_eventAllCardShift hN)).mono
    fun _ h ↦ mem_eventAllCardShift_iff.mp h

/-- Level-set sufficiency criterion for `(F)`: if `p_{b + c} ≥ δ > 0` for all `b ∈ B₀`, `c ∈ C₀`
with infinite `B₀, C₀ ⊆ posNatSet`, then `CondF p` holds. -/
theorem condF_of_levelSet (p : ℕ → unitInterval) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {B₀ C₀ : Set ℕ}
    (hBp : B₀ ⊆ posNatSet) (hCp : C₀ ⊆ posNatSet) (hB : B₀.Infinite) (hC : C₀.Infinite)
    (h : ∀ b ∈ B₀, ∀ c ∈ C₀, δ ≤ probNat p (b + c)) :
    CondF p := by
  refine ⟨B₀, C₀, hBp, hCp, hB, hC, fun U hU ↦ ?_, fun V hV ↦ ?_⟩
  · rw [weightSum_def]
    refine tsum_indicator_eq_top hC (pow_ne_zero U.card hδ) fun c hc ↦ ?_
    rw [weightPos_def, ← Finset.prod_const]
    exact Finset.prod_le_prod fun u hu ↦ by rw [add_comm]; exact h u (hU hu) c hc
  · rw [weightSum_def]
    refine tsum_indicator_eq_top hB (pow_ne_zero V.card hδ) fun b hb ↦ ?_
    rw [weightPos_def, ← Finset.prod_const]
    exact Finset.prod_le_prod fun v hv ↦ h b hb v (hV hv)

/-- Scaled indicator probability sequence `p = q 1_D` (`q : unitInterval`, `D : Set ℕ`). -/
noncomputable def qInd (q : unitInterval) (D : Set ℕ) : ℕ → unitInterval := fun n ↦ by
  classical exact if n ∈ D then q else 0

/-- Scaled indicator characterization (`qInd_iff`): for `p = q 1_D` with `0 < q ≤ 1`,
`P_p(E_{BC}) = 1` iff `HasPosSumset D`. -/
theorem qInd_iff {q : unitInterval} (hq : 0 < (q : ℝ)) (D : Set ℕ) :
    bernoulliProdMeasure (qInd q D) eventBC = 1 ↔ HasPosSumset D := by
  classical
  have hm := nullMeasurableSet_eventBC (qInd q D)
  rw [prob_eq_one_iff_ae hm]
  constructor
  · intro hae
    have hsub : ∀ n : ℕ, ∀ᵐ ω ∂bernoulliProdMeasure (qInd q D),
        n ∈ randPosSet ω → n ∈ D := by
      intro n
      by_cases hn : n ∈ D
      · exact ae_of_all _ fun _ _ ↦ hn
      · have h0 : bernoulliProdMeasure (qInd q D) (cylNat {n}) = 0 := by
          rw [measure_cylNat, Finset.prod_singleton]
          by_cases hn1 : 1 ≤ n <;> simp [probNat_def, hn1, qInd, hn]
        refine (measure_eq_zero_iff_ae_notMem.mp h0).mono fun ω hω hmem ↦ absurd ?_ hω
        rw [mem_cylNat_iff]
        intro k hk
        rw [Finset.mem_singleton] at hk
        exact hk ▸ hmem
    obtain ⟨ω, hBCω, hω⟩ := (hae.and (ae_all_iff.mpr hsub)).exists
    rw [mem_eventBC_iff, hasPosSumset_def] at hBCω
    rcases hBCω with ⟨B, C, hBp, hCp, hB, hC, hBC⟩
    rw [hasPosSumset_def]
    exact ⟨B, C, hBp, hCp, hB, hC, fun n hn ↦ hω n (hBC hn)⟩
  · intro hD
    rw [hasPosSumset_def] at hD
    rcases hD with ⟨B₀, C₀, hBp, hCp, hB₀, hC₀, hBC⟩
    have hF : CondF (qInd q D) := by
      refine condF_of_levelSet (qInd q D) (δ := (toNNReal q : ℝ≥0∞)) ?_ hBp hCp hB₀ hC₀
        fun b hb c hc ↦ ?_
      · exact ne_of_gt (ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; exact hq))
      · have hmem : b + c ∈ D := hBC ⟨b, hb, c, hc, rfl⟩
        have hb1 : 1 ≤ b := hBp hb
        have hpos : 1 ≤ b + c := by omega
        simp [qInd, hpos, hmem]
    exact (condF_imp_ae_hasPosSumset hF).mono fun _ h ↦ mem_eventBC_iff.mpr h

end HierarchyTheorem

/-! ### 2. Strictness Examples `ex_half` and `ex_rigid` -/

section DeterministicStrictnessExamples

private lemma isRigidShift_mono {lam : ℕ → ℕ} {X Γ X' Γ' : Set ℤ} {t : ℤ}
    (hX : X' ⊆ X) (hΓ : Γ' ⊆ Γ) (ht : IsRigidShift lam X Γ t) :
    IsRigidShift lam X' Γ' t := by
  rw [isRigidShift_def] at ht ⊢
  exact ⟨fun x hx ↦ ht.1 x (hX hx), fun c hc ↦ ht.2.1 c (hΓ hc),
    fun x hx c hc ↦ ht.2.2 x (hX hx) c (hΓ hc)⟩

private lemma hasPosFiniteShift_cast_iff_infinite_pos {G : Finset ℕ} {A : Set ℕ} :
    HasPosFiniteShift (G.map Nat.castEmbedding) A ↔
      {n : ℕ | n ∈ posNatSet ∧ ∀ g ∈ G, n + g ∈ A}.Infinite := by
  rw [hasPosFiniteShift_cast_iff]
  constructor
  · rintro ⟨B, hBp, hB, hBG⟩
    exact hB.mono fun b hb ↦ ⟨hBp hb, fun g hg ↦ hBG ⟨b, hb, g, hg, rfl⟩⟩
  · intro hinf
    refine ⟨{n : ℕ | n ∈ posNatSet ∧ ∀ g ∈ G, n + g ∈ A}, fun _ hn ↦ hn.1, hinf, ?_⟩
    rintro _ ⟨n, hn, g, hg, rfl⟩
    exact hn.2 g hg

private lemma seriesNat_indP_eq_top_iff {D : Set ℕ} {G : Finset ℕ} (hG : G.Nonempty) :
    seriesNat (indP D) G = ∞ ↔ HasPosFiniteShift (G.map Nat.castEmbedding) D := by
  have hne : (G.map (Nat.castEmbedding (R := ℤ))).Nonempty := Finset.map_nonempty.mpr hG
  have hiffD : HasPosFiniteShift (G.map Nat.castEmbedding) (D ∩ posNatSet) ↔
      HasPosFiniteShift (G.map Nat.castEmbedding) D := by
    rw [hasPosFiniteShift_cast_iff, hasPosFiniteShift_cast_iff]
    refine ⟨fun ⟨B, hBp, hB, hBG⟩ ↦ ⟨B, hBp, hB, hBG.trans Set.inter_subset_left⟩,
      fun ⟨B, hBp, hB, hBG⟩ ↦ ⟨B, hBp, hB, fun z hz ↦ ⟨hBG hz, ?_⟩⟩⟩
    rcases hz with ⟨b, hb, g, _, rfl⟩
    have hb1 : 1 ≤ b := hBp hb
    rw [mem_posNatSet_iff]
    change 1 ≤ b + g
    omega
  constructor
  · intro htop
    rw [seriesNat_def] at htop
    have hae := (thm_finite_ae (indP D) hne).1 htop
    obtain ⟨ω, h1, h2⟩ := (hae.and (ae_randPosSet_indP D)).exists
    rw [h2] at h1
    exact hiffD.mp h1
  · intro hshift
    by_contra hfin
    rw [seriesNat_def] at hfin
    have hae := (thm_finite_ae (indP D) hne).2 hfin
    obtain ⟨ω, h1, h2⟩ := (hae.and (ae_randPosSet_indP D)).exists
    rw [h2] at h1
    exact h1 (hiffD.mpr hshift)

private lemma finite_of_natCast_subset {s : Set ℕ} {T : Set ℤ} (hT : T.Finite)
    (h : ∀ n ∈ s, (n : ℤ) ∈ T) : s.Finite :=
  (hT.preimage Nat.cast_injective.injOn).subset fun n hn ↦ h n hn

/-- Deterministic set `D = {λ_{2⟨k, m⟩} + λ_{2i + 1} : i ≤ k}` for `ex_half`. -/
def halfSet (lam : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ k m i : ℕ, i ≤ k ∧ n = lam (2 * Nat.pair k m) + lam (2 * i + 1)}

/-- **Second strictness example (`ex_half`)**: for `p = 1_D` with `D = halfSet lam`, condition `(N)`
holds (`CondN p`) and `HasAllPosCardShift D` holds (`P_p(E_{<ω}) = 1`), yet `P_p(E_{BC}) = 0`
(`¬ HasPosSumset D`). -/
theorem ex_half {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    CondN (indP (halfSet lam)) ∧
      bernoulliProdMeasure (indP (halfSet lam)) eventBC = 0 ∧
      HasAllPosCardShift (halfSet lam) ∧
      ¬ HasPosSumset (halfSet lam) := by
  have hmono := h.strictMono
  have hγinj : Function.Injective fun i : ℕ ↦ lam (2 * i + 1) :=
    h.injective.comp fun a b heq ↦ by omega
  have hC0_pos : (Set.range fun i : ℕ ↦ lam (2 * i + 1)) ⊆ posNatSet := by
    rintro _ ⟨i, rfl⟩
    exact h.one_le _
  have hC0_inf : (Set.range fun i : ℕ ↦ lam (2 * i + 1)).Infinite :=
    Set.infinite_range_of_injective hγinj
  have hkey : ∀ G : Finset ℕ, G.Nonempty →
      (G : Set ℕ) ⊆ Set.range (fun i : ℕ ↦ lam (2 * i + 1)) →
        seriesNat (indP (halfSet lam)) G = ∞ := by
    intro G hGne hG
    rw [seriesNat_indP_eq_top_iff hGne, hasPosFiniteShift_cast_iff]
    set K : ℕ := G.sup id
    refine ⟨Set.range fun m : ℕ ↦ lam (2 * Nat.pair K m),
      by rintro _ ⟨m, rfl⟩; exact h.one_le _,
      Set.infinite_range_of_injective (h.injective.comp fun a b heq ↦ by
        simpa [Nat.pair_eq_pair] using heq), ?_⟩
    rintro _ ⟨_, ⟨m, rfl⟩, g, hg, rfl⟩
    obtain ⟨i, rfl⟩ := hG hg
    refine ⟨K, m, i, ?_, rfl⟩
    have h1 : 2 * i + 1 ≤ lam (2 * i + 1) := hmono.id_le _
    have h2 : lam (2 * i + 1) ≤ K := Finset.le_sup (f := id) hg
    omega
  have hN : CondN (indP (halfSet lam)) :=
    ⟨_, _, hC0_pos, hC0_pos, hC0_inf, hC0_inf, hkey, hkey⟩
  have hnoBC : ¬ HasPosSumset (halfSet lam) := by
    rw [hasPosSumset_def]
    rintro ⟨B, C, _, _, hB, hC, hBCD⟩
    have hmem : ∀ b ∈ B, ∀ c ∈ C, ∃ k m i : ℕ, i ≤ k ∧
        b + c = lam (2 * Nat.pair k m) + lam (2 * i + 1) :=
      fun b hb c hc ↦ hBCD ⟨b, hb, c, hc, rfl⟩
    obtain ⟨t, jb, jc, hjb, hjc⟩ := cor_R_nat h hB hC fun b hb c hc ↦ by
      obtain ⟨k, m, i, -, heq⟩ := hmem b hb c hc
      exact ⟨2 * Nat.pair k m, 2 * i + 1, heq⟩
    obtain ⟨b1, hb1⟩ := hB.nonempty
    obtain ⟨c1, hc1⟩ := hC.nonempty
    rcases Nat.even_or_odd (jb b1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · apply hC
      refine finite_of_natCast_subset
        (T := (fun i : ℕ ↦ (lam (2 * i + 1) : ℤ) - t) '' Set.Iic (Nat.unpair r).1)
        ((Set.finite_Iic _).image _) fun c hc ↦ ?_
      obtain ⟨k, m, i, hik, heq⟩ := hmem b1 hb1 c hc
      rcases rigid_pair_shift_nat h (hjb b1 hb1) (hjc c hc) heq with ⟨e1, e2⟩ | ⟨e1, -⟩
      · have hpair : Nat.pair k m = r := by omega
        refine ⟨i, ?_, ?_⟩
        · rw [Set.mem_Iic, ← hpair, Nat.unpair_pair]
          exact hik
        · dsimp only
          rw [← e2, ← hjc c hc]
          ring
      · omega
    · obtain ⟨k1, m1, i1, -, heq1⟩ := hmem b1 hb1 c1 hc1
      have hc1β : jc c1 = 2 * Nat.pair k1 m1 := by
        rcases rigid_pair_shift_nat h (hjb b1 hb1) (hjc c1 hc1) heq1 with ⟨e1, -⟩ | ⟨-, e2⟩
        · omega
        · exact e2
      apply hB
      refine finite_of_natCast_subset
        (T := (fun i : ℕ ↦ (lam (2 * i + 1) : ℤ) + t) '' Set.Iic k1)
        ((Set.finite_Iic _).image _) fun b hb ↦ ?_
      obtain ⟨k, m, i, hik, heq⟩ := hmem b hb c1 hc1
      rcases rigid_pair_shift_nat h (hjb b hb) (hjc c1 hc1) heq with ⟨-, e2⟩ | ⟨e1, e2⟩
      · omega
      · have hpair : Nat.pair k m = Nat.pair k1 m1 := by omega
        rw [Nat.pair_eq_pair] at hpair
        refine ⟨i, by rw [Set.mem_Iic, ← hpair.1]; exact hik, ?_⟩
        dsimp only
        rw [← e1, ← hjb b hb]
        ring
  have hp0 : bernoulliProdMeasure (indP (halfSet lam)) eventBC = 0 := by
    rcases (thm_strategy (indP (halfSet lam))).1 with hp0 | hp1
    · exact hp0
    · exfalso
      exact hnoBC ((strategy_deterministic (halfSet lam)).mp
        ((thm_strategy (indP (halfSet lam))).2.mp hp1))
  have hall : HasAllPosCardShift (halfSet lam) := by
    have hae := (thm_hierarchy_ae (indP (halfSet lam))).2.2 hN
    obtain ⟨ω, h1, h2⟩ := (hae.and (ae_randPosSet_indP (halfSet lam))).exists
    rw [h2, hasAllPosCardShift_def] at h1
    rw [hasAllPosCardShift_def]
    intro k hk
    have h1k := h1 k hk
    rw [hasPosCardShift_def] at h1k ⊢
    rcases h1k with ⟨F, hFp, hFk, hEF⟩
    exact ⟨F, hFp, hFk, hEF.mono Set.inter_subset_left⟩
  exact ⟨hN, hp0, hall, hnoBC⟩

/-- Deterministic set `D = {λ_{2⟨k, m⟩} + λ_{2⟨k, i⟩ + 1} : i < k}` for `ex_rigid`. -/
def rigidCounterSet (lam : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ k m i : ℕ, i < k ∧ n = lam (2 * Nat.pair k m) + lam (2 * Nat.pair k i + 1)}

/-- **Third strictness example (`ex_rigid`)**: for `p = 1_D` with `D = rigidCounterSet lam`,
`HasAllPosCardShift D` holds and `P_p(E_{<ω}) = 1`, yet condition `(N)` fails (`¬ CondN p`). -/
theorem ex_rigid {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    HasAllPosCardShift (rigidCounterSet lam) ∧
      bernoulliProdMeasure (indP (rigidCounterSet lam)) eventAllCardShift = 1 ∧
      ¬ CondN (indP (rigidCounterSet lam)) := by
  have hinj := h.injective
  have hall : HasAllPosCardShift (rigidCounterSet lam) := by
    rw [hasAllPosCardShift_def]
    intro k _
    rw [hasPosCardShift_def]
    have hfinj : Function.Injective fun i : ℕ ↦ lam (2 * Nat.pair k i + 1) :=
      hinj.comp fun a b heq ↦ by simpa [Nat.pair_eq_pair] using heq
    refine ⟨(Finset.range k).image fun i ↦ lam (2 * Nat.pair k i + 1), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact h.one_le _
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
    · rw [hasPosFiniteShift_cast_iff]
      refine ⟨Set.range fun m : ℕ ↦ lam (2 * Nat.pair k m),
        by rintro _ ⟨m, rfl⟩; exact h.one_le _,
        Set.infinite_range_of_injective (hinj.comp fun a b heq ↦ by
          simpa [Nat.pair_eq_pair] using heq), ?_⟩
      rintro _ ⟨_, ⟨m, rfl⟩, g, hg, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨k, m, i, Finset.mem_range.mp hi, rfl⟩
  have hp1 : bernoulliProdMeasure (indP (rigidCounterSet lam)) eventAllCardShift = 1 := by
    have hm := measurableSet_eventAllCardShift.nullMeasurableSet
      (μ := bernoulliProdMeasure (indP (rigidCounterSet lam)))
    rw [prob_eq_one_iff_ae hm]
    filter_upwards [ae_randPosSet_indP (rigidCounterSet lam)] with ω hω
    rw [mem_eventAllCardShift_iff, hω, hasAllPosCardShift_def]
    intro k hk
    have hall' := hall
    rw [hasAllPosCardShift_def] at hall'
    have hk' := hall' k hk
    rw [hasPosCardShift_def] at hk' ⊢
    rcases hk' with ⟨F, hFp, hFk, hEF⟩
    refine ⟨F, hFp, hFk, ?_⟩
    rw [hasPosFiniteShift_cast_iff] at hEF ⊢
    rcases hEF with ⟨B, hBp, hB, hBF⟩
    refine ⟨B, hBp, hB, fun z hz ↦ ⟨hBF hz, ?_⟩⟩
    rcases hz with ⟨b, hb, f, _, rfl⟩
    have hb1 : 1 ≤ b := hBp hb
    rw [mem_posNatSet_iff]
    change 1 ≤ b + f
    omega
  refine ⟨hall, hp1, ?_⟩
  rw [condN_def]
  rintro ⟨_, C₀, _, _, _, hC, _, hG⟩
  have hEF : ∀ G : Finset ℕ, G.Nonempty → (G : Set ℕ) ⊆ C₀ →
      {n : ℕ | n ∈ posNatSet ∧ ∀ g ∈ G, n + g ∈ rigidCounterSet lam}.Infinite :=
    fun G hne hGC ↦ hasPosFiniteShift_cast_iff_infinite_pos.mp
      ((seriesNat_indP_eq_top_iff hne).mp (hG G hne hGC))
  have hLL : ∀ n ∈ rigidCounterSet lam, (n : ℤ) ∈ rigidSet lam + rigidSet lam := by
    rintro n ⟨k, m, i, -, rfl⟩
    exact mem_rigidSet_add_rigidSet_iff.mpr ⟨_, _, by push_cast; rfl⟩
  obtain ⟨c1, hc1, c2, hc2, hc12⟩ := hC.nontrivial
  set Γ : Set ℕ := {n : ℕ | n ∈ posNatSet ∧
    ∀ g ∈ ({c1, c2} : Finset ℕ), n + g ∈ rigidCounterSet lam}
  have hΓ : Γ.Infinite := hEF {c1, c2} (by simp) (by simp [Set.insert_subset_iff, hc1, hc2])
  set X : Set ℤ := {(c1 : ℤ), (c2 : ℤ)}
  have hX : X.Nontrivial := ⟨c1, by simp [X], c2, by simp [X], by exact_mod_cast hc12⟩
  have hΓZ : (((↑) : ℕ → ℤ) '' Γ).Nontrivial := (hΓ.image Nat.cast_injective.injOn).nontrivial
  have hXΓ : X + (((↑) : ℕ → ℤ) '' Γ) ⊆ rigidSet lam + rigidSet lam := by
    rintro _ ⟨x, hx, _, ⟨n, hn, rfl⟩, rfl⟩
    rcases hx with rfl | rfl
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hn.2 c1 (by simp))
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hn.2 c2 (by simp))
  obtain ⟨t, ht, -⟩ := lem_R h hX hΓZ hXΓ
  have ht_def := (isRigidShift_def lam X (((↑) : ℕ → ℤ) '' Γ) t).mp ht
  obtain ⟨j1, hj1⟩ := mem_rigidSet_iff.mp (ht_def.1 c1 (by simp [X]))
  have hl_ex : ∀ n : ℕ, ∃ l : ℕ, n ∈ Γ → (n : ℤ) + t = (lam l : ℤ) := fun n ↦ by
    by_cases hn : n ∈ Γ
    · obtain ⟨l, hl⟩ := mem_rigidSet_iff.mp (ht_def.2.1 (n : ℤ) ⟨n, hn, rfl⟩)
      exact ⟨l, fun _ ↦ hl.symm⟩
    · exact ⟨0, fun h' ↦ absurd h' hn⟩
  choose l hl using hl_ex
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ∈ Γ, ∃ m : ℕ, l n = 2 * Nat.pair K m := by
    rcases Nat.even_or_odd j1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      apply hΓ
      refine finite_of_natCast_subset
        (T := (fun i : ℕ ↦ (lam (2 * Nat.pair (Nat.unpair r).1 i + 1) : ℤ) - t) ''
          Set.Iio (Nat.unpair r).1)
        ((Set.finite_Iio _).image _) fun n hn ↦ ?_
      obtain ⟨k, m, i, hik, heq⟩ := hn.2 c1 (by simp)
      rw [add_comm] at heq
      rcases rigid_pair_shift_nat h hj1.symm (hl n hn) heq with ⟨e1, e2⟩ | ⟨e1, -⟩
      · have hpair : Nat.pair k m = r := by omega
        refine ⟨i, ?_, ?_⟩
        · rw [Set.mem_Iio, ← hpair, Nat.unpair_pair]
          exact hik
        · dsimp only
          rw [← hpair, Nat.unpair_pair, ← e2, ← hl n hn]
          ring
      · omega
    · refine ⟨(Nat.unpair r).1, fun n hn ↦ ?_⟩
      obtain ⟨k, m, i, -, heq⟩ := hn.2 c1 (by simp)
      rw [add_comm] at heq
      rcases rigid_pair_shift_nat h hj1.symm (hl n hn) heq with ⟨e1, -⟩ | ⟨e1, e2⟩
      · omega
      · have hpair : Nat.pair k i = r := by omega
        exact ⟨m, by rw [e2, ← hpair, Nat.unpair_pair]⟩
  apply hC
  refine finite_of_natCast_subset
    (T := (fun i : ℕ ↦ (lam (2 * Nat.pair K i + 1) : ℤ) + t) '' Set.Iio K)
    ((Set.finite_Iio _).image _) fun c hc ↦ ?_
  set Γc : Set ℕ := {n : ℕ | n ∈ posNatSet ∧
    ∀ g ∈ ({c1, c2, c} : Finset ℕ), n + g ∈ rigidCounterSet lam}
  have hΓc : Γc.Infinite := hEF {c1, c2, c} (by simp)
    (by simp [Set.insert_subset_iff, hc1, hc2, hc])
  have hΓcΓ : Γc ⊆ Γ := fun n hn ↦ ⟨hn.1, fun g hg ↦ hn.2 g (by simp at hg ⊢; tauto)⟩
  set Xc : Set ℤ := {(c1 : ℤ), (c2 : ℤ), (c : ℤ)}
  have hXcΓc : Xc + (((↑) : ℕ → ℤ) '' Γc) ⊆ rigidSet lam + rigidSet lam := by
    rintro _ ⟨x, hx, _, ⟨n, hn, rfl⟩, rfl⟩
    simp only [Xc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hn.2 c1 (by simp))
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hn.2 c2 (by simp))
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hn.2 c (by simp))
  have hXc_nontriv : Xc.Nontrivial := ⟨c1, by simp [Xc], c2, by simp [Xc], by exact_mod_cast hc12⟩
  have hΓcZ_nontriv : (((↑) : ℕ → ℤ) '' Γc).Nontrivial :=
    (hΓc.image Nat.cast_injective.injOn).nontrivial
  obtain ⟨tc, htc, -⟩ := lem_R h hXc_nontriv hΓcZ_nontriv hXcΓc
  have hXXc : X ⊆ Xc := by
    intro x hx
    simp only [X, Xc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have htc_sub : IsRigidShift lam X (((↑) : ℕ → ℤ) '' Γc) tc :=
    isRigidShift_mono hXXc Subset.rfl htc
  have htt : tc = t := lem_R_mono h hX hΓcZ_nontriv Subset.rfl (Set.image_mono hΓcΓ) ht htc_sub
  have htc_def := (isRigidShift_def lam Xc (((↑) : ℕ → ℤ) '' Γc) tc).mp htc
  obtain ⟨jc, hjc⟩ := mem_rigidSet_iff.mp (htc_def.1 c (by simp [Xc]))
  rw [htt] at hjc
  obtain ⟨n1, hn1⟩ := hΓc.nonempty
  obtain ⟨k, m, i, hik, heq⟩ := hn1.2 c (by simp)
  rw [add_comm] at heq
  obtain ⟨m1, hm1⟩ := hK n1 (hΓcΓ hn1)
  rcases rigid_pair_shift_nat h hjc.symm (hl n1 (hΓcΓ hn1)) heq with ⟨-, e2⟩ | ⟨e1, e2⟩
  · omega
  · have hpair : Nat.pair K m1 = Nat.pair k m := by omega
    rw [Nat.pair_eq_pair] at hpair
    refine ⟨i, by rw [Set.mem_Iio, hpair.1]; exact hik, ?_⟩
    dsimp only
    rw [hpair.1, ← e1, hjc]
    ring

end DeterministicStrictnessExamples

/-! ### 3. Binary-Tree Comparability Example (`ex_tree`) and Full Strictness Theorem -/

section BinaryTreeExample

/-- Prefix comparability of finite lists: one list is an initial segment of the other. -/
def PrefixComparable {α : Type*} (a b : List α) : Prop :=
  a <+: b ∨ b <+: a

@[simp, grind =]
lemma prefixComparable_iff {α : Type*} {a b : List α} :
    PrefixComparable a b ↔ a <+: b ∨ b <+: a := by
  rfl

theorem PrefixComparable.symm {α : Type*} {a b : List α} (h : PrefixComparable a b) :
    PrefixComparable b a :=
  Or.symm h

private noncomputable def thetaUnit (j : ℕ) : unitInterval :=
  ⟨((j : ℝ) + 1)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩

private noncomputable def thetaENN (j : ℕ) : ℝ≥0∞ :=
  ((j : ℝ≥0∞) + 1)⁻¹

private lemma coe_toNNReal_thetaUnit (j : ℕ) :
    (toNNReal (thetaUnit j) : ℝ≥0∞) = thetaENN j := by
  have hnn : toNNReal (thetaUnit j) = ((j : NNReal) + 1)⁻¹ := by
    ext
    simp only [toNNReal, thetaUnit, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one]
    rfl
  rw [hnn, ENNReal.coe_inv (by positivity), thetaENN]
  push_cast
  rfl

private lemma thetaENN_anti {i j : ℕ} (h : i ≤ j) : thetaENN j ≤ thetaENN i := by
  unfold thetaENN
  exact ENNReal.inv_le_inv.mpr (by gcongr)

private lemma tsum_thetaENN_sq_ne_top : ∑' j : ℕ, thetaENN j ^ 2 ≠ ∞ := by
  have heq : ∀ j : ℕ, thetaENN j ^ 2 = ENNReal.ofReal (((j : ℝ) + 1) ^ 2)⁻¹ := by
    intro j
    rw [ENNReal.ofReal_inv_of_pos (by positivity), thetaENN, ← ENNReal.inv_pow]
    congr 1
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  simp only [heq]
  have hsum : Summable fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hp := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa using hp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (g : β → ℝ≥0∞) : ∑' a : α, g (f a) ≤ ∑' b : β, g b := by
  have heq : ∑' a : α, g (f a) = ∑' b : Set.range f, g b := by
    simpa only [Equiv.ofInjective_apply] using
      (Equiv.ofInjective f hf).tsum_eq (fun b : Set.range f ↦ g b)
  rw [heq, _root_.tsum_subtype]
  exact Summable.tsum_le_tsum (fun b ↦ Set.indicator_le_self _ _ b)
    CompleteLattice.summable CompleteLattice.summable

private lemma exists_two_pow_ge_poly (M d k : ℕ) : ∃ j : ℕ, M * (d + j + 1) ^ k ≤ 2 ^ j := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < ((M : ℝ) * 2 ^ (d + 1) + 1)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  refine ⟨N + 1, ?_⟩
  have h1 := hN (d + N + 2) (by omega)
  rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
  set a : ℝ := 2 ^ (d + 1)
  set X : ℝ := ((d + N + 2 : ℕ) : ℝ) ^ k
  have ha : 0 < a := by positivity
  have hX : 0 ≤ X := by positivity
  have heq : (2 : ℝ) ^ (d + N + 2) = 2 ^ (N + 1) * a := by rw [← pow_add]; ring_nf
  rw [heq] at h1
  have h2 : (M : ℝ) * X * a < 2 ^ (N + 1) * a := by nlinarith
  have h3 : (M : ℝ) * X < 2 ^ (N + 1) := lt_of_mul_lt_mul_right h2 ha.le
  have h4 : ((M * (d + (N + 1) + 1) ^ k : ℕ) : ℝ) = (M : ℝ) * X := by
    simp only [X]
    push_cast
    ring_nf
  exact_mod_cast (h4 ▸ h3).le

private lemma tsum_thetaENN_binary_eq_top (d k : ℕ) :
    ∑' η : List Bool, thetaENN (d + η.length) ^ k = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (r : ℝ)
  obtain ⟨j, hj⟩ := exists_two_pow_ge_poly M d k
  have h1 : ∑' v : Fin j → Bool, thetaENN (d + (List.ofFn v).length) ^ k ≤
      ∑' η : List Bool, thetaENN (d + η.length) ^ k :=
    tsum_comp_le_tsum_of_inj (List.ofFn_injective (n := j))
      (fun η : List Bool ↦ thetaENN (d + η.length) ^ k)
  refine le_trans ?_ h1
  have h2 : ∑' v : Fin j → Bool, thetaENN (d + (List.ofFn v).length) ^ k =
      ((2 ^ j : ℕ) : ℝ≥0∞) * thetaENN (d + j) ^ k := by
    simp only [List.length_ofFn, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [h2]
  have h3 : (M : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) * thetaENN (d + j) ^ k := by
    rw [thetaENN, ← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
    have hcast : ((M * (d + j + 1) ^ k : ℕ) : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hj
    simpa using hcast
  refine le_trans ?_ h3
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hM.le

private def treeBeta (lam : ℕ → ℕ) (a : List Bool) : ℕ :=
  lam (2 * Encodable.encode a)

private def treeGamma (lam : ℕ → ℕ) (a : List Bool) : ℕ :=
  lam (2 * Encodable.encode a + 1)

private lemma treeBeta_injective {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    Function.Injective (treeBeta lam) :=
  fun _ _ heq ↦ Encodable.encode_injective (by have := h.injective heq; omega)

private lemma treeGamma_injective {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    Function.Injective (treeGamma lam) :=
  fun _ _ heq ↦ Encodable.encode_injective (by have := h.injective heq; omega)

private lemma tree_rep_unique {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b a' b' : List Bool}
    (heq : treeBeta lam a + treeGamma lam b = treeBeta lam a' + treeGamma lam b') :
    a = a' ∧ b = b' := by
  rcases lem_rigid_pair h heq with ⟨e1, e2⟩ | ⟨e1, -⟩
  · exact ⟨Encodable.encode_injective (by omega), Encodable.encode_injective (by omega)⟩
  · omega

/-- Probability sequence `p` of `ex_tree`: `p_{β_a + γ_b} = 1 / (max(|a|, |b|) + 1)` for prefix-
comparable binary words `a, b ∈ List Bool`, and `0` otherwise. -/
noncomputable def treeProb (lam : ℕ → ℕ) (n : ℕ) : unitInterval := by
  classical
  exact if hn : ∃ q : List Bool × List Bool,
      PrefixComparable q.1 q.2 ∧ n = treeBeta lam q.1 + treeGamma lam q.2 then
    thetaUnit (max hn.choose.1.length hn.choose.2.length)
  else 0

private lemma probNat_treeProb_of_comp {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b : List Bool}
    (hab : PrefixComparable a b) :
    probNat (treeProb lam) (treeBeta lam a + treeGamma lam b) =
      thetaENN (max a.length b.length) := by
  classical
  have h1 : 1 ≤ treeBeta lam a + treeGamma lam b := by
    have := h.one_le (2 * Encodable.encode a)
    unfold treeBeta treeGamma
    omega
  have hn : ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
      treeBeta lam a + treeGamma lam b = treeBeta lam q.1 + treeGamma lam q.2 :=
    ⟨(a, b), hab, rfl⟩
  have hq := tree_rep_unique h hn.choose_spec.2
  rw [probNat_of_one_le _ h1]
  change (toNNReal (if hn' : ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
      treeBeta lam a + treeGamma lam b = treeBeta lam q.1 + treeGamma lam q.2 then
    thetaUnit (max hn'.choose.1.length hn'.choose.2.length) else 0) : ℝ≥0∞) = _
  simp only [hn, ↓reduceDIte, ← hq.1, ← hq.2, coe_toNNReal_thetaUnit]

private lemma probNat_treeProb_of_not_comp {lam : ℕ → ℕ} (h : IsRigidSeq lam) {a b : List Bool}
    (hab : ¬ PrefixComparable a b) :
    probNat (treeProb lam) (treeBeta lam a + treeGamma lam b) = 0 := by
  classical
  have hn : ¬ ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
      treeBeta lam a + treeGamma lam b = treeBeta lam q.1 + treeGamma lam q.2 := by
    rintro ⟨q, hq, heq⟩
    obtain ⟨rfl, rfl⟩ := tree_rep_unique h heq
    exact hab hq
  rw [probNat_def]
  split_ifs with h1
  · change (toNNReal (if hn' : ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
        treeBeta lam a + treeGamma lam b = treeBeta lam q.1 + treeGamma lam q.2 then
      thetaUnit (max hn'.choose.1.length hn'.choose.2.length) else 0) : ℝ≥0∞) = 0
    simp only [hn, ↓reduceDIte, toNNReal_zero, ENNReal.coe_zero]
  · rfl

private lemma probNat_treeProb_supp {lam : ℕ → ℕ} {n : ℕ}
    (hn : probNat (treeProb lam) n ≠ 0) :
    ∃ a b : List Bool, PrefixComparable a b ∧ n = treeBeta lam a + treeGamma lam b := by
  classical
  by_contra hno
  apply hn
  rw [probNat_def]
  split_ifs with h1
  · have hn' : ¬ ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
        n = treeBeta lam q.1 + treeGamma lam q.2 :=
      fun ⟨q, hq, heq⟩ ↦ hno ⟨q.1, q.2, hq, heq⟩
    change (toNNReal (if hn'' : ∃ q : List Bool × List Bool, PrefixComparable q.1 q.2 ∧
        n = treeBeta lam q.1 + treeGamma lam q.2 then
      thetaUnit (max hn''.choose.1.length hn''.choose.2.length) else 0) : ℝ≥0∞) = 0
    simp only [hn', ↓reduceDIte, toNNReal_zero, ENNReal.coe_zero]
  · rfl

private lemma probNat_treeProb_le {lam : ℕ → ℕ} (h : IsRigidSeq lam) (a b : List Bool) :
    probNat (treeProb lam) (treeBeta lam a + treeGamma lam b) ≤ thetaENN a.length ∧
      probNat (treeProb lam) (treeBeta lam a + treeGamma lam b) ≤ thetaENN b.length := by
  by_cases hab : PrefixComparable a b
  · rw [probNat_treeProb_of_comp h hab]
    exact ⟨thetaENN_anti (le_max_left _ _), thetaENN_anti (le_max_right _ _)⟩
  · rw [probNat_treeProb_of_not_comp h hab]
    exact ⟨bot_le, bot_le⟩

private def IsWordChain (R : Finset (List Bool)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, PrefixComparable a b

private lemma wordChain_ub {R : Finset (List Bool)} (hR : IsWordChain R) :
    ∃ δ : List Bool, ∀ a ∈ R, a <+: δ := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  · obtain ⟨δ, hδ, hmax⟩ := R.exists_max_image List.length hne
    refine ⟨δ, fun a ha ↦ ?_⟩
    rcases hR a ha δ hδ with h1 | h1
    · exact h1
    · rw [h1.eq_of_length_le (hmax a ha)]

private lemma wordChain_insert {P Q : Finset (List Bool)} (hc : IsWordChain (P ∪ Q))
    {δ c : List Bool} (hδ : ∀ a ∈ P ∪ Q, a <+: δ) (hc' : δ <+: c) :
    IsWordChain (insert c (P ∪ Q)) := by
  intro a ha b hb
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact Or.inl (List.prefix_refl _)
  · exact Or.inr ((hδ b hb).trans hc')
  · exact Or.inl ((hδ a ha).trans hc')
  · exact hc a ha b hb

private def treeChainStrategy (lam : ℕ → ℕ) : Set (Finset ℕ × Finset ℕ) :=
  {q | ∃ P Q : Finset (List Bool),
    q.1 = P.image (treeBeta lam) ∧ q.2 = Q.image (treeGamma lam) ∧ IsWordChain (P ∪ Q)}

private lemma isBCStrategy_treeChainStrategy {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    IsBCStrategy (treeProb lam) (treeChainStrategy lam) := by
  classical
  rw [isBCStrategy_def]
  refine ⟨?_, ⟨∅, ∅, by simp, by simp, by simp [IsWordChain]⟩, ?_⟩
  · rintro ⟨U, V⟩ ⟨P, Q, rfl, rfl, -⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact h.one_le _
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      exact h.one_le _
  · rintro U V ⟨P, Q, rfl, rfl, hPQ⟩
    obtain ⟨δ, hδ⟩ := wordChain_ub hPQ
    set g : List Bool → List Bool := fun η ↦ δ ++ false :: η
    have hg : Function.Injective g := fun a b heq ↦ by simpa [g] using heq
    have hlen : ∀ η : List Bool, (g η).length = (δ.length + 1) + η.length := fun η ↦ by
      simp [g]
      ring
    have hpre : ∀ η : List Bool, δ <+: g η := fun _ ↦ List.prefix_append _ _
    have hlt : ∀ (η : List Bool), ∀ a ∈ P ∪ Q, a <+: g η ∧ a.length < (g η).length :=
      fun η a ha ↦ ⟨(hδ a ha).trans (hpre η), by have := (hδ a ha).length_le; rw [hlen]; omega⟩
    have hnotin : ∀ η : List Bool, g η ∉ P ∪ Q := fun η hm ↦ by
      have := (hlt η _ hm).2
      omega
    refine ⟨?_, ?_⟩
    · have key : ∀ η : List Bool, thetaENN ((δ.length + 1) + η.length) ^ P.card ≤
          (candX (treeChainStrategy lam) (P.image (treeBeta lam))
            (Q.image (treeGamma lam))).indicator
              (weightPos (treeProb lam) (P.image (treeBeta lam))) (treeGamma lam (g η)) := by
        intro η
        rw [Set.indicator_of_mem]
        · rw [weightPos_def, Finset.prod_image fun a _ b _ heq ↦ treeBeta_injective h heq,
            ← hlen, ← Finset.prod_const]
          refine le_of_eq (Finset.prod_congr rfl fun a ha ↦ ?_)
          rw [add_comm,
            probNat_treeProb_of_comp h (Or.inl (hlt η a (Finset.mem_union_left _ ha)).1),
            max_eq_right (hlt η a (Finset.mem_union_left _ ha)).2.le]
        · rw [mem_candX_iff, mem_posNatSet_iff]
          refine ⟨h.one_le _, fun hm ↦ ?_, P, insert (g η) Q, rfl,
            by rw [Finset.image_insert], ?_⟩
          · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hm
            exact hnotin η (Finset.mem_union_right _ (treeGamma_injective h heq ▸ hc))
          · rw [Finset.union_insert]
            exact wordChain_insert hPQ hδ (hpre η)
      refine top_le_iff.mp ?_
      rw [← tsum_thetaENN_binary_eq_top (δ.length + 1) P.card, weightSum_def]
      exact (Summable.tsum_le_tsum key CompleteLattice.summable CompleteLattice.summable).trans
        (tsum_comp_le_tsum_of_inj ((treeGamma_injective h).comp hg) _)
    · have key : ∀ η : List Bool, thetaENN ((δ.length + 1) + η.length) ^ Q.card ≤
          (candY (treeChainStrategy lam) (P.image (treeBeta lam))
            (Q.image (treeGamma lam))).indicator
              (weightPos (treeProb lam) (Q.image (treeGamma lam))) (treeBeta lam (g η)) := by
        intro η
        rw [Set.indicator_of_mem]
        · rw [weightPos_def, Finset.prod_image fun a _ b _ heq ↦ treeGamma_injective h heq,
            ← hlen, ← Finset.prod_const]
          refine le_of_eq (Finset.prod_congr rfl fun a ha ↦ ?_)
          rw [probNat_treeProb_of_comp h (Or.inr (hlt η a (Finset.mem_union_right _ ha)).1),
            max_eq_left (hlt η a (Finset.mem_union_right _ ha)).2.le]
        · rw [mem_candY_iff, mem_posNatSet_iff]
          refine ⟨h.one_le _, fun hm ↦ ?_, insert (g η) P, Q, by rw [Finset.image_insert], rfl, ?_⟩
          · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hm
            exact hnotin η (Finset.mem_union_left _ (treeBeta_injective h heq ▸ hc))
          · rw [Finset.insert_union]
            exact wordChain_insert hPQ hδ (hpre η)
      refine top_le_iff.mp ?_
      rw [← tsum_thetaENN_binary_eq_top (δ.length + 1) Q.card, weightSum_def]
      exact (Summable.tsum_le_tsum key CompleteLattice.summable CompleteLattice.summable).trans
        (tsum_comp_le_tsum_of_inj ((treeBeta_injective h).comp hg) _)

private lemma infinite_of_weightSum_eq_top {p : ℕ → unitInterval} {U : Finset ℕ} {C : Set ℕ}
    (h : weightSum p U C = ∞) :
    {c : ℕ | c ∈ C ∧ weightPos p U c ≠ 0}.Infinite := by
  intro hfin
  apply (show weightSum p U C ≠ ∞ from ?_) h
  have heq : weightSum p U C =
      ∑' c : ℕ, {c : ℕ | c ∈ C ∧ weightPos p U c ≠ 0}.indicator (weightPos p U) c := by
    rw [weightSum_def]
    refine tsum_congr fun c ↦ ?_
    by_cases hc : c ∈ C <;> by_cases hw : weightPos p U c = 0 <;> simp [hc, hw]
  rw [heq, ← _root_.tsum_subtype]
  let _ : Fintype {c : ℕ | c ∈ C ∧ weightPos p U c ≠ 0} := hfin.fintype
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun c _ ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (weightPos_le_one p U c)

private lemma tree_not_condF_core {lam : ℕ → ℕ} (h : IsRigidSeq lam) (βs γs : List Bool → ℕ)
    (hβ : Function.Injective βs) (hγ : Function.Injective γs)
    (hd : ∀ a b : List Bool, βs a ≠ γs b) (p : ℕ → unitInterval)
    (hsupp : ∀ n : ℕ, probNat p n ≠ 0 →
      ∃ a b : List Bool, PrefixComparable a b ∧ n = lam (βs a) + lam (γs b))
    (hval : ∀ a b : List Bool, probNat p (lam (βs a) + lam (γs b)) ≤ thetaENN b.length)
    {B₀ C₀ : Set ℕ} (hB₀ : B₀.Infinite)
    (hU : ∀ U : Finset ℕ, (U : Set ℕ) ⊆ B₀ → weightSum p U C₀ = ∞)
    (hV : ∀ V : Finset ℕ, (V : Set ℕ) ⊆ C₀ → weightSum p V B₀ = ∞)
    (t : ℤ) (hB : ∀ b ∈ B₀, ∃ a : List Bool, (b : ℤ) - t = (lam (βs a) : ℤ)) : False := by
  choose! σb hσb using hB
  have hσinj : ∀ b ∈ B₀, ∀ b' ∈ B₀, σb b = σb b' → b = b' := by
    intro b hb b' hb' heq
    have h1 := hσb b hb
    have h2 := hσb b' hb'
    rw [heq] at h1
    exact_mod_cast (by linarith : (b : ℤ) = (b' : ℤ))
  have hC : ∀ c ∈ C₀, ∃ y : List Bool, (c : ℤ) + t = (lam (γs y) : ℤ) := by
    intro c hc
    have hinf := infinite_of_weightSum_eq_top (hV {c} (by simpa using hc))
    obtain ⟨b, ⟨hb, hb0⟩, b', ⟨hb', hb0'⟩, hne⟩ := hinf.nontrivial
    rw [weightPos_singleton] at hb0 hb0'
    obtain ⟨a1, c1, -, e1⟩ := hsupp _ hb0
    obtain ⟨a2, c2, -, e2⟩ := hsupp _ hb0'
    have hs1 := hσb b hb
    have hs2 := hσb b' hb'
    have hne' : σb b ≠ σb b' := fun heq ↦ hne (hσinj b hb b' hb' heq)
    have hrel : (({βs a1, γs c1, βs (σb b')} : Multiset ℕ).map lam).sum =
        (({βs a2, γs c2, βs (σb b)} : Multiset ℕ).map lam).sum := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton]
      have e1' : ((b + c : ℕ) : ℤ) = (lam (βs a1) : ℤ) + (lam (γs c1) : ℤ) := by
        rw [e1]; push_cast; rfl
      have e2' : ((b' + c : ℕ) : ℤ) = (lam (βs a2) : ℤ) + (lam (γs c2) : ℤ) := by
        rw [e2]; push_cast; rfl
      push_cast at e1' e2'
      have hcast : ((lam (βs a1) + (lam (γs c1) + lam (βs (σb b'))) : ℕ) : ℤ) =
          ((lam (βs a2) + (lam (γs c2) + lam (βs (σb b))) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have hms := rigid_multiset_eq h (by simp) hrel
    have hmem : γs c1 ∈ ({βs a2, γs c2, βs (σb b)} : Multiset ℕ) := hms ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with hm | hm | hm
    · exact absurd hm.symm (hd _ _)
    · have e1' : ((b + c : ℕ) : ℤ) = (lam (βs a1) : ℤ) + (lam (γs c1) : ℤ) := by
        rw [e1]; push_cast; rfl
      have e2' : ((b' + c : ℕ) : ℤ) = (lam (βs a2) : ℤ) + (lam (γs c2) : ℤ) := by
        rw [e2]; push_cast; rfl
      push_cast at e1' e2'
      rw [← hm] at e2'
      rcases lem_rigid_pair_int h (a := βs a1) (b := βs (σb b')) (c := βs a2)
        (d := βs (σb b)) (by linarith) with ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd (hβ e).symm hne'
      · exact ⟨c1, by rw [e] at e1'; linarith⟩
    · exact absurd hm.symm (hd _ _)
  choose! τc hτc using hC
  have hsum : ∀ b ∈ B₀, ∀ c ∈ C₀, b + c = lam (βs (σb b)) + lam (γs (τc c)) := by
    intro b hb c hc
    have h1 := hσb b hb
    have h2 := hτc c hc
    have hcast : ((b + c : ℕ) : ℤ) = ((lam (βs (σb b)) + lam (γs (τc c)) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hcomp : ∀ b ∈ B₀, ∀ c ∈ C₀, probNat p (b + c) ≠ 0 → PrefixComparable (σb b) (τc c) := by
    intro b hb c hc hne
    obtain ⟨a, a', hc', heq⟩ := hsupp _ hne
    rw [hsum b hb c hc] at heq
    rcases lem_rigid_pair h heq with ⟨e1, e2⟩ | ⟨e1, -⟩
    · rw [hβ e1, hγ e2]
      exact hc'
    · exact absurd e1 (hd _ _)
  have hchain : ∀ c ∈ C₀, ∀ c' ∈ C₀, PrefixComparable (τc c) (τc c') := by
    intro c hc c' hc'
    by_contra hnc
    have hinf :=
      infinite_of_weightSum_eq_top (hV {c, c'} (by simp [Set.insert_subset_iff, hc, hc']))
    have hmaps : Set.MapsTo σb {b : ℕ | b ∈ B₀ ∧ weightPos p {c, c'} b ≠ 0}
        {a : List Bool | a ∈ (τc c).inits} := by
      rintro b ⟨hb, hw⟩
      rw [weightPos_ne_zero_iff] at hw
      have h1 := hcomp b hb c hc (hw c (by simp))
      have h2 := hcomp b hb c' hc' (hw c' (by simp))
      change σb b ∈ (τc c).inits
      rw [List.mem_inits]
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact absurd (Or.inl (h1.trans h2)) hnc
        · exact absurd (List.prefix_or_prefix_of_prefix h1 h2) hnc
    obtain ⟨b, hb, b', hb', hne, heq⟩ :=
      hinf.exists_ne_map_eq_of_mapsTo hmaps (List.finite_toSet _)
    exact hne (hσinj b hb.1 b' hb'.1 heq)
  obtain ⟨b1, hb1, b2, hb2, hb12⟩ := hB₀.nontrivial
  have hU2 := hU {b1, b2} (by simp [Set.insert_subset_iff, hb1, hb2])
  apply (show weightSum p {b1, b2} C₀ ≠ ∞ from ?_) hU2
  have hle : ∀ c ∈ C₀, weightPos p {b1, b2} c ≤ thetaENN (τc c).length ^ 2 := by
    intro c hc
    rw [weightPos_def, Finset.prod_pair hb12, sq, add_comm c b1, add_comm c b2,
      hsum b1 hb1 c hc, hsum b2 hb2 c hc]
    exact mul_le_mul' (hval _ _) (hval _ _)
  have hinj : Function.Injective fun c : C₀ ↦ (τc c).length := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ heq
    dsimp only at heq
    have heq' : τc c = τc c' := by
      rcases hchain c hc c' hc' with h1 | h1
      · exact h1.eq_of_length_le heq.ge
      · exact (h1.eq_of_length_le heq.le).symm
    have h1 := hτc c hc
    have h2 := hτc c' hc'
    rw [heq'] at h1
    exact Subtype.ext (by exact_mod_cast (by linarith : (c : ℤ) = (c' : ℤ)))
  have hb : weightSum p {b1, b2} C₀ ≤ ∑' j : ℕ, thetaENN j ^ 2 := by
    calc weightSum p {b1, b2} C₀
        = ∑' c : C₀, weightPos p {b1, b2} c := by rw [weightSum_def, _root_.tsum_subtype]
      _ ≤ ∑' c : C₀, thetaENN (τc c).length ^ 2 :=
          Summable.tsum_le_tsum (fun c ↦ hle c c.2)
            CompleteLattice.summable CompleteLattice.summable
      _ ≤ ∑' j : ℕ, thetaENN j ^ 2 :=
          tsum_comp_le_tsum_of_inj hinj (fun j ↦ thetaENN j ^ 2)
  exact ne_top_of_le_ne_top tsum_thetaENN_sq_ne_top hb

private lemma not_condF_treeProb {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    ¬ CondF (treeProb lam) := by
  rw [condF_def]
  rintro ⟨B₀, C₀, _, _, hB₀, _, hU, hV⟩
  obtain ⟨b1, hb1, b2, hb2, hb12⟩ := hB₀.nontrivial
  have hLL : ∀ n : ℕ, probNat (treeProb lam) n ≠ 0 → (n : ℤ) ∈ rigidSet lam + rigidSet lam := by
    intro n hn
    obtain ⟨a, b, -, rfl⟩ := probNat_treeProb_supp hn
    exact mem_rigidSet_add_rigidSet_iff.mpr ⟨2 * Encodable.encode a, 2 * Encodable.encode b + 1,
      by simp [treeBeta, treeGamma]⟩
  set Γ : Set ℕ := {c : ℕ | c ∈ C₀ ∧ weightPos (treeProb lam) {b1, b2} c ≠ 0}
  have hΓ : Γ.Infinite :=
    infinite_of_weightSum_eq_top (hU {b1, b2} (by simp [Set.insert_subset_iff, hb1, hb2]))
  set X : Set ℤ := {(b1 : ℤ), (b2 : ℤ)}
  have hX : X.Nontrivial := ⟨b1, by simp [X], b2, by simp [X], by exact_mod_cast hb12⟩
  have hΓZ : (((↑) : ℕ → ℤ) '' Γ).Nontrivial := (hΓ.image Nat.cast_injective.injOn).nontrivial
  have hXΓ : X + (((↑) : ℕ → ℤ) '' Γ) ⊆ rigidSet lam + rigidSet lam := by
    rintro _ ⟨x, hx, _, ⟨c, hc, rfl⟩, rfl⟩
    have hw := weightPos_ne_zero_iff.mp hc.2
    rcases hx with rfl | rfl
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hw b1 (by simp))
    · simpa only [Nat.cast_add, add_comm] using hLL _ (hw b2 (by simp))
  obtain ⟨t, ht, -⟩ := lem_R h hX hΓZ hXΓ
  have ht_def := (isRigidShift_def lam X (((↑) : ℕ → ℤ) '' Γ) t).mp ht
  have hBt : ∀ b ∈ B₀, ∃ j : ℕ, (b : ℤ) - t = (lam j : ℤ) ∧
      ∃ c ∈ Γ, probNat (treeProb lam) (b + c) ≠ 0 := by
    intro b hb
    set Γb : Set ℕ := {c : ℕ | c ∈ C₀ ∧ weightPos (treeProb lam) {b1, b2, b} c ≠ 0}
    have hΓb : Γb.Infinite :=
      infinite_of_weightSum_eq_top (hU {b1, b2, b} (by simp [Set.insert_subset_iff, hb1, hb2, hb]))
    have hΓbΓ : Γb ⊆ Γ := fun c hc ↦ ⟨hc.1, weightPos_ne_zero_iff.mpr fun u hu ↦
      weightPos_ne_zero_iff.mp hc.2 u (by simp at hu ⊢; tauto)⟩
    set Xb : Set ℤ := {(b1 : ℤ), (b2 : ℤ), (b : ℤ)}
    have hXb_nontriv : Xb.Nontrivial :=
      ⟨b1, by simp [Xb], b2, by simp [Xb], by exact_mod_cast hb12⟩
    have hΓbZ : (((↑) : ℕ → ℤ) '' Γb).Nontrivial :=
      (hΓb.image Nat.cast_injective.injOn).nontrivial
    have hXbΓb : Xb + (((↑) : ℕ → ℤ) '' Γb) ⊆ rigidSet lam + rigidSet lam := by
      rintro _ ⟨x, hx, _, ⟨c, hc, rfl⟩, rfl⟩
      have hw := weightPos_ne_zero_iff.mp hc.2
      simp only [Xb, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simpa only [Nat.cast_add, add_comm] using hLL _ (hw b1 (by simp))
      · simpa only [Nat.cast_add, add_comm] using hLL _ (hw b2 (by simp))
      · simpa only [Nat.cast_add, add_comm] using hLL _ (hw b (by simp))
    obtain ⟨tb, htb, -⟩ := lem_R h hXb_nontriv hΓbZ hXbΓb
    have hXXb : X ⊆ Xb := by
      intro x hx
      simp only [X, Xb, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have htb_sub : IsRigidShift lam X (((↑) : ℕ → ℤ) '' Γb) tb :=
      isRigidShift_mono hXXb Subset.rfl htb
    have htt : tb = t := lem_R_mono h hX hΓbZ Subset.rfl (Set.image_mono hΓbΓ) ht htb_sub
    have htb_def := (isRigidShift_def lam Xb (((↑) : ℕ → ℤ) '' Γb) tb).mp htb
    obtain ⟨j, hj⟩ := mem_rigidSet_iff.mp (htb_def.1 b (by simp [Xb]))
    obtain ⟨n1, hn1⟩ := hΓb.nonempty
    refine ⟨j, by rw [← htt]; exact hj.symm, n1, hΓbΓ hn1, ?_⟩
    rw [add_comm]
    exact weightPos_ne_zero_iff.mp hn1.2 b (by simp)
  choose! jb hjb hcb using hBt
  have hpar : ∀ b ∈ B₀, ∀ c ∈ Γ, probNat (treeProb lam) (b + c) ≠ 0 →
      ∀ jc : ℕ, (c : ℤ) + t = (lam jc : ℤ) →
        (∃ x : List Bool, jb b = 2 * Encodable.encode x ∧
          ∃ y : List Bool, jc = 2 * Encodable.encode y + 1) ∨
        (∃ y : List Bool, jb b = 2 * Encodable.encode y + 1 ∧
          ∃ x : List Bool, jc = 2 * Encodable.encode x) := by
    intro b hb c _ hne jc hjc
    obtain ⟨x, y, -, heq⟩ := probNat_treeProb_supp hne
    rcases rigid_pair_shift_nat h (hjb b hb) hjc heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨x, e1, y, e2⟩
    · exact Or.inr ⟨y, e1, x, e2⟩
  have hb1c : ∀ c ∈ Γ, probNat (treeProb lam) (b1 + c) ≠ 0 := fun c hc ↦ by
    rw [add_comm]
    exact weightPos_ne_zero_iff.mp hc.2 b1 (by simp)
  have hjc : ∀ c ∈ Γ, ∃ jc : ℕ, (c : ℤ) + t = (lam jc : ℤ) := fun c hc ↦ by
    obtain ⟨jc, h'⟩ := mem_rigidSet_iff.mp (ht_def.2.1 (c : ℤ) ⟨c, hc, rfl⟩)
    exact ⟨jc, h'.symm⟩
  rcases Nat.even_or_odd (jb b1) with hev | hod
  · refine tree_not_condF_core h (fun a ↦ 2 * Encodable.encode a)
      (fun a ↦ 2 * Encodable.encode a + 1)
      (fun _ _ heq ↦ Encodable.encode_injective (by dsimp only at heq; omega))
      (fun _ _ heq ↦ Encodable.encode_injective (by dsimp only at heq; omega))
      (fun _ _ ↦ by omega) (treeProb lam)
      (fun _ hn ↦ probNat_treeProb_supp hn)
      (fun a b ↦ (probNat_treeProb_le h a b).2) hB₀ hU hV t fun b hb ↦ ?_
    obtain ⟨c, hc, hne⟩ := hcb b hb
    obtain ⟨jc, hjc'⟩ := hjc c hc
    rcases hpar b hb c hc hne jc hjc' with ⟨x, hx, -⟩ | ⟨y, hy, z, hz⟩
    · exact ⟨x, by rw [hjb b hb, hx]⟩
    · exfalso
      rcases hpar b1 hb1 c hc (hb1c c hc) jc hjc' with ⟨-, -, y', hy'⟩ | ⟨y', hy', -⟩
      · omega
      · obtain ⟨r, hr⟩ := hev
        omega
  · refine tree_not_condF_core h (fun a ↦ 2 * Encodable.encode a + 1)
      (fun a ↦ 2 * Encodable.encode a)
      (fun _ _ heq ↦ Encodable.encode_injective (by dsimp only at heq; omega))
      (fun _ _ heq ↦ Encodable.encode_injective (by dsimp only at heq; omega))
      (fun _ _ ↦ by omega) (treeProb lam)
      (fun _ hn ↦ ?_)
      (fun a b ↦ by rw [add_comm]; exact (probNat_treeProb_le h b a).1) hB₀ hU hV t fun b hb ↦ ?_
    · obtain ⟨a, b, hab, rfl⟩ := probNat_treeProb_supp hn
      exact ⟨b, a, hab.symm, by simp only [treeBeta, treeGamma]; ring⟩
    · obtain ⟨c, hc, hne⟩ := hcb b hb
      obtain ⟨jc, hjc'⟩ := hjc c hc
      rcases hpar b hb c hc hne jc hjc' with ⟨x, hx, z, hz⟩ | ⟨y, hy, -⟩
      · exfalso
        rcases hpar b1 hb1 c hc (hb1c c hc) jc hjc' with ⟨x', hx', -⟩ | ⟨-, -, x', hx'⟩
        · obtain ⟨r, hr⟩ := hod
          omega
        · omega
      · exact ⟨y, by rw [hjb b hb, hy]⟩

/-- **First strictness example (`ex_tree`)**: for any rigid sequence `lam`, `treeProb lam`
satisfies `P_p(E_{BC}) = 1` while condition `(F)` fails (`¬ CondF (treeProb lam)`). -/
theorem ex_tree {lam : ℕ → ℕ} (h : IsRigidSeq lam) :
    bernoulliProdMeasure (treeProb lam) eventBC = 1 ∧ ¬ CondF (treeProb lam) :=
  ⟨(thm_strategy (treeProb lam)).2.mpr ⟨treeChainStrategy lam, isBCStrategy_treeChainStrategy h⟩,
    not_condF_treeProb h⟩

/-- **Strictness of all three implications in `thm_hierarchy` (`thm_hierarchy_strict`)**:
instantiated unconditionally on `nineRigidSeq` (`9^{j + 1}`), none of the three implications in
`CondF p ⇒ P_p(E_{BC}) = 1 ⇒ CondN p ⇒ P_p(E_{<ω}) = 1` can be reversed. -/
theorem thm_hierarchy_strict :
    (∃ p : ℕ → unitInterval, bernoulliProdMeasure p eventBC = 1 ∧ ¬ CondF p) ∧
      (∃ p : ℕ → unitInterval, CondN p ∧ bernoulliProdMeasure p eventBC = 0) ∧
      (∃ p : ℕ → unitInterval, bernoulliProdMeasure p eventAllCardShift = 1 ∧ ¬ CondN p) :=
  ⟨⟨treeProb nineRigidSeq, ex_tree isRigidSeq_nineRigidSeq⟩,
    ⟨indP (halfSet nineRigidSeq), (ex_half isRigidSeq_nineRigidSeq).1,
      (ex_half isRigidSeq_nineRigidSeq).2.1⟩,
    ⟨indP (rigidCounterSet nineRigidSeq), (ex_rigid isRigidSeq_nineRigidSeq).2.1,
      (ex_rigid isRigidSeq_nineRigidSeq).2.2⟩⟩

end BinaryTreeExample

end Papers.arxiv_2610_39637

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.ClassicalSwitch

/-!
# Rejection-Sampled Pairing Lift and Mixing Time of the Classical Switch Chain

This module constructs the calibrated lazy rejection-sampled walk $\widehat{\mathbf{S}}$ on stub
pairings, proves its fiber projection onto $\mathbf{S}$ and its relative-entropy comparison with
$\mathbf{K}_\alpha$, and deduces Corollary 6.3 and Theorem 1.2 of `v4.tex` (`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.classicalLaziness`,
  `Papers.arxiv_2610_09506.extClassicalWalk`,
  `Papers.arxiv_2610_09506.sum_extClassicalWalk_fiber`,
  `Papers.arxiv_2610_09506.pow_extClassicalWalk_fiber`,
  `Papers.arxiv_2610_09506.relEntropy_extClassicalWalk_le`.
- `Papers.arxiv_2610_09506.classical_switch_mixing`,
  `Papers.arxiv_2610_09506.intro_mixing`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - `\label{cor:classical-switch-mixing}`, `\label{eq:classical-switch-mixing-quantitative}`:
    `classical_switch_mixing`.
  - `\label{thm:intro-mixing}`:
    `intro_mixing`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Calibrated Laziness and Rejection-Sampled Pairing Lift -/

section ClassicalLazinessDefs

/-- Laziness parameter $\alpha = \frac{b}{2 a}$ calibrating `lazyPairingResampleKernel` to the
off-diagonal transition rate $\frac{\alpha}{3 b} = \frac{1}{6 a}$ of `classicalSwitchChain`. -/
noncomputable def classicalLaziness {V : Type*} [Fintype V] (d : V → ℕ) : ℝ :=
  (Nat.choose (edgeCount d) 2 : ℝ) / (2 * (disjointEdgePairCount d : ℝ))

lemma classicalLaziness_def {V : Type*} [Fintype V] (d : V → ℕ) :
    classicalLaziness d =
      (Nat.choose (edgeCount d) 2 : ℝ) / (2 * (disjointEdgePairCount d : ℝ)) := by
  unfold classicalLaziness; rfl

end ClassicalLazinessDefs

section ClassicalMixing
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem classicalLaziness_bounds {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) :
    (1 / 2 : ℝ) ≤ classicalLaziness d ∧ classicalLaziness d ≤ 1 := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨ha1, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  obtain ⟨ha_le_b, hb_le_2a⟩ := disjointEdgePairCount_bounds_of_four_mul_maxDegree hd hΔ hm
  have ha_pos : 0 < (disjointEdgePairCount d : ℝ) := Nat.cast_pos.mpr ha1
  rw [classicalLaziness_def]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hr : (disjointEdgePairCount d : ℝ) ≤ (Nat.choose (edgeCount d) 2 : ℝ) :=
      Nat.cast_le.mpr ha_le_b
    linarith
  · rw [div_le_one (by positivity)]
    have hr : (Nat.choose (edgeCount d) 2 : ℝ) ≤ ((2 * disjointEdgePairCount d : ℕ) : ℝ) :=
      Nat.cast_le.mpr hb_le_2a
    push_cast at hr
    exact hr

private lemma lazyPairingResampleKernel_of_ne {S : Type*} [Fintype S] [DecidableEq S]
    (α : ℝ) {X Y : Pairing S} (hne : X ≠ Y) :
    lazyPairingResampleKernel S α X Y = α * pairingResampleKernel S X Y := by
  simp [lazyPairingResampleKernel_apply, hne]

private lemma lazyPairingResampleKernel_diag {S : Type*} [Fintype S] [DecidableEq S]
    {m : ℕ} (hm : 2 ≤ m) (hS : Fintype.card S = 2 * m) (α : ℝ) (X : Pairing S) :
    lazyPairingResampleKernel S α X X = (1 - α) + α * (1 / 3 : ℝ) := by
  have h1 : lazyPairingResampleKernel S α X X = (1 - α) + α * pairingResampleKernel S X X := by
    simp [lazyPairingResampleKernel_apply]
  rw [h1, pairingResampleKernel_eq_cases hm hS X X, ite_eq_left rfl]

/-- Extended rejection-sampled walk on `Pairing (Stub d ∅)` rejecting transitions of
$\mathbf{K}_\alpha$ outside $\mathcal{Q}$ (and coinciding with $\mathbf{K}_\alpha$ outside
$\mathcal{Q}$). -/
noncomputable def extClassicalWalk (d : V → ℕ) :
    Matrix (Pairing (Stub d ∅)) (Pairing (Stub d ∅)) ℝ :=
  let Kα := lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d)
  Matrix.of fun X Y ↦
    if IsValidPairing d ∅ X then
      if IsValidPairing d ∅ Y then
        if X = Y then
          Kα X X + ∑ Z ∈ univ.filter (fun Z ↦ ¬ IsValidPairing d ∅ Z), Kα X Z
        else Kα X Y
      else 0
    else Kα X Y

lemma extClassicalWalk_apply (d : V → ℕ) (X Y : Pairing (Stub d ∅)) :
    extClassicalWalk d X Y =
      let Kα := lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d)
      if IsValidPairing d ∅ X then
        if IsValidPairing d ∅ Y then
          if X = Y then
            Kα X X + ∑ Z ∈ univ.filter (fun Z ↦ ¬ IsValidPairing d ∅ Z), Kα X Z
          else Kα X Y
        else 0
      else Kα X Y := by
  unfold extClassicalWalk; rfl

theorem isStochasticMatrix_extClassicalWalk {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) :
    IsStochasticMatrix (extClassicalWalk d) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨_, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  obtain ⟨hα_ge, hα_le⟩ := classicalLaziness_bounds hd2 hm
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (edgeCount d - edgeCount d) := by
    simp
  have hS : Fintype.card (Stub d ∅) = 2 * edgeCount d := card_stub hd le_rfl hempty
  have hKα_stoch := (lazyPairingResampleKernel_props hm2 hS (by linarith) hα_le).1
  let Kα := lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d)
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · rw [extClassicalWalk_apply]
    by_cases hX : IsValidPairing d ∅ X
    · rw [ite_eq_left hX]
      by_cases hY : IsValidPairing d ∅ Y
      · rw [ite_eq_left hY]
        by_cases heq : X = Y
        · rw [ite_eq_left heq]
          exact add_nonneg (hKα_stoch.nonneg X X) (sum_nonneg fun Z _ ↦ hKα_stoch.nonneg X Z)
        · rw [ite_eq_right heq]; exact hKα_stoch.nonneg X Y
      · rw [ite_eq_right hY]
    · rw [ite_eq_right hX]; exact hKα_stoch.nonneg X Y
  · simp_rw [extClassicalWalk_apply]
    by_cases hX : IsValidPairing d ∅ X
    · simp_rw [ite_eq_left hX]
      rw [← add_sum_erase _ _ (mem_univ X)]
      simp only [↓reduceIte, hX]
      have herase_split :
          (∑ Y ∈ univ.erase X, if IsValidPairing d ∅ Y then
              if X = Y then Kα X X + ∑ Z ∈ univ.filter (fun Z ↦ ¬ IsValidPairing d ∅ Z), Kα X Z
              else Kα X Y else 0) =
          ∑ Y ∈ (univ.erase X).filter (IsValidPairing d ∅), Kα X Y := by
        rw [← sum_filter]
        exact sum_congr rfl fun Y hY ↦ ite_eq_right (Ne.symm (mem_erase.mp (mem_filter.mp hY).1).1)
      rw [herase_split]
      have hpart : (∑ Y : Pairing (Stub d ∅), Kα X Y) =
          Kα X X + (∑ Z ∈ univ.filter (fun Z ↦ ¬ IsValidPairing d ∅ Z), Kα X Z) +
            (∑ Y ∈ (univ.erase X).filter (IsValidPairing d ∅), Kα X Y) := by
        rw [← add_sum_erase _ _ (mem_univ X)]
        have h2 := sum_filter_add_sum_filter_not (univ.erase X) (IsValidPairing d ∅) (Kα X)
        have hnot_eq : (univ.erase X).filter (fun Z ↦ ¬ IsValidPairing d ∅ Z) =
            univ.filter (fun Z ↦ ¬ IsValidPairing d ∅ Z) := by
          ext Z; simp only [mem_filter, mem_erase, mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun (heq : Z = X) ↦ h (heq.symm ▸ hX), trivial⟩, h⟩⟩
        rw [hnot_eq] at h2
        linarith
      linarith [hKα_stoch.row_sum X]
    · simp_rw [ite_eq_right hX]; exact hKα_stoch.row_sum X

/-- One-step fiber projection identity for `extClassicalWalk`: for any $X \in \mathcal{Q}$ and
$\tau \in \mathcal{R}_{\mathbf{d}}(m)$,
$$\sum_{Y \in \mathcal{Q} : \Phi(Y) = \tau} \widehat{\mathbf{S}}(X, Y) =
\mathbf{S}(\Phi(X), \tau).$$ -/
theorem sum_extClassicalWalk_fiber {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) (X : ValidPairing d ∅)
    (τ : (switchComplex d).Level (edgeCount d)) :
    (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
        IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
      extClassicalWalk d X.1 Y) =
      classicalSwitchChain d (projToTop (hasTwoRealizations_def d ▸ hd2).1 X) τ := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨ha1, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  let m := edgeCount d
  let ηX := projToTop hd X
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hb_pos : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm2)
  have ha_pos : 0 < (disjointEdgePairCount d : ℝ) := Nat.cast_pos.mpr ha1
  have hoff_eq : ∀ τ' : (switchComplex d).Level m, ηX ≠ τ' →
      (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
          IsValidPairing d ∅ Y ∧ projPairing Y = τ'.1),
        extClassicalWalk d X.1 Y) =
        classicalSwitchChain d ηX τ' := by
    intro τ' hne
    have hterm : ∀ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
        IsValidPairing d ∅ Y ∧ projPairing Y = τ'.1),
        extClassicalWalk d X.1 Y =
          (classicalLaziness d / (3 * (Nat.choose m 2 : ℝ))) *
            ∑ U ∈ powersetCard (m - 2) X.1.pairs, if U ⊆ Y.pairs then 1 else 0 := by
      intro Y hY
      obtain ⟨_, hVY, hprojY⟩ := mem_filter.mp hY
      have hneY : X.1 ≠ Y := fun heq ↦
        hne (Subtype.ext ((projToTop_coe hd X).trans (heq ▸ hprojY)))
      rw [extClassicalWalk_apply, ite_eq_left X.2, ite_eq_left hVY, ite_eq_right hneY,
        lazyPairingResampleKernel_of_ne _ hneY, pairingResampleKernel_apply,
        show Fintype.card (Stub d ∅) / 2 = m by omega]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    have hU_sum : ∀ U ∈ powersetCard (m - 2) X.1.pairs,
        (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
            IsValidPairing d ∅ Y ∧ projPairing Y = τ'.1),
          if U ⊆ Y.pairs then (1 : ℝ) else 0) =
        if U.image (Sym2.map Sigma.fst) ⊆ τ'.1 then
          ((∏ v : V, Nat.factorial (resDeg d (U.image (Sym2.map Sigma.fst)) v) : ℕ) : ℝ)
        else 0 := fun U hU ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hset : (univ.filter (fun Y : Pairing (Stub d ∅) ↦
          IsValidPairing d ∅ Y ∧ projPairing Y = τ'.1)).filter (fun Y ↦ U ⊆ Y.pairs) =
          univ.filter (fun Y : Pairing (Stub d ∅) ↦
            U ⊆ Y.pairs ∧ IsValidPairing d ∅ Y ∧ projPairing Y = τ'.1) := by
        ext Y; simp only [mem_filter, mem_univ, true_and]; tauto
      rw [hset, card_valid_supersets_projPairing hd hm2 X τ' hU]
      split_ifs <;> simp
    rw [sum_congr rfl hU_sum]
    by_cases hcard : (ηX.1 ∩ τ'.1).card = m - 2
    · obtain ⟨_, _, _, _, hres_le1⟩ := switch_pair_structure hd hne hcard
      let ρ₀ := ηX.1 ∩ τ'.1
      let U₀ := X.1.pairs.filter (fun α ↦ Sym2.map Sigma.fst α ∈ ρ₀)
      have hU₀_sub : U₀ ⊆ X.1.pairs := filter_subset _ _
      have hU₀_img : U₀.image (Sym2.map Sigma.fst) = ρ₀ := by
        ext e; simp only [U₀, mem_image, mem_filter]
        refine ⟨fun ⟨α, ⟨_, heρ⟩, hmap⟩ ↦ hmap ▸ heρ, fun heρ ↦ ?_⟩
        have heX : e ∈ projPairing X.1 := (projToTop_coe hd X) ▸ inter_subset_left heρ
        obtain ⟨p, hp_eq⟩ := (mem_projPairing_iff X.1 e).mp heX
        have hp_map : Sym2.map Sigma.fst s(p, X.1.partner p) = e :=
          (Sym2.map_mk Sigma.fst p (X.1.partner p)).trans hp_eq
        exact ⟨s(p, X.1.partner p), ⟨(X.1.mem_pairs_iff p _).mpr rfl, hp_map ▸ heρ⟩, hp_map⟩
      have hU₀_mem : U₀ ∈ powersetCard (m - 2) X.1.pairs := by
        refine mem_powersetCard.mpr ⟨hU₀_sub, ?_⟩
        have hc := card_image_of_injOn ((injOn_projPairing X.2).mono hU₀_sub)
        rw [hU₀_img, hcard] at hc; exact hc.symm
      have hsum_1 : (∑ U ∈ powersetCard (m - 2) X.1.pairs,
          if U.image (Sym2.map Sigma.fst) ⊆ τ'.1 then
            ((∏ v : V, Nat.factorial (resDeg d (U.image (Sym2.map Sigma.fst)) v) : ℕ) : ℝ)
          else 0) = 1 := by
        rw [sum_eq_single U₀]
        · have hsub_τ : U₀.image (Sym2.map Sigma.fst) ⊆ τ'.1 :=
            hU₀_img.symm ▸ inter_subset_right
          rw [ite_eq_left hsub_τ, hU₀_img]
          have hprod1 : (∏ v : V, Nat.factorial (resDeg d ρ₀ v)) = 1 :=
            prod_eq_one fun v _ ↦ by
              have hle := hres_le1 v
              interval_cases resDeg d ρ₀ v <;> rfl
          rw [hprod1, Nat.cast_one]
        · intro U hU hneU
          refine ite_eq_right fun hsub_τ ↦ hneU ?_
          have hsub_X : U.image (Sym2.map Sigma.fst) ⊆ ηX.1 := by
            rw [projToTop_coe]
            intro e he
            obtain ⟨α, hαU, rfl⟩ := mem_image.mp he
            exact mem_projPairing_of_mem_pairs ((mem_powersetCard.mp hU).1 hαU)
          have himg_c : (U.image (Sym2.map Sigma.fst)).card = m - 2 := by
            rw [card_image_of_injOn ((injOn_projPairing X.2).mono (mem_powersetCard.mp hU).1),
              (mem_powersetCard.mp hU).2]
          have himg_eq : U.image (Sym2.map Sigma.fst) = ρ₀ :=
            eq_of_subset_of_card_le (subset_inter hsub_X hsub_τ) (by dsimp [ρ₀]; omega)
          ext α
          refine ⟨fun h1 ↦ mem_filter.mpr ⟨(mem_powersetCard.mp hU).1 h1,
              himg_eq ▸ mem_image_of_mem _ h1⟩,
            fun h2 ↦ ?_⟩
          obtain ⟨β, hβ, hmap⟩ := mem_image.mp (himg_eq.symm ▸ (mem_filter.mp h2).2)
          exact injOn_projPairing X.2 (mem_filter.mp h2).1
            ((mem_powersetCard.mp hU).1 hβ) hmap.symm ▸ hβ
        · intro habs; exact absurd hU₀_mem habs
      rw [hsum_1, mul_one, classicalLaziness_def, classicalSwitchChain_of_ne ha1 hne,
        ite_eq_left hcard]
      change ((Nat.choose m 2 : ℝ) / (2 * (disjointEdgePairCount d : ℝ))) /
        (3 * (Nat.choose m 2 : ℝ)) = 1 / (6 * (disjointEdgePairCount d : ℝ))
      field_simp [hb_pos.ne', ha_pos.ne']; ring
    · have hlt : (ηX.1 ∩ τ'.1).card < m - 2 :=
        lt_of_le_of_ne (inter_card_le_sub_two_of_ne hd hne) hcard
      have hsum_0 : (∑ U ∈ powersetCard (m - 2) X.1.pairs,
          if U.image (Sym2.map Sigma.fst) ⊆ τ'.1 then
            ((∏ v : V, Nat.factorial (resDeg d (U.image (Sym2.map Sigma.fst)) v) : ℕ) : ℝ)
          else 0) = 0 :=
        sum_eq_zero fun U hU ↦ ite_eq_right fun hsub_τ ↦ by
          have hsub_X : U.image (Sym2.map Sigma.fst) ⊆ ηX.1 := by
            rw [projToTop_coe]
            intro e he
            obtain ⟨α, hαU, rfl⟩ := mem_image.mp he
            exact mem_projPairing_of_mem_pairs ((mem_powersetCard.mp hU).1 hαU)
          have himg_c : (U.image (Sym2.map Sigma.fst)).card = m - 2 := by
            rw [card_image_of_injOn ((injOn_projPairing X.2).mono (mem_powersetCard.mp hU).1),
              (mem_powersetCard.mp hU).2]
          have hle := card_le_card (subset_inter hsub_X hsub_τ)
          omega
      rw [hsum_0, mul_zero, classicalSwitchChain_of_ne ha1 hne, ite_eq_right hcard]
  by_cases hτ : ηX = τ
  · subst hτ
    have hP_stoch := isStochasticMatrix_extClassicalWalk hd2 hm
    have hS_stoch := (classicalSwitchChain_markov_props hd).1
    let fibSum : (switchComplex d).Level m → ℝ := fun σ ↦
      ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
        IsValidPairing d ∅ Y ∧ projPairing Y = σ.1), extClassicalWalk d X.1 Y
    have htot_fib : ∑ σ : (switchComplex d).Level m, fibSum σ = 1 := by
      have hrow := hP_stoch.row_sum X.1
      have hsupp : (∑ Y : Pairing (Stub d ∅), extClassicalWalk d X.1 Y) =
          ∑ Y : ValidPairing d ∅, extClassicalWalk d X.1 Y.1 := by
        rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))]
        · exact sum_bij (fun Y hY ↦ ⟨Y, (mem_filter.mp hY).2⟩) (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun W _ ↦ ⟨W.1, mem_filter.mpr ⟨mem_univ _, W.2⟩, rfl⟩) (fun _ _ ↦ rfl)
        · intro Y _ hnot
          have hnv : ¬ IsValidPairing d ∅ Y := fun hv ↦ hnot (mem_filter.mpr ⟨mem_univ _, hv⟩)
          rw [extClassicalWalk_apply, ite_eq_left X.2, ite_eq_right hnv]
      rw [hsupp, ← sum_fiberwise_of_maps_to (g := projToTop hd) (fun _ _ ↦ mem_univ _)] at hrow
      rw [← hrow]
      refine sum_congr rfl fun σ _ ↦ ?_
      dsimp [fibSum]
      exact sum_bij (fun Y hY ↦ ⟨Y, (mem_filter.mp hY).2.1⟩)
        (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _, Subtype.ext
          ((projToTop_coe hd ⟨Y, (mem_filter.mp hY).2.1⟩).trans (mem_filter.mp hY).2.2)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun Z hZ ↦ ⟨Z.1, mem_filter.mpr ⟨mem_univ _, Z.2,
          (projToTop_coe hd Z).symm.trans (congrArg Subtype.val (mem_filter.mp hZ).2)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have htot_S : ∑ σ : (switchComplex d).Level m, classicalSwitchChain d ηX σ = 1 :=
      hS_stoch.row_sum ηX
    rw [← add_sum_erase _ _ (mem_univ ηX)] at htot_fib htot_S
    have herase_eq : ∑ σ ∈ univ.erase ηX, fibSum σ =
        ∑ σ ∈ univ.erase ηX, classicalSwitchChain d ηX σ :=
      sum_congr rfl fun σ hσ ↦ hoff_eq σ (Ne.symm (mem_erase.mp hσ).1)
    linarith
  · exact hoff_eq τ hτ

/-- Iterated $s$-step support preservation and fiber projection for `extClassicalWalk` onto
`classicalSwitchChain`. -/
theorem pow_extClassicalWalk_fiber {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) (X : ValidPairing d ∅) (s : ℕ) :
    (∀ Y : Pairing (Stub d ∅), ¬ IsValidPairing d ∅ Y → (extClassicalWalk d ^ s) X.1 Y = 0) ∧
    (∀ τ : (switchComplex d).Level (edgeCount d),
      (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
          IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
        (extClassicalWalk d ^ s) X.1 Y) =
        (classicalSwitchChain d ^ s) (projToTop (hasTwoRealizations_def d ▸ hd2).1 X) τ) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  induction s with
  | zero =>
    refine ⟨fun Y hnot ↦ ?_, fun τ ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      by_cases h : X.1 = Y
      · subst h; exact absurd X.2 hnot
      · exact ite_eq_right h
    · simp only [pow_zero, Matrix.one_apply]
      by_cases hτ : projToTop hd X = τ
      · rw [ite_eq_left hτ, sum_eq_single X.1]
        · simp
        · intro Y _ hne; exact ite_eq_right (Ne.symm hne)
        · intro habs
          have hxτ : projPairing X.1 = τ.1 :=
            (projToTop_coe hd X).symm.trans (congrArg Subtype.val hτ)
          exact absurd (mem_filter.mpr ⟨mem_univ _, X.2, hxτ⟩) habs
      · rw [ite_eq_right hτ]
        refine sum_eq_zero fun Y hY ↦ ?_
        by_cases heq : X.1 = Y
        · subst heq
          exact absurd (Subtype.ext ((projToTop_coe hd X).trans (mem_filter.mp hY).2.2)) hτ
        · exact ite_eq_right heq
  | succ s ih =>
    obtain ⟨hzero_s, hfib_s⟩ := ih
    refine ⟨fun Y hnot ↦ ?_, fun τ ↦ ?_⟩
    · simp only [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun Z _ ↦ ?_
      by_cases hZ : IsValidPairing d ∅ Z
      · have h0 : extClassicalWalk d Z Y = 0 := by
          rw [extClassicalWalk_apply, ite_eq_left hZ, ite_eq_right hnot]
        rw [h0, mul_zero]
      · rw [hzero_s Z hZ, zero_mul]
    · simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      have hvp_sum :
          (∑ Z : Pairing (Stub d ∅),
            ∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
                IsValidPairing d ∅ Y ∧ projPairing Y = τ.1),
              (extClassicalWalk d ^ s) X.1 Z * extClassicalWalk d Z Y) =
          ∑ Z : ValidPairing d ∅,
            (extClassicalWalk d ^ s) X.1 Z.1 *
              classicalSwitchChain d (projToTop hd Z) τ := by
        rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))]
        · refine sum_bij (fun Z hZ ↦ ⟨Z, (mem_filter.mp hZ).2⟩)
            (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
            (fun W _ ↦ ⟨W.1, mem_filter.mpr ⟨mem_univ _, W.2⟩, rfl⟩)
            (fun Z hZ ↦ by
              rw [← mul_sum, sum_extClassicalWalk_fiber hd2 hm ⟨Z, (mem_filter.mp hZ).2⟩ τ])
        · intro Z _ hnotZ
          have hnv : ¬ IsValidPairing d ∅ Z := fun hv ↦ hnotZ (mem_filter.mpr ⟨mem_univ _, hv⟩)
          exact sum_eq_zero fun Y _ ↦ by rw [hzero_s Z hnv, zero_mul]
      rw [hvp_sum, ← sum_fiberwise_of_maps_to (g := projToTop hd) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun σ _ ↦ ?_
      have hσ_eq :
          (∑ Z ∈ univ.filter (fun Z : ValidPairing d ∅ ↦ projToTop hd Z = σ),
            (extClassicalWalk d ^ s) X.1 Z.1 *
              classicalSwitchChain d (projToTop hd Z) τ) =
          (∑ Y ∈ univ.filter (fun Y : Pairing (Stub d ∅) ↦
              IsValidPairing d ∅ Y ∧ projPairing Y = σ.1),
            (extClassicalWalk d ^ s) X.1 Y) *
            classicalSwitchChain d σ τ := by
        rw [sum_mul]
        refine sum_bij (fun Z _ ↦ Z.1)
          (fun Z hZ ↦ mem_filter.mpr ⟨mem_univ _, Z.2,
            (projToTop_coe hd Z).symm.trans (congrArg Subtype.val (mem_filter.mp hZ).2)⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2.1⟩, mem_filter.mpr ⟨mem_univ _,
            Subtype.ext ((projToTop_coe hd ⟨Y, (mem_filter.mp hY).2.1⟩).trans
              (mem_filter.mp hY).2.2)⟩, rfl⟩)
          (fun Z hZ ↦ by rw [(mem_filter.mp hZ).2])
      rw [hσ_eq, hfib_s σ]

/-- One-step KL divergence bound between `extClassicalWalk` and `lazyPairingResampleKernel` at
laziness $\alpha = \mathrm{classicalLaziness}(d)$:
$$D(\widehat{\mathbf{S}}(Z, \cdot) \,\Vert\, \mathbf{K}_\alpha(Z, \cdot)) \le
\frac{24 \Delta^2}{m}.$$ -/
theorem relEntropy_extClassicalWalk_le {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) (Z : Pairing (Stub d ∅)) :
    relEntropy (extClassicalWalk d Z)
      (lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d) Z) ≤
      ENNReal.ofReal (24 * (maxDegree d : ℝ) ^ 2 / (edgeCount d : ℝ)) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨_, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  obtain ⟨hα_ge, hα_le⟩ := classicalLaziness_bounds hd2 hm
  let m := edgeCount d
  let α := classicalLaziness d
  let Kα := lazyPairingResampleKernel (Stub d ∅) α
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hKα_stoch := (lazyPairingResampleKernel_props hm2 hS (by linarith) hα_le).1
  have hP_stoch := isStochasticMatrix_extClassicalWalk hd2 hm
  by_cases hZ : IsValidPairing d ∅ Z
  · have hp0_ge : (1 / 3 : ℝ) ≤ Kα Z Z := by
      dsimp [Kα]; rw [lazyPairingResampleKernel_diag hm2 hS α Z]; linarith
    have hp0_pos : 0 < Kα Z Z := by linarith
    let q := ∑ W ∈ univ.filter (fun W : Pairing (Stub d ∅) ↦ ¬ IsValidPairing d ∅ W), Kα Z W
    have hq_nn : 0 ≤ q := sum_nonneg fun W _ ↦ hKα_stoch.nonneg Z W
    have hac : ∀ Y : Pairing (Stub d ∅), 0 < extClassicalWalk d Z Y → 0 < Kα Z Y := by
      intro Y hpos
      rw [extClassicalWalk_apply, ite_eq_left hZ] at hpos
      by_cases hY : IsValidPairing d ∅ Y
      · rw [ite_eq_left hY] at hpos
        by_cases heq : Z = Y
        · subst heq; exact hp0_pos
        · rwa [ite_eq_right heq] at hpos
      · rw [ite_eq_right hY] at hpos; linarith
    rw [relEntropy_of_ac hac]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_diag :
        (∑ Y : Pairing (Stub d ∅),
          extClassicalWalk d Z Y * Real.log (extClassicalWalk d Z Y / Kα Z Y)) =
        extClassicalWalk d Z Z * Real.log (extClassicalWalk d Z Z / Kα Z Z) := by
      rw [sum_eq_single Z]
      · intro Y _ hne
        rw [extClassicalWalk_apply, ite_eq_left hZ]
        by_cases hY : IsValidPairing d ∅ Y
        · rw [ite_eq_left hY, ite_eq_right (Ne.symm hne)]
          by_cases hk0 : Kα Z Y = 0
          · rw [hk0]; simp
          · rw [div_self hk0, Real.log_one, mul_zero]
        · rw [ite_eq_right hY, zero_mul]
      · intro habs; exact absurd (mem_univ Z) habs
    rw [hsum_diag]
    have hdiag_eq : extClassicalWalk d Z Z = Kα Z Z + q := by
      rw [extClassicalWalk_apply, ite_eq_left hZ, ite_eq_left hZ, ite_eq_left rfl]
    have hdiag_le1 : Kα Z Z + q ≤ 1 := by
      rw [← hdiag_eq]
      have hsingle := single_le_sum (f := fun Y ↦ extClassicalWalk d Z Y)
        (fun Y _ ↦ hP_stoch.nonneg Z Y) (mem_univ Z)
      linarith [hP_stoch.row_sum Z]
    have hq_le : q ≤ 8 * (maxDegree d : ℝ) ^ 2 / (m : ℝ) := by
      have hq_α : q = α * ∑ W ∈ univ.filter (fun W ↦ ¬ IsValidPairing d ∅ W),
          pairingResampleKernel (Stub d ∅) Z W := by
        dsimp [q, Kα]
        rw [mul_sum]
        refine sum_congr rfl fun W hW ↦ ?_
        have hneW : Z ≠ W := fun heq ↦ (mem_filter.mp hW).2 (heq ▸ hZ)
        exact lazyPairingResampleKernel_of_ne α hneW
      rw [hq_α]
      calc α * ∑ W ∈ univ.filter (fun W ↦ ¬ IsValidPairing d ∅ W),
            pairingResampleKernel (Stub d ∅) Z W
          ≤ 1 * ∑ W ∈ univ.filter (fun W ↦ ¬ IsValidPairing d ∅ W),
              pairingResampleKernel (Stub d ∅) Z W :=
            mul_le_mul_of_nonneg_right hα_le
              (sum_nonneg fun W _ ↦
                (isStochasticMatrix_pairingResampleKernel hm2 hS).nonneg Z W)
        _ ≤ 8 * (maxDegree d : ℝ) ^ 2 / (m : ℝ) := by
            rw [one_mul]; exact invalid_pairingResample_mass_le hd hm2 ⟨Z, hZ⟩
    rw [hdiag_eq]
    have hdiv_pos : 0 < (Kα Z Z + q) / Kα Z Z := div_pos (by linarith) hp0_pos
    have hlog_le : Real.log ((Kα Z Z + q) / Kα Z Z) ≤ q / Kα Z Z := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have h2 : (Kα Z Z + q) / Kα Z Z - 1 = q / Kα Z Z := by field_simp [hp0_pos.ne']; ring
      rwa [h2] at h1
    calc (Kα Z Z + q) * Real.log ((Kα Z Z + q) / Kα Z Z)
        ≤ (Kα Z Z + q) * (q / Kα Z Z) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ ≤ 1 * (q / (1 / 3 : ℝ)) :=
          mul_le_mul hdiag_le1 (div_le_div_of_nonneg_left hq_nn (by norm_num) hp0_ge)
            (div_nonneg hq_nn hp0_pos.le) zero_le_one
      _ = 3 * q := by ring
      _ ≤ 3 * (8 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le (by norm_num)
      _ = 24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ) := by ring
  · have heq_row : extClassicalWalk d Z = Kα Z := by
      ext Y; rw [extClassicalWalk_apply, ite_eq_right hZ]
    rw [heq_row, (relEntropy_eq_zero_iff ⟨hKα_stoch.nonneg Z, hKα_stoch.row_sum Z⟩
      ⟨hKα_stoch.nonneg Z, hKα_stoch.row_sum Z⟩).mpr rfl]
    exact zero_le

private theorem relEntropy_extClassicalWalk_pow_le {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) (Z : Pairing (Stub d ∅)) (s : ℕ) :
    relEntropy ((extClassicalWalk d ^ s) Z)
      ((lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d) ^ s) Z) ≤
      ENNReal.ofReal ((s : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (edgeCount d : ℝ))) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨_, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  obtain ⟨hα_ge, hα_le⟩ := classicalLaziness_bounds hd2 hm
  let m := edgeCount d
  let Kα := lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d)
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  have hKα_stoch := (lazyPairingResampleKernel_props hm2 hS (by linarith) hα_le).1
  have hP_stoch := isStochasticMatrix_extClassicalWalk hd2 hm
  let B : ℝ := 24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  induction s with
  | zero =>
    have h0 : IsProbDist ((extClassicalWalk d ^ 0) Z) :=
      ⟨(hP_stoch.pow 0).nonneg Z, (hP_stoch.pow 0).row_sum Z⟩
    simp only [pow_zero] at h0 ⊢
    rw [(relEntropy_eq_zero_iff h0 h0).mpr rfl]; simp
  | succ s ih =>
    have hμ : IsProbDist ((extClassicalWalk d ^ s) Z) :=
      ⟨(hP_stoch.pow s).nonneg Z, (hP_stoch.pow s).row_sum Z⟩
    have hν : IsProbDist ((Kα ^ s) Z) :=
      ⟨(hKα_stoch.pow s).nonneg Z, (hKα_stoch.pow s).row_sum Z⟩
    have hp1 : (extClassicalWalk d ^ (s + 1)) Z =
        ((extClassicalWalk d ^ s) Z) ᵥ* extClassicalWalk d := by
      ext Y; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hk1 : (Kα ^ (s + 1)) Z = ((Kα ^ s) Z) ᵥ* Kα := by
      ext Y; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hp1, hk1]
    refine (entropy_chain_rule hP_stoch hKα_stoch hμ hν).trans ?_
    let pRow : Pairing (Stub d ∅) → ℝ := fun W ↦ (extClassicalWalk d ^ s) Z W
    have hpRow_nn : ∀ W ∈ (univ : Finset (Pairing (Stub d ∅))), 0 ≤ pRow W :=
      fun W _ ↦ hμ.nonneg W
    have hstep_sum :
        (∑ W : Pairing (Stub d ∅),
          ENNReal.ofReal ((extClassicalWalk d ^ s) Z W) *
            relEntropy (extClassicalWalk d W) (Kα W)) ≤
        ENNReal.ofReal B := by
      calc (∑ W : Pairing (Stub d ∅), ENNReal.ofReal (pRow W) *
              relEntropy (extClassicalWalk d W) (Kα W))
          ≤ ∑ W : Pairing (Stub d ∅), ENNReal.ofReal (pRow W) * ENNReal.ofReal B :=
            sum_le_sum fun W _ ↦
              mul_le_mul_of_nonneg_left (relEntropy_extClassicalWalk_le hd2 hm W) zero_le
        _ = (∑ W : Pairing (Stub d ∅), ENNReal.ofReal (pRow W)) * ENNReal.ofReal B :=
            (sum_mul _ _ _).symm
        _ = ENNReal.ofReal 1 * ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_sum_of_nonneg hpRow_nn, hμ.sum_eq_one]
        _ = ENNReal.ofReal B := by simp
    calc relEntropy ((extClassicalWalk d ^ s) Z) ((Kα ^ s) Z) +
          ∑ W : Pairing (Stub d ∅),
            ENNReal.ofReal ((extClassicalWalk d ^ s) Z W) *
              relEntropy (extClassicalWalk d W) (Kα W)
        ≤ ENNReal.ofReal ((s : ℝ) * B) + ENNReal.ofReal B := add_le_add ih hstep_sum
      _ = ENNReal.ofReal (((s + 1 : ℕ) : ℝ) * B) := by
          rw [← ENNReal.ofReal_add (by positivity) hB_nn]
          congr 1; push_cast; ring

private theorem relEntropy_classicalSwitchChain_le_extClassicalWalk
    {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d) (X : ValidPairing d ∅)
    {σ : (switchComplex d).Level (edgeCount d)} (hX_proj : projPairing X.1 = σ.1) (s : ℕ) :
    relEntropy ((classicalSwitchChain d ^ s) σ)
      ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) ≤
      relEntropy ((extClassicalWalk d ^ s) X.1) (Pairing.uniformProb (Stub d ∅)) := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  let m := edgeCount d
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hne_Q : Nonempty (ValidPairing d ∅) := validPairing_nonempty hd le_rfl hempty
  have hne_P : Nonempty (Pairing (Stub d ∅)) := ⟨X.1⟩
  let Φ₀ : ValidPairing d ∅ → (switchComplex d).Level m := projToTop hd
  have hΦ₀_X : Φ₀ X = σ := Subtype.ext ((projToTop_coe hd X).trans hX_proj)
  obtain ⟨hsupp_s, hfib_s⟩ := pow_extClassicalWalk_fiber hd2 hm X s
  let μQ : ValidPairing d ∅ → ℝ := fun Y ↦ (extClassicalWalk d ^ s) X.1 Y.1
  have hP_stoch := isStochasticMatrix_extClassicalWalk hd2 hm
  have hμQ_prob : IsProbDist μQ := by
    refine ⟨fun Y ↦ (hP_stoch.pow s).nonneg X.1 Y.1, ?_⟩
    have hsum1 := (hP_stoch.pow s).row_sum X.1
    rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))
      (fun Y _ hnot ↦ hsupp_s Y (fun hv ↦ hnot (mem_filter.mpr ⟨mem_univ _, hv⟩)))] at hsum1
    rw [← hsum1]
    exact sum_bij (fun Y _ ↦ Y.1) (fun Y _ ↦ mem_filter.mpr ⟨mem_univ _, Y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpush_μQ : pushforwardProb Φ₀ μQ = (classicalSwitchChain d ^ s) σ := by
    ext τ
    rw [pushforwardProb_apply, ← hΦ₀_X, ← hfib_s τ]
    exact sum_bij (fun Y _ ↦ Y.1)
      (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _, Y.2,
        (projToTop_coe hd Y).symm.trans (congrArg Subtype.val (mem_filter.mp hY).2)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Y hY ↦ ⟨⟨Y, (mem_filter.mp hY).2.1⟩,
        mem_filter.mpr ⟨mem_univ _, Subtype.ext
          ((projToTop_coe hd ⟨Y, (mem_filter.mp hY).2.1⟩).trans (mem_filter.mp hY).2.2)⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpush_πQ : pushforwardProb Φ₀ (validPairingProb d ∅) = (switchComplex d).faceProb m m := by
    ext τ
    rw [pushforwardProb_apply]
    let ind : ((switchComplex d).link ∅).Level m → ℝ := fun η ↦ if η.1 = τ.1 then 1 else 0
    have hexp := probExpect_projPairing hd le_rfl hempty ind
    have hl : probExpect (validPairingProb d ∅)
        (fun Z ↦ ind ⟨projPairing Z.1, projPairing_mem_link_level hd le_rfl hempty Z.2⟩) =
        ∑ Z ∈ univ.filter (fun Z : ValidPairing d ∅ ↦ Φ₀ Z = τ), validPairingProb d ∅ Z := by
      rw [probExpect_def]
      simp_rw [show ∀ Z : ValidPairing d ∅,
        ind ⟨projPairing Z.1, projPairing_mem_link_level hd le_rfl hempty Z.2⟩ =
          if Φ₀ Z = τ then 1 else 0 from fun Z ↦ by simp [ind, Φ₀, projToTop_coe, Subtype.ext_iff]]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
    have hr_eq : probExpect (((switchComplex d).link ∅).faceProb m m) ind =
        (switchComplex d).faceProb m m τ := by
      let τ_l : ((switchComplex d).link ∅).Level m :=
        ⟨τ.1, by let t0 := τ.1; have ht : t0 ∈ (switchComplex d).level m := τ.2
                 rwa [SimplicialComplex.link_empty]⟩
      rw [probExpect_def, sum_eq_single τ_l]
      · have hc : (((switchComplex d).link ∅).level m).card = ((switchComplex d).level m).card := by
          rw [SimplicialComplex.link_empty]
        simp only [ind, τ_l, ↓reduceIte, mul_one, SimplicialComplex.faceProb_top, hc]
      · intro η _ hne
        have hne_val : η.1 ≠ τ.1 := fun h ↦ hne (Subtype.ext h)
        simp [ind, hne_val]
      · intro habs; exact absurd (mem_univ τ_l) habs
    rw [← hl, hexp, hr_eq]
  have hπQ_pos : ∀ Y : ValidPairing d ∅, 0 < validPairingProb d ∅ Y := fun Y ↦ by
    rw [validPairingProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hπP_pos : ∀ Y : Pairing (Stub d ∅), 0 < Pairing.uniformProb (Stub d ∅) Y := fun Y ↦ by
    rw [Pairing.uniformProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hdp := relEntropy_pushforward_le Φ₀ hμQ_prob isProbDist_validPairingProb
    (fun Y _ ↦ hπQ_pos Y)
  rw [hpush_μQ, hpush_πQ] at hdp
  refine hdp.trans ?_
  rw [relEntropy_of_ac (fun Y _ ↦ hπQ_pos Y), relEntropy_of_ac (fun Y _ ↦ hπP_pos Y)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrhs_sub :
      (∑ Y : Pairing (Stub d ∅),
        (extClassicalWalk d ^ s) X.1 Y *
          Real.log ((extClassicalWalk d ^ s) X.1 Y / Pairing.uniformProb (Stub d ∅) Y)) =
      ∑ Y : ValidPairing d ∅,
        μQ Y * Real.log (μQ Y / Pairing.uniformProb (Stub d ∅) Y.1) := by
    rw [← sum_subset (subset_univ (univ.filter (IsValidPairing d ∅)))
      (fun Y _ hnot ↦ by
        rw [hsupp_s Y (fun hv ↦ hnot (mem_filter.mpr ⟨mem_univ _, hv⟩)), zero_mul])]
    exact sum_bij (fun Y hY ↦ ⟨Y, (mem_filter.mp hY).2⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun W _ ↦ ⟨W.1, mem_filter.mpr ⟨mem_univ _, W.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hrhs_sub]
  refine sum_le_sum fun Y _ ↦ ?_
  by_cases hpos : 0 < μQ Y
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hcard_le : (Fintype.card (ValidPairing d ∅) : ℝ) ≤
        (Fintype.card (Pairing (Stub d ∅)) : ℝ) := by exact_mod_cast Fintype.card_subtype_le _
    have hQ_pos : 0 < (Fintype.card (ValidPairing d ∅) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [validPairingProb_apply, Pairing.uniformProb_apply, one_div, div_inv_eq_mul,
      one_div, div_inv_eq_mul]
    exact Real.log_le_log (mul_pos hpos hQ_pos) (mul_le_mul_of_nonneg_left hcard_le hpos.le)
  · have h0 : μQ Y = 0 := le_antisymm (not_lt.mp hpos) (hμQ_prob.nonneg Y)
    rw [h0]; simp

private theorem classical_switch_entropy_bound {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm : 4 * maxDegree d ≤ edgeCount d)
    (σ : (switchComplex d).Level (edgeCount d)) :
    let m := edgeCount d
    let r₀ := Nat.ceil (6 * (m : ℝ) * Real.log (2 * (m : ℝ)))
    relEntropy ((classicalSwitchChain d ^ r₀) σ)
      ((switchComplex d).faceProb m m) ≤
      ENNReal.ofReal (337 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) := by
  intro m r₀
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨_, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  obtain ⟨hα_ge, hα_le⟩ := classicalLaziness_bounds hd2 hm
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hS : Fintype.card (Stub d ∅) = 2 * m := card_stub hd le_rfl hempty
  let σ_link : ((switchComplex d).link ∅).Level m :=
    ⟨σ.1, by let s0 := σ.1; have hs : s0 ∈ (switchComplex d).level m := σ.2
             rwa [SimplicialComplex.link_empty]⟩
  have hX_exists : ∃ X : ValidPairing d ∅, projPairing X.1 = σ.1 := by
    have hpos : 0 < (univ.filter (fun X : ValidPairing d ∅ ↦ projPairing X.1 = σ_link.1)).card := by
      rw [card_validPairing_fiber hd le_rfl hempty σ_link]
      exact prod_pos fun v _ ↦ Nat.factorial_pos _
    obtain ⟨X, hX⟩ := card_pos.mp hpos
    exact ⟨X, (mem_filter.mp hX).2⟩
  obtain ⟨X, hX_proj⟩ := hX_exists
  have hne_P : Nonempty (Pairing (Stub d ∅)) := ⟨X.1⟩
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (- (1 / 2 : ℝ))
      have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hl
  have hlog4 : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith [Real.log_le_log (by norm_num) h4]
  have hr₀_ge : 6 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_le : (r₀ : ℝ) ≤ 7 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (m : ℝ) * Real.log (2 * (m : ℝ)))).le
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  let Kα := lazyPairingResampleKernel (Stub d ∅) (classicalLaziness d)
  have hP_stoch := isStochasticMatrix_extClassicalWalk hd2 hm
  have hKα_stoch := (lazyPairingResampleKernel_props hm2 hS (by linarith) hα_le).1
  have hac_pow : ∀ (s : ℕ) (Z Y : Pairing (Stub d ∅)),
      0 < (extClassicalWalk d ^ s) Z Y → 0 < (Kα ^ s) Z Y := by
    intro s; induction s with
    | zero => intro Z Y h; simpa using h
    | succ s ih =>
      intro Z Y h
      rw [pow_succ, Matrix.mul_apply] at h ⊢
      obtain ⟨W, _, hW_pos⟩ : ∃ W ∈ univ,
          0 < (extClassicalWalk d ^ s) Z W * extClassicalWalk d W Y := by
        by_contra hall; push Not at hall; linarith [sum_nonpos hall]
      have h1 : 0 < (extClassicalWalk d ^ s) Z W := pos_of_mul_pos_left hW_pos (hP_stoch.nonneg W Y)
      have h2 : 0 < extClassicalWalk d W Y :=
        pos_of_mul_pos_right hW_pos ((hP_stoch.pow s).nonneg Z W)
      have hk2 : 0 < Kα W Y := by
        by_cases hW : IsValidPairing d ∅ W
        · rw [extClassicalWalk_apply, ite_eq_left hW] at h2
          by_cases hY : IsValidPairing d ∅ Y
          · rw [ite_eq_left hY] at h2
            by_cases heq : W = Y
            · subst heq
              dsimp [Kα]; rw [lazyPairingResampleKernel_diag hm2 hS _ W]; linarith
            · rwa [ite_eq_right heq] at h2
          · rw [ite_eq_right hY] at h2; linarith
        · rwa [extClassicalWalk_apply, ite_eq_right hW] at h2
      exact sum_pos' (fun A _ ↦ mul_nonneg ((hKα_stoch.pow s).nonneg Z A) (hKα_stoch.nonneg A Y))
        ⟨W, mem_univ W, mul_pos (ih Z W h1) hk2⟩
  have hπP_pos : ∀ Y : Pairing (Stub d ∅), 0 < Pairing.uniformProb (Stub d ∅) Y := fun Y ↦ by
    rw [Pairing.uniformProb_apply]
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hwti := weak_triangle_inequality
    ⟨(hP_stoch.pow r₀).nonneg X.1, (hP_stoch.pow r₀).row_sum X.1⟩
    ⟨(hKα_stoch.pow r₀).nonneg X.1, (hKα_stoch.pow r₀).row_sum X.1⟩
    Pairing.isProbDist_uniformProb hπP_pos (hac_pow r₀ X.1)
  have hαr₀_ge : 3 * (m : ℝ) * Real.log (2 * (m : ℝ)) ≤ classicalLaziness d * (r₀ : ℝ) := by
    calc 3 * (m : ℝ) * Real.log (2 * (m : ℝ))
        = (1 / 2 : ℝ) * (6 * (m : ℝ) * Real.log (2 * (m : ℝ))) := by ring
      _ ≤ classicalLaziness d * (r₀ : ℝ) :=
          mul_le_mul hα_ge hr₀_ge (by positivity) (by linarith)
  have hl2_r₀ :
      weightedNormSq (Pairing.uniformProb (Stub d ∅))
        (fun Y ↦ (Kα ^ r₀) X.1 Y / Pairing.uniformProb (Stub d ∅) Y - 1) ≤ 1 :=
    lazyPairingResampleKernel_pow_l2_le_one hm2 hS (by linarith) hα_le X.1 hαr₀_ge
  have hlog_l2 :
      Real.log (1 + weightedNormSq (Pairing.uniformProb (Stub d ∅))
        (fun Y ↦ (Kα ^ r₀) X.1 Y / Pairing.uniformProb (Stub d ∅) Y - 1)) ≤ 1 := by
    have hnn := weightedNormSq_nonneg Pairing.isProbDist_uniformProb.nonneg
      (fun Y ↦ (Kα ^ r₀) X.1 Y / Pairing.uniformProb (Stub d ∅) Y - 1)
    have hl2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.log_le_log (by linarith) (by linarith)).trans hl2
  have hkl_r₀ := relEntropy_extClassicalWalk_pow_le hd2 hm X.1 r₀
  refine (relEntropy_classicalSwitchChain_le_extClassicalWalk hd2 hm X hX_proj r₀).trans
    (hwti.trans ?_)
  calc 2 * relEntropy ((extClassicalWalk d ^ r₀) X.1) ((Kα ^ r₀) X.1) +
        ENNReal.ofReal (Real.log (1 + weightedNormSq (Pairing.uniformProb (Stub d ∅))
          (fun Y ↦ (Kα ^ r₀) X.1 Y / Pairing.uniformProb (Stub d ∅) Y - 1)))
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal
          ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) + ENNReal.ofReal 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_left hkl_r₀ zero_le)
          (ENNReal.ofReal_le_ofReal hlog_l2)
    _ = ENNReal.ofReal (2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) + 1) := by
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) zero_le_one]
    _ ≤ ENNReal.ofReal (337 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm_pos : 0 < (m : ℝ) := by positivity
        have h336 :
            2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ))) ≤
              336 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
          calc 2 * ((r₀ : ℝ) * (24 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)))
              = (48 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) * (r₀ : ℝ) := by ring
            _ ≤ (48 * (maxDegree d : ℝ) ^ 2 / (m : ℝ)) *
                  (7 * (m : ℝ) * Real.log (2 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hr₀_le (by positivity)
            _ = 336 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
                field_simp [hm_pos.ne']; ring
        have hΔ2 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by
          have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
          exact_mod_cast this
        nlinarith

end ClassicalMixing

/-! ### 2. Mixing Time Bounds for the Classical Switch Chain -/

section ClassicalMixingMain

/-- Total variation mixing time bound for the classical switch chain $\mathbf{S}$:
there exists an absolute constant $C > 0$ such that for any graphical degree sequence $\mathbf{d}$
with at least two realizations satisfying $m \ge C \Delta^8$,
$$t_{\mathrm{mix}}(\mathbf{S}, 1/4) \le C \Delta^2 m \log m.$$ -/
theorem classical_switch_mixing.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        ((tvMixingTime (classicalSwitchChain d)
          ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) (1 / 4) : ℕ∞) : EReal) ≤
          ((C * (maxDegree d : ℝ) ^ 2 * (edgeCount d : ℝ) *
            Real.log (edgeCount d : ℝ) : ℝ) : EReal) := by
  obtain ⟨C₁, hC₁_pos, heig_S⟩ := classical_switch_eigenvalue.{u}
  let C : ℝ := max (max C₁ 4) (2 * (7 + 1352 * C₁))
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC₁_pos (le_max_left _ _)) (le_max_left _ _)
  have hC_ge1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge4 : 4 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge_main : 2 * (7 + 1352 * C₁) ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_⟩
  intro V _ _ d hd2 hmC
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  obtain ⟨_, hm2⟩ := one_le_disjointEdgePairCount_of_hasTwoRealizations hd2
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  let m := edgeCount d
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hm_4Δ : 4 * maxDegree d ≤ m := by
    have hΔ7 : 1 ≤ maxDegree d ^ 7 := one_le_pow₀ hΔ
    have hΔ_le : maxDegree d ≤ maxDegree d ^ 8 := by
      calc maxDegree d = maxDegree d * 1 := (mul_one _).symm
        _ ≤ maxDegree d * maxDegree d ^ 7 := Nat.mul_le_mul_left _ hΔ7
        _ = maxDegree d ^ 8 := by ring
    have hreal : (4 * maxDegree d : ℝ) ≤ (m : ℝ) := by
      have hΔ_r : (maxDegree d : ℝ) ≤ (maxDegree d : ℝ) ^ 8 := by exact_mod_cast hΔ_le
      calc (4 * maxDegree d : ℝ)
          ≤ 4 * (maxDegree d : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hΔ_r (by norm_num)
        _ ≤ C * (maxDegree d : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hC_ge4 (by positivity)
        _ ≤ (m : ℝ) := hmC
    exact_mod_cast hreal
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_C1 : C₁ * (maxDegree d : ℝ) ^ 8 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right hC_ge1 (by positivity)).trans hmC
  have heig_m := (heig_S hd2 hm_C1).2
  have hgap_ge : 1 / (C₁ * (m : ℝ)) ≤ 1 - (classicalSwitchChain d).secondEigenvalue := by linarith
  obtain ⟨hS_stoch, hS_rev, hS_psd⟩ := classicalSwitchChain_markov_props hd
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπm_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hS_irr := isIrreducible_of_secondEigenvalue_lt_one hS_stoch hS_rev hπm_prob hπm_pos
    (by
      have : 0 < 1 / (C₁ * (m : ℝ)) := by positivity
      linarith)
  let r := Nat.ceil (6 * (m : ℝ) * Real.log (2 * (m : ℝ)))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (- (1 / 2 : ℝ))
      have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hl
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
    rw [Real.log_mul two_ne_zero hm_pos.ne']; linarith
  have hlog2m_ge1 : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith [Real.log_le_log (by norm_num) h4]
  have hr_le : (r : ℝ) ≤ 7 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (m : ℝ) * Real.log (2 * (m : ℝ)))).le
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  let K : ℝ := 337 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))
  have hK_nn : 0 ≤ K := by positivity
  have hsalez := salez_entropy_gap hS_stoch hS_irr hS_rev hπm_prob hS_psd hK_nn
    (fun σ ↦ classical_switch_entropy_bound hd2 hm_4Δ σ)
  refine hsalez.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hΔ2_ge1 : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 2 := by
    have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
    exact_mod_cast this
  have h4K1_le : 4 * (K + 1) ≤ 1352 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
    dsimp [K]; nlinarith
  have hfrac_le :
      4 * (K + 1) / (1 - (classicalSwitchChain d).secondEigenvalue) ≤
        1352 * C₁ * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    calc 4 * (K + 1) / (1 - (classicalSwitchChain d).secondEigenvalue)
        ≤ (1352 * (maxDegree d : ℝ) ^ 2 * Real.log (2 * (m : ℝ))) / (1 / (C₁ * (m : ℝ))) :=
          div_le_div₀ (by positivity) h4K1_le (by positivity) hgap_ge
      _ = 1352 * C₁ * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
          field_simp [hC₁_pos.ne', hm_pos.ne']
  have hsum_2m :
      (r : ℝ) + 4 * (K + 1) / (1 - (classicalSwitchChain d).secondEigenvalue) ≤
        (7 + 1352 * C₁) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
    have hr_Δ : (r : ℝ) ≤ 7 * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by
      nlinarith
    linarith
  calc (r : ℝ) + 4 * (K + 1) / (1 - (classicalSwitchChain d).secondEigenvalue)
      ≤ (7 + 1352 * C₁) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ)) := hsum_2m
    _ ≤ (7 + 1352 * C₁) * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * (2 * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2m_le (by positivity)
    _ = (2 * (7 + 1352 * C₁)) * ((maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ C * ((maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_ge_main (by positivity)
    _ = C * (maxDegree d : ℝ) ^ 2 * (m : ℝ) * Real.log (m : ℝ) := by ring

/-- Main mixing time theorem for the classical switch chain $\mathbf{S}$:
there exists an absolute constant $C > 0$ such that for any graphical degree sequence $\mathbf{d}$
with at least two realizations satisfying $m \ge C \Delta^8$,
$$t_{\mathrm{mix}}(\mathbf{S}) \le C \Delta^2 m \log m.$$ -/
theorem intro_mixing.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        ((tvMixingTimeQuarter (classicalSwitchChain d)
          ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) : ℕ∞) : EReal) ≤
          ((C * (maxDegree d : ℝ) ^ 2 * (edgeCount d : ℝ) *
            Real.log (edgeCount d : ℝ) : ℝ) : EReal) := by
  simpa only [tvMixingTimeQuarter_def] using classical_switch_mixing.{u}

end ClassicalMixingMain

end Papers.arxiv_2610_09506

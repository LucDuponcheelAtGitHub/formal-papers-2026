module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_09308.LatticeDivergenceLimits

import PaperLib.InformationTheory.KullbackLeibler.ConditionalPinsker
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Coincidence, Additivity, and Data Processing for Measure-Lattice Divergence

This module establishes the structural bridge between `measureLatticeKLDiv` (defined as the supremum
of finite distributive sublattice divergences) and `InformationTheory.klDiv` on measures, proving:

1. **Finite sublattice comparison and coincidence**: upper bound
   `finDistribLatticeKLDiv ≤ klDiv μ ν` for finite measures (`K`-to-`K_top` adjunction), and exact
   identity
   `finDistribLatticeKLDiv = klDiv ((μ.restrict S_K).trim hm_K) ((ν.restrict S_K).trim hm_K)`
   for general measures on sublattices of finite measure.
2. **Restriction lower bound and coincidence for finite measures**:
   `klDiv (μ.restrict S) (ν.restrict S) ≤ measureLatticeKLDiv μ ν` whenever `S` is measurable with
   `μ S ≠ ⊤` and `ν S ≠ ⊤`, and `measureLatticeKLDiv μ ν = klDiv μ ν` for finite measures.
3. **Countable subadditivity of `ennrealScalarKLDiv`**: `ennrealScalarKLDiv_tsum_le`.
4. **Restriction monotonicity and countable additivity**: `measureLatticeKLDiv_restrict_le`,
   `measureLatticeKLDiv_restrict_add_compl`, `measureLatticeKLDiv_eq_restrict_of_compl_eq`, and
   `measureLatticeKLDiv_eq_tsum_restrict`.
5. **Data processing and `SigmaFinite` monotonicity**: `sigmaFinite_trim_of_le`,
   `measureLatticeKLDiv_trim_le`, and `measureLatticeKLDiv_trim_le_self`.
6. **Unrestricted abstract finite-lattice Corollary 8** (`RadonArXiv.tex` lines 405–407):
   `exists_measure_extension_finDistribLatticeKLDiv_eq_measureLatticeKLDiv` removes the finiteness
   hypothesis $\mu(\top) < \infty, \nu(\top) < \infty$ via `measureLatticeKLDiv`, while
   `exists_boolProd_finDistribLatticeKLDiv_ne_klDiv_of_top` witnesses the discrepancy with
   Mathlib's `InformationTheory.klDiv` when valuations attain $\infty$.

## Main results

See the six thematic groups above: `klDiv_restrict_le_measureLatticeKLDiv`,
`finDistribLatticeKLDiv_sublattice_le_klDiv_of_isFiniteMeasure`,
`finDistribLatticeKLDiv_sublattice_eq_klDiv`, `measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure`,
`ennrealScalarKLDiv_tsum_le`, `measureLatticeKLDiv_restrict_le`,
`measureLatticeKLDiv_restrict_add_compl`, `measureLatticeKLDiv_eq_restrict_of_compl_eq`,
`measureLatticeKLDiv_eq_tsum_restrict`, `sigmaFinite_trim_of_le`,
`measureLatticeKLDiv_trim_le`, `measureLatticeKLDiv_trim_le_self`,
`exists_measure_extension_finDistribLatticeKLDiv_eq_measureLatticeKLDiv`, and
`exists_boolProd_finDistribLatticeKLDiv_ne_klDiv_of_top`.
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

section SublatticeAndCoincidence

private lemma finDistribLatticeKLDiv_congr_orderIso {L₁ L₂ : Type*}
    [DistribLattice L₁] [OrderBot L₁] [Finite L₁]
    [DistribLattice L₂] [OrderBot L₂] [Finite L₂]
    (e : L₁ ≃o L₂) (μ ν : L₂ → ℝ≥0∞) :
    finDistribLatticeKLDiv (fun x ↦ μ (e x)) (fun x ↦ ν (e x)) = finDistribLatticeKLDiv μ ν := by
  classical
  let _ : Fintype L₁ := Fintype.ofFinite L₁; let _ : Fintype L₂ := Fintype.ofFinite L₂
  simp only [finDistribLatticeKLDiv_def, irredIncrement_def]
  have hmin_iff : ∀ x : L₁, IsMin (e x) ↔ IsMin x := fun x ↦
    ⟨fun h b hb ↦ e.le_iff_le.mp (h (e.le_iff_le.mpr hb)),
     fun h b hb ↦ e.le_symm_apply.mp (by simpa using h (e.symm_apply_le.mpr hb))⟩
  have hirr_iff : ∀ x : L₁, SupIrred (e x) ↔ SupIrred x := fun x ↦ by
    refine ⟨fun h ↦ ⟨fun hm ↦ h.1 ((hmin_iff x).mpr hm), fun a b hab ↦ ?_⟩,
      fun h ↦ ⟨fun hm ↦ h.1 ((hmin_iff x).mp hm), fun a b hab ↦ ?_⟩⟩
    · rcases h.2 (by rw [← e.map_sup a b, hab]) with h1 | h2
      · exact Or.inl (e.injective h1)
      · exact Or.inr (e.injective h2)
    · have hab' : e.symm a ⊔ e.symm b = x := e.injective (by simp [e.map_sup, hab])
      rcases h.2 hab' with h1 | h2
      · exact Or.inl (e.symm.injective (by simpa using h1))
      · exact Or.inr (e.symm.injective (by simpa using h2))
  let eIrr : {x : L₁ // SupIrred x} ≃ {y : L₂ // SupIrred y} :=
    ⟨fun s ↦ ⟨e s.1, (hirr_iff s.1).mpr s.2⟩,
     fun s ↦ ⟨e.symm s.1, (hirr_iff _).mp (by simpa using s.2)⟩,
     fun s ↦ Subtype.ext (e.symm_apply_apply s.1), fun s ↦ Subtype.ext (e.apply_symm_apply s.1)⟩
  refine Fintype.sum_equiv eIrr _ _ fun s ↦ ?_
  have hcov : irredLowerCover (e s.1) = e (irredLowerCover s.1) := by
    refine (eq_irredLowerCover_of_covBy ((hirr_iff s.1).mpr s.2)
      ⟨e.lt_iff_lt.mpr (irredLowerCover_covBy s.2).lt, fun y h1 h2 ↦ ?_⟩).symm
    exact (irredLowerCover_covBy s.2).2 (by simpa using e.symm.lt_iff_lt.mpr h1)
      (by simpa using e.symm.lt_iff_lt.mpr h2)
  simp [eIrr, hcov]

private def adjoinTopSublattice {L : Type*} [DistribLattice L] [BoundedOrder L]
    (K : Sublattice L) : Sublattice L where
  carrier := {s : L | s ∈ K ∨ s = ⊤}
  supClosed' := by
    rintro a (ha | rfl) b (hb | rfl)
    exacts [Or.inl (K.supClosed ha hb), Or.inr (sup_top_eq a),
      Or.inr (top_sup_eq b), Or.inr (top_sup_eq ⊤)]
  infClosed' := by
    rintro a (ha | rfl) b (hb | rfl)
    exacts [Or.inl (K.infClosed ha hb), Or.inl ((inf_top_eq a).symm ▸ ha),
      Or.inl ((top_inf_eq b).symm ▸ hb), Or.inr (top_inf_eq ⊤)]

private lemma adjoinTopSublattice_finite {L : Type*} [DistribLattice L] [BoundedOrder L]
    (K : Sublattice L) [Finite K] : Finite (adjoinTopSublattice K) := by
  have hset : (adjoinTopSublattice K : Set L) = insert (⊤ : L) (K : Set L) := by
    ext x; change x ∈ {s : L | s ∈ K ∨ s = ⊤} ↔ x ∈ insert (⊤ : L) (K : Set L); simp [or_comm]
  exact Set.Finite.to_subtype (hset ▸ (Set.toFinite (K : Set L)).insert ⊤)

/-- Finite-measure sublattice divergence upper bound: for finite measures `μ, ν` and any finite
sublattice `K` of measurable sets containing `⊥`,
`finDistribLatticeKLDiv (μ|_K) (ν|_K) ≤ klDiv μ ν`. -/
theorem finDistribLatticeKLDiv_sublattice_le_klDiv_of_isFiniteMeasure
    {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ ν : @Measure Ω m₀)
    [@IsFiniteMeasure Ω m₀ μ] [@IsFiniteMeasure Ω m₀ ν]
    (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K] (hbot : ⊥ ∈ K) :
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≤ klDiv μ ν := by
  let _ : MeasurableSpace Ω := m₀; let L := {s : Set Ω // MeasurableSet s}
  let K_top := adjoinTopSublattice K; have hKtop_fin : Finite K_top := adjoinTopSublattice_finite K
  let hm_top : MeasurableSpace.generateFrom (Set.range (fun x : K_top ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hle_K := @finDistribLatticeKLDiv_mono L _ _ (fun s : L ↦ μ s.1) (fun s : L ↦ ν s.1)
    (measure_isExtendedValuation μ) (measure_isExtendedValuation ν) K K_top _ hKtop_fin
    (fun _ hx ↦ Or.inl hx) hbot (fun _ _ ↦ measure_ne_top μ _) (fun _ _ ↦ measure_ne_top ν _)
  dsimp only at hle_K ⊢; refine hle_K.trans ?_
  rw [finDistribLatticeKLDiv_eq_klDiv K_top (Or.inl hbot) (Or.inr rfl) hm_top μ ν]
  simpa only [trim_eq_self] using klDiv_trim_mono hm_top le_rfl μ ν

/-- General-measure finite sublattice divergence formula: if `μ` and `ν` are finite on all sets of
a finite sublattice `K` containing `⊥`, then `finDistribLatticeKLDiv` on `K` equals `klDiv` of the
restrictions of `μ, ν` to the top element `S_K` of `K` trimmed to the σ-algebra generated by `K`. -/
theorem finDistribLatticeKLDiv_sublattice_eq_klDiv
    {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ ν : @Measure Ω m₀)
    (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤) :
    let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    let _ : Fintype K := Fintype.ofFinite K
    let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
    let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
      MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
    finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) =
      klDiv ((μ.restrict S_K).trim hm_K) ((ν.restrict S_K).trim hm_K) := by
  classical
  let _ : MeasurableSpace Ω := m₀; let L := {s : Set Ω // MeasurableSet s}
  let _ : Fintype K := Fintype.ofFinite K
  let instBotK : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  have hsup_mem : ∀ s : Finset K, (s.sup (fun x : K ↦ x.1)) ∈ K := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact hbot
    | @insert a s _ ih => rw [Finset.sup_insert]; exact K.supClosed a.2 ih
  let top_el : L := Finset.univ.sup (fun x : K ↦ x.1)
  have htop_el_mem : top_el ∈ K := hsup_mem Finset.univ
  let S_K : Set Ω := top_el.1; have hS_K_meas : MeasurableSet S_K := top_el.2
  let μS := μ.restrict S_K; let νS := ν.restrict S_K
  have _ : IsFiniteMeasure μS :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμK top_el htop_el_mem)⟩
  have _ : IsFiniteMeasure νS :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hνK top_el htop_el_mem)⟩
  have hle_top_el : ∀ x : K, x.1.1 ⊆ S_K := fun x ↦
    Finset.le_sup (f := fun y : K ↦ y.1) (Finset.mem_univ x)
  have h_eq_S : ∀ ρ : @Measure Ω m₀, (fun x : K ↦ ρ x.1.1) = fun x : K ↦ (ρ.restrict S_K) x.1.1 :=
    fun ρ ↦ funext fun x ↦ by
      rw [Measure.restrict_apply' hS_K_meas, Set.inter_eq_left.mpr (hle_top_el x)]
  dsimp only; change finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) = _
  rw [h_eq_S μ, h_eq_S ν]
  let K_top := adjoinTopSublattice K; have hKtop_fin : Finite K_top := adjoinTopSublattice_finite K
  let _ : Fintype K_top := Fintype.ofFinite K_top
  have hbot_top : ⊥ ∈ K_top := Or.inl hbot; have htop_top : ⊤ ∈ K_top := Or.inr rfl
  let instBotTop : OrderBot K_top := { bot := ⟨⊥, hbot_top⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let instBddTop : BoundedOrder K_top :=
    { toOrderBot := instBotTop, top := ⟨⊤, htop_top⟩, le_top := fun x ↦ le_top (a := x.1) }
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  let hm_top : MeasurableSpace.generateFrom (Set.range (fun x : K_top ↦ (x.1 : Set Ω))) ≤ m₀ :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hm_eq : MeasurableSpace.generateFrom (Set.range (fun x : K_top ↦ (x.1 : Set Ω))) =
      MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨⟨x, hx | rfl⟩, rfl⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨⟨x, hx⟩, rfl⟩
      · exact MeasurableSet.univ
    · rintro _ ⟨x, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨⟨x.1, Or.inl x.2⟩, rfl⟩
  have htrim_eq : ∀ hm' :
      MeasurableSpace.generateFrom (Set.range (fun x : K_top ↦ (x.1 : Set Ω))) ≤ m₀,
      klDiv (μS.trim hm') (νS.trim hm') = klDiv (μS.trim hm_K) (νS.trim hm_K) := by
    intro hm'; revert hm'; rw [hm_eq]; intro _; rfl
  rw [← htrim_eq hm_top, ← finDistribLatticeKLDiv_eq_klDiv K_top hbot_top htop_top hm_top μS νS]
  by_cases htopK : (⊤ : L) ∈ K
  · let e : K ≃o K_top :=
      { toFun := fun x ↦ ⟨x.1, Or.inl x.2⟩
        invFun := fun y ↦ ⟨y.1, y.2.elim id fun h ↦ h.symm ▸ htopK⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact finDistribLatticeKLDiv_congr_orderIso e
      (fun x : K_top ↦ μS x.1.1) (fun x : K_top ↦ νS x.1.1)
  · let topK : K := ⟨top_el, htop_el_mem⟩
    let instBddK : BoundedOrder K :=
      { toOrderBot := instBotK, top := topK, le_top := fun x ↦ hle_top_el x }
    obtain ⟨r, c, hc0, hcr, hcov⟩ := exists_maximal_chain_Icc (bot_le : (⊥ : K) ≤ topK)
    have hvalK : ∀ (J : Sublattice L) (instBotJ : OrderBot J) (ρ : @Measure Ω m₀),
        ((⊥ : J).1 = ⊥) → @IsExtendedValuation J _ instBotJ (fun x : J ↦ ρ x.1.1) :=
      fun J _ ρ hbotJ ↦ ⟨by change ρ (⊥ : J).1.1 = 0; rw [hbotJ]; exact measure_empty,
        fun _ _ h ↦ measure_mono h, fun x y ↦ (measure_isExtendedValuation ρ).modular x.1 y.1⟩
    let c' : Fin (r + 2) → K_top := Fin.snoc (fun i ↦ ⟨(c i).1, Or.inl (c i).2⟩) (⊤ : K_top)
    have hc'0 : c' 0 = (⊥ : K_top) := by
      have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
      dsimp only [c']; rw [h0,
        Fin.snoc_castSucc]; exact Subtype.ext (congrArg (fun x : K ↦ x.1) hc0)
    have hcov_top : (⟨topK.1, Or.inl topK.2⟩ : K_top) ⋖ (⊤ : K_top) := by
      refine ⟨lt_of_le_of_ne (le_top (a := (⟨topK.1, Or.inl topK.2⟩ : K_top))) ?_,
        fun ⟨z, hz⟩ h1 h2 ↦ ?_⟩
      · intro heq
        have h1 : (⊤ : L) = topK.1 := (congrArg (fun x : K_top ↦ x.1) heq).symm
        exact htopK (h1 ▸ topK.2)
      · rcases hz with hz | rfl
        · exact h1.not_ge (hle_top_el ⟨z, hz⟩)
        · exact h2.ne rfl
    have hcov' : ∀ i : Fin (r + 1), c' i.castSucc ⋖ c' i.succ := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hj : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
        simpa [c', hj, hcr] using hcov_top
      · have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        dsimp only [c']; rw [Fin.snoc_castSucc, hj, Fin.snoc_castSucc]
        refine ⟨(hcov j).lt, fun ⟨z, hz⟩ h1 h2 ↦ ?_⟩
        rcases hz with hz | rfl
        · exact (hcov j).2 (show c j.castSucc < ⟨z, hz⟩ from h1) (show ⟨z, hz⟩ < c j.succ from h2)
        · exact absurd (le_top (a := (⟨(c j.succ).1, Or.inl (c j.succ).2⟩ : K_top))) h2.not_ge
    rw [@finDistribLatticeKLDiv_eq_chain K _ instBddK _ (fun x : K ↦ μS x.1.1)
        (fun x : K ↦ νS x.1.1) (hvalK K instBotK μS rfl) (hvalK K instBotK νS rfl)
        (measure_ne_top μS _) (measure_ne_top νS _) r c hc0 hcr hcov,
      @finDistribLatticeKLDiv_eq_chain K_top _ instBddTop _ (fun x : K_top ↦ μS x.1.1)
        (fun x : K_top ↦ νS x.1.1) (hvalK K_top instBotTop μS rfl)
        (hvalK K_top instBotTop νS rfl) (measure_ne_top μS _) (measure_ne_top νS _)
        (r + 1) c' hc'0 (Fin.snoc_last _ _) hcov',
      chainKLDiv_def, chainKLDiv_def, Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin r, ennrealScalarKLDiv
          (μS (c' i.castSucc.succ).1.1 - μS (c' i.castSucc.castSucc).1.1)
          (νS (c' i.castSucc.succ).1.1 - νS (c' i.castSucc.castSucc).1.1) =
        ∑ i : Fin r, ennrealScalarKLDiv
          (μS (c i.succ).1.1 - μS (c i.castSucc).1.1)
          (νS (c i.succ).1.1 - νS (c i.castSucc).1.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      dsimp only [c']; rw [Fin.snoc_castSucc, hj, Fin.snoc_castSucc]
    have hlast : ∀ ρ : @Measure Ω m₀,
        (ρ.restrict S_K) (c' (Fin.last r).succ).1.1 -
          (ρ.restrict S_K) (c' (Fin.last r).castSucc).1.1 = 0 := fun ρ ↦ by
      have hj : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
      dsimp only [c']; rw [hj, Fin.snoc_last, Fin.snoc_castSucc, hcr]
      change (ρ.restrict S_K) Set.univ - (ρ.restrict S_K) S_K = 0
      rw [Measure.restrict_apply_univ, Measure.restrict_apply' hS_K_meas, Set.inter_self, tsub_self]
    rw [hhead, hlast μ, hlast ν, ennrealScalarKLDiv_self, add_zero]

private lemma simpleFunc_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    (s : SimpleFunc Ω ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |s x| ≤ C := by
  by_cases hne : s.range.Nonempty
  · exact ⟨max 0 (s.range.sup' hne (fun y ↦ |y|)), le_max_left _ _, fun x ↦
      (Finset.le_sup' (f := fun y ↦ |y|) (s.mem_range_self x)).trans (le_max_right _ _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun x ↦ False.elim (Finset.notMem_empty _ (hne ▸ s.mem_range_self x))⟩

private lemma simpleFunc_variational_trim_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) [IsFiniteMeasure (μ.restrict S)]
    [IsFiniteMeasure (ν.restrict S)] (s : SimpleFunc Ω ℝ) (m_K : MeasurableSpace Ω)
    (hm_K : m_K ≤ m₀)
    (hs_K : ∀ U : Set ℝ, MeasurableSet U → MeasurableSet[m_K] (s ⁻¹' U ∩ S)) :
    ENNReal.ofReal (∫ x, s x ∂(μ.restrict S) - ∫ x, (Real.exp (s x) - 1) ∂(ν.restrict S)) ≤
      @klDiv Ω m_K ((μ.restrict S).trim hm_K) ((ν.restrict S).trim hm_K) := by
  classical
  let μS := μ.restrict S; let νS := ν.restrict S
  let s' : Ω → ℝ := fun x ↦ if x ∈ S then s x else 0
  have hs'_meas : @Measurable Ω ℝ m_K _ s' := fun U hU ↦ by
    by_cases h0 : (0 : ℝ) ∈ U
    · have hcompl : (s' ⁻¹' U)ᶜ = s ⁻¹' Uᶜ ∩ S := by
        ext x; by_cases hx : x ∈ S <;> simp [s', hx, h0]
      exact MeasurableSet.of_compl (hcompl ▸ hs_K Uᶜ hU.compl)
    · have heq : s' ⁻¹' U = s ⁻¹' U ∩ S := by
        ext x; by_cases hx : x ∈ S <;> simp [s', hx, h0]
      exact heq ▸ hs_K U hU
  have hexp_meas : @Measurable Ω ℝ m_K _ (fun x ↦ Real.exp (s' x) - 1) :=
    hs'_meas.exp.sub measurable_const
  obtain ⟨C, _, hsC⟩ := @simpleFunc_abs_bound Ω m₀ s
  have hC : ∀ x, |s' x| ≤ C := fun x ↦ by
    dsimp only [s']; split_ifs with hx <;> [exact hsC x; simpa]
  have hs'_ae_μ : s' =ᵐ[μS] s := ae_restrict_of_forall_mem hS fun x hx ↦ by simp [s', hx]
  have hs'_ae_ν : s' =ᵐ[νS] s := ae_restrict_of_forall_mem hS fun x hx ↦ by simp [s', hx]
  have hdv := @TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv Ω m_K
    (μS.trim hm_K) (νS.trim hm_K) s' (isFiniteMeasure_trim hm_K) (isFiniteMeasure_trim hm_K)
    (.of_bound hs'_meas.aestronglyMeasurable C (ae_of_all _ hC))
    (.of_bound hs'_meas.exp.aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_of_abs_le (hC x))))
  have hint_μ : ∫ x, s' x ∂(μS.trim hm_K) = ∫ x, s x ∂μS :=
    (integral_trim hm_K hs'_meas.stronglyMeasurable).symm.trans (integral_congr_ae hs'_ae_μ)
  have hint_ν : ∫ x, (Real.exp (s' x) - 1) ∂(νS.trim hm_K) =
      ∫ x, (Real.exp (s x) - 1) ∂νS := by
    refine (integral_trim hm_K hexp_meas.stronglyMeasurable).symm.trans (integral_congr_ae ?_)
    filter_upwards [hs'_ae_ν] with x hx; rw [hx]
  rwa [hint_μ, hint_ν] at hdv

/-- Variational lower bound: for any measurable set `S` of finite `μ`- and `ν`-measure,
`klDiv (μ.restrict S) (ν.restrict S) ≤ measureLatticeKLDiv μ ν`. -/
theorem klDiv_restrict_le_measureLatticeKLDiv {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) {S : Set Ω} (hS : @MeasurableSet Ω m₀ S)
    (hμS : μ S ≠ ⊤) (hνS : ν S ≠ ⊤) :
    klDiv (μ.restrict S) (ν.restrict S) ≤ @measureLatticeKLDiv Ω m₀ μ ν := by
  classical
  let _ : MeasurableSpace Ω := m₀
  let μS := μ.restrict S; let νS := ν.restrict S
  have _ : IsFiniteMeasure μS :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμS⟩
  have _ : IsFiniteMeasure νS :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνS⟩
  rw [klDiv_eq_iSup_simpleFunc_integral_sub_integral_exp_sub_one μS νS]
  refine iSup_le fun s ↦ ?_
  let L : Type _ := {A : Set Ω // @MeasurableSet Ω m₀ A}
  let K : Sublattice L :=
    { carrier := {A : L | ∃ U : Set ℝ, A.1 = s ⁻¹' U ∩ S},
      supClosed' := by
        rintro a ⟨U, hU⟩ b ⟨V, hV⟩
        exact ⟨U ∪ V, by
          change a.1 ∪ b.1 = s ⁻¹' (U ∪ V) ∩ S
          rw [hU, hV, Set.preimage_union, Set.union_inter_distrib_right]⟩
      infClosed' := by
        rintro a ⟨U, hU⟩ b ⟨V, hV⟩
        exact ⟨U ∩ V, by
          change a.1 ∩ b.1 = s ⁻¹' (U ∩ V) ∩ S
          rw [hU, hV, Set.preimage_inter]; ext z; simp only [Set.mem_inter_iff]; tauto⟩ }
  have _ : Finite s.range := s.range.finite_toSet.to_subtype
  have hK_fin : Finite K := by
    refine Set.Finite.to_subtype ((Set.finite_iUnion
      (f := fun T : Set s.range ↦ {A : L | A.1 = s ⁻¹' (Subtype.val '' T) ∩ S})
      fun _ ↦ Set.Subsingleton.finite
        (fun _ ha _ hb ↦ Subtype.ext (ha.trans hb.symm))).subset ?_)
    rintro a ⟨U, hU⟩
    refine Set.mem_iUnion.mpr ⟨{y : s.range | y.1 ∈ U}, ?_⟩
    change a.1 = s ⁻¹' (Subtype.val '' {y : s.range | y.1 ∈ U}) ∩ S
    rw [hU]; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨⟨s x, s.mem_range_self x, hx, rfl⟩, hxS⟩,
      fun ⟨⟨_, _, hx, hfx⟩, hxS⟩ ↦ ⟨hfx ▸ hx, hxS⟩⟩
  let _ : Fintype K := Fintype.ofFinite K
  have hbotK : ⊥ ∈ K := ⟨∅, by simp; rfl⟩
  have hμK : ∀ x ∈ K, μ x.1 ≠ ⊤ := fun x ⟨U, hU⟩ ↦
    ne_top_of_le_ne_top hμS (measure_mono (hU ▸ Set.inter_subset_right))
  have hνK : ∀ x ∈ K, ν x.1 ≠ ⊤ := fun x ⟨U, hU⟩ ↦
    ne_top_of_le_ne_top hνS (measure_mono (hU ▸ Set.inter_subset_right))
  let S_el : K := ⟨⟨S, hS⟩, ⟨Set.univ, by simp⟩⟩
  have hSK_eq : (Finset.univ.sup (fun x : K ↦ x.1)).1 = S :=
    Subtype.ext_iff.mp <| le_antisymm
      (show Finset.univ.sup (fun x : K ↦ x.1) ≤ ⟨S, hS⟩ from Finset.sup_le fun x _ ↦
        let ⟨_, hU⟩ := x.2; show x.1.1 ⊆ S from hU ▸ Set.inter_subset_right)
      (Finset.le_sup (f := fun x : K ↦ x.1) (Finset.mem_univ S_el))
  have hdv := simpleFunc_variational_trim_le μ ν hS s
    (MeasurableSpace.generateFrom (Set.range (fun x : K ↦ (x.1 : Set Ω))))
    (MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2)
    fun U hU ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨⟨⟨s ⁻¹' U ∩ S, (s.measurable hU).inter hS⟩, ⟨U, rfl⟩⟩, rfl⟩
  have heq_sub := finDistribLatticeKLDiv_sublattice_eq_klDiv μ ν K hbotK hμK hνK
  dsimp only at heq_sub
  rw [hSK_eq] at heq_sub
  refine hdv.trans (heq_sub.symm.le.trans ?_)
  rw [measureLatticeKLDiv_def]
  exact le_iSup_of_le K (le_iSup_of_le hK_fin (le_iSup_of_le hbotK le_rfl))

/-- **Coincidence for finite measures**: for `[IsFiniteMeasure μ] [IsFiniteMeasure ν]`,
`measureLatticeKLDiv μ ν = klDiv μ ν`. -/
theorem measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    measureLatticeKLDiv μ ν = klDiv μ ν := by
  refine le_antisymm ?_ ?_
  · rw [measureLatticeKLDiv_def]
    exact iSup₂_le fun K _ ↦ iSup_le fun hbot ↦
      finDistribLatticeKLDiv_sublattice_le_klDiv_of_isFiniteMeasure μ ν K hbot
  · simpa only [Measure.restrict_univ] using klDiv_restrict_le_measureLatticeKLDiv μ ν
      MeasurableSet.univ (measure_ne_top μ _) (measure_ne_top ν _)

end SublatticeAndCoincidence

section ScalarTsumAndMeasureAdditivity

private lemma tendsto_toReal_atTop_of_tsum_eq_top {a : ℕ → ℝ≥0∞}
    (ha_sum : ∑' k, a k = ⊤) (ha_fin : ∀ N, (∑ k ∈ Finset.range N, a k) ≠ ⊤) (C : ℝ) :
    ∃ N : ℕ, C ≤ (∑ k ∈ Finset.range N, a k).toReal := by
  have htend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 ⊤) := by
    simpa [ha_sum] using ENNReal.tendsto_nat_tsum a
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).1 _ ENNReal.ofReal_lt_top)
  exact ⟨N, (le_max_left C 0).trans <| by
    rw [← ENNReal.toReal_ofReal (le_max_right C 0)]
    exact ENNReal.toReal_mono (ha_fin N) (hN N le_rfl).le⟩

private lemma contra_of_partial_klDiv_bound {sa sb RHS : ℝ≥0∞}
    (hRHS : RHS ≠ ⊤) (hle : ennrealScalarKLDiv sa sb ≤ RHS) (haN : sa ≠ ⊤) (hbN : sb ≠ ⊤)
    (hgap : 2 * min sa.toReal sb.toReal + 8 * RHS.toReal + 2 ≤
      max sa.toReal sb.toReal) : False := by
  have hkl_ne : ennrealScalarKLDiv sa sb ≠ ⊤ := ne_top_of_le_ne_top hRHS hle
  have h0_of : sb = 0 → sa = 0 := fun hsb0 ↦ by
    rcases ennrealScalarKLDiv_ne_top_iff.mp hkl_ne with h | ⟨_, _, hb0⟩
    · exact h.trans hsb0
    · exact absurd hsb0 hb0
  have h0 : sb.toReal = 0 → sa.toReal = 0 := fun hsb0 ↦ by
    simp [h0_of ((ENNReal.toReal_eq_zero_iff sb).mp hsb0 |>.resolve_right hbN)]
  have hp := InformationTheory.three_mul_sq_sub_le_perspective_klFun
    (a := sa.toReal) (b := sb.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg h0
  have hval : sb.toReal * klFun (sa.toReal / sb.toReal) = (ennrealScalarKLDiv sa sb).toReal := by
    by_cases hsb0 : sb = 0
    · simp [hsb0, h0_of hsb0]
    · rw [ennrealScalarKLDiv_of_ne_top haN hbN hsb0, ENNReal.toReal_ofReal
        (mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg)))]
  have hbound : 3 * (sa.toReal - sb.toReal) ^ 2 ≤
      (2 * sa.toReal + 4 * sb.toReal) * RHS.toReal :=
    hp.trans (hval ▸ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hRHS hle) (by
      have := ENNReal.toReal_nonneg (a := sa); have := ENNReal.toReal_nonneg (a := sb); linarith))
  have hm0 : 0 ≤ min sa.toReal sb.toReal := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hR0 : 0 ≤ RHS.toReal := ENNReal.toReal_nonneg
  have hsq : (max sa.toReal sb.toReal - min sa.toReal sb.toReal) ^ 2 =
      (sa.toReal - sb.toReal) ^ 2 := by
    rcases le_total sa.toReal sb.toReal with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hlin : 2 * sa.toReal + 4 * sb.toReal ≤
    4 * (max sa.toReal sb.toReal + min sa.toReal sb.toReal) := by
    rcases le_total sa.toReal sb.toReal with h | h
    · simp [max_eq_right h, min_eq_left h]; linarith [ENNReal.toReal_nonneg (a := sa)]
    · simp [max_eq_left h, min_eq_right h]; linarith [ENNReal.toReal_nonneg (a := sb)]
  nlinarith

/-- **Countable subadditivity of `ennrealScalarKLDiv`**:
`D(∑' k, a k ‖ ∑' k, b k) ≤ ∑' k, D(a k ‖ b k)`. -/
theorem ennrealScalarKLDiv_tsum_le (a b : ℕ → ℝ≥0∞) :
    ennrealScalarKLDiv (∑' k, a k) (∑' k, b k) ≤ ∑' k, ennrealScalarKLDiv (a k) (b k) := by
  set A := ∑' k, a k; set B := ∑' k, b k; set RHS := ∑' k, ennrealScalarKLDiv (a k) (b k)
  by_cases hRHS : RHS = ⊤
  · rw [hRHS]; exact le_top
  have hpartial : ∀ N : ℕ, ennrealScalarKLDiv (∑ k ∈ Finset.range N, a k)
      (∑ k ∈ Finset.range N, b k) ≤ RHS := fun N ↦ by
    have h1 := ennrealScalarKLDiv_fin_sum_le N (fun i : Fin N ↦ a i) (fun i : Fin N ↦ b i)
    rw [Fin.sum_univ_eq_sum_range a N, Fin.sum_univ_eq_sum_range b N,
      Fin.sum_univ_eq_sum_range (fun k ↦ ennrealScalarKLDiv (a k) (b k)) N] at h1
    exact h1.trans (sum_le_tsum (Finset.range N))
  by_cases hA_top : A = ⊤ <;> by_cases hB_top : B = ⊤
  · rw [hA_top, hB_top, ennrealScalarKLDiv_self]; exact bot_le
  · exfalso
    have hbN : ∀ N, (∑ k ∈ Finset.range N, b k) ≠ ⊤ := fun N ↦
      ne_top_of_le_ne_top hB_top (sum_le_tsum (Finset.range N))
    have haN : ∀ N, (∑ k ∈ Finset.range N, a k) ≠ ⊤ := fun N h ↦ by
      have hne := ne_top_of_le_ne_top hRHS (hpartial N); rw [h] at hne
      rcases ennrealScalarKLDiv_ne_top_iff.mp hne with heq | ⟨ht, _⟩
      · exact hbN N heq.symm
      · exact ht rfl
    obtain ⟨N, hN⟩ :=
      tendsto_toReal_atTop_of_tsum_eq_top hA_top haN (2 * B.toReal + 8 * RHS.toReal + 2)
    have hvb : (∑ k ∈ Finset.range N, b k).toReal ≤ B.toReal :=
      ENNReal.toReal_mono hB_top (sum_le_tsum (Finset.range N))
    exact contra_of_partial_klDiv_bound hRHS (hpartial N) (haN N) (hbN N)
      (by linarith [min_le_right (∑ k ∈ Finset.range N, a k).toReal (∑ k ∈ Finset.range N,
        b k).toReal,
        le_max_left (∑ k ∈ Finset.range N, a k).toReal (∑ k ∈ Finset.range N, b k).toReal])
  · exfalso
    have haN : ∀ N, (∑ k ∈ Finset.range N, a k) ≠ ⊤ := fun N ↦
      ne_top_of_le_ne_top hA_top (sum_le_tsum (Finset.range N))
    have hbN : ∀ N, (∑ k ∈ Finset.range N, b k) ≠ ⊤ := fun N h ↦ by
      have hne := ne_top_of_le_ne_top hRHS (hpartial N); rw [h] at hne
      rcases ennrealScalarKLDiv_ne_top_iff.mp hne with heq | ⟨_, ht, _⟩
      · exact haN N heq
      · exact ht rfl
    obtain ⟨N, hN⟩ :=
      tendsto_toReal_atTop_of_tsum_eq_top hB_top hbN (2 * A.toReal + 8 * RHS.toReal + 2)
    have hua : (∑ k ∈ Finset.range N, a k).toReal ≤ A.toReal :=
      ENNReal.toReal_mono hA_top (sum_le_tsum (Finset.range N))
    exact contra_of_partial_klDiv_bound hRHS (hpartial N) (haN N) (hbN N)
      (by linarith [min_le_left (∑ k ∈ Finset.range N, a k).toReal (∑ k ∈ Finset.range N,
        b k).toReal,
        le_max_right (∑ k ∈ Finset.range N, a k).toReal (∑ k ∈ Finset.range N, b k).toReal])
  · by_cases hB0 : B = 0
    · have ha0 : ∀ k, a k = 0 := fun k ↦ by
        have hbk0 : b k = 0 := le_antisymm (hB0 ▸ le_tsum b k) bot_le
        have hne := ne_top_of_le_ne_top hRHS (le_tsum (fun i ↦ ennrealScalarKLDiv (a i) (b i)) k)
        rcases ennrealScalarKLDiv_ne_top_iff.mp hne with h | ⟨_, _, hb⟩
        · exact h.trans hbk0
        · exact absurd hbk0 hb
      rw [show A = 0 by simp [A, ha0], hB0, ennrealScalarKLDiv_self]; exact bot_le
    · have ht_a := (ENNReal.continuousAt_toReal hA_top).tendsto.comp (ENNReal.tendsto_nat_tsum a)
      have ht_b := (ENNReal.continuousAt_toReal hB_top).tendsto.comp (ENNReal.tendsto_nat_tsum b)
      have hcont : ContinuousAt
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 * klFun (p.1 / p.2))) (A.toReal, B.toReal) :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuousAt_snd.mul (continuous_klFun.continuousAt.comp
            (continuousAt_fst.div continuousAt_snd (ENNReal.toReal_pos hB0 hB_top).ne')))
      have ht_kl : Tendsto
          (fun N ↦ ENNReal.ofReal ((∑ k ∈ Finset.range N, b k).toReal *
            klFun ((∑ k ∈ Finset.range N, a k).toReal / (∑ k ∈ Finset.range N, b k).toReal)))
          atTop (𝓝 (ennrealScalarKLDiv A B)) := by
        rw [ennrealScalarKLDiv_of_ne_top hA_top hB_top hB0]
        exact hcont.tendsto.comp (ht_a.prodMk_nhds ht_b)
      have hev_b0 : ∀ᶠ N in atTop, (∑ k ∈ Finset.range N, b k) ≠ 0 :=
        ((tendsto_order.mp (ENNReal.tendsto_nat_tsum b)).1 0 (pos_iff_ne_zero.mpr hB0)).mono
          fun _ h ↦ h.ne'
      have ht_eq : Tendsto
          (fun N ↦ ennrealScalarKLDiv (∑ k ∈ Finset.range N, a k) (∑ k ∈ Finset.range N, b k))
          atTop (𝓝 (ennrealScalarKLDiv A B)) := by
        refine ht_kl.congr' (hev_b0.mono fun N hbN0 ↦ ?_)
        exact (ennrealScalarKLDiv_of_ne_top
          (ne_top_of_le_ne_top hA_top (sum_le_tsum (Finset.range N)))
          (ne_top_of_le_ne_top hB_top (sum_le_tsum (Finset.range N))) hbN0).symm
      exact le_of_tendsto ht_eq (Eventually.of_forall hpartial)

private lemma finDistribLatticeKLDiv_restrict_le_klDiv_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {R : Set Ω} (hR : MeasurableSet R)
    (K : Sublattice {s : Set Ω // MeasurableSet s}) [Finite K] (hbot : ⊥ ∈ K)
    (htop_K : ∀ x ∈ K, (μ.restrict R) x.1 = ⊤ ↔ (ν.restrict R) x.1 = ⊤) :
    ∃ S' : Set Ω, MeasurableSet S' ∧ S' ⊆ R ∧ μ S' ≠ ⊤ ∧ ν S' ≠ ⊤ ∧
      (let _ : OrderBot K := { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
       finDistribLatticeKLDiv (fun x : K ↦ (μ.restrict R) x.1.1)
         (fun x : K ↦ (ν.restrict R) x.1.1)) ≤ klDiv (μ.restrict S') (ν.restrict S') := by
  let μR := μ.restrict R; let νR := ν.restrict R
  have hres := @finDistribLatticeKLDiv_restrict_ne_top {s : Set Ω // MeasurableSet s} _ _
    (fun s ↦ μR s.1) (fun s ↦ νR s.1) K _ hbot (measure_isExtendedValuation μR) htop_K
  dsimp only at hres
  let K_fin := neTopSublattice (fun s : {s : Set Ω // MeasurableSet s} ↦ μR s.1)
    (measure_isExtendedValuation μR).monotone (measure_isExtendedValuation μR).subadditive K
  have _ : Finite K_fin := neTopSublattice_finite _ _ _ K
  let _ : Fintype K_fin := Fintype.ofFinite K_fin
  have hbot_fin : ⊥ ∈ K_fin := ⟨hbot, by change μR (⊥ : {s : Set Ω // MeasurableSet s}).1 ≠ ⊤; simp⟩
  have hμ_fin : ∀ x ∈ K_fin, μR x.1 ≠ ⊤ := fun _ hx ↦ hx.2
  have hν_fin : ∀ x ∈ K_fin, νR x.1 ≠ ⊤ := fun x hx hνx ↦ hx.2 ((htop_K x hx.1).mpr hνx)
  have hsup_mem : ∀ s : Finset K_fin, (s.sup (fun x : K_fin ↦ x.1)) ∈ K_fin := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => exact hbot_fin
    | @insert a s _ ih => rw [Finset.sup_insert]; exact K_fin.supClosed a.2 ih
  set top_el := Finset.univ.sup (fun x : K_fin ↦ x.1); set S_K := top_el.1
  have hS_K_meas : MeasurableSet S_K := top_el.2
  have _ : IsFiniteMeasure (μR.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμ_fin top_el (hsup_mem _))⟩
  have _ : IsFiniteMeasure (νR.restrict S_K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hν_fin top_el (hsup_mem _))⟩
  let hm_K : MeasurableSpace.generateFrom (Set.range (fun x : K_fin ↦ (x.1 : Set Ω))) ≤ ‹_› :=
    MeasurableSpace.generateFrom_le fun _ ⟨x, hx⟩ ↦ hx ▸ x.1.2
  refine ⟨S_K ∩ R, hS_K_meas.inter hR, Set.inter_subset_right,
    by rw [← Measure.restrict_apply' hR]; exact hμ_fin top_el (hsup_mem _),
    by rw [← Measure.restrict_apply' hR]; exact hν_fin top_el (hsup_mem _), ?_⟩
  dsimp only
  rw [← hres, finDistribLatticeKLDiv_sublattice_eq_klDiv μR νR K_fin hbot_fin hμ_fin hν_fin]
  have htr : klDiv ((μR.restrict S_K).trim hm_K) ((νR.restrict S_K).trim hm_K) ≤
      klDiv (μR.restrict S_K) (νR.restrict S_K) := by
    simpa only [trim_eq_self] using klDiv_trim_mono hm_K le_rfl (μR.restrict S_K) (νR.restrict S_K)
  refine htr.trans ?_
  rw [Measure.restrict_restrict hS_K_meas, Measure.restrict_restrict hS_K_meas]

/-- Monotonicity of `measureLatticeKLDiv` under restriction to any measurable set `S`. -/
theorem measureLatticeKLDiv_restrict_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) :
    measureLatticeKLDiv (μ.restrict S) (ν.restrict S) ≤ measureLatticeKLDiv μ ν := by
  by_cases hfin : measureLatticeKLDiv μ ν = ⊤
  · rw [hfin]; exact le_top
  rw [measureLatticeKLDiv_def]
  refine iSup₂_le fun K _ ↦ iSup_le fun hbotK ↦ ?_
  have htop_K : ∀ x ∈ K, (μ.restrict S) x.1 = ⊤ ↔ (ν.restrict S) x.1 = ⊤ := fun x _ ↦ by
    rw [Measure.restrict_apply' hS, Measure.restrict_apply' hS]
    exact measure_eq_top_iff_of_measureLatticeKLDiv_ne_top hfin (x.2.inter hS)
  obtain ⟨S', hS', _, hμS', hνS', hle⟩ :=
    finDistribLatticeKLDiv_restrict_le_klDiv_subset μ ν hS K hbotK htop_K
  exact hle.trans (klDiv_restrict_le_measureLatticeKLDiv μ ν hS' hμS' hνS')

theorem rnDeriv_restrict_ae_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ ν : @Measure Ω m₀} [SigmaFinite μ] [SigmaFinite ν] (hac : μ ≪ ν)
    {S : Set Ω} (hS : @MeasurableSet Ω m₀ S) :
    (μ.restrict S).rnDeriv (ν.restrict S) =ᵐ[ν.restrict S] μ.rnDeriv ν := by
  let _ : MeasurableSpace Ω := m₀
  have h1 : μ.restrict S = (ν.restrict S).withDensity (μ.rnDeriv ν) := by
    rw [← restrict_withDensity hS, Measure.withDensity_rnDeriv_eq μ ν hac]
  rw [h1]; exact Measure.rnDeriv_withDensity (ν.restrict S) (Measure.measurable_rnDeriv μ ν)

theorem klDiv_restrict_union_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (hμA : μ A ≠ ⊤) (hνA : ν A ≠ ⊤)
    (hμB : μ B ≠ ⊤) (hνB : ν B ≠ ⊤) :
    klDiv (μ.restrict (A ∪ B)) (ν.restrict (A ∪ B)) =
      klDiv (μ.restrict A) (ν.restrict A) + klDiv (μ.restrict B) (ν.restrict B) := by
  have hfin_res : ∀ {C : Set Ω}, μ C ≠ ⊤ → ν C ≠ ⊤ →
      IsFiniteMeasure (μ.restrict C) ∧ IsFiniteMeasure (ν.restrict C) := fun hμC hνC ↦
    ⟨⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμC⟩,
     ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνC⟩⟩
  obtain ⟨_, _⟩ := hfin_res (C := A ∪ B)
    (by rw [measure_union hdisj hB]; exact ENNReal.add_ne_top.mpr ⟨hμA, hμB⟩)
    (by rw [measure_union hdisj hB]; exact ENNReal.add_ne_top.mpr ⟨hνA, hνB⟩)
  obtain ⟨_, _⟩ := hfin_res hμA hνA; obtain ⟨_, _⟩ := hfin_res hμB hνB
  by_cases hac : μ.restrict (A ∪ B) ≪ ν.restrict (A ∪ B)
  · have h_ac_sub : ∀ C ⊆ A ∪ B, μ.restrict C ≪ ν.restrict C := fun C hCB ↦ by
      rw [← Measure.restrict_restrict_of_subset hCB (μ := μ),
        ← Measure.restrict_restrict_of_subset hCB (μ := ν)]
      exact hac.restrict C
    have h_rn_sub : ∀ (C : Set Ω), MeasurableSet C → C ⊆ A ∪ B →
        (μ.restrict (A ∪ B)).rnDeriv (ν.restrict (A ∪ B)) =ᵐ[ν.restrict C]
          (μ.restrict C).rnDeriv (ν.restrict C) := fun C hC hCB ↦ by
      have h1 := (rnDeriv_restrict_ae_eq hac hC).symm
      rwa [Measure.restrict_restrict_of_subset hCB, Measure.restrict_restrict_of_subset hCB] at h1
    rw [klDiv_eq_lintegral_klFun_of_ac hac,
      klDiv_eq_lintegral_klFun_of_ac (h_ac_sub A Set.subset_union_left),
      klDiv_eq_lintegral_klFun_of_ac (h_ac_sub B Set.subset_union_right),
      lintegral_union hB hdisj]
    congr 1 <;> refine lintegral_congr_ae ?_
    · filter_upwards [h_rn_sub A hA Set.subset_union_left] with x hx; rw [hx]
    · filter_upwards [h_rn_sub B hB Set.subset_union_right] with x hx; rw [hx]
  · rw [klDiv_of_not_ac hac]
    have hnot : ¬ (μ.restrict A ≪ ν.restrict A ∧ μ.restrict B ≪ ν.restrict B) := by
      rintro ⟨hA', hB'⟩; apply hac
      rw [Measure.restrict_union hdisj hB, Measure.restrict_union hdisj hB]; exact hA'.add hB'
    by_cases hA' : μ.restrict A ≪ ν.restrict A
    · rw [klDiv_of_not_ac (fun h ↦ hnot ⟨hA', h⟩), add_top]
    · rw [klDiv_of_not_ac hA', top_add]

private lemma iSup_sublattice_add_le {α : Type*} {P Q : α → Prop}
    (f g : ∀ x : α, P x → Q x → ℝ≥0∞) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hf : (⨆ (x : α) (h₁ : P x) (h₂ : Q x), f x h₁ h₂) ≤ M)
    (hg : (⨆ (x : α) (h₁ : P x) (h₂ : Q x), g x h₁ h₂) ≤ M)
    (hpair : ∀ x hx₁ hx₂ y hy₁ hy₂, f x hx₁ hx₂ + g y hy₁ hy₂ ≤ M) :
    (⨆ (x : α) (h₁ : P x) (h₂ : Q x), f x h₁ h₂) +
      (⨆ (x : α) (h₁ : P x) (h₂ : Q x), g x h₁ h₂) ≤ M := by
  have hb_ne : (⨆ (x : α) (h₁ : P x) (h₂ : Q x), g x h₁ h₂) ≠ ⊤ := ne_top_of_le_ne_top hM hg
  suffices ha : (⨆ (x : α) (h₁ : P x) (h₂ : Q x), f x h₁ h₂) ≤
      M - (⨆ (x : α) (h₁ : P x) (h₂ : Q x), g x h₁ h₂) from
    (add_le_add ha le_rfl).trans (tsub_add_cancel_of_le hg).le
  refine iSup₂_le fun x hx₁ ↦ iSup_le fun hx₂ ↦ ?_
  have hx_le : f x hx₁ hx₂ ≤ M :=
    (le_iSup_of_le x (le_iSup_of_le hx₁ (le_iSup_of_le hx₂ le_rfl))).trans hf
  refine ENNReal.le_sub_of_add_le_right hb_ne ?_
  suffices hb : (⨆ (y : α) (h₁ : P y) (h₂ : Q y), g y h₁ h₂) ≤ M - f x hx₁ hx₂ from
    (add_le_add le_rfl hb).trans (add_tsub_cancel_of_le hx_le).le
  refine iSup₂_le fun y hy₁ ↦ iSup_le fun hy₂ ↦ ?_
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hM hx_le) (hpair x hx₁ hx₂ y hy₁ hy₂)

private lemma measureLatticeKLDiv_restrict_add_le_union {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hdisj : Disjoint S T) :
    measureLatticeKLDiv (μ.restrict S) (ν.restrict S) +
      measureLatticeKLDiv (μ.restrict T) (ν.restrict T) ≤
      measureLatticeKLDiv (μ.restrict (S ∪ T)) (ν.restrict (S ∪ T)) := by
  let μST := μ.restrict (S ∪ T); let νST := ν.restrict (S ∪ T)
  by_cases hM : measureLatticeKLDiv μST νST = ⊤
  · rw [show measureLatticeKLDiv (μ.restrict (S ∪ T)) (ν.restrict (S ∪ T)) =
    ⊤ from hM]; exact le_top
  have ha_le : measureLatticeKLDiv (μ.restrict S) (ν.restrict S) ≤ measureLatticeKLDiv μST νST := by
    rw [← Measure.restrict_restrict_of_subset Set.subset_union_left (μ := μ),
      ← Measure.restrict_restrict_of_subset Set.subset_union_left (μ := ν)]
    exact measureLatticeKLDiv_restrict_le μST νST hS
  have hb_le : measureLatticeKLDiv (μ.restrict T) (ν.restrict T) ≤ measureLatticeKLDiv μST νST := by
    rw [← Measure.restrict_restrict_of_subset Set.subset_union_right (μ := μ),
      ← Measure.restrict_restrict_of_subset Set.subset_union_right (μ := ν)]
    exact measureLatticeKLDiv_restrict_le μST νST hT
  have ha_ne : measureLatticeKLDiv (μ.restrict S) (ν.restrict S) ≠ ⊤ := ne_top_of_le_ne_top hM ha_le
  have hb_ne : measureLatticeKLDiv (μ.restrict T) (ν.restrict T) ≠ ⊤ := ne_top_of_le_ne_top hM hb_le
  rw [measureLatticeKLDiv_def, measureLatticeKLDiv_def] at ha_le hb_le ⊢
  refine iSup_sublattice_add_le _ _ _ hM ha_le hb_le fun K₁ _ hbot₁ K₂ _ hbot₂ ↦ ?_
  obtain ⟨A, hA, hAS, hμA, hνA, h1⟩ :=
    finDistribLatticeKLDiv_restrict_le_klDiv_subset μ ν hS K₁ hbot₁
      (fun x _ ↦ measure_eq_top_iff_of_measureLatticeKLDiv_ne_top ha_ne x.2)
  obtain ⟨B, hB, hBT, hμB, hνB, h2⟩ :=
    finDistribLatticeKLDiv_restrict_le_klDiv_subset μ ν hT K₂ hbot₂
      (fun x _ ↦ measure_eq_top_iff_of_measureLatticeKLDiv_ne_top hb_ne x.2)
  have hdisjAB : Disjoint A B := hdisj.mono hAS hBT
  have hAB_sub : A ∪ B ⊆ S ∪ T := Set.union_subset_union hAS hBT
  have hμAB : μST (A ∪ B) ≠ ⊤ := by
    rw [Measure.restrict_apply' (hS.union hT), Set.inter_eq_left.mpr hAB_sub,
      measure_union hdisjAB hB]; exact ENNReal.add_ne_top.mpr ⟨hμA, hμB⟩
  have hνAB : νST (A ∪ B) ≠ ⊤ := by
    rw [Measure.restrict_apply' (hS.union hT), Set.inter_eq_left.mpr hAB_sub,
      measure_union hdisjAB hB]; exact ENNReal.add_ne_top.mpr ⟨hνA, hνB⟩
  refine (add_le_add h1 h2).trans ?_
  rw [← klDiv_restrict_union_disjoint μ ν hA hB hdisjAB hμA hνA hμB hνB,
    ← Measure.restrict_restrict_of_subset hAB_sub (μ := μ),
    ← Measure.restrict_restrict_of_subset hAB_sub (μ := ν)]
  exact klDiv_restrict_le_measureLatticeKLDiv μST νST (hA.union hB) hμAB hνAB

private lemma finset_sum_tsum_comm {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' k, f i k = ∑' k, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, ih, tsum_add]

/-- **Countable partition additivity for `measureLatticeKLDiv`**: for any measurable countable
partition `(E k)` of `Set.univ`,
`measureLatticeKLDiv μ ν = ∑' k, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k))`. -/
theorem measureLatticeKLDiv_eq_tsum_restrict {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (E : ℕ → Set Ω) (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    measureLatticeKLDiv μ ν =
      ∑' k, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k)) := by
  classical
  have h_sum_apply : ∀ (ρ : Measure Ω) {A : Set Ω} (hA : MeasurableSet A),
      ρ A = ∑' k, (ρ.restrict (E k)) A := fun ρ {A} hA ↦ by
    have hdisj : Pairwise (Disjoint on fun k ↦ A ∩ E k) := fun i j hij ↦
      (hEd hij).mono Set.inter_subset_right Set.inter_subset_right
    have hunion : (⋃ k, A ∩ E k) = A := by rw [← Set.inter_iUnion, hEu, Set.inter_univ]
    calc ρ A = ρ (⋃ k, A ∩ E k) := by rw [hunion]
      _ = ∑' k, ρ (A ∩ E k) := measure_iUnion hdisj fun k ↦ hA.inter (hEm k)
      _ = ∑' k, (ρ.restrict (E k)) A := tsum_congr fun k ↦ (Measure.restrict_apply' (hEm k)).symm
  refine le_antisymm ?_ ?_
  · by_cases hRHS : ∑' k, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k)) = ⊤
    · rw [hRHS]; exact le_top
    have htop_all : ∀ {A : Set Ω}, MeasurableSet A → (μ A = ⊤ ↔ ν A = ⊤) := fun {A} hA ↦ by
      have hle : ennrealScalarKLDiv (μ A) (ν A) ≤
          ∑' k, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k)) := by
        rw [h_sum_apply μ hA, h_sum_apply ν hA]
        exact (ennrealScalarKLDiv_tsum_le _ _).trans
          (tsum_le_tsum fun k ↦ ennrealScalarKLDiv_apply_le_measureLatticeKLDiv _ _ hA)
      rcases ennrealScalarKLDiv_ne_top_iff.mp (ne_top_of_le_ne_top hRHS hle) with h | ⟨h1, h2, _⟩
      · rw [h]
      · exact iff_of_false h1 h2
    rw [measureLatticeKLDiv_def]
    refine iSup₂_le fun K hfinK ↦ iSup_le fun hbotK ↦ ?_
    have hres := @finDistribLatticeKLDiv_restrict_ne_top {s : Set Ω // MeasurableSet s} _ _
      (fun s ↦ μ s.1) (fun s ↦ ν s.1) K _ hbotK (measure_isExtendedValuation μ)
      (fun x _ ↦ htop_all x.2)
    dsimp only at hres ⊢; rw [← hres]
    let K_fin := neTopSublattice (fun s : {s : Set Ω // MeasurableSet s} ↦ μ s.1)
      (measure_isExtendedValuation μ).monotone (measure_isExtendedValuation μ).subadditive K
    have _ : Finite K_fin := neTopSublattice_finite _ _ _ K
    let _ : Fintype K_fin := Fintype.ofFinite K_fin
    have hbot_fin : ⊥ ∈ K_fin :=
      ⟨hbotK, by change μ (⊥ : {s : Set Ω // MeasurableSet s}).1 ≠ ⊤; simp⟩
    let instBotFin : OrderBot K_fin := { bot := ⟨⊥, hbot_fin⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    let D : {j : K_fin // SupIrred j} → Set Ω := fun j ↦
      j.1.1.1 \ (@irredLowerCover K_fin _ instBotFin _ j.1).1.1
    have hD_meas : ∀ j, MeasurableSet (D j) := fun j ↦
      j.1.1.2.diff (@irredLowerCover K_fin _ instBotFin _ j.1).1.2
    have hinc_eq : ∀ (ρ : Measure Ω), (∀ x ∈ K_fin, ρ x.1 ≠ ⊤) →
        ∀ j : {j : K_fin // SupIrred j},
          @irredIncrement K_fin _ instBotFin _ (fun x : K_fin ↦ ρ x.1.1) j.1 = ρ (D j) :=
      fun ρ hfin j ↦ by
        rw [irredIncrement_def]
        exact (measure_sdiff (@irredLowerCover_covBy K_fin _ instBotFin _ j.1 j.2).le
          (@irredLowerCover K_fin _ instBotFin _ j.1).1.2.nullMeasurableSet
          (hfin _ (@irredLowerCover K_fin _ instBotFin _ j.1).2)).symm
    have hμ_fin : ∀ x ∈ K_fin, μ x.1 ≠ ⊤ := fun _ hx ↦ hx.2
    have hν_fin : ∀ x ∈ K_fin, ν x.1 ≠ ⊤ := fun x hx hνx ↦ hx.2 ((htop_all x.2).mpr hνx)
    have h_res_fin : ∀ (ρ : Measure Ω), (∀ x ∈ K_fin, ρ x.1 ≠ ⊤) →
        ∀ k, ∀ x ∈ K_fin, (ρ.restrict (E k)) x.1 ≠ ⊤ := fun ρ hfin k x hx ↦
      ne_top_of_le_ne_top (hfin x hx) (Measure.restrict_le_self x.1)
    rw [finDistribLatticeKLDiv_def]
    calc ∑ j : {j : K_fin // SupIrred j},
            ennrealScalarKLDiv
              (@irredIncrement K_fin _ instBotFin _ (fun x : K_fin ↦ μ x.1.1) j.1)
              (@irredIncrement K_fin _ instBotFin _ (fun x : K_fin ↦ ν x.1.1) j.1)
        = ∑ j : {j : K_fin // SupIrred j}, ennrealScalarKLDiv (μ (D j)) (ν (D j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hinc_eq μ hμ_fin j, hinc_eq ν hν_fin j]
      _ = ∑ j : {j : K_fin // SupIrred j},
            ennrealScalarKLDiv (∑' k, (μ.restrict (E k)) (D j))
              (∑' k, (ν.restrict (E k)) (D j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [h_sum_apply μ (hD_meas j),
            h_sum_apply ν (hD_meas j)]
      _ ≤ ∑ j : {j : K_fin // SupIrred j}, ∑' k,
            ennrealScalarKLDiv ((μ.restrict (E k)) (D j)) ((ν.restrict (E k)) (D j)) :=
          Finset.sum_le_sum fun j _ ↦ ennrealScalarKLDiv_tsum_le _ _
      _ = ∑' k, ∑ j : {j : K_fin // SupIrred j},
            ennrealScalarKLDiv ((μ.restrict (E k)) (D j)) ((ν.restrict (E k)) (D j)) :=
          finset_sum_tsum_comm Finset.univ _
      _ = ∑' k, @finDistribLatticeKLDiv K_fin _ instBotFin _
            (fun x : K_fin ↦ (μ.restrict (E k)) x.1.1)
            (fun x : K_fin ↦ (ν.restrict (E k)) x.1.1) := tsum_congr fun k ↦ by
          rw [finDistribLatticeKLDiv_def]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hinc_eq (μ.restrict (E k)) (h_res_fin μ hμ_fin k) j,
              hinc_eq (ν.restrict (E k)) (h_res_fin ν hν_fin k) j]
      _ ≤ ∑' k, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k)) := tsum_le_tsum fun k ↦ by
          rw [measureLatticeKLDiv_def]
          exact le_iSup_of_le K_fin (le_iSup_of_le ‹Finite K_fin› (le_iSup_of_le hbot_fin le_rfl))
  · have hrange : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, measureLatticeKLDiv (μ.restrict (E k)) (ν.restrict (E k)) ≤
          measureLatticeKLDiv (μ.restrict (⋃ k ∈ Finset.range N, E k))
            (ν.restrict (⋃ k ∈ Finset.range N, E k)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have hunion : (⋃ k ∈ Finset.range (N + 1), E k) =
            (⋃ k ∈ Finset.range N, E k) ∪ E N := by
          rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
        rw [Finset.sum_range_succ, hunion]
        have hdisj : Disjoint (⋃ k ∈ Finset.range N, E k) (E N) :=
          Set.disjoint_iUnion_left.mpr fun k ↦ Set.disjoint_iUnion_left.mpr fun hk ↦
            hEd (Finset.mem_range.mp hk).ne
        refine (add_le_add ih le_rfl).trans ?_
        exact measureLatticeKLDiv_restrict_add_le_union μ ν
          (Finset.measurableSet_biUnion (Finset.range N) fun k _ ↦ hEm k) (hEm N) hdisj
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ (hrange N).trans ?_
    exact measureLatticeKLDiv_restrict_le μ ν (Finset.measurableSet_biUnion _ fun k _ ↦ hEm k)

/-- **Binary complement additivity for `measureLatticeKLDiv`**: for any measurable set `S`,
`measureLatticeKLDiv μ ν =
  measureLatticeKLDiv (μ.restrict S) (ν.restrict S) +
    measureLatticeKLDiv (μ.restrict Sᶜ) (ν.restrict Sᶜ)`. -/
theorem measureLatticeKLDiv_restrict_add_compl {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) :
    measureLatticeKLDiv μ ν =
      measureLatticeKLDiv (μ.restrict S) (ν.restrict S) +
        measureLatticeKLDiv (μ.restrict Sᶜ) (ν.restrict Sᶜ) := by
  let E : ℕ → Set Ω := fun k ↦ if k = 0 then S else if k = 1 then Sᶜ else ∅
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦ by
    dsimp [E]; split_ifs <;> [exact hS; exact hS.compl; exact MeasurableSet.empty]
  have hEd : Pairwise (Disjoint on E) := fun i j hij ↦ by
    dsimp [Function.onFun, E]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp_all [disjoint_compl_right, disjoint_compl_left]
  have hEu : (⋃ k, E k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ S <;> [exact ⟨0, by simp [E, hx]⟩; exact ⟨1, by simp [E, hx]⟩]
  rw [measureLatticeKLDiv_eq_tsum_restrict μ ν E hEm hEd hEu,
    tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by
      have hk0 : k ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hk.1
      have hk1 : k ≠ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hk.2
      simp [E, hk0, hk1, measureLatticeKLDiv_eq_zero_iff])]
  simp [E]

/-- If `μ` and `ν` agree on the complement `Sᶜ` of a measurable set `S`, then
`measureLatticeKLDiv μ ν = measureLatticeKLDiv (μ.restrict S) (ν.restrict S)`. -/
theorem measureLatticeKLDiv_eq_restrict_of_compl_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S)
    (hc : μ.restrict Sᶜ = ν.restrict Sᶜ) :
    measureLatticeKLDiv μ ν = measureLatticeKLDiv (μ.restrict S) (ν.restrict S) := by
  rw [measureLatticeKLDiv_restrict_add_compl μ ν hS, hc,
    measureLatticeKLDiv_eq_zero_iff.mpr rfl, add_zero]

end ScalarTsumAndMeasureAdditivity

section DataProcessingAndTrim

/-- Monotonicity of `SigmaFinite` under trimming: if `m₁ ≤ m₂ ≤ m₀` and `μ.trim (hm₁₂.trans hm₂)`
is `SigmaFinite`, then `μ.trim hm₂` is `SigmaFinite`. -/
theorem sigmaFinite_trim_of_le {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (μ : @Measure Ω m₀)
    [h : @SigmaFinite Ω m₁ (μ.trim (hm₁₂.trans hm₂))] :
    @SigmaFinite Ω m₂ (μ.trim hm₂) :=
  @sigmaFiniteTrim_mono Ω m₂ m₁ m₀ μ hm₂ hm₁₂ h

/-- **Data processing inequality for `measureLatticeKLDiv` (self form)**: for any sub-σ-algebra
`m ≤ m₀` and arbitrary measures `μ, ν` on `(Ω, m₀)`,
`measureLatticeKLDiv (μ.trim hm) (ν.trim hm) ≤ measureLatticeKLDiv μ ν`. -/
theorem measureLatticeKLDiv_trim_le_self {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ ν : @Measure Ω m₀) :
    @measureLatticeKLDiv Ω m (μ.trim hm) (ν.trim hm) ≤ @measureLatticeKLDiv Ω m₀ μ ν := by
  let Lm := {s : Set Ω // @MeasurableSet Ω m s}; let L0 := {s : Set Ω // @MeasurableSet Ω m₀ s}
  rw [@measureLatticeKLDiv_def Ω m (μ.trim hm) (ν.trim hm), @measureLatticeKLDiv_def Ω m₀ μ ν]
  refine iSup₂_le fun K hfinK ↦ iSup_le fun hbotK ↦ ?_
  let ι : Lm → L0 := fun s ↦ ⟨s.1, hm s.1 s.2⟩
  let K' : Sublattice L0 :=
    { carrier := {s : L0 | ∃ x ∈ K, s = ι x}
      supClosed' := by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x ⊔ y, K.supClosed hx hy, rfl⟩
      infClosed' := by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x ⊓ y, K.infClosed hx hy, rfl⟩ }
  have hK'_fin : Finite K' := by
    have _ : Finite K := hfinK
    exact ((Set.finite_range (fun x : K ↦ ι x.1)).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)).to_subtype
  have hbotK' : ⊥ ∈ K' := ⟨⊥, hbotK, rfl⟩
  let instBotK : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  let instBotK' : OrderBot K' := { bot := ⟨⊥, hbotK'⟩, bot_le := fun x ↦ bot_le (a := x.1) }
  have hex : ∀ x : K, ∃ y ∈ K, ι x.1 = ι y := fun x ↦ ⟨x.1, x.2, rfl⟩
  let e : K ≃o K' :=
    { toFun := fun x ↦ ⟨ι x.1, hex x⟩, invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩,
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val
        (hex x).choose_spec.2).symm),
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2.symm, map_rel_iff' := Iff.rfl }
  have hcongr := @finDistribLatticeKLDiv_congr_orderIso K K' _ instBotK hfinK _ instBotK' hK'_fin e
    (fun x : K' ↦ μ x.1.1) (fun x : K' ↦ ν x.1.1)
  have htrim_eq :
      @finDistribLatticeKLDiv K _ instBotK hfinK
        (fun x : K ↦ (μ.trim hm) x.1.1) (fun x : K ↦ (ν.trim hm) x.1.1) =
      @finDistribLatticeKLDiv K _ instBotK hfinK (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) := by
    congr 1 <;> ext x <;> exact trim_measurableSet_eq hm x.1.2
  change @finDistribLatticeKLDiv K _ instBotK hfinK
      (fun x : K ↦ (μ.trim hm) x.1.1) (fun x : K ↦ (ν.trim hm) x.1.1) ≤ _
  rw [htrim_eq]
  change @finDistribLatticeKLDiv K _ instBotK hfinK
      (fun x : K ↦ μ (e x).1.1) (fun x : K ↦ ν (e x).1.1) ≤ _
  rw [hcongr]
  exact le_iSup_of_le K' (le_iSup_of_le hK'_fin (le_iSup_of_le hbotK' le_rfl))

/-- **Data processing inequality for `measureLatticeKLDiv`**: for nested sub-σ-algebras
`m₁ ≤ m₂ ≤ m₀` and arbitrary measures `μ, ν` on `(Ω, m₀)`,
`measureLatticeKLDiv (μ.trim (hm₁₂.trans hm₂)) (ν.trim (hm₁₂.trans hm₂)) ≤
  measureLatticeKLDiv (μ.trim hm₂) (ν.trim hm₂)`. -/
theorem measureLatticeKLDiv_trim_le {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (μ ν : @Measure Ω m₀) :
    @measureLatticeKLDiv Ω m₁ (μ.trim (hm₁₂.trans hm₂)) (ν.trim (hm₁₂.trans hm₂)) ≤
      @measureLatticeKLDiv Ω m₂ (μ.trim hm₂) (ν.trim hm₂) := by
  rw [← trim_trim (μ := μ) (hm₁₂ := hm₁₂) (hm₂ := hm₂),
    ← trim_trim (μ := ν) (hm₁₂ := hm₁₂) (hm₂ := hm₂)]
  exact measureLatticeKLDiv_trim_le_self hm₁₂ (μ.trim hm₂) (ν.trim hm₂)

end DataProcessingAndTrim

section AbstractMeasureExtension

private lemma ennreal_tsub_add_eq_of_add_eq {a b c d : ℝ≥0∞}
    (hab : a ≤ b) (hac : a ≤ c) (hcd : c ≤ d) (heq : c + b = a + d) :
    (b - a) + c = d := by
  by_cases hc : c = ⊤
  · rw [hc, add_top]; exact (top_le_iff.mp (hc ▸ hcd)).symm
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc hac
    refine (ENNReal.add_right_inj ha).mp ?_
    calc a + ((b - a) + c) = (a + (b - a)) + c := (add_assoc _ _ _).symm
      _ = c + b := by rw [add_tsub_cancel_of_le hab, add_comm]
      _ = a + d := heq

private lemma sum_irredIncrement_filter_le_eq {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] [Fintype {j : L // SupIrred j}] [DecidableRel (· ≤ · : L → L → Prop)]
    {ρ : L → ℝ≥0∞} (hρ : IsExtendedValuation ρ) (x : L) :
    (Finset.univ.filter fun j : {j : L // SupIrred j} ↦ j.1 ≤ x).sum
      (fun j ↦ irredIncrement ρ j.1) = ρ x := by
  classical
  let J := {j : L // SupIrred j}
  have hmain : ∀ (n : ℕ) (z : L),
      (Finset.univ.filter fun j : J ↦ j.1 ≤ z).card = n →
      (Finset.univ.filter fun j : J ↦ j.1 ≤ z).sum (fun j ↦ irredIncrement ρ j.1) = ρ z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hS_empty : (Finset.univ.filter fun j : J ↦ j.1 ≤ z) = ∅ := Finset.card_eq_zero.mp hz
      have hz_bot : z = ⊥ := le_antisymm (le_iff_forall_supIrred.mpr fun j hj hjz ↦ by
        have hmem : (⟨j, hj⟩ : J) ∈ Finset.univ.filter (fun i : J ↦ i.1 ≤ z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩
        rw [hS_empty] at hmem; exact False.elim (Finset.notMem_empty _ hmem)) bot_le
      rw [hS_empty, Finset.sum_empty, hz_bot, hρ.bot_eq_zero]
    | succ k ih =>
      intro z hz
      let S : Finset J := Finset.univ.filter fun j : J ↦ j.1 ≤ z
      have hS_card : S.card = k + 1 := hz
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_maximal hS_ne
      have hj₀z : j₀.1 ≤ z := (Finset.mem_filter.mp hj₀S).2
      let y : L := (S.erase j₀).sup Subtype.val
      have hy_le_z : y ≤ z := Finset.sup_le fun j hj ↦
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      have hsup_le : ∀ (j : L) (T : Finset J), SupIrred j → j ≤ T.sup Subtype.val →
          ∃ a ∈ T, j ≤ a.1 := by
        intro j T hj
        induction T using Finset.induction_on with
        | empty =>
          intro hbot
          exact absurd (le_antisymm hbot bot_le) (not_isMin_iff_ne_bot.mp hj.1)
        | @insert a T' _ ihT =>
          rw [Finset.sup_insert]
          intro hle
          rcases (supIrred_iff_ne_bot_and_le_sup_or.mp hj).2 a.1 (T'.sup Subtype.val) hle with
            h1 | h2
          · exact ⟨a, Finset.mem_insert_self a T', h1⟩
          · obtain ⟨b, hbT', hjb⟩ := ihT h2
            exact ⟨b, Finset.mem_insert_of_mem hbT', hjb⟩
      have hS'_eq : (Finset.univ.filter fun j : J ↦ j.1 ≤ y) = S.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
        refine ⟨fun hjy ↦ ⟨fun heq ↦ ?_, hjy.trans hy_le_z⟩,
          fun ⟨hne, hjz⟩ ↦ Finset.le_sup (f := Subtype.val)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩⟩)⟩
        rw [heq] at hjy
        obtain ⟨a, ha, hja⟩ := hsup_le j₀.1 (S.erase j₀) j₀.2 hjy
        exact Finset.ne_of_mem_erase ha
          (le_antisymm (hj₀_max (Finset.mem_of_mem_erase ha) hja) hja)
      have hcard' : (Finset.univ.filter fun j : J ↦ j.1 ≤ y).card = k := by
        rw [hS'_eq, Finset.card_erase_of_mem hj₀S, hS_card]; omega
      have hsup_eq : y ⊔ j₀.1 = z := by
        refine le_antisymm (sup_le hy_le_z hj₀z) (le_iff_forall_supIrred.mpr fun j hj hjz ↦ ?_)
        by_cases heq : (⟨j, hj⟩ : J) = j₀
        · exact le_sup_of_le_right (congrArg Subtype.val heq ▸ le_rfl)
        · exact le_sup_of_le_left (Finset.le_sup (f := Subtype.val) (b := (⟨j, hj⟩ : J))
            (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩⟩))
      have hinf_eq : y ⊓ j₀.1 = irredLowerCover j₀.1 := by
        refine le_antisymm ?_ (le_inf (le_iff_forall_supIrred.mpr fun j hj hjcov ↦ ?_)
          (irredLowerCover_covBy j₀.2).le)
        · have hlt : y ⊓ j₀.1 < j₀.1 := lt_of_le_of_ne inf_le_right fun heq ↦ by
            have hj₀y : j₀.1 ≤ y := heq.symm.trans_le inf_le_left
            have hmem : j₀ ∈ S.erase j₀ :=
              hS'_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀y⟩
            exact Finset.notMem_erase j₀ S hmem
          rw [irredLowerCover_eq_uniqueCover j₀.2, ← j₀.2.lt_iff_le_uniqueCover]
          exact hlt
        · have hj_lt : j < j₀.1 := hjcov.trans_lt (irredLowerCover_covBy j₀.2).lt
          exact Finset.le_sup (f := Subtype.val) (b := (⟨j, hj⟩ : J)) (Finset.mem_erase.mpr
            ⟨fun heq ↦ hj_lt.ne (congrArg Subtype.val heq),
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt.le.trans hj₀z⟩⟩)
      have hsum_eq : S.sum (fun j ↦ irredIncrement ρ j.1) = irredIncrement ρ j₀.1 + ρ y := by
        rw [← Finset.insert_erase hj₀S, Finset.sum_insert (Finset.notMem_erase j₀ S),
          ← hS'_eq, ih y hcard']
      have hmod : ρ y + ρ j₀.1 = ρ (irredLowerCover j₀.1) + ρ z := by
        rw [← hinf_eq, ← hsup_eq]; exact hρ.modular y j₀.1
      rw [hsum_eq, irredIncrement_def]
      exact ennreal_tsub_add_eq_of_add_eq
        (hρ.monotone (irredLowerCover_covBy j₀.2).le)
        (hρ.monotone (hinf_eq ▸ inf_le_left))
        (hρ.monotone hy_le_z) hmod
  exact hmain (Finset.univ.filter fun j : J ↦ j.1 ≤ x).card x rfl

private lemma klDiv_trim_eq_of_eq {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (heq : m₁ = m₂) (hm : m₁ ≤ m₂) (μ ν : @Measure α m₂) :
    @klDiv α m₁ (μ.trim hm) (ν.trim hm) = @klDiv α m₂ μ ν := by
  subst heq
  simp [trim_eq_self]

/-- **Corollary 8 (unrestricted abstract finite distributive lattice)** (`RadonArXiv.tex`
lines 405–407): any pair of $[0, \infty]$-valued extended valuations $\mu, \nu$ on a finite
distributive lattice $L$ with bottom (without assuming finiteness $\mu(x) \ne \top$ or
$\nu(x) \ne \top$) extends to measures $\mu_{\mathrm{ext}}, \nu_{\mathrm{ext}}$ on the
$\sigma$-algebra on the join-irreducibles $J(L)$ generated by the principal ideals
$\{j \in J(L) \mid j \le x\}$, so that $D(\mu \Vert \nu)$ coincides with
`measureLatticeKLDiv μ_ext ν_ext`. -/
theorem exists_measure_extension_finDistribLatticeKLDiv_eq_measureLatticeKLDiv
    {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    {μ ν : L → ℝ≥0∞} (hμ : IsExtendedValuation μ) (hν : IsExtendedValuation ν) :
    let J := {j : L // SupIrred j}
    let mL : MeasurableSpace J :=
      MeasurableSpace.generateFrom (Set.range fun x : L ↦ {j : J | j.1 ≤ x})
    ∃ μ_ext ν_ext : @Measure J mL,
      (∀ x : L, μ_ext {j : J | j.1 ≤ x} = μ x) ∧
      (∀ x : L, ν_ext {j : J | j.1 ≤ x} = ν x) ∧
      finDistribLatticeKLDiv μ ν = @measureLatticeKLDiv J mL μ_ext ν_ext := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let J := {j : L // SupIrred j}
  let mL : MeasurableSpace J :=
    MeasurableSpace.generateFrom (Set.range fun x : L ↦ {j : J | j.1 ≤ x})
  let _ : MeasurableSpace J := mL
  have hsing : ∀ j : J, MeasurableSet ({j} : Set J) := fun j ↦ by
    have hset : ({j} : Set J) =
        {i : J | i.1 ≤ j.1} \ {i : J | i.1 ≤ irredLowerCover j.1} := by
      ext i
      simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        irredLowerCover_eq_uniqueCover j.2, ← j.2.lt_iff_le_uniqueCover]
      refine ⟨fun h ↦ h ▸ ⟨le_rfl, lt_irrefl _⟩, fun ⟨hle, hnlt⟩ ↦ ?_⟩
      by_contra hne
      exact hnlt (lt_of_le_of_ne hle fun hval ↦ hne (Subtype.ext hval))
    rw [hset]
    exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨j.1, rfl⟩)).diff
      (MeasurableSpace.measurableSet_generateFrom
        (Set.mem_range.mpr ⟨irredLowerCover j.1, rfl⟩))
  let _ : MeasurableSingletonClass J := ⟨hsing⟩
  have hmL_top : mL = ⊤ := eq_top_iff.mpr fun s _ ↦ s.toFinite.measurableSet
  let mkExt : (L → ℝ≥0∞) → Measure J := fun ρ ↦
    Measure.sum (fun j : J ↦ irredIncrement ρ j.1 • Measure.dirac j)
  have hmk_set : ∀ (ρ : L → ℝ≥0∞) (s : Set J),
      mkExt ρ s = ∑ j ∈ Finset.univ.filter (· ∈ s), irredIncrement ρ j.1 := fun ρ s ↦ by
    rw [Measure.sum_apply _ s.toFinite.measurableSet, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  have hmk_sing : ∀ (ρ : L → ℝ≥0∞) (j : J), mkExt ρ {j} = irredIncrement ρ j.1 := fun ρ j ↦ by
    rw [Measure.sum_apply _ (hsing j), tsum_fintype]
    simp [smul_apply, Pi.single_apply]
  have hmk_eval : ∀ {ρ : L → ℝ≥0∞}, IsExtendedValuation ρ →
      ∀ x : L, mkExt ρ {j : J | j.1 ≤ x} = ρ x := fun hρ x ↦ by
    rw [hmk_set]
    exact sum_irredIncrement_filter_le_eq hρ x
  let μ_ext := mkExt μ
  let ν_ext := mkExt ν
  have hμ_ext : ∀ x : L, μ_ext {j : J | j.1 ≤ x} = μ x := hmk_eval hμ
  have hν_ext : ∀ x : L, ν_ext {j : J | j.1 ≤ x} = ν x := hmk_eval hν
  refine ⟨μ_ext, ν_ext, hμ_ext, hν_ext, le_antisymm ?_ ?_⟩
  · let S := {s : Set J // MeasurableSet s}
    let φ : L → S := fun x ↦
      ⟨{j : J | j.1 ≤ x}, MeasurableSpace.measurableSet_generateFrom (Set.mem_range.mpr ⟨x, rfl⟩)⟩
    have hφ_le : ∀ {x y : L}, φ x ≤ φ y ↔ x ≤ y := fun {x y} ↦ by
      change {j : J | j.1 ≤ x} ⊆ {j : J | j.1 ≤ y} ↔ x ≤ y
      exact ⟨fun h ↦ le_iff_forall_supIrred.mpr fun j hj hjx ↦ h (a := (⟨j, hj⟩ : J)) hjx,
        fun hxy _ hjx ↦ hjx.trans hxy⟩
    have hφ_inj : Function.Injective φ := fun x y hxy ↦
      le_antisymm (hφ_le.mp hxy.le) (hφ_le.mp hxy.ge)
    have hφ_sup : ∀ x y : L, φ (x ⊔ y) = φ x ⊔ φ y := fun x y ↦ by
      apply Subtype.ext; ext j
      exact ⟨(supIrred_iff_ne_bot_and_le_sup_or.mp j.2).2 x y,
        fun h ↦ h.elim (fun h1 ↦ h1.trans le_sup_left) (fun h2 ↦ h2.trans le_sup_right)⟩
    have hφ_inf : ∀ x y : L, φ (x ⊓ y) = φ x ⊓ φ y := fun x y ↦ by
      apply Subtype.ext; ext j; exact le_inf_iff
    have hφ_bot : φ ⊥ = ⊥ := by
      apply Subtype.ext; ext j
      change j.1 ≤ ⊥ ↔ False
      simp [not_isMin_iff_ne_bot.mp j.2.1]
    let K : Sublattice S :=
      { carrier := Set.range φ
        supClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, hφ_sup x y⟩
        infClosed' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, hφ_inf x y⟩ }
    have hbotK : ⊥ ∈ K := ⟨⊥, hφ_bot⟩
    let e : L ≃o K :=
      { toFun := fun x ↦ ⟨φ x, x, rfl⟩
        invFun := fun k ↦ k.2.choose
        left_inv := fun x ↦ hφ_inj (⟨x, rfl⟩ : ∃ y, φ y = φ x).choose_spec
        right_inv := fun k ↦ Subtype.ext k.2.choose_spec
        map_rel_iff' := fun {x y} ↦ hφ_le }
    have hfinK : Finite K := Finite.of_equiv L e.toEquiv
    let instBotK : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
    have hcongr : finDistribLatticeKLDiv μ ν =
        @finDistribLatticeKLDiv K _ instBotK hfinK
          (fun k : K ↦ μ_ext k.1.1) (fun k : K ↦ ν_ext k.1.1) := by
      rw [← @finDistribLatticeKLDiv_congr_orderIso L K _ _ _ _ instBotK hfinK e
        (fun k : K ↦ μ_ext k.1.1) (fun k : K ↦ ν_ext k.1.1)]
      congr 1
      · funext x; exact (hμ_ext x).symm
      · funext x; exact (hν_ext x).symm
    rw [hcongr, measureLatticeKLDiv_def]
    exact le_iSup_of_le K (le_iSup_of_le hfinK (le_iSup_of_le hbotK le_rfl))
  · by_cases hfin : finDistribLatticeKLDiv μ ν = ⊤
    · rw [hfin]; exact le_top
    have hkl_sing_ne : ∀ j : J, ennrealScalarKLDiv (μ_ext {j}) (ν_ext {j}) ≠ ⊤ := fun j ↦ by
      refine ne_top_of_le_ne_top hfin ?_
      rw [hmk_sing μ j, hmk_sing ν j, finDistribLatticeKLDiv_def]
      exact Finset.single_le_sum
        (f := fun k : J ↦ ennrealScalarKLDiv (irredIncrement μ k.1) (irredIncrement ν k.1))
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    have htop_sing : ∀ j : J, μ_ext {j} = ⊤ ↔ ν_ext {j} = ⊤ := fun j ↦ by
      rcases ennrealScalarKLDiv_ne_top_iff.mp (hkl_sing_ne j) with h | ⟨h1, h2, _⟩
      · rw [h]
      · exact iff_of_false h1 h2
    have hν0_sing : ∀ j : J, ν_ext {j} = 0 → μ_ext {j} = 0 := fun j hj0 ↦ by
      rcases ennrealScalarKLDiv_ne_top_iff.mp (hkl_sing_ne j) with h | ⟨_, _, hb0⟩
      · exact h.trans hj0
      · exact absurd hj0 hb0
    have htop_set : ∀ s : Set J, μ_ext s = ⊤ ↔ ν_ext s = ⊤ := fun s ↦ by
      rw [hmk_set μ s, hmk_set ν s, ENNReal.sum_eq_top, ENNReal.sum_eq_top]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
      rw [← hmk_sing μ j, ← hmk_sing ν j]; exact htop_sing j
    rw [measureLatticeKLDiv_def]
    refine iSup₂_le fun K _ ↦ iSup_le fun hbotK ↦ ?_
    obtain ⟨S', hS', _, hμS', hνS', hle_kl⟩ := finDistribLatticeKLDiv_restrict_le_klDiv_subset
      μ_ext ν_ext MeasurableSet.univ K hbotK (fun x _ ↦ by
        simp_rw [Measure.restrict_univ]; exact htop_set x.1)
    have hle_K :
        (let _ : OrderBot K := { bot := ⟨⊥, hbotK⟩, bot_le := fun x ↦ bot_le (a := x.1) }
         finDistribLatticeKLDiv (fun x : K ↦ μ_ext x.1.1) (fun x : K ↦ ν_ext x.1.1)) ≤
          klDiv (μ_ext.restrict S') (ν_ext.restrict S') := by
      simpa only [Measure.restrict_univ] using hle_kl
    refine hle_K.trans ?_
    let μS := μ_ext.restrict S'
    let νS := ν_ext.restrict S'
    have _ : IsFiniteMeasure μS :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμS'⟩
    have _ : IsFiniteMeasure νS :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνS'⟩
    let E : J → Set J := fun j ↦ {j}
    have hEm : ∀ j : J, MeasurableSet (E j) := fun j ↦ hsing j
    have hEd : Pairwise (Disjoint on E) := fun i j hij ↦ Set.disjoint_singleton.mpr hij
    have hEu : (⋃ j : J, E j) = Set.univ := by ext j; simp [E]
    let mE : MeasurableSpace J := MeasurableSpace.generateFrom (Set.range E)
    have hmE_eq : mE = mL := by
      refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
      · rintro _ ⟨j, rfl⟩; exact hsing j
      · rw [hmL_top]; intro s _
        let _ : MeasurableSpace J := mE
        let _ : MeasurableSingletonClass J :=
          ⟨fun j ↦ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩⟩
        exact s.toFinite.measurableSet
    have hmE_le : mE ≤ mL := le_of_eq hmE_eq
    have hac_E : ∀ j : J, νS (E j) = 0 → μS (E j) = 0 := fun j hj0 ↦ by
      dsimp only [μS, νS, E] at hj0 ⊢
      rw [Measure.restrict_apply' hS'] at hj0 ⊢
      by_cases hjS : j ∈ S'
      · have hij : ({j} : Set J) ∩ S' = {j} :=
          Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hjS)
        rw [hij] at hj0 ⊢; exact hν0_sing j hj0
      · have hij : ({j} : Set J) ∩ S' = ∅ := by ext z; simp [hjS]
        rw [hij, measure_empty]
    rw [← klDiv_trim_eq_of_eq hmE_eq hmE_le μS νS,
      @klDiv_trim_generateFrom_partition_eq_sum_klFun J mL _ _ E hEm hEd hEu hmE_le μS νS _ _
        hac_E,
      finDistribLatticeKLDiv_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hmk_sing μ j, ← hmk_sing ν j]
    by_cases hjS : j ∈ S'
    · have hij : E j ∩ S' = {j} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hjS)
      have hμ_eq : μS (E j) = μ_ext {j} := by
        dsimp only [μS]; rw [Measure.restrict_apply' hS', hij]
      have hν_eq : νS (E j) = ν_ext {j} := by
        dsimp only [νS]; rw [Measure.restrict_apply' hS', hij]
      have hμj_ne : μ_ext {j} ≠ ⊤ :=
        ne_top_of_le_ne_top hμS' (measure_mono (Set.singleton_subset_iff.mpr hjS))
      have hνj_ne : ν_ext {j} ≠ ⊤ :=
        ne_top_of_le_ne_top hνS' (measure_mono (Set.singleton_subset_iff.mpr hjS))
      by_cases hν0 : ν_ext {j} = 0
      · simp [hν_eq, hν0]
      · rw [hν_eq, ennrealScalarKLDiv_of_ne_top hμj_ne hνj_ne hν0,
          mul_comm (ν_ext {j}).toReal,
          ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hνj_ne]
        simp only [Measure.real, hμ_eq, hν_eq]
        rfl
    · have hν_eq : νS (E j) = 0 := by
        dsimp only [νS, E]
        have hij : ({j} : Set J) ∩ S' = ∅ := by ext z; simp [hjS]
        rw [Measure.restrict_apply' hS', hij, measure_empty]
      rw [hν_eq, mul_zero]; exact bot_le

/-- **Discrepancy with `InformationTheory.klDiv` for infinite valuations**: on `Bool × Bool`,
extending $[0, \infty]$-valued valuations attaining $\infty$ yields finite lattice divergence
`finDistribLatticeKLDiv μ ν = ennrealScalarKLDiv 1 2` (`∈ (0, ∞)`), which disagrees with Mathlib's
`InformationTheory.klDiv` for every measure extension (`0` or `∞`), whereas `measureLatticeKLDiv`
coincides via `exists_measure_extension_finDistribLatticeKLDiv_eq_measureLatticeKLDiv`. -/
theorem exists_boolProd_finDistribLatticeKLDiv_ne_klDiv_of_top :
    let L := Bool × Bool
    let J := {j : L // SupIrred j}
    let mL : MeasurableSpace J :=
      MeasurableSpace.generateFrom (Set.range fun x : L ↦ {j : J | j.1 ≤ x})
    ∃ (μ ν : L → ℝ≥0∞), IsExtendedValuation μ ∧ IsExtendedValuation ν ∧
      ∃ μ_ext ν_ext : @Measure J mL,
        (∀ x : L, μ_ext {j : J | j.1 ≤ x} = μ x) ∧
        (∀ x : L, ν_ext {j : J | j.1 ≤ x} = ν x) ∧
        finDistribLatticeKLDiv μ ν = @measureLatticeKLDiv J mL μ_ext ν_ext ∧
        ∀ μ' ν' : @Measure J mL,
          (∀ x : L, μ' {j : J | j.1 ≤ x} = μ x) →
          (∀ x : L, ν' {j : J | j.1 ≤ x} = ν x) →
          finDistribLatticeKLDiv μ ν ≠ @klDiv J mL μ' ν' := by
  classical
  let L := Bool × Bool
  let J := {j : L // SupIrred j}
  let mL : MeasurableSpace J :=
    MeasurableSpace.generateFrom (Set.range fun x : L ↦ {j : J | j.1 ≤ x})
  let _ : MeasurableSpace J := mL
  let μ : Bool × Bool → ℝ≥0∞ := fun p ↦ if p.1 then ⊤ else if p.2 then 1 else 0
  let ν : Bool × Bool → ℝ≥0∞ := fun p ↦ if p.1 then ⊤ else if p.2 then 2 else 0
  have hval : ∀ c : ℝ≥0∞,
      IsExtendedValuation (fun p : Bool × Bool ↦ if p.1 then ⊤ else if p.2 then c else 0) :=
    fun c ↦ ⟨by simp, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
      cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
        first | exact absurd h (by decide) | simp,
      fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp⟩
  have hμ : IsExtendedValuation μ := hval 1
  have hν : IsExtendedValuation ν := hval 2
  obtain ⟨μ_ext, ν_ext, hμ_ext, hν_ext, hmeas⟩ :=
    exists_measure_extension_finDistribLatticeKLDiv_eq_measureLatticeKLDiv hμ hν
  refine ⟨μ, ν, hμ, hν, μ_ext, ν_ext, hμ_ext, hν_ext, hmeas, fun μ' ν' hμ' hν' heq ↦ ?_⟩
  have hirr₁ : SupIrred ((true, false) : Bool × Bool) :=
    ⟨fun hm ↦ absurd (hm bot_le) (by decide),
     fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab ↦ by
       cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all⟩
  have hirr₂ : SupIrred ((false, true) : Bool × Bool) :=
    ⟨fun hm ↦ absurd (hm bot_le) (by decide),
     fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab ↦ by
       cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all⟩
  let j₁ : J := ⟨(true, false), hirr₁⟩
  let j₂ : J := ⟨(false, true), hirr₂⟩
  have hj_cases : ∀ j : J, j = j₁ ∨ j = j₂ := by
    rintro ⟨⟨x, y⟩, hj⟩
    cases x <;> cases y
    · exact absurd isMin_bot hj.1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · rcases hj.2 (show ((true, false) : Bool × Bool) ⊔ (false, true) = (true, true) from rfl) with
        h | h <;> cases h
  have hj_ne : j₁ ≠ j₂ := fun h ↦ by
    have h1 := congrArg (fun j : J ↦ j.1.1) h
    simp [j₁, j₂] at h1
  have h12 : ¬ ((true, false) : Bool × Bool) ≤ (false, true) := by decide
  have h21 : ¬ ((false, true) : Bool × Bool) ≤ (true, false) := by decide
  have h1t : ((true, false) : Bool × Bool) ≤ (true, true) := by decide
  have h2t : ((false, true) : Bool × Bool) ≤ (true, true) := by decide
  have hset₁ : {j : J | j.1 ≤ (true, false)} = {j₁} := by
    ext j; rcases hj_cases j with rfl | rfl <;> simp [j₁, j₂, hj_ne.symm, h21]
  have hset₂ : {j : J | j.1 ≤ (false, true)} = {j₂} := by
    ext j; rcases hj_cases j with rfl | rfl <;> simp [j₁, j₂, hj_ne, h12]
  have hset_top : {j : J | j.1 ≤ (true, true)} = Set.univ := by
    ext j; rcases hj_cases j with rfl | rfl <;> simp [j₁, j₂, h1t, h2t]
  have hsing_meas : ∀ j : J, MeasurableSet ({j} : Set J) := fun j ↦ by
    rcases hj_cases j with rfl | rfl
    · rw [← hset₁]; exact MeasurableSpace.measurableSet_generateFrom ⟨(true, false), rfl⟩
    · rw [← hset₂]; exact MeasurableSpace.measurableSet_generateFrom ⟨(false, true), rfl⟩
  let _ : MeasurableSingletonClass J := ⟨hsing_meas⟩
  have hcov₁ : irredLowerCover j₁.1 = (false, false) :=
    (eq_irredLowerCover_of_covBy hirr₁ (d := ((false, false) : Bool × Bool))
      ⟨by rw [lt_iff_le_and_ne]; simp, fun ⟨x, y⟩ h1 h2 ↦ by
        rw [lt_iff_le_and_ne, Prod.le_def] at h1 h2
        cases x <;> cases y <;> simp_all⟩).symm
  have hcov₂ : irredLowerCover j₂.1 = (false, false) :=
    (eq_irredLowerCover_of_covBy hirr₂ (d := ((false, false) : Bool × Bool))
      ⟨by rw [lt_iff_le_and_ne]; simp, fun ⟨x, y⟩ h1 h2 ↦ by
        rw [lt_iff_le_and_ne, Prod.le_def] at h1 h2
        cases x <;> cases y <;> simp_all⟩).symm
  have hfin_eq : finDistribLatticeKLDiv μ ν = ennrealScalarKLDiv 1 2 := by
    have huniv : ∀ (_ : Fintype J), (Finset.univ : Finset J) = {j₁, j₂} := fun _ ↦ by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hj_cases j
    rw [finDistribLatticeKLDiv_def]
    dsimp only
    rw [huniv _, Finset.sum_pair hj_ne]
    simp only [irredIncrement_def, hcov₁, hcov₂]
    simp [μ, ν, j₂]
  have hne_top : @klDiv J mL μ' ν' ≠ ⊤ := by
    rw [← heq, hfin_eq, ennrealScalarKLDiv_ne_top_iff]
    exact Or.inr ⟨by simp, by simp, by simp⟩
  have hne_zero : ennrealScalarKLDiv 1 2 ≠ 0 := by
    intro h12
    rw [ennrealScalarKLDiv_eq_zero_iff] at h12
    exact absurd (congrArg ENNReal.toReal h12) (by norm_num)
  obtain ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp hne_top
  have hμ'_top : μ' Set.univ = ⊤ := by
    rw [← hset_top, hμ' (true, true)]; simp [μ]
  have hν'_top : ν' Set.univ = ⊤ := by
    rw [← hset_top, hν' (true, true)]; simp [ν]
  have hμ'j₁ : μ' {j₁} = ⊤ := by rw [← hset₁, hμ' (true, false)]; simp [μ]
  have hμ'j₂ : μ' {j₂} = 1 := by rw [← hset₂, hμ' (false, true)]; simp [μ]
  have hν'j₂ : ν' {j₂} = 2 := by rw [← hset₂, hν' (false, true)]; simp [ν]
  have hllr₁ : llr μ' ν' j₁ = 0 := by
    have hlt_top : ∫⁻ x, ‖llr μ' ν' x‖ₑ ∂μ' < ⊤ := h_int.2
    have hle : ‖llr μ' ν' j₁‖ₑ * μ' {j₁} ≤ ∫⁻ x, ‖llr μ' ν' x‖ₑ ∂μ' := calc
      ‖llr μ' ν' j₁‖ₑ * μ' {j₁}
          = ∫⁻ x, ‖llr μ' ν' x‖ₑ ∂(μ' {j₁} • Measure.dirac j₁) := by
            rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
      _ = ∫⁻ x in {j₁}, ‖llr μ' ν' x‖ₑ ∂μ' := by rw [Measure.restrict_singleton]
      _ ≤ ∫⁻ x, ‖llr μ' ν' x‖ₑ ∂μ' := setLIntegral_le_lintegral {j₁} _
    have hmul_ne : ‖llr μ' ν' j₁‖ₑ * ⊤ ≠ ⊤ := hμ'j₁ ▸ (hle.trans_lt hlt_top).ne
    by_contra hne0
    exact hmul_ne (ENNReal.mul_top (eNorm_ne_zero.mpr hne0))
  have hllr₂ : llr μ' ν' j₂ ≤ 0 := by
    change Real.log (μ'.rnDeriv ν' j₂).toReal ≤ 0
    have hle_with : ν'.withDensity (μ'.rnDeriv ν') ≤ μ' := by
      by_cases hdec : μ'.HaveLebesgueDecomposition ν'
      · conv_rhs => rw [Measure.haveLebesgueDecomposition_add μ' ν']
        exact Measure.le_iff.mpr fun s _ ↦ le_add_self
      · rw [Measure.rnDeriv_of_not_haveLebesgueDecomposition hdec, withDensity_zero]
        exact bot_le
    have hle_j₂ : (ν'.withDensity (μ'.rnDeriv ν')) {j₂} ≤ μ' {j₂} := hle_with {j₂}
    rw [withDensity_apply _ (hsing_meas j₂), Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, hμ'j₂, hν'j₂] at hle_j₂
    have htoReal_le : (μ'.rnDeriv ν' j₂).toReal ≤ 1 / 2 := by
      have h1 : (2 * (μ'.rnDeriv ν' j₂)).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) hle_j₂
      rw [ENNReal.toReal_mul] at h1
      norm_num at h1 ⊢
      linarith
    by_cases h0 : (μ'.rnDeriv ν' j₂).toReal = 0
    · simp [h0]
    · exact Real.log_nonpos ENNReal.toReal_nonneg (htoReal_le.trans (by norm_num))
  have h_nonpos : ∀ x : J, llr μ' ν' x ≤ 0 := fun x ↦ by
    rcases hj_cases x with rfl | rfl
    · exact hllr₁.le
    · exact hllr₂
  have hint_nonpos : ∫ x, llr μ' ν' x ∂μ' ≤ 0 := integral_nonpos h_nonpos
  have hkl_zero : @klDiv J mL μ' ν' = 0 := by
    rw [klDiv_of_ac_of_integrable h_ac h_int]
    simp only [Measure.real, hμ'_top, hν'_top, ENNReal.toReal_top, add_zero, sub_zero,
      ENNReal.ofReal_eq_zero]
    exact hint_nonpos
  rw [hfin_eq, hkl_zero] at heq
  exact hne_zero heq

end AbstractMeasureExtension

end Papers.arxiv_2601_09308

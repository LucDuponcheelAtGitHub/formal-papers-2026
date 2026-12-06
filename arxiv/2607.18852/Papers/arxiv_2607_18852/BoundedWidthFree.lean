module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.SubvarietyLattice
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.ZeroQuotientAndInterlacing
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import Papers.arxiv_2607_18852.FreeBrouwerianAndBounds
public import Papers.arxiv_2607_18852.BoundedHeightFree

/-!
# Free Algebras in Varieties of Bounded Width (`arXiv:2607.18852v1`)

Formalization of Section 8.2 (repaired `lem:bounded-width`, explicit counterexamples to the
unamended bounded-width lemma, and bounded-width free representation corollaries) of Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence)

private lemma structure_ext_local {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

/-! ### 4. Repaired `lem:bounded-width`, Counterexamples, and Bounded-Width Corollaries -/

section BoundedWidthFree

private lemma cmPosetBoundedWidth_iff_of_orderIso_withBot {M Q : Type w}
    [hilbertLanguage.Structure M] [PartialOrder Q] {G : UpperSet Q}
    (e : CmPoset hilbertLanguage M ≃o WithBot (G : Set Q)) {k : ℕ} (hk : 1 ≤ k) :
    cmPosetBoundedWidth M k ↔
      ∀ T : Finset Q, (T : Set Q) ⊆ (G : Set Q) → IsAntichain (· ≤ ·) (T : Set Q) →
        T.card ≤ k := by
  rw [cmPosetBoundedWidth_def]
  refine ⟨fun h T hTG hTa ↦ h T.card
      (fun i ↦ e.symm (WithBot.some ⟨(T.equivFin.symm i).1, hTG (T.equivFin.symm i).2⟩))
      (e.symm ⊥) (fun _ ↦ e.symm.monotone bot_le) fun i j hij hle ↦ ?_,
    fun h m f _ _ hpw ↦ ?_⟩
  · have hle' := e.symm.le_iff_le.mp hle; rw [WithBot.coe_le_coe, Subtype.mk_le_mk] at hle'
    exact hTa (T.equivFin.symm i).2 (T.equivFin.symm j).2
      (fun heq ↦ hij (T.equivFin.symm.injective (Subtype.ext heq))) hle'
  · by_cases hbot : ∃ i₀, e (f i₀) = ⊥
    · obtain ⟨i₀, hi₀⟩ := hbot
      have hsub : ∀ j : Fin m, j = i₀ := fun j ↦ by_contra fun hne ↦
        hpw (Ne.symm hne) (e.le_iff_le.mp (hi₀.symm ▸ (bot_le : ⊥ ≤ e (f j))))
      by_contra hm
      exact hpw (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ from by simp)
        (by rw [hsub ⟨0, by omega⟩, hsub ⟨1, by omega⟩])
    · push Not at hbot; choose g hg using fun i ↦ WithBot.ne_bot_iff_exists.mp (hbot i)
      have hinj : Function.Injective (fun i ↦ (g i).1) := fun i j hij ↦ by_contra fun hne ↦
        hpw hne (e.le_iff_le.mp ((hg i).symm ▸ (hg j).symm ▸
          WithBot.coe_le_coe.mpr (Subtype.mk_le_mk.mpr hij.le)))
      let _ := Classical.decEq Q; let T : Finset Q := Finset.univ.image fun i ↦ (g i).1
      refine ((Finset.card_image_of_injective _ hinj).trans (Fintype.card_fin m)) ▸
        h T (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (g i).2)
          fun x hx y hy hxy hle ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact hpw (fun hij ↦ hxy (congrArg (fun r ↦ (g r).1) hij)) (e.le_iff_le.mp
              ((hg i).symm ▸ (hg j).symm ▸ WithBot.coe_le_coe.mpr (Subtype.mk_le_mk.mpr hle)))

/-- `Masting γ.Quotient ∈ varHbk k` iff every antichain in `G` has size `≤ k` (`1 ≤ k`). -/
theorem mastingQuot_mem_varHbk_iff {A : Bundled.{w} hilbertLanguage.Structure}
    (hA : A ∈ varHi.{w}) [Finite (CmPoset hilbertLanguage A)]
    (G : UpperSet (CmPoset hilbertLanguage A)) {k : ℕ} (hk : 1 ≤ k) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage A)), μ.1
    let _ := quotHilbertAlgebra hA γ; let _ := hilbertStructure (Masting γ.Quotient)
    Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ varHbk.{w} k ↔
      ∀ T : Finset (CmPoset hilbertLanguage A),
        (T : Set (CmPoset hilbertLanguage A)) ⊆ (G : Set (CmPoset hilbertLanguage A)) →
        IsAntichain (· ≤ ·) (T : Set (CmPoset hilbertLanguage A)) → T.card ≤ k := by
  intro γ _ _; let _ := A.str; let _ := Fintype.ofFinite (CmPoset hilbertLanguage A)
  let _ := quotHilbertAlgebra hA γ; let _ := hilbertStructure (Masting γ.Quotient)
  rw [mem_varHbk_iff_cmPosetBoundedWidth (mastingQuot_mem_varHi hA γ) k]
  exact cmPosetBoundedWidth_iff_of_orderIso_withBot (mastingQuotCmPosetOrderIsoWithBot hA G) hk

/-- Zero-expanded characterization of `Masting γ.Quotient ∈ varHoBk k` for `1 ≤ k`. -/
theorem mastingQuot_mem_varHoBk_iff {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) [Finite (CmPoset hilbertZeroLanguage A)]
    (G : UpperSet (CmPoset hilbertZeroLanguage A)) {k : ℕ} (hk : 1 ≤ k) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertZeroLanguage A)), μ.1
    let _ := quotHilbertZeroAlgebra hA γ; let _ := quotHilbertZeroBot γ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ varHoBk.{w} k ↔
      ∀ T : Finset (CmPoset hilbertZeroLanguage A),
        (T : Set (CmPoset hilbertZeroLanguage A)) ⊆ (G : Set (CmPoset hilbertZeroLanguage A)) →
        IsAntichain (· ≤ ·) (T : Set (CmPoset hilbertZeroLanguage A)) → T.card ≤ k := by
  intro γ _ _ _ _; let _ := A.str; let _ := Fintype.ofFinite (CmPoset hilbertZeroLanguage A)
  let _ := quotHilbertZeroAlgebra hA γ; let _ := quotHilbertZeroBot γ
  let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
  have hM_ho := mastingQuot_mem_varHo hA γ
  rw [mem_varHoBk_iff, and_iff_right hM_ho,
    mem_varHbk_iff_cmPosetBoundedWidth (mem_varHi_hilbertZeroToHilbert hM_ho) k]
  exact @cmPosetBoundedWidth_iff_of_orderIso_withBot (Masting γ.Quotient)
    (CmPoset hilbertZeroLanguage A) (hilbertZeroToHilbertStr (Masting γ.Quotient)) _ G
    ((cmPosetHoOrderIsoHi (Masting γ.Quotient)).symm.trans
      (mastingQuotCmPosetHoOrderIsoWithBot hA G)) k hk

private lemma twoHi_cm_eq_bot (μ : CmPoset hilbertLanguage TwoHi.{w}) : μ.1 = ⊥ :=
  (isSimpleStructure_twoHi.eq_bot_or_eq_top μ.1).resolve_right μ.2.ne_top

/-- Two-element Hilbert algebra `TwoHi` belongs to `varHbk k` for every `k ≥ 1`. -/
theorem twoHi_mem_varHbk {k : ℕ} (hk : 1 ≤ k) :
    Bundled.of (c := hilbertLanguage.Structure) TwoHi.{w} ∈ varHbk.{w} k := by
  rw [mem_varHbk_iff_cmPosetBoundedWidth
      (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure TwoHi.{w})) k,
    cmPosetBoundedWidth_def]
  intro m f _ _ hpw; by_contra hm
  exact @hpw ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    (Subtype.mk_le_mk.mpr (by rw [twoHi_cm_eq_bot (f _), twoHi_cm_eq_bot (f _)]))

private lemma twoHi_mem_varHik {k : ℕ} (hk : 1 ≤ k) :
    Bundled.of (c := hilbertLanguage.Structure) TwoHi.{w} ∈ varHik.{w} k := by
  rw [mem_varHik_iff_cmPosetHeightLe
      (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure TwoHi.{w})) k,
    cmPosetHeightLe_def]
  intro m f hf; by_contra hm
  exact (hf (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ from Nat.zero_lt_one)).ne
    (Subtype.ext ((twoHi_cm_eq_bot _).trans (twoHi_cm_eq_bot _).symm))

/-- Two-element Hilbert algebra with zero `TwoHo` belongs to `varHoBk k` for every `k ≥ 1`. -/
theorem twoHo_mem_varHoBk {k : ℕ} (hk : 1 ≤ k) :
    Bundled.of (c := hilbertZeroLanguage.Structure) TwoHo.{w} ∈ varHoBk.{w} k := by
  have heq : hilbertZeroToHilbert (Bundled.of (c := hilbertZeroLanguage.Structure) TwoHo.{w}) =
      Bundled.of (c := hilbertLanguage.Structure) TwoHi.{w} :=
    congrArg (fun s ↦ (⟨TwoHi.{w}, s⟩ : Bundled.{w} hilbertLanguage.Structure))
      (@structure_ext_local hilbertLanguage TwoHi.{w} _ _ _ fun {n} fn _ ↦ by cases fn <;> rfl)
  exact mem_varHoBk_iff.mpr
    ⟨(@mem_varHo_iff (Bundled.of TwoHo.{w})).mpr TwoHi.instIsHilbertZeroStructure,
      heq ▸ twoHi_mem_varHbk hk⟩

/-- **Lemma `lem:bounded-width` (`Hi` case, repaired)**: for `V ⊆ varHi` nontrivial, `k ≥ 1`,
`R_k = V ∩ varHbk k`, `|P_1(n)| = 2^n - 1` and for every `r ≥ 2`, `P_r(n)` uses upper sets
`G` with antichains `≤ k`, `Masting γ.Quotient ∈ V`, and `L ⊂ freeOneSetHi γ`. -/
theorem lem_bounded_width_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    let R_k := V ∩ varHbk.{w} k
    let hRk := SubvarietyClass.isEquationalVariety_inter hV (isEquationalVariety_varHbk k)
    let hRk_sub : R_k ⊆ varHi.{w} := Set.inter_subset_left.trans hVsub
    let _ := finite_freeAlgebra_hi hRk hRk_sub n
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi R_k n)
    let C := CmPoset hilbertLanguage (FreeHi R_k n); let hF := freeAlgebra_mem_varHi hRk hRk_sub n
    have hnt_Rk : ∃ A ∈ R_k, Nontrivial A :=
      ⟨Bundled.of TwoHi.{w}, ⟨nontrivial_var_contains_two_hi hV hVsub hnt, twoHi_mem_varHbk hk⟩,
        TwoHi.instNontrivial⟩
    (Order.depthLayer C 1 = {μ : C | ∃ J : Set (Fin n),
        J ≠ Set.univ ∧ μ.1 = muLayer1Hi R_k hRk hRk_sub hnt_Rk n J} ∧
      Nat.card (Order.depthLayer C 1) = 2 ^ n - 1) ∧
    (∀ r : ℕ, 2 ≤ r →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ j ∈ Finset.Icc 1 (r - 1), Order.depthLayer C j →
        ((G : Set C) ∩ Order.depthLayer C (r - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1; L ⊆ freeOneSetHi γ → L ≠ freeOneSetHi γ →
        (∀ T : Finset C, (T : Set C) ⊆ (G : Set C) → IsAntichain (· ≤ ·) (T : Set C) →
          T.card ≤ k) →
        (hMastV : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) →
        ∃ (hMast : let _ := quotHilbertAlgebra hF γ
            let _ := hilbertStructure (Masting γ.Quotient)
            Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ R_k)
          (hμ : IsCompletelyMeetIrred (muNextHi hF G L hMast)),
          Order.posetPointDepth (⟨muNextHi hF G L hMast, hμ⟩ : C) = r ∧
          cmCover (muNextHi hF G L hMast) = γ ∧ freeOneSetHi (muNextHi hF G L hMast) = L) ∧
      (∀ μ ∈ Order.depthLayer C r,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1; let L := freeOneSetHi μ.1
        (G : Set C) ⊆ ⋃ j ∈ Finset.Icc 1 (r - 1), Order.depthLayer C j ∧
        ((G : Set C) ∩ Order.depthLayer C (r - 1)).Nonempty ∧ L ⊆ freeOneSetHi γ ∧
        L ≠ freeOneSetHi γ ∧ (∀ ν : C, μ < ν → ∃ i : Fin n, i ∈ freeOneSetHi ν.1 ∧ i ∉ L) ∧
        (∀ T : Finset C, (T : Set C) ⊆ (G : Set C) → IsAntichain (· ≤ ·) (T : Set C) →
          T.card ≤ k) ∧
        ∃ (hMast : let _ := quotHilbertAlgebra hF γ
            let _ := hilbertStructure (Masting γ.Quotient)
            Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ R_k),
          μ.1 = muNextHi hF G L hMast)) := by
  intro R_k hRk hRk_sub _ ft C hF hnt_Rk; let _ := ft
  obtain ⟨hgen, _, _⟩ := lem_layers_gen_hi hRk hRk_sub n
  refine ⟨lem_P1_hi hRk hRk_sub hnt_Rk n, fun r hr ↦ ⟨fun G L hG hGne hLsub hLne hAnti hMastV ↦
      ?_, fun μ hμ ↦ ?_⟩⟩
  · exact ⟨⟨hMastV, (@mastingQuot_mem_varHbk_iff _ hF (by exact ft.finite) G k hk).mpr hAnti⟩,
      (hgen r hr).1 G L hG hGne hLsub hLne _⟩
  · obtain ⟨hG, hGne, hLsub, hLne, hstr, hMast, hker⟩ := (hgen r hr).2 μ hμ
    exact ⟨hG, hGne, hLsub, hLne, hstr,
      (@mastingQuot_mem_varHbk_iff _ hF (by exact ft.finite) _ k hk).mp hMast.2, hMast, hker⟩

/-- **Lemma `lem:bounded-width` (`Ho` case, repaired)**: zero-expanded analogue of
`lem_bounded_width_hi` for `V₀ ⊆ varHo` nontrivial, `k ≥ 1`, `R₀_k = V₀ ∩ varHoBk k`. -/
theorem lem_bounded_width_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    let R₀_k := V₀ ∩ varHoBk.{w} k
    let hR0k := SubvarietyClass.isEquationalVariety_inter hV₀ (isEquationalVariety_varHoBk k)
    let hR0k_sub : R₀_k ⊆ varHo.{w} := Set.inter_subset_left.trans hV₀sub
    let _ := finite_freeAlgebra_ho hR0k hR0k_sub n
    let _ := fintypeCmPoset (L := hilbertZeroLanguage) (M := FreeHo R₀_k n)
    let C := CmPoset hilbertZeroLanguage (FreeHo R₀_k n)
    let hF := freeAlgebra_mem_varHo hR0k hR0k_sub n
    have hnt_R0k : ∃ A ∈ R₀_k, Nontrivial A :=
      ⟨Bundled.of TwoHo.{w},
        ⟨nontrivial_var_contains_two_ho hV₀ hV₀sub hnt, twoHo_mem_varHoBk hk⟩,
        TwoHi.instNontrivial⟩
    (Order.depthLayer C 1 =
        {μ : C | ∃ J : Set (Fin n), μ.1 = muLayer1Ho R₀_k hR0k hR0k_sub hnt_R0k n J} ∧
      Nat.card (Order.depthLayer C 1) = 2 ^ n) ∧
    (∀ r : ℕ, 2 ≤ r →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ j ∈ Finset.Icc 1 (r - 1), Order.depthLayer C j →
        ((G : Set C) ∩ Order.depthLayer C (r - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1; L ⊆ freeOneSetHo γ → L ≠ freeOneSetHo γ →
        (∀ T : Finset C, (T : Set C) ⊆ (G : Set C) → IsAntichain (· ≤ ·) (T : Set C) →
          T.card ≤ k) →
        (hMastV : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
          let _ := mastingBot (A := γ.Quotient)
          let _ := hilbertZeroStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ V₀) →
        ∃ (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
            let _ := mastingBot (A := γ.Quotient)
            let _ := hilbertZeroStructure (Masting γ.Quotient)
            Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ R₀_k)
          (hμ : IsCompletelyMeetIrred (muNextHo hF G L hMast)),
          Order.posetPointDepth (⟨muNextHo hF G L hMast, hμ⟩ : C) = r ∧
          cmCover (muNextHo hF G L hMast) = γ ∧ freeOneSetHo (muNextHo hF G L hMast) = L) ∧
      (∀ μ ∈ Order.depthLayer C r,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1; let L := freeOneSetHo μ.1
        (G : Set C) ⊆ ⋃ j ∈ Finset.Icc 1 (r - 1), Order.depthLayer C j ∧
        ((G : Set C) ∩ Order.depthLayer C (r - 1)).Nonempty ∧ L ⊆ freeOneSetHo γ ∧
        L ≠ freeOneSetHo γ ∧ (∀ ν : C, μ < ν → ∃ i : Fin n, i ∈ freeOneSetHo ν.1 ∧ i ∉ L) ∧
        (∀ T : Finset C, (T : Set C) ⊆ (G : Set C) → IsAntichain (· ≤ ·) (T : Set C) →
          T.card ≤ k) ∧
        ∃ (hMast : let _ := quotHilbertZeroAlgebra hF γ; let _ := quotHilbertZeroBot γ
            let _ := mastingBot (A := γ.Quotient)
            let _ := hilbertZeroStructure (Masting γ.Quotient)
            Bundled.of (c := hilbertZeroLanguage.Structure) (Masting γ.Quotient) ∈ R₀_k),
          μ.1 = muNextHo hF G L hMast)) := by
  intro R₀_k hR0k hR0k_sub _ ft C hF hnt_R0k; let _ := ft
  obtain ⟨hgen, _, _⟩ := lem_layers_gen_ho hR0k hR0k_sub n
  refine ⟨lem_P1_ho hR0k hR0k_sub hnt_R0k n, fun r hr ↦ ⟨fun G L hG hGne hLsub hLne hAnti hMastV ↦
      ?_, fun μ hμ ↦ ?_⟩⟩
  · exact ⟨⟨hMastV, (@mastingQuot_mem_varHoBk_iff _ hF (by exact ft.finite) G k hk).mpr hAnti⟩,
      (hgen r hr).1 G L hG hGne hLsub hLne _⟩
  · obtain ⟨hG, hGne, hLsub, hLne, hstr, hMast, hker⟩ := (hgen r hr).2 μ hμ
    exact ⟨hG, hGne, hLsub, hLne, hstr,
      (@mastingQuot_mem_varHoBk_iff _ hF (by exact ft.finite) _ k hk).mp hMast.2, hMast, hker⟩

private lemma eq_of_mem_depthLayer_one_le {P : Type*} [PartialOrder P] [Fintype P]
    {μ ν : P} (hμ : μ ∈ Order.depthLayer P 1) (hle : μ ≤ ν) : ν = μ := by
  by_contra hne
  have := Order.posetPointDepth_strict_anti (lt_of_le_of_ne hle (Ne.symm hne))
  have := Order.one_le_posetPointDepth ν; rw [Order.mem_depthLayer_iff] at hμ; omega

private lemma iInf_Ici_cm_eq {L : Language.{0, 0}} {A : Type w} [L.Structure A]
    (μ : CmPoset L A) : (⨅ ν ∈ (UpperSet.Ici μ : Set (CmPoset L A)), ν.1) = μ.1 :=
  le_antisymm (iInf₂_le μ (UpperSet.mem_Ici_iff.mpr le_rfl)) (le_iInf₂ fun _ hν ↦ hν)

/-- **Counterexample 1 to unamended `lem:bounded-width`**: for `V = varHik 1`, `k = 2`, `n = 2`,
`(G, L)` satisfies all printed conditions yet `Masting γ.Quotient ∉ V` and `P_2(2) = ∅`. -/
theorem counterexample_boundedWidth_missing_mem_var :
    let V := varHik.{0} 1; let R₂ := V ∩ varHbk.{0} 2
    let hR₂ := SubvarietyClass.isEquationalVariety_inter (isEquationalVariety_varHik 1)
      (isEquationalVariety_varHbk 2)
    let hR₂_sub : R₂ ⊆ varHi.{0} := Set.inter_subset_left.trans fun _ h ↦ (mem_varHik_iff.mp h).1
    let _ := finite_freeAlgebra_hi hR₂ hR₂_sub 2
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi R₂ 2)
    let C := CmPoset hilbertLanguage (FreeHi R₂ 2); let hF := freeAlgebra_mem_varHi hR₂ hR₂_sub 2
    ∃ (G : UpperSet C) (L : Set (Fin 2)),
      (G : Set C) ⊆ ⋃ j ∈ Finset.Icc 1 1, Order.depthLayer C j ∧
      ((G : Set C) ∩ Order.depthLayer C 1).Nonempty ∧
      let γ := ⨅ μ ∈ (G : Set C), μ.1
      L ⊆ freeOneSetHi γ ∧ L ≠ freeOneSetHi γ ∧
      (∀ T : Finset C, (T : Set C) ⊆ (G : Set C) → IsAntichain (· ≤ ·) (T : Set C) →
        T.card ≤ 2) ∧
      (let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
       Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∉ V) ∧
      Order.depthLayer C 2 = ∅ := by
  intro V R₂ hR₂ hR₂_sub _ ft C hF; let _ := ft
  have hnt : ∃ A ∈ R₂, Nontrivial A :=
    ⟨Bundled.of TwoHi.{0}, ⟨twoHi_mem_varHik le_rfl, twoHi_mem_varHbk (by decide)⟩,
      TwoHi.instNontrivial⟩
  let J : Set (Fin 2) := {0}
  have hJ : J ≠ Set.univ := fun h ↦
    absurd (h ▸ Set.mem_univ _ : (1 : Fin 2) ∈ J) (by simp [J])
  let μ₀ : C :=
    ⟨muLayer1Hi R₂ hR₂ hR₂_sub hnt 2 J, muLayer1Hi_isCompletelyMeetIrred hR₂ hR₂_sub hnt hJ⟩
  have hμ₀_l : μ₀ ∈ Order.depthLayer C 1 := muLayer1Hi_mem_depthLayer_one hR₂ hR₂_sub hnt hJ
  let G : UpperSet C := UpperSet.Ici μ₀
  refine ⟨G, ∅, fun ν hν ↦ Set.mem_iUnion₂.mpr
      ⟨1, by simp, (eq_of_mem_depthLayer_one_le hμ₀_l hν) ▸ hμ₀_l⟩,
    ⟨μ₀, UpperSet.mem_Ici_iff.mpr le_rfl, hμ₀_l⟩, Set.empty_subset _,
    fun h0 ↦ absurd (h0 ▸ (iInf_Ici_cm_eq μ₀) ▸ mem_freeOneSetHi_iff.mpr
      ((muLayer1Hi_one_iot_iff (V := R₂) hR₂ hR₂_sub hnt J 0).mpr rfl) :
      (0 : Fin 2) ∈ (∅ : Set (Fin 2))) (Set.notMem_empty _),
    fun T hTG _ ↦ by
      let _ := Classical.decEq C
      exact (Finset.card_le_card (Finset.subset_singleton_iff'.mpr
        fun ν hν ↦ eq_of_mem_depthLayer_one_le hμ₀_l (hTG hν))).trans (by simp),
    @mastingQuot_not_mem_varHik_of_layer _ hF ft 1 G ⟨μ₀, UpperSet.mem_Ici_iff.mpr le_rfl, hμ₀_l⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
      have hdepth : Order.posetDepth C ≤ 1 := (cmPosetHeightLe_iff_posetDepth_le _ 1).mp
        ((mem_varHik_iff_cmPosetHeightLe hF 1).mp (freeAlgebra_mem_of_variety hR₂ 2).1)
      rw [Order.mem_depthLayer_iff] at hμ; have := Order.posetPointDepth_le_posetDepth μ; omega⟩

/-- **Counterexample 2 to unamended `lem:bounded-width`**: for `V = varHi`, `k = 2`, `n = 3`,
layer `P_3(3)` (`r = 3 > k = 2`) is nonempty. -/
theorem counterexample_boundedWidth_layer_gt_width :
    let R₂ := varHi.{0} ∩ varHbk.{0} 2
    let hR₂ := SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHi
      (isEquationalVariety_varHbk 2)
    let hR₂_sub : R₂ ⊆ varHi.{0} := Set.inter_subset_left
    let _ := finite_freeAlgebra_hi hR₂ hR₂_sub 3
    let _ := fintypeCmPoset (L := hilbertLanguage) (M := FreeHi R₂ 3)
    Order.depthLayer (CmPoset hilbertLanguage (FreeHi R₂ 3)) 3 ≠ ∅ := by
  intro R₂ hR₂ hR₂_sub _ ft; let _ := ft
  let C := CmPoset hilbertLanguage (FreeHi R₂ 3); let hF := freeAlgebra_mem_varHi hR₂ hR₂_sub 3
  have hnt : ∃ A ∈ R₂, Nontrivial A :=
    ⟨Bundled.of TwoHi.{0}, ⟨(@mem_varHi_iff (Bundled.of TwoHi.{0})).mpr
      (instIsHilbertStructureOfHilbertStructure TwoHi.{0}), twoHi_mem_varHbk (by decide)⟩,
      TwoHi.instNontrivial⟩
  let J₁ : Set (Fin 3) := {1, 2}
  have hJ₁ : J₁ ≠ Set.univ := fun h ↦
    absurd (h ▸ Set.mem_univ _ : (0 : Fin 3) ∈ J₁) (by simp [J₁])
  let μ₁ : C :=
    ⟨muLayer1Hi R₂ hR₂ hR₂_sub hnt 3 J₁, muLayer1Hi_isCompletelyMeetIrred hR₂ hR₂_sub hnt hJ₁⟩
  have hμ₁_l : μ₁ ∈ Order.depthLayer C 1 := muLayer1Hi_mem_depthLayer_one hR₂ hR₂_sub hnt hJ₁
  let G₁ : UpperSet C := UpperSet.Ici μ₁; let L₂ : Set (Fin 3) := {2}
  have hMast₁ : let _ := quotHilbertAlgebra hF (⨅ ν ∈ (G₁ : Set C), ν.1)
      let _ := hilbertStructure (Masting (⨅ ν ∈ (G₁ : Set C), ν.1).Quotient)
      Bundled.of (c := hilbertLanguage.Structure)
        (Masting (⨅ ν ∈ (G₁ : Set C), ν.1).Quotient) ∈ R₂ :=
    ⟨mastingQuot_mem_varHi hF _, (@mastingQuot_mem_varHbk_iff _ hF (by exact ft.finite) G₁ 2
      (by decide)).mpr fun (T : Finset C) hT _ ↦ by
        let _ := Classical.decEq C
        exact (Finset.card_le_card (Finset.subset_singleton_iff'.mpr
          fun ν hν ↦ eq_of_mem_depthLayer_one_le hμ₁_l (hT hν))).trans (by simp)⟩
  obtain ⟨hμ₂_cm, hμ₂_d, hμ₂_cov, hμ₂_one⟩ :=
    ((lem_layers_gen_hi hR₂ hR₂_sub 3).1 2 le_rfl).1 G₁ L₂
      (fun ν hν ↦ Set.mem_iUnion₂.mpr
        ⟨1, by simp, (eq_of_mem_depthLayer_one_le hμ₁_l hν) ▸ hμ₁_l⟩)
      ⟨μ₁, UpperSet.mem_Ici_iff.mpr le_rfl, hμ₁_l⟩
      (fun i hi ↦ by
        rw [iInf_Ici_cm_eq]; change i ∈ freeOneSetHi (muLayer1Hi R₂ hR₂ hR₂_sub hnt 3 J₁)
        rw [mem_freeOneSetHi_iff, muLayer1Hi_one_iot_iff (V := R₂)]; simp_all [L₂, J₁])
      (fun heq ↦ absurd (heq ▸ (iInf_Ici_cm_eq μ₁) ▸ mem_freeOneSetHi_iff.mpr
          ((muLayer1Hi_one_iot_iff (V := R₂) hR₂ hR₂_sub hnt J₁ 1).mpr (by simp [J₁])) :
          (1 : Fin 3) ∈ L₂) (by simp [L₂]))
      hMast₁
  let μ₂ : C := ⟨muNextHi hF G₁ L₂ hMast₁, hμ₂_cm⟩; let G₂ : UpperSet C := UpperSet.Ici μ₂
  have hMast₂ : let _ := quotHilbertAlgebra hF (⨅ ν ∈ (G₂ : Set C), ν.1)
      let _ := hilbertStructure (Masting (⨅ ν ∈ (G₂ : Set C), ν.1).Quotient)
      Bundled.of (c := hilbertLanguage.Structure)
        (Masting (⨅ ν ∈ (G₂ : Set C), ν.1).Quotient) ∈ R₂ :=
    ⟨mastingQuot_mem_varHi hF _, (@mastingQuot_mem_varHbk_iff _ hF (by exact ft.finite) G₂ 2
      (by decide)).mpr fun (T : Finset C) hT _ ↦ by
        let _ := Classical.decEq C
        refine (Finset.card_le_card (show T ⊆ {μ₂, μ₁} from fun ν hν ↦ ?_)).trans
          Finset.card_le_two
        rcases eq_or_lt_of_le (UpperSet.mem_Ici_iff.mp (hT hν)) with rfl | hlt
        · simp
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (eq_of_mem_depthLayer_one_le hμ₁_l <| Subtype.mk_le_mk.mpr <|
            (le_of_eq (iInf_Ici_cm_eq μ₁).symm).trans <|
              (le_of_eq hμ₂_cov.symm).trans (cmCover_le_of_lt hlt))⟩
  obtain ⟨hμ₃_cm, hμ₃_d, _⟩ := ((lem_layers_gen_hi hR₂ hR₂_sub 3).1 3 (by decide)).1 G₂ ∅
    (fun ν hν ↦ Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
      ⟨Order.one_le_posetPointDepth ν,
        (Order.posetPointDepth_antitone (UpperSet.mem_Ici_iff.mp hν)).trans_eq hμ₂_d⟩,
      Order.mem_depthLayer_iff.mpr rfl⟩)
    ⟨μ₂, UpperSet.mem_Ici_iff.mpr le_rfl, Order.mem_depthLayer_iff.mpr hμ₂_d⟩ (Set.empty_subset _)
    (fun h0 ↦ absurd (h0 ▸ (iInf_Ici_cm_eq μ₂) ▸ hμ₂_one ▸ rfl : (2 : Fin 3) ∈ (∅ : Set (Fin 3)))
      (Set.notMem_empty _))
    hMast₂
  exact Set.Nonempty.ne_empty ⟨⟨_, hμ₃_cm⟩, Order.mem_depthLayer_iff.mpr hμ₃_d⟩

/-- Bounded-width free representation corollary for `R_k = V ∩ varHbk k` (`Hi` case). -/
theorem thm_free_Hbk_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let R_k := V ∩ varHbk.{w} k
    let hRk := SubvarietyClass.isEquationalVariety_inter hV (isEquationalVariety_varHbk k)
    let hRk_sub : R_k ⊆ varHi.{w} := Set.inter_subset_left.trans hVsub
    let _ := acHilbertStr (CmPoset hilbertLanguage (FreeHi R_k n))
    Nonempty (FreeHi R_k n ≃[hilbertLanguage] freeHiRepSubalgebra hRk hRk_sub hn) :=
  ⟨thm_free_hilbert_alg _ _ hn⟩

/-- Bounded-width free representation corollary for `R₀_k = V₀ ∩ varHoBk k` (`Ho` case). -/
theorem thm_free_HoBk_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let R₀_k := V₀ ∩ varHoBk.{w} k
    let hR0k := SubvarietyClass.isEquationalVariety_inter hV₀ (isEquationalVariety_varHoBk k)
    let hR0k_sub : R₀_k ⊆ varHo.{w} := Set.inter_subset_left.trans hV₀sub
    let _ := acHilbertZeroStr (CmPoset hilbertZeroLanguage (FreeHo R₀_k n))
    Nonempty (FreeHo R₀_k n ≃[hilbertZeroLanguage] freeHoRepSubalgebra hR0k hR0k_sub hn) :=
  ⟨thm_free_hi0_alg _ _ hn⟩

/-- Bounded-width free representation corollary for `W ∩ varBrBk k` (`Br` case). -/
theorem thm_free_BrBk_br (W : SubvarietyClass varBr.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let W_k : SubvarietyClass varBr.{w} :=
      ⟨(W : Set _) ∩ varBrBk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W.isVariety (isEquationalVariety_varBrBk k),
        Set.inter_subset_left.trans W.subset⟩
    let V_k : Set (Bundled.{w} hilbertLanguage.Structure) := (subvarietyEmbedBrHi W_k : Set _)
    let _ := acBrouwerianStr (CmPoset hilbertLanguage (FreeHi V_k n))
    V_k = (subvarietyEmbedBrHi W : Set _) ∩ varHbk.{w} k ∧
    Nonempty (FreeBr W_k n ≃[brouwerianLanguage] AcAlg (CmPoset hilbertLanguage (FreeHi V_k n))) ∧
    Substructure.closure brouwerianLanguage (⋃ i : Fin n,
      {C : AcAlg (CmPoset hilbertLanguage (FreeHi V_k n)) |
        (C : Set _) ⊆ cmMapSSet hilbertLanguage hilbertOneTerm
          (FreeAlgebra.iot V_k _ (ULift.up i))}) = ⊤ :=
  ⟨subvarietyEmbedBrHi_inter_varBrBk W k, thm_free_br_semi _ hn⟩

/-- Bounded-width free representation corollary for `W₀ ∩ varBoBk k` (`Bo` case). -/
theorem thm_free_BoBk_bo (W₀ : SubvarietyClass varBo.{w}) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let W₀_k : SubvarietyClass varBo.{w} :=
      ⟨(W₀ : Set _) ∩ varBoBk.{w} k,
        SubvarietyClass.isEquationalVariety_inter W₀.isVariety (isEquationalVariety_varBoBk k),
        Set.inter_subset_left.trans W₀.subset⟩
    let V₀_k : Set (Bundled.{w} hilbertZeroLanguage.Structure) :=
      (subvarietyEmbedBoHo W₀_k : Set _)
    let _ := acBrouwerianZeroStr (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))
    let _ : Finite (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) :=
      @cmPoset_finite_of_finite hilbertZeroLanguage (FreeHo V₀_k n) _
        (finite_freeAlgebra_ho (V₀ := V₀_k) (subvarietyEmbedBoHo W₀_k).isVariety
          (subvarietyEmbedBoHo W₀_k).subset n)
    let _ := Fintype.ofFinite (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))
    V₀_k = (subvarietyEmbedBoHo W₀ : Set _) ∩ varHoBk.{w} k ∧
    Nonempty (FreeBo W₀_k n ≃[brouwerianZeroLanguage]
      AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n))) ∧
    Substructure.closure brouwerianZeroLanguage
      ((⋃ i : Fin n, {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) |
        (C : Set _) ⊆ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
          (FreeAlgebra.iot V₀_k _ (ULift.up i))}) ∪
      {C : AcAlg (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) |
        (C : Set _) ⊆ Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo V₀_k n)) 1}) = ⊤ :=
  ⟨subvarietyEmbedBoHo_inter_varBoBk W₀ k, thm_free_br_semi_0 _ hn⟩

end BoundedWidthFree

end Papers.arxiv_2607_18852
